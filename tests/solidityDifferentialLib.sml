structure solidityDifferentialLib :> solidityDifferentialLib =
struct

open HolKernel boolLib bossLib solidityDifferentialTheory solidityBytecodeTheory
     solidityBytecodeLib cv_transLib intLib wordsLib

val ERR = mk_HOL_ERR "solidityDifferentialLib"

val result_output = ref (NONE : TextIO.outstream option)

fun with_results path run =
  let
    val stream = TextIO.openOut path
    val previous = !result_output
    fun close () = (result_output := previous; TextIO.closeOut stream)
  in
    result_output := SOME stream;
    (run () handle e => (close (); raise e));
    close ()
  end

fun emit_result prefix fields =
  let val line = prefix ^ json_object fields ^ "\n" in
    print line;
    case !result_output of
      NONE => ()
    | SOME stream => (TextIO.output (stream, line); TextIO.flushOut stream)
  end

fun emit fields = emit_result "differential-result: " fields

fun prepared_constants prefix (prepared : solidityPrepareLib.prepared) =
  let
    (* Each constant is defined as preparation's, which is translated already:
     * translating a large unit's whole term again took hours. *)
    fun constant name def =
      let val th = define (prefix ^ name) (lhs (concl def)) in
        cv_auto_trans th; TRANS th def
      end
    val unit_def = constant "_unit" (#unit_def prepared)
    val program_def = constant "_program" (#program_def prepared)
    fun named name th = save_thm (prefix ^ name,
      REWRITE_RULE [SYM unit_def, SYM program_def] th)
    val _ = named "_source_valid" (#source_valid prepared)
    val _ = named "_elaborates" (#elaborates prepared)
    val _ = named "_program_wf" (#core_wf prepared)
    (* Independently calculate every supplied solc struct layout. This also
     * runs for suites whose cases never navigate a struct field. *)
    fun check_layouts c =
      let val structs = record_field "contract_structs" c in
        EQT_ELIM (cv_eval
          “SOME (computed_struct_layouts (LENGTH ^structs) ^structs) =
           elab_struct_layouts ^structs”)
      end
    val _ = save_thm (prefix ^ "_struct_layouts_match_solc",
      LIST_CONJ (map check_layouts
        (fst (listSyntax.dest_list (record_field "unit_contracts" (#unit prepared))))))
  in
    (lhs (concl unit_def), lhs (concl program_def))
  end

(* The contract's immutables, by name, and, from the artifact, the offsets in
 * its deployed code of each immutable the code reads. An artifact exported
 * without the offsets serves only a contract without immutables. *)

fun unit_immutables unit artifact source contract =
  let
    val names =
      case fst (listSyntax.dest_list (record_field "unit_contracts" unit)) of
        c :: _ =>
          map (fn v =>
                 (stringSyntax.fromHOLstring (record_field "var_name" v),
                  IntInf.fromInt (numSyntax.int_of_term
                    (record_field "node_id" (record_field "var_info" v)))))
            (fst (listSyntax.dest_list (record_field "contract_immutables" c)))
      | [] => []
    val path = map JSONUtil.SEL ["output", "contracts", source, contract, "evm",
                                 "deployedBytecode", "immutableReferences"]
    val kvs =
      case (SOME (JSONUtil.get (artifact, path)) handle _ => NONE) of
        SOME (JSON.OBJECT kvs) => kvs
      | SOME _ => fail "immutableReferences is not an object"
      | NONE =>
          if null names then []
          else fail "the artifact lists no immutableReferences"
    fun entry (k, JSON.ARRAY rs) =
          pairSyntax.mk_pair (num_term (decimal k),
            listSyntax.mk_list
              (map (fn r => num_term (integer (field r "start"))) rs,
               numSyntax.num))
      | entry _ = fail "an immutable's references are a list"
  in
    {names = names,
     refs = listSyntax.mk_list (map entry (named_immutable_references kvs), “:num # num list”)}
  end

(* The fuel the core run of a case is given: the case's own, or the corpus's
 * for one that declares none. The Yul run has its own (yul_fuel below) and
 * does not read this.
 *)
fun case_fuel c fuel =
  case JSONUtil.findField c "fuel" of SOME v => integer v | NONE => fuel

fun run_case {suite, code, initcode, fixture, immutables, unit, program, fuel, bytecode} c =
  let
    val case_name = name_field c "name"
    val theorem = suite ^ "_" ^ case_name
    val fuel = case_fuel c fuel
    val input = call_input initcode c

    val expect = expectation (field c "expect")
    val case_tm = case_term fixture immutables input c
    val verdict_tm =
      list_mk_comb (prim_mk_const {Thy = "solidityDifferential",
                                   Name = "differential_verdict"},
                    [code, unit, program, num_term fuel, case_tm])
    val verdict =
      case bytecode of
        NONE => cv_eval verdict_tm
      | SOME theory =>
          let
            val cached = DB.fetch theory ("bytecode_" ^ theorem)
            val cached_input = rand (lhs (concl cached))
            val prepared = “prepared_evm_input ^code ^unit ^case_tm”
            val bridge_result = cv_eval “^prepared = INR ^cached_input”
          in
            if not (rhs (concl bridge_result) ~~ T) andalso
               sumSyntax.is_inl (rhs (concl (cv_eval prepared))) then
              cv_eval verdict_tm
            else let
            val () = if rhs (concl bridge_result) ~~ T then () else
              let
                val checks =
                  [("accounts", “case ^prepared of INL d => F | INR (a,t,r) => a = FST ^cached_input”),
                   ("transaction", “case ^prepared of INL d => F | INR (a,t,r) => t = FST (SND ^cached_input)”),
                   ("immutable references", “case ^prepared of INL d => F | INR (a,t,r) => r = SND (SND ^cached_input)”)]
                val different = List.filter
                  (fn (_, tm) => not (rhs (concl (cv_eval tm)) ~~ T)) checks
              in
                fail ("prepared EVM input differs from cached bytecode input: " ^
                      String.concatWith ", " (map #1 different))
              end
            val bridge = EQT_ELIM bridge_result
            val unfolded =
              (REWRITE_CONV [evm_execution_def, bridge, sumTheory.sum_case_def]
               THENC DEPTH_CONV BETA_CONV)
                “evm_execution ^code ^unit ^case_tm”
            val (gas_bad, invalid_gas, _) = boolSyntax.dest_cond (rhs (concl unfolded))
            val gas_check = cv_eval gas_bad
            val expected =
              if rhs (concl gas_check) ~~ T then invalid_gas
              else if rhs (concl gas_check) ~~ F then rhs (concl cached)
              else fail "gas evidence check did not reduce to a boolean"
            val evm = CONV_RULE
              (RAND_CONV
                (RATOR_CONV (RATOR_CONV (RAND_CONV (K gas_check)))
                 THENC REWRITE_CONV [cached])) unfolded
            val () = if rhs (concl evm) ~~ expected then () else
              fail "cached bytecode result was not substituted completely"
          in
            (PURE_REWRITE_CONV [differential_verdict_def, evm] THENC cv_eval) verdict_tm
            end
          end
    val result = rhs (concl verdict)
    val base = [("kind", json_string "case"), ("suite", json_string suite),
                ("case", json_string case_name)]
  in
    if is_con "Agree" result then
      let
        val agrees_tm = list_mk_comb (prim_mk_const {Thy = "solidityDifferential",
                                                     Name = "differential_agrees"},
                                      snd (strip_comb verdict_tm))
        val th = EQT_ELIM ((PURE_REWRITE_CONV [differential_agrees_def, verdict]
                            THENC REWRITE_CONV [is_agreement_def]) agrees_tm)
        val _ = save_thm (theorem, th)
      in
        emit (base @ [("status", json_string "agree"),
                      ("theorem", json_string theorem),
                      ("outcome", outcome_json (rand result))]);
        true
      end
    else if is_con "LogMismatch" result orelse is_con "LogUnexpected" result then
      let
        val mismatch = is_con "LogMismatch" result
        val (bytecode, other) =
          case snd (strip_comb result) of
            [b, x] => (b, x)
          | _ => raise ERR "run_case" "unexpected verdict"
      in
        emit (base @ [("status", json_string (if mismatch then "log-mismatch"
                                              else "log-unexpected")),
                      ("bytecode_logs", logs_json bytecode),
                      (if mismatch then "source_logs" else "expected_logs",
                       logs_json other)]);
        false
      end
    else if is_con "MemorySizeMismatch" result then
      let
        fun size tm = if optionSyntax.is_some tm then
                        json_string (term_to_string (optionSyntax.dest_some tm))
                      else json_string "none"
        val (bytecode, source, expected) =
          case snd (strip_comb result) of
            [b, s, e] => (b, s, e)
          | _ => raise ERR "run_case" "unexpected verdict"
      in
        emit (base @ [("status", json_string "memory-size-mismatch"),
                      ("bytecode_memory_size", size bytecode),
                      ("source_memory_size", size source),
                      ("expected_memory_size", json_string (term_to_string expected))]);
        false
      end
    else if is_con "MemoryMismatch" result then
      let
        fun memory tm = if optionSyntax.is_some tm then
                          json_string (hex_of_bytes (optionSyntax.dest_some tm))
                        else json_string "none"
        val (bytecode, source) =
          case snd (strip_comb result) of
            [b, s] => (b, s)
          | _ => raise ERR "run_case" "unexpected verdict"
      in
        emit (base @ [("status", json_string "memory-mismatch"),
                      ("bytecode_memory", memory bytecode),
                      ("source_memory", memory source)]);
        false
      end
    else if is_con "StorageMismatch" result orelse is_con "StorageUnexpected" result
    then
      let
        (* a mismatch carries the source's storage, an unexpected result the
         * expected one; in the latter both runs ended with the first *)
        val mismatch = is_con "StorageMismatch" result
        val (bytecode, other) =
          case snd (strip_comb result) of
            [b, x] => (b, x)
          | _ => raise ERR "run_case" "unexpected verdict"
      in
        emit (base @ [("message", json_string
                        "Complete storage is compared; displayed values cover the listed slots."),
                      ("status", json_string (if mismatch then "storage-mismatch"
                                              else "storage-unexpected")),
                      ("bytecode_storage", storage_json bytecode),
                      (if mismatch then "source_storage" else "expected_storage",
                       storage_json other)]);
        false
      end
    else
      let
        val expected = rhs (concl (cv_eval
                         (list_mk_comb (prim_mk_const {Thy = "solidityDifferential",
                                                       Name = "expected_outcome"},
                                        [unit, input, expect]))))
        val (kind, args) = strip_comb result
        val (bytecode, source) =
          case (fst (dest_const kind), args) of
            ("Unexpected", [agreed, _]) => (agreed, agreed)
          | (_, [b, s]) => (b, s)
          | _ => raise ERR "run_case" "unexpected verdict"
      in
        emit (base @ [("status", json_string (String.map Char.toLower
                                                (fst (dest_const kind)))),
                      ("bytecode", outcome_json bytecode),
                      ("source", outcome_json source),
                      ("expected", outcome_json expected)]);
        false
      end
  end
  handle e =>
    (emit [("kind", json_string "case"), ("suite", json_string suite),
           ("case", json_string (string_field c "name" handle _ => "?")),
           ("status", json_string "error"),
           ("message", json_string (General.exnMessage e))];
     false)

(* Suites *)

fun suite_failure suite status message =
  (emit [("kind", json_string "suite"), ("suite", json_string suite),
         ("status", json_string status), ("message", json_string message)];
   false)

(* The importer keeps the one contract no other inherits; the bytecode
 * compared must be that contract's, on both sides of the comparison.
 *)

fun check_unit_contracts prepared contract =
  let
    val names =
      map (stringSyntax.fromHOLstring o record_field "contract_name")
        (fst (listSyntax.dest_list
                (record_field "unit_contracts" (#unit prepared))))
  in
    if names = [contract] then ()
    else fail ("the unit's contracts are [" ^ String.concatWith ", " names ^
               "], not " ^ contract)
  end

(* The corpus checks supported features, so each of its functions and its
 * creation must be supported: a function the frontend marks unsupported, or
 * a creation without a procedure, fails the suite. *)
fun check_supported (prepared : solidityPrepareLib.prepared) =
  case (List.filter (isSome o #reason) (#functions prepared), #creation prepared) of
    ([], []) => ()
  | ([], lines) => fail ("unsupported creation: " ^ String.concatWith "; " lines)
  | (fs, _) => fail ("unsupported functions: " ^
                String.concatWith "; "
                  (map (fn {name, reason, ...} => name ^ ": " ^ valOf reason) fs))

fun prepare_fixture artifact source contract links =
  let
    val template = solidityPrepareLib.prepare_contract_template artifact source contract
    val addresses = map (fn (key, address) =>
      (solidityLinkLib.key_term key, word_term 160 address)) links
    val prepared = solidityPrepareLib.prepare_bound template addresses
  in
    {artifact = artifact, prepared = prepared}
  end

fun run_suite_with_bytecode read bytecode root fuel s =
  let
    val suite = name_field s "name"
    val prefix = "corpus_" ^ suite
    val artifact = root ^ "/" ^ string_field s "artifact"
    val source = string_field s "source"
    val contract = string_field s "contract"
    val cases = array_field s "cases"
  in
    let
      val input = read {root = root, path = artifact}
      val links = fixture_links s
      val checked = prepare_fixture input source (SOME contract) links
      val () = check_unit_contracts (#prepared checked) contract
      val () = check_supported (#prepared checked)
      val (unit, program) = prepared_constants prefix (#prepared checked)
      val code = deployed_code_constant (prefix ^ "_code") links
                   (#artifact checked) source contract “contract_address”
      (* Defined once, by the suite's first creation case. *)
      val initcode_constant = ref NONE
      fun initcode () =
        case !initcode_constant of
          SOME tm => tm
        | NONE =>
            let val tm = code_constant (prefix ^ "_initcode") "bytecode" links
                           (#artifact checked) source contract
            in initcode_constant := SOME tm; tm end
      val fixture = fixture_code root prefix s (#artifact checked) links
      val () = emit [("kind", json_string "suite"),
                     ("suite", json_string suite),
                     ("status", json_string "ok"),
                     ("theorems", json_array (map json_string
                       [prefix ^ "_elaborates", prefix ^ "_program_wf"]))]
      val immutables = unit_immutables (#unit (#prepared checked))
                         (#artifact checked) source contract
      val env = {suite = suite, code = code, initcode = initcode, fixture = fixture,
                 immutables = immutables, unit = unit, program = program,
                 fuel = fuel, bytecode = bytecode}
    in
      List.foldl (fn (c, ok) => run_case env c andalso ok) true cases
    end
  end
  handle solidityPrepareLib.PreparationError (kind, message) =>
           suite_failure (string_field s "name" handle _ => "?")
             (solidityPrepareLib.failure_name kind) message
       | CorpusError msg => suite_failure (string_field s "name" handle _ => "?")
                              "error" msg
       | e as HOL_ERR _ => suite_failure (string_field s "name" handle _ => "?")
                             "error" (General.exnMessage e)

fun read_for_pin pin {root, path} =
  solidityPrepareLib.read_artifact_for_pin {pin = pin, root = root, path = path}

(* The source side reuses its suite's independently checked bytecode results. *)
fun run_suite_file_with prepare {root, suite_file, fuel, bytecode_theory} =
  if run_suite_with_bytecode prepare
       (SOME bytecode_theory) root fuel
       (JSONParser.parseFile (root ^ "/" ^ suite_file)) then ()
  else raise ERR "run_suite_file" "differential suite failed"

fun run_suite_file args =
  run_suite_file_with solidityPrepareLib.read_artifact args

fun run_suite_file_for_pin {root, suite_file, fuel, bytecode_theory, pin} =
  run_suite_file_with (read_for_pin pin)
    {root = root, suite_file = suite_file, fuel = fuel, bytecode_theory = bytecode_theory}

(* Suite paths are relative to the corpus config; artifact/source paths remain
 * relative to the repository root. Inline suites support standalone corpora. *)
fun corpus_suites path v =
  case JSONUtil.findField v "suite_directory" of
      NONE => array_field v "suites"
    | SOME value =>
        let
          val () = if JSONUtil.hasField "suites" v then
                     fail "suite_directory excludes suites" else ()
          val dir = OS.Path.concat (OS.Path.dir path, JSONUtil.asString value)
          val names = Listsort.sort String.compare
                        (List.filter (String.isSuffix ".json") (Portable.listDir dir))
          val () = if null names then fail (dir ^ ": no suite JSON files") else ()
        in map (fn name => JSONParser.parseFile (OS.Path.concat (dir, name))) names end

fun manifest_reader explicit manifest =
  case (explicit, Option.map JSONUtil.asString (JSONUtil.findField manifest "compiler_pin")) of
    (NONE, NONE) => solidityPrepareLib.read_artifact
  | (SOME pin, NONE) => read_for_pin pin
  | (NONE, SOME pin) => read_for_pin pin
  | (SOME pin, SOME expected) =>
      if pin = expected then read_for_pin pin
      else fail ("corpus compiler pin " ^ expected ^ " differs from profile " ^ pin)

fun run_corpus_with pin {root, corpus} =
  let
    val path = root ^ "/" ^ corpus
    val v = JSONParser.parseFile path
    val () = if string_field v "format" = "solidity-hol-differential-corpus-v1"
             then () else raise ERR "run_corpus" (path ^ ": unsupported format")
    val fuel = integer (field v "fuel")
    val prepare = manifest_reader pin v
    val ok = List.foldl
      (fn (s, ok) => run_suite_with_bytecode prepare NONE root fuel s andalso ok) true
               (corpus_suites path v)
  in
    if ok then ()
    else raise ERR "run_corpus" "differential corpus failed; see the \
                                \differential-result lines"
  end
  handle CorpusError msg => raise ERR "run_corpus" msg

fun run_corpus args = run_corpus_with NONE args

fun run_corpus_for_pin {root, corpus, pin} =
  run_corpus_with (SOME pin) {root = root, corpus = corpus}

(* The three-way run: the compiler's own Yul, at the three stages the design
 * separates, held to the same expectation the corpus theory holds the
 * elaborated core and the deployed bytecode to (yulDifferentialTheory says
 * what the comparison is). This reads the corpus, imports each suite's Yul,
 * runs every case at every stage, and reports each result as a line
 * "yul-differential-result: " followed by JSON.
 *)

fun emit_yul fields =
  emit_result "yul-differential-result: " fields

(* A stage as the name its theorem carries, the name the report uses, the
 * artifact it is imported from, and which of the two ASTs in that artifact to
 * read. The optimizer-off artifact holds both stages the compiler defines:
 * irAst, the code generator's own output, and irOptimizedAst, what its
 * transformations leave. The optimizer-on artifact is the production build's
 * irOptimizedAst.
 *)
fun yul_stages yul_root suite pin =
  let
    fun read tag =
      let
        val path = yul_root ^ "/" ^ suite ^ "." ^ tag ^ ".json"
        val artifact = JSONParser.parseFile path
        val format = string_field artifact "format"
        val () = if List.exists (fn supported => format = supported)
             ["solidity-hol-solc-artifact-v1", "solidity-hol-solc-artifact-v2",
              "solidity-hol-solc-yul-artifact-v2"] then ()
          else fail (path ^ ": unsupported compiler artifact " ^ format)
      in
        if string_field (field artifact "compiler") "pin" = pin then artifact
        else fail (path ^ ": compiler pin differs from selected profile")
      end
    val ir = read "ir"
    val optimized = read "optimized"
  in
    [("ir", "ir", ir, yulImportLib.Ir),
     ("ir_optimized", "ir-optimized", ir, yulImportLib.IrOptimized),
     ("optimized", "optimized", optimized, yulImportLib.IrOptimized)]
  end

(* One fuel for every case, and a generous one: a frame that runs out is a
 * diagnostic rather than an agreement, and fuel costs nothing unless it runs
 * out.
 *)
val yul_fuel = 1000000;

val yul_encoding_conv =
  EVAL THENC PURE_REWRITE_CONV [cv_primTheory.cv_rep_T, cv_primTheory.cv_rep_F];

(* Decode the actual offset operands; the same byte sequence can occur
 * inside the executable code or inside a larger object.
 *)
fun yul_relocations assembly image immutables =
  let
    fun instruction_width pc =
      if pc >= size image then fail "assembly extends past the frame bytecode"
      else
        let val opcode = ord (String.sub (image, pc)) in
          if 0x60 <= opcode andalso opcode <= 0x7F then opcode - 0x5E else 1
        end
    fun skip n pc = if n = 0 then pc else skip (n - 1) (pc + instruction_width pc)
    fun read (item, (pc, offsets)) =
      case string_field item "name" of
        "tag" => (pc, offsets) (* assemblyJSON includes its JUMPDEST separately *)
      | "ASSIGNIMMUTABLE" =>
          let
            val id = string_field item "value"
            val count = case AList.lookup (op =) immutables id of NONE => 0 | SOME n => n
          in (skip (if count = 0 then 2 else 5 * count - 2) pc, offsets) end
      | "VERBATIM" => fail "verbatim in compiler Yul assembly"
      | "PUSH [$]" =>
          let
            val next = pc + instruction_width pc
            val () = if pc + 1 < next andalso next <= size image then ()
                     else fail "subobject relocation is not a PUSH operand"
            val id = integer (JSON.STRING ("0x" ^ string_field item "value"))
            val argument = String.substring (image, pc + 1, next - (pc + 1))
            val offset = CharVector.foldl
              (fn (byte, n) => n * 256 + IntInf.fromInt (ord byte)) 0 argument
            val () = if offset < IntInf.fromInt (size image) then ()
                     else fail "subobject relocation is outside the frame bytecode"
          in (next, (id, IntInf.toInt offset) :: offsets) end
      | _ => (pc + instruction_width pc, offsets)
    val (end_of_code, offsets) = List.foldl read (0, []) (array_field assembly ".code")
    val () = if null offsets orelse
                (end_of_code < size image andalso
                 String.sub (image, end_of_code) = Char.chr 0xFE andalso
                 List.all (fn (_, off) => off > end_of_code) offsets)
             then () else fail "subobject relocations do not follow the code separator"
  in Lib.mk_set offsets end

fun yul_code_hex declared links obj =
  materialized_hex links (solidityLinkLib.read_image declared obj)
fun byte_image hex = String.implode (map chr (hex_bytes ("0x" ^ hex)))

(* Offsets matter for dataoffset; datasize also works on an unembedded object. *)
fun yul_object_references code =
  let
    val size_pat = “YulBuiltin YDataSize [YulLit (LitBytes bs)]”
    val offset_pat = “YulBuiltin YDataOffset [YulLit (LitBytes bs)]”
    fun matches pat t = can (match_term pat) t
    fun read pat t =
      let
        val (bindings, _) = match_term pat t
        val bytes = fst (listSyntax.dest_list (#residue (hd bindings)))
      in String.implode (map (Char.chr o wordsSyntax.uint_of_word) bytes) end
    val sizes = map (read size_pat) (find_terms (matches size_pat) code)
    val offsets = map (read offset_pat) (find_terms (matches offset_pat) code)
  in (Lib.mk_set sizes, Lib.mk_set offsets) end

fun yul_object_name node = string_field node "name"

fun indexed_yul_objects frame =
  let val names = map yul_object_name (yulImportLib.child_objects frame)
  in ListPair.zip (names, List.tabulate (length names, IntInf.fromInt)) end

fun yul_object_images output =
  let
    fun images (_, contract) =
      case JSONUtil.findField contract "irOptimizedAst" of
        SOME (ast as JSON.OBJECT _) =>
          let
            val evm = field contract "evm"
            val name = yul_object_name ast
            fun image (kind, key) =
              Option.map (fn image => (key, image))
                (JSONUtil.findField evm kind)
          in
            List.mapPartial image
              [("bytecode", name), ("deployedBytecode", name ^ "_deployed")]
          end
      | _ => []
    val contracts = List.concat
      (map (object o #2) (object (field output "contracts")))
  in List.concat (map images contracts) end

(* Data builtins resolve within the importing frame, never by a global
 * short-name lookup. Only the resolved leaf's bytes come from the artifact's
 * per-contract code images.
 *)
fun yul_layout read_image frame indexed assembly hex immutables body required =
  let
    val (sizes, offsets) = yul_object_references body
    val offsets = Lib.mk_set (required @ offsets)
    val name = yul_object_name frame
    val image = byte_image hex
    val relocations =
      if List.exists (fn key => key <> name) offsets then
        yul_relocations (assembly ()) image immutables
      else []
    fun layout key =
      if key = name then (key, SOME 0, hex)
      else
        let
          val prefix = name ^ "."
          val path = String.fields (fn c => c = #".")
            (if String.isPrefix prefix key then String.extract (key, size prefix, NONE)
             else key)
          fun descend node [] = yul_object_name node
            | descend node (part :: rest) =
                (case List.find (fn child => yul_object_name child = part)
                        (yulImportLib.child_objects node) of
                   NONE => fail ("unknown Yul object " ^ key)
                 | SOME child => descend child rest)
          val leaf = descend frame path
          val expected = case read_image leaf of
                           NONE => fail ("no bytecode for Yul object " ^ key)
                         | SOME code => code
          val offset =
            if List.exists (fn n => n = key) offsets then
              let
                val bytes = byte_image expected
                fun matches offset =
                  size bytes > 0 andalso offset + size bytes <= size image andalso
                  String.substring (image, offset, size bytes) = bytes
                fun refers id =
                  case path of
                    [_] => AList.lookup (op =) indexed leaf = SOME id
                  | _ => id >= IntInf.fromInt (length indexed)
              in
                case Lib.mk_set (List.mapPartial (fn (id, offset) =>
                       if refers id andalso matches offset then SOME offset else NONE)
                       relocations) of
                  [offset] => SOME offset
                | [] => fail ("no relocated byte span for Yul object " ^ key)
                | _ => fail ("ambiguous relocated byte span for Yul object " ^ key)
              end
            else NONE
        in (key, offset, expected) end
  in map layout (Lib.mk_set (sizes @ offsets)) end

fun yul_object_terms prefix entries =
  let
    fun entry ((name, offset, hex), index) =
      let
        val encoded_name = stringSyntax.fromMLstring name
        val bytes = code_definition (prefix ^ "_object_" ^ Int.toString index) hex
        val encoded_offset =
          case offset of
            NONE => optionSyntax.mk_none numSyntax.num
          | SOME n => optionSyntax.mk_some (num_term (IntInf.fromInt n))
      in “(^encoded_name, ^encoded_offset, ^bytes)” end
  in
    listSyntax.mk_list
      (map entry (ListPair.zip (entries, List.tabulate (length entries, I))),
       “:string # num option # byte list”)
  end

fun yul_code_constant name declared links artifact source contract stage unit deploy =
  let
    val output = field artifact "output"
    fun resolve name =
      Option.map (word_term 160 o #2)
        (List.find (fn (key, _) => solidityLinkLib.qualified_name key = name) links)
    val settings = field (field artifact "input") "settings"
    val () = if Option.isSome (JSONUtil.findField settings "libraries")
             then fail "Yul artifact contains a recorded library assignment" else ()
    val code_hex =
      if string_field artifact "format" = "solidity-hol-solc-yul-artifact-v2"
      then yul_code_hex declared links
      else fn obj => string_field obj "object"
    val body = yulImportLib.import_runtime_with resolve output source contract stage
    val runtime_def = define (name ^ "_runtime") body
    val () = cv_trans_deep_embedding yul_encoding_conv runtime_def
    val runtime = lhs (concl runtime_def)
    val (creation_ast, runtime_ast) =
      yulImportLib.contract_objects output source contract stage
    val (backend_creation, backend_runtime) =
      yulImportLib.contract_objects output source contract yulImportLib.IrOptimized
    val evm = field (artifact_contract artifact source contract) "evm"
    val backend_objects = indexed_yul_objects backend_creation
    val deployed_name = yul_object_name runtime_ast
    val runtime_id =
      case AList.lookup (op =) backend_objects deployed_name of
        SOME id => id
      | NONE => fail ("no backend sub-assembly for " ^ deployed_name)
    fun creation_assembly () = field evm "legacyAssembly"
    fun runtime_assembly () = field (field (creation_assembly ()) ".data")
      (String.map Char.toLower (IntInf.fmt StringCvt.HEX runtime_id))
    val deployed_hex = code_hex (field evm "deployedBytecode")
    val deployed = code_definition (name ^ "_deployed") deployed_hex
    val offsets = library_address_offsets (field evm "deployedBytecode")
    val name_tm = stringSyntax.fromMLstring library_address_key
    val implicit_refs = listSyntax.mk_list
      (if null offsets then [] else
         [pairSyntax.mk_pair (name_tm, listSyntax.mk_list (offsets, numSyntax.num))],
       “:string # num list”)
    val contracts = fst (listSyntax.dest_list (record_field "unit_contracts" unit))
    val library = List.exists (aconv T o record_field "contract_is_library") contracts
    val implicit_values = listSyntax.mk_list
      (if library then [“(^name_tm, w2w contract_address : bytes32)”] else [],
       “:string # bytes32”)
    val runtime_bytes =
      if null offsets then deployed else
        let
          val positions = listSyntax.mk_list (offsets, numSyntax.num)
          val patched = define (name ^ "_runtime_bytes")
            “FOLDL (patch_word (word_to_bytes_be (w2w contract_address : bytes32)))
              ^deployed ^positions”
          val () = cv_auto_trans patched
        in lhs (concl patched) end
    val images = yul_object_images output
    fun read_image leaf = Option.map code_hex (AList.lookup (op =) images leaf)
    val runtime_layout = yul_object_terms (name ^ "_runtime")
      (yul_layout read_image runtime_ast (indexed_yul_objects backend_runtime)
        runtime_assembly deployed_hex [] body [])
    val refs = #refs (unit_immutables unit artifact source contract)
    val creation =
      if not deploy then optionSyntax.mk_none “:yul_creation_program”
      else
        let
          val (obj_name, _, body) =
            yulImportLib.import_creation_with resolve output source contract stage
          val body_def = define (name ^ "_creation") body
          val () = cv_trans_deep_embedding yul_encoding_conv body_def
          val initcode_hex = code_hex (field evm "bytecode")
          val initcode = code_definition (name ^ "_initcode") initcode_hex
          val immutable_counts =
            case JSONUtil.findField (field evm "deployedBytecode") "immutableReferences" of
              NONE => []
            | SOME counts =>
                map (fn (id, offsets) => (id, Vector.length (JSONUtil.asArray offsets)))
                  (object counts)
          val entries = yul_layout read_image creation_ast backend_objects
            creation_assembly initcode_hex immutable_counts body [deployed_name]
          val offset =
            case List.find (fn (key, _, _) => key = deployed_name) entries of
              SOME (_, SOME n, _) => n
            | _ => fail ("no deployment relocation for " ^ deployed_name)
          val objects = yul_object_terms (name ^ "_creation")
            (List.filter (fn (key, _, _) => key <> deployed_name andalso key <> obj_name)
              entries)
          val program =
            “<| creation_body := ^(lhs (concl body_def));
                creation_name := ^(stringSyntax.fromMLstring obj_name);
                deployed_name := ^(stringSyntax.fromMLstring deployed_name);
                creation_bytes := ^initcode; deployed_bytes := ^deployed;
                deployed_offset := ^(num_term (IntInf.fromInt offset));
                creation_refs := ^refs; creation_implicit_refs := ^implicit_refs;
                creation_objects := ^objects |>”
        in optionSyntax.mk_some program end
    val def = define name
      “<| runtime_body := ^runtime; runtime_bytes := ^runtime_bytes;
          runtime_refs := ^refs; runtime_implicit_values := ^implicit_values;
          runtime_objects := ^runtime_layout;
          creation_program := ^creation |>”
    val () = cv_auto_trans def
  in lhs (concl def) end

(* Importing is where a stage is admitted, so admission is reported on its own
 * line: an unknown node kind, builtin or object form leaves the stage not
 * admitted, and its cases are not run at that stage. The report counts these
 * separately from agreements.
 *)
fun yul_stage_code prefix suite source contract unit deploy declared links (tag, json_tag, artifact, stage) =
  let
    fun reject status message =
      (emit_yul [("kind", json_string "stage"), ("suite", json_string suite),
                 ("stage", json_string json_tag), ("status", json_string status),
                 ("message", json_string message)];
       NONE)
  in
    SOME (tag, json_tag,
          yul_code_constant (prefix ^ "_" ^ tag ^ "_code") declared links artifact source contract
            stage unit deploy)
    handle yulImportLib.ImportError msg => reject "import-rejected" msg
         | yulImportLib.MalformedInput msg => reject "import-malformed" msg
         | e => reject "error" (General.exnMessage e)
  end

(* The Yul run has its own fuel (yul_fuel below): the corpus's fuel is the
 * core evaluator's, which this verdict does not call.
 *)
fun yul_verdict_term {code, unit, program, case_tm, ycode} =
  list_mk_comb
    (prim_mk_const {Thy = "yulDifferential", Name = "yul_case_verdict"},
     [code, unit, program, case_tm,
      num_term (IntInf.fromInt yul_fuel), ycode])

fun yul_expected_outcome unit input expect =
  rhs (concl (cv_eval
    (list_mk_comb (prim_mk_const {Thy = "solidityDifferential",
                                  Name = "expected_outcome"},
                   [unit, input, expect]))))

(* One case at one stage: a single cv_eval of the verdict, which runs the
 * bytecode and the Yul. An agreement saves the case's yul_agrees theorem.
 *)
fun run_yul_stage env (stage_tag, json_tag, ycode) =
  let
    val suite = #suite env
    val case_name = #case_name env
    val theorem = "yul_" ^ suite ^ "_" ^ case_name ^ "_" ^ stage_tag
    val base = [("kind", json_string "case"), ("suite", json_string suite),
                ("case", json_string case_name),
                ("stage", json_string json_tag)]
    fun emit_status status extra =
      emit_yul (base @ [("status", json_string status)] @ extra)
    (* The expected memory size is the optimizer-off code's; the optimizer
     * can leave a different active memory, so the optimized stage does not
     * check it. *)
    val (code, expect, case_tm) =
      if json_tag <> "optimized" then (#code env, #expect env, #case_tm env)
      else
        let val c = #case_tm env in
          case #optimized_expect env of
            NONE => (#code env, #expect env, “^c with case_memory_size := NONE”)
          | SOME expect =>
              (“^ycode.runtime_bytes”, expect,
               “^c with <| case_expect := ^expect; case_memory_size := NONE;
                           case_immutable_refs := ^ycode.runtime_refs |>”)
        end
    val tm = yul_verdict_term
      {code = code, unit = #unit env, program = #program env,
       case_tm = case_tm, ycode = ycode}
    val th = cv_eval tm
    val verdict = rhs (concl th)
    fun both_sides () =
      (* On Unexpected the second operand is the expectation, not the Yul run
       * (see run_case's own case for it), and printing it as the Yul run would
       * name the wrong thing.
       *)
      case (fst (dest_const (fst (strip_comb verdict))), snd (strip_comb verdict)) of
        ("Unexpected", [agreed, _]) =>
          [("bytecode", outcome_json agreed), ("yul", outcome_json agreed)]
      | (_, [a, b]) => [("bytecode", outcome_json a), ("yul", outcome_json b)]
      | _ => []
  in
    if is_con "Agree" verdict then
      let
        val agrees_tm =
          list_mk_comb
            (prim_mk_const {Thy = "yulDifferential", Name = "yul_agrees"},
             snd (strip_comb tm))
        val proved = EQT_ELIM
          ((PURE_REWRITE_CONV [yulDifferentialTheory.yul_agrees_def, th]
              THENC REWRITE_CONV [is_agreement_def])
             agrees_tm)
        val _ = save_thm (theorem, proved)
      in
        emit_status "agree"
          [("theorem", json_string theorem),
           ("outcome", outcome_json (rand verdict))];
        true
      end
    else if is_con "StorageMismatch" verdict orelse
            is_con "StorageUnexpected" verdict then
      let
        val mismatch = is_con "StorageMismatch" verdict
        val (bytecode_st, other_st) =
          case snd (strip_comb verdict) of
            [b, x] => (b, x)
          | _ => raise ERR "run_yul_stage" "unexpected verdict"
      in
        emit_status
          (if mismatch then "storage-mismatch" else "storage-unexpected")
          [("message", json_string
             "Complete storage is compared; displayed values cover the listed slots."),
           ("bytecode_storage", storage_json bytecode_st),
           (if mismatch then "yul_storage" else "expected_storage",
            storage_json other_st)];
        false
      end
    else if is_con "LogMismatch" verdict orelse is_con "LogUnexpected" verdict then
      let
        val mismatch = is_con "LogMismatch" verdict
        val (bytecode_logs, other_logs) =
          case snd (strip_comb verdict) of
            [b, x] => (b, x)
          | _ => raise ERR "run_yul_stage" "unexpected verdict"
      in
        emit_status
          (if mismatch then "log-mismatch" else "log-unexpected")
          [("bytecode_logs", logs_json bytecode_logs),
           (if mismatch then "yul_logs" else "expected_logs",
            logs_json other_logs)];
        false
      end
    else if is_con "MemorySizeMismatch" verdict then
      let
        fun size tm = if optionSyntax.is_some tm then
                        json_string (term_to_string (optionSyntax.dest_some tm))
                      else json_string "none"
        val (bytecode, yul, expected) =
          case snd (strip_comb verdict) of
            [b, y, e] => (b, y, e)
          | _ => raise ERR "run_yul_stage" "unexpected verdict"
      in
        emit_status "memory-size-mismatch"
          [("bytecode_memory_size", size bytecode),
           ("yul_memory_size", size yul),
           ("expected_memory_size", json_string (term_to_string expected))];
        false
      end
    else
      (emit_status
         (String.map Char.toLower (fst (dest_const (fst (strip_comb verdict)))))
         ([("expected",
            outcome_json (yul_expected_outcome (#unit env) (#input env) expect))]
          @ both_sides ());
       false)
  end
  handle e =>
    (emit_yul [("kind", json_string "case"), ("suite", json_string (#suite env)),
               ("case", json_string (#case_name env)),
               ("stage", json_string json_tag),
               ("status", json_string "error"),
               ("message", json_string (General.exnMessage e))];
     false)

fun run_case_three_way suite_name env c =
  let
    val input = call_input (#initcode env) c
    val case_env =
      {suite = suite_name, case_name = name_field c "name",
       case_tm = case_term (#fixture env) (#immutables env) input c, input = input,
       expect = expectation (field c "expect"),
       optimized_expect = Option.map (fn bytes =>
         expectation (JSON.OBJECT [("returned", bytes)])) (JSONUtil.findField c "optimized_return"),
       unit = #unit env, code = #code env, program = #program env}
  in
    if null (fst (listSyntax.dest_list (record_field "case_gas" (#case_tm case_env)))) then
      List.foldl (fn (stage, ok) => run_yul_stage case_env stage andalso ok)
        true (#stages env)
    else
      (List.app (fn (_, json_tag, _) =>
         emit_yul [("kind", json_string "case"), ("suite", json_string suite_name),
                   ("case", json_string (#case_name case_env)),
                   ("stage", json_string json_tag),
                   ("status", json_string "inconclusive"),
                   ("message", json_string "gas observations not modelled in raw Yul")])
         (#stages env);
       true)
  end
  handle e =>
    (emit_yul [("kind", json_string "case"), ("suite", json_string suite_name),
               ("case", json_string (string_field c "name" handle _ => "?")),
               ("status", json_string "error"),
               ("message", json_string (General.exnMessage e))];
     false)

fun run_suite_three_way prepare root yul_root s =
  let
    val suite = name_field s "name"
    val prefix = "corpus_" ^ suite
    val artifact = root ^ "/" ^ string_field s "artifact"
    val source = string_field s "source"
    val contract = string_field s "contract"
    val cases = array_field s "cases"
    val input = prepare {root = root, path = artifact}
    val links = fixture_links s
    val checked = prepare_fixture input source (SOME contract) links
    val () = check_unit_contracts (#prepared checked) contract
    val () = check_supported (#prepared checked)
    val pin = string_field (field (#artifact checked) "compiler") "pin"
    val stage_artifacts = yul_stages yul_root suite pin
    val (unit, program) = prepared_constants prefix (#prepared checked)
    val code = deployed_code_constant (prefix ^ "_code") links
                 (#artifact checked) source contract “contract_address”
    val fixture = fixture_code root prefix s (#artifact checked) links
    val deploy = List.exists (fn c =>
      case JSONUtil.findField c "deploy" of SOME (JSON.BOOL true) => true
                                           | _ => false) cases
    val declared = map #1 (solidityLinkLib.library_declarations (field input "output"))
    val stages = List.mapPartial
      (yul_stage_code prefix suite source contract (#unit (#prepared checked)) deploy declared links)
      stage_artifacts
    val initcode_tm = ref (NONE : term option)
    fun initcode () =
      case !initcode_tm of SOME tm => tm | NONE =>
        let val tm = code_constant (prefix ^ "_initcode") "bytecode" links
                       (#artifact checked) source contract
        in initcode_tm := SOME tm; tm end
    val immutables = unit_immutables (#unit (#prepared checked))
                       (#artifact checked) source contract
    val env = {unit = unit, code = code, fixture = fixture, immutables = immutables,
               program = program, stages = stages, initcode = initcode}
  in
    emit_yul [("kind", json_string "suite"), ("suite", json_string suite),
              ("status", json_string "ok"),
              ("stages",
               json_array (map (fn (_, json_tag, _) => json_string json_tag)
                             stages))];
    List.foldl (fn (c, ok) => run_case_three_way suite env c andalso ok)
      true cases
  end
  handle solidityPrepareLib.PreparationError (kind, message) =>
           (emit_yul [("kind", json_string "suite"),
                      ("suite", json_string (string_field s "name" handle _ => "?")),
                      ("status", json_string
                         (solidityPrepareLib.failure_name kind)),
                      ("message", json_string message)];
            false)
       | CorpusError msg =>
           (emit_yul [("kind", json_string "suite"),
                      ("suite", json_string (string_field s "name" handle _ => "?")),
                      ("status", json_string "error"),
                      ("message", json_string msg)];
            false)
       | e as HOL_ERR _ =>
           (emit_yul [("kind", json_string "suite"),
                      ("suite", json_string (string_field s "name" handle _ => "?")),
                      ("status", json_string "error"),
                      ("message", json_string (General.exnMessage e))];
            false)

fun run_yul_suite_file_with prepare {root, suite_file, yul_root} =
  if run_suite_three_way prepare root yul_root
       (JSONParser.parseFile (root ^ "/" ^ suite_file)) then ()
  else raise ERR "run_yul_suite_file" "Yul differential suite failed"

fun run_yul_suite_file args =
  run_yul_suite_file_with solidityPrepareLib.read_artifact args

fun run_yul_suite_file_for_pin {root, suite_file, yul_root, pin} =
  run_yul_suite_file_with (read_for_pin pin)
    {root = root, suite_file = suite_file, yul_root = yul_root}

fun run_three_way_with pin {root, corpus, yul_root} =
  let
    val path = root ^ "/" ^ corpus
    val v = JSONParser.parseFile path
    val () = if string_field v "format" = "solidity-hol-differential-corpus-v1"
             then () else raise ERR "run_three_way" (path ^ ": unsupported format")
    val prepare = manifest_reader pin v
    val ok = List.foldl (fn (s, ok) =>
                           run_suite_three_way prepare root yul_root s andalso ok)
               true (corpus_suites path v)
  in
    if ok then ()
    else raise ERR "run_three_way" "the Yul corpus failed; see the \
                                   \yul-differential-result lines"
  end
  handle CorpusError msg => raise ERR "run_three_way" msg

fun run_three_way args = run_three_way_with NONE args

fun run_three_way_for_pin {root, corpus, yul_root, pin} =
  run_three_way_with (SOME pin) {root = root, corpus = corpus, yul_root = yul_root}


(* The sweep uses the same preparation, bytecode reader, frames and cv evaluator
 * as the maintained corpus. Only transaction sequencing differs. *)
fun run_expectations {root, manifest} =
  let
    val input = JSONParser.parseFile manifest
    val prepare = manifest_reader NONE input
    fun discharge th =
      if is_imp (concl th) then
        let val premise = fst (dest_imp (concl th))
            val proved = EQT_ELIM (discharge (cv_eval premise))
        in discharge (MP th proved) end
      else th
    fun eval tm = rhs (concl (discharge (cv_eval tm)))
    fun event_logs_json tm =
      logs_json (listSyntax.mk_list
        (map (fn e => TypeBase.mk_record (“:event”,
          [("logger", eval “^e.logger”), ("topics", eval “^e.topics”),
           ("data", eval “^e.data”)]))
          (fst (listSyntax.dest_list tm)), “:event”))
    val serial = ref 0
    fun keep tm =
      let val () = serial := !serial + 1 in
        rhs (concl (discharge (cv_eval_pat
          (cvName ("expectation_state_" ^ Int.toString (!serial))) tm)))
      end
    fun output fields =
      (print ("expectation-result: " ^ json_object fields ^ "\n");
       TextIO.flushOut TextIO.stdOut)
    fun input_error message =
      raise solidityPrepareLib.PreparationError (solidityPrepareLib.MalformedInput, message)
    fun prepare_linked_input work =
      work () handle CorpusError message => input_error message
    fun run_test (index, test) =
      let
        val name = string_field test "test"
        val base = [("test", json_string name)]
        val () = case JSONUtil.findField test "preparation_error" of
          NONE => ()
        | SOME reason => input_error (JSONUtil.asString reason)
        val artifact = string_field test "artifact"
        val source = string_field test "source"
        val contract = string_field test "contract"
        val prefix = "expectation_" ^ Int.toString index
        val input = prepare {root = root, path = artifact}
        val links = prepare_linked_input (fn () => fixture_links test)
        val checked = prepare_fixture input source (SOME contract) links
        val () = check_unit_contracts (#prepared checked) contract
        val library_count = length links
        val nonce = num_term (IntInf.fromInt (1 + library_count))
        val (unit, program) = prepared_constants prefix (#prepared checked)
        val refs = #refs (unit_immutables (#unit (#prepared checked))
                           (#artifact checked) source contract)
        val initial_sender = “0x1212121212121212121212121212120000000012w : address”
        val address = eval “address_for_create ^initial_sender ^nonce”
        val code = prepare_linked_input (fn () => deployed_code_constant (prefix ^ "_code") links
                     (#artifact checked) source contract address)
        val precompile_accounts = List.foldl (fn (i, accounts) =>
          let val addr = word_term 160 (IntInf.fromInt i) in
            “update_account ^addr (empty_account_state with balance := 1) ^accounts”
          end) “empty_accounts” (List.tabulate (8, fn i => i + 1))
        val accounts = List.foldl (fn (i, accounts) =>
          let val n = num_term (IntInf.fromInt i) in
            “update_account (n2w (w2n ^initial_sender + ^n * 4096))
              (empty_account_state with balance := 2 ** 100) ^accounts”
          end) precompile_accounts (List.tabulate (10, fn i => i))
        val accounts = if null links then accounts else
          let val code = prepare_linked_input (fn () => linked_library_terms prefix (#artifact checked) links)
          (* Unfold this concrete list before cv evaluation. The recursive
           * translation's precondition discharge is local to the corpus. *)
          in rhs (concl (REWRITE_CONV [seed_libraries_def]
               “seed_libraries ^code ^accounts”)) end
        val world = ref (keep “differential_world ^accounts”)
        val evm_accounts = ref (keep “update_account ^initial_sender
          ((lookup_account ^initial_sender ^accounts) with nonce := ^nonce) ^accounts”)
        val verify = case JSONUtil.findField test "verify_bytecode" of
          SOME (JSON.BOOL v) => v | _ => false
        val initcode = if verify then
          prepare_linked_input (fn () => code_constant (prefix ^ "_initcode") "bytecode" links
            (#artifact checked) source contract) else bytes_term []
        val block = ref library_count
        val imm = ref “FEMPTY : num |-> scalar”
        val stopped = ref (NONE : string option)
        val bytecode_stopped = ref false
        fun run_call c =
          let
            val id = integer (field c "index")
            val fields = base @ [("index", String.translate (fn #"~" => "-" | c => String.str c) (IntInf.toString id))]
            fun unavailable message =
              [("status", json_string "not-runnable"),
               ("reason", json_string message)]
            val calldata = JSONUtil.findField c "calldata"
            val builtin = JSONUtil.findField c "builtin"
            val replay_bytecode = verify andalso not (!bytecode_stopped)
            val () = if not (isSome calldata orelse isSome builtin) then
                       bytecode_stopped := true else ()
          in
            case if replay_bytecode andalso isSome calldata then NONE else !stopped of
              SOME reason => output (fields @ unavailable ("earlier transaction not runnable: " ^ reason))
            | NONE =>
              (case builtin of
                 SOME (JSON.STRING builtin) =>
                   let
                     val arg = case JSONUtil.findField c "builtin_arg" of
                       NONE => address
                     | SOME v => word_term 160 (integer v)
                     val n = case builtin of
                       "account" => eval “w2n ^arg”
                     | "balance" => eval “(lookup_account ^arg ^(!world).accounts).balance”
                     | "storageEmpty" => eval “if
                         (lookup_account ^address ^(!world).accounts).storage = empty_storage
                         then 1n else 0”
                     | _ => fail ("unknown builtin " ^ builtin)
                     val bs = eval “word_to_bytes (n2w ^n : bytes32) T”
                   in output (fields @ [("status", json_string "executed"),
                        ("actual", outcome_json (con "Returned" [bs]))]) end
               | SOME _ => fail "builtin must be a string"
               | NONE => (case calldata of
                 NONE =>
                   let val reason = string_field c "reason" in
                     stopped := SOME reason; output (fields @ unavailable reason)
                   end
               | SOME (JSON.STRING hex) =>
                 let
                   val creating = JSONUtil.asBool (field c "deploy")
                   val raw_data = bytes_term (hex_bytes hex)
                   val data = case JSONUtil.findField c "signature" of
                     NONE => raw_data
                   | SOME v =>
                       let val sig_bytes = bytes_term (map ord
                         (explode (JSONUtil.asString v))) in
                         eval “TAKE 4 (Keccak_256_w64 ^sig_bytes) ++ ^raw_data”
                       end
                   val value = num_term (integer (field c "value"))
                   val sender = word_term 160 (integer (field c "sender"))
                   val () = block := !block + 1
                   val bn = num_term (IntInf.fromInt (!block))
                   (* The pinned solc test/EVMHost.cpp supplies both blob hashes. *)
                   val fr = eval “(differential_frame ^sender ^value ^data) with
                     <| self_address := ^address; code_address := ^address;
                        tx_params := (differential_frame ^sender ^value ^data).tx_params with
                          <| origin := 0x9292929292929292929292929292929292929292w;
                             gasPrice := 3000000000; blockNumber := ^bn;
                             prevHashes := test_block_hashes ^bn;
                             blobHashes :=
                               [0x0100000000000000000000000000000000000000000000000000000000000001w;
                                0x0100000000000000000000000000000000000000000000000000000000000002w];
                             blockTimeStamp := 15 * ^bn; chainId := 1;
                             blockCoinBase := 0x7878787878787878787878787878787878787878w;
                             blockGasLimit := 20000000;
                             prevRandao := 0xa86c2e601b6c44eb4848f7d23d9df3113fbcac42041c49cbed5000cb4f118777w |> |>”
                   fun bytecode () =
                     if not replay_bytecode then [] else
                     let
                       fun unavailable reason =
                         (bytecode_stopped := true; [("bytecode_reason", json_string reason)])
                       fun observed outcome logs =
                         (if creating andalso is_con "Reverted" outcome then
                            bytecode_stopped := true else ();
                          [("bytecode", outcome_json outcome),
                           ("bytecode_logs", event_logs_json logs)])
                     in
                       if creating then
                         let
                           val blk = eval “differential_block with
                             <| number := ^bn; timeStamp := 15 * ^bn;
                                coinBase := 0x7878787878787878787878787878787878787878w;
                                baseFeePerGas := 0; gasLimit := 100000000;
                                prevRandao := ^fr.tx_params.prevRandao |>”
                           val tx = eval “(differential_tx ^sender ^value
                             (^initcode ++ ^data)) with
                             <| to := NONE; nonce := ^nonce; gasLimit := 10000000;
                                gasPrice := 0 |>”
                           val start = keep “run_create (Collect empty_domain) F 1 []
                             ^blk ^(!evm_accounts) ^tx”
                           val runnable = eval “case ^start of
                             SOME (INR _) => 1n | _ => 0”
                         in
                           if aconv runnable “0n” then
                             unavailable "creation transaction not runnable"
                           else
                             let
                               val acc = keep “FST (THE (case ^start of
                                 SOME (INR p) => SOME p | _ => NONE))”
                               val initial = keep “FST (SND (THE (case ^start of
                                 SOME (INR p) => SOME p | _ => NONE))) with txParams := ^fr.tx_params”
                               val state = keep “^initial with contexts :=
                                 (case ^initial.contexts of
                                    [] => []
                                  | (ctxt, rb)::rest =>
                                      (ctxt with msgParams updated_by
                                        (λmsg. msg with gasLimit := 100000000), rb)::rest)”
                               val ran = keep “run ^state”
                               val finished = eval “case ^ran of
                                 SOME (INR _, _) => 1n | _ => 0”
                             in
                               if aconv finished “0n” then
                                 unavailable "creation EVM left the model"
                               else
                                 let
                                   val resultvalue = eval “OUTR (FST (THE ^ran))”
                                   val post = keep “post_transaction_accounting ^blk
                                     (^tx with gasLimit := 100000000)
                                     ^resultvalue ^acc (SND (THE ^ran))”
                                   val success = aconv “1n” (eval “if IS_NONE (FST ^post).result then 1n else 0”)
                                   val () = evm_accounts := keep “SND ^post”
                                   val outcome = con (if success then "Returned" else "Reverted")
                                     [bytes_term []]
                                 in
                                   if aconv resultvalue “SOME OutOfGas” then
                                     unavailable "creation EVM ran out of gas"
                                   else observed outcome (eval “(FST ^post).logs”)
                                 end
                             end
                         end
                       else
                         let
                           val result = keep “run_external_call ^sender ^address ^data
                             ^value F (100000000 - (if ^value = 0 then 0 else call_stipend))
                             ^(!evm_accounts) ^(!evm_accounts) empty_transient_storage
                             ^fr.tx_params”
                         in
                           if aconv “1n” (eval “if IS_NONE ^result then 1n else 0”) then
                             unavailable "EVM call left the model"
                           else
                             let
                               val success = aconv “1n” (eval “if (THE ^result).call_success then 1n else 0”)
                               val () = evm_accounts := keep “process_deletions
                                 (THE ^result).call_to_delete (THE ^result).call_accounts”
                             in
                               observed (con (if success then "Returned" else "Reverted")
                                 [eval “(THE ^result).call_return”])
                                 (eval “(THE ^result).call_logs”)
                             end
                         end
                     end
                   val bytecode_fields = bytecode ()
                   fun run_source () =
                   let
                   val prior_world = !world
                   val entered = “^prior_world with <| accounts :=
                     transfer_value ^sender ^address ^value ^prior_world.accounts;
                     original := ^prior_world.accounts; to_delete := [] |>”
                   val entered = if creating then
                     “^entered with accounts := update_account ^address
                       ((lookup_account ^address ^entered.accounts) with nonce := 1)
                       ^entered.accounts”
                     else entered
                   val invocation = if creating then
                     “deploy_contract 10000 ^program 0 ^fr ^entered”
                     else “call_contract 10000 ^program 0 ^(!imm) ^fr ^entered”
                   val result = keep “if
                     (lookup_account ^sender ^prior_world.accounts).balance < ^value then
                       ContractReverted [] ^prior_world else ^invocation”
                   val r = eval “case ^result of
                     ContractCreated im _ => ContractCreated im (differential_world empty_accounts)
                   | ContractReturned bs _ => ContractReturned bs (differential_world empty_accounts)
                   | ContractReverted bs _ => ContractReverted bs (differential_world empty_accounts)
                   | ContractAborted _ => ContractAborted (differential_world empty_accounts)
                   | other => other”
                   val result_world = “case ^result of
                     ContractCreated _ w => w | ContractReturned _ w => w
                     | ContractReverted _ w => w | _ => ^entered”
                   (* A failed call keeps no state; a failed creation stops the test. *)
                   fun rolled_back why bs =
                     (world := prior_world;
                      if creating then stopped := SOME why else ();
                      (con "Reverted" [if creating then bytes_term [] else bs], bytes_term []))
                   val (constructor, args) = strip_comb r
                   val kind = fst (dest_const constructor)
                   val (outcome, logs) =
                     case (kind, args) of
                       ("ContractCreated", [_, _]) =>
                         let
                           val im = “case ^result of ContractCreated im _ => im | _ => FEMPTY”
                           fun patch (entry, code) =
                             let
                               val (_, offsets) = pairSyntax.dest_pair entry
                               val one = listSyntax.mk_list ([entry], “:num # num list”)
                               val word = eval “created_immutable_words ^unit ^one ^im”
                             in List.foldl (fn (offset, code) =>
                                  eval “patch_word ^word ^code ^offset”) code
                                  (fst (listSyntax.dest_list offsets)) end
                           val patched = List.foldl patch code
                             (fst (listSyntax.dest_list refs))
                           (* The world is settled: a constructor that destroyed
                            * its own account (EIP-6780) left it empty, nonce
                            * included, where a surviving one keeps the nonce one
                            * it entered with. Verifereum installs the code before
                            * the deletions run, so a deleted account gets none,
                            * and later calls would run the source program on an
                            * account with no code: the sequence stops there. *)
                           val destroyed = eval “(lookup_account ^address
                             ^result_world.accounts).nonce = 0” ~~ T
                           val w = if destroyed then result_world
                             else “^result_world with accounts :=
                               update_account ^address
                                 ((lookup_account ^address ^result_world.accounts)
                                    with code := ^patched) ^result_world.accounts”
                         in
                           imm := im; world := w;
                           if destroyed then
                             stopped := SOME "constructor destroyed the contract"
                           else ();
                           (con "Returned" [bytes_term []], eval “^w.logs”)
                         end
                     (* A creation that returned its own code deploys it;
                      * later calls would run the source program against
                      * other code, so the sequence stops there. *)
                     | ("ContractReturned", [bs, w]) =>
                         if creating then
                           let
                             val destroyed = eval “(lookup_account ^address
                               ^result_world.accounts).nonce = 0” ~~ T
                           in
                             world := (if destroyed then result_world
                               else “^result_world with accounts :=
                                 update_account ^address
                                   ((lookup_account ^address ^result_world.accounts)
                                      with code := ^bs) ^result_world.accounts”);
                             stopped := SOME (if destroyed
                               then "constructor destroyed the contract"
                               else "constructor returned its own code");
                             (con "Returned" [bytes_term []], eval “^result_world.logs”)
                           end
                         else
                           (world := result_world;
                            (con "Returned" [bs], eval “^result_world.logs”))
                     | ("ContractReverted", [bs, _]) => rolled_back "deployment reverted" bs
                     (* An abort fails with no return data, which the expectation
                      * format, like the bytecode run, shows as an empty revert. *)
                     | ("ContractAborted", [_]) => rolled_back "deployment aborted" (bytes_term [])
                     | ("ContractInvalid", [reason]) =>
                         (stopped := SOME (stringSyntax.fromHOLstring reason);
                          (con "Diagnostic" [“InvalidCompletion”], bytes_term []))
                     | ("ContractOutOfFuel", []) =>
                         (stopped := SOME "core evaluator exhausted fuel";
                          (con "Diagnostic" [“OutOfFuel”], bytes_term []))
                     | _ => raise ERR "run_expectations" "unexpected contract_result"
                   val () = world := keep “^(!world) with
                     <| logs := []; transient := empty_transient_storage;
                        original := ^(!world).accounts; to_delete := [] |>”
                   val diagnostic = is_con "Diagnostic" outcome
                   in
                     (not diagnostic,
                      [("status", json_string (if diagnostic then "not-runnable" else "executed")),
                       ("actual", outcome_json outcome)] @
                      (if not diagnostic then
                         [("logs", if is_con "Reverted" outcome then "[]" else event_logs_json logs)]
                       else []) @
                      (case !stopped of SOME why => [("reason", json_string why)] | NONE => []))
                   end
                   val (source_ran, source_fields) = case !stopped of
                     NONE => run_source ()
                   | SOME reason => (false, unavailable ("earlier transaction not runnable: " ^ reason))
                   fun expected_event e =
                     let
                       val event_sig = string_field e "signature"
                       val sigbytes = bytes_term (map ord (explode event_sig))
                       val sigtopic = eval “n2w (num_of_be_bytes
                         (Keccak_256_w64 ^sigbytes)) : bytes32”
                       val topics = (if event_sig = "<anonymous>" then [] else [sigtopic]) @
                         map (word_term 256 o integer) (array_field e "topics")
                       val logger = case JSONUtil.findField e "logger" of
                         SOME JSON.NULL => address
                       | NONE => address
                       | SOME v => word_term 160 (integer v)
                     in
                       TypeBase.mk_record (“:event”,
                         [("logger", logger),
                          ("topics", listSyntax.mk_list (topics, “:bytes32”)),
                          ("data", bytes_term (hex_bytes (string_field e "data")))])
                     end
                   val expected_fields =
                     if source_ran orelse replay_bytecode then
                       let val events = map expected_event (array_field c "events") in
                         [("expected_logs", event_logs_json (listSyntax.mk_list (events, “:event”)))]
                       end
                     else []
                 in output (fields @ bytecode_fields @ source_fields @ expected_fields) end
               | _ => fail "calldata must be a hex string"))
          end
        val () = List.app run_call (array_field test "calls")
      in
        output (base @ [("kind", json_string "complete")])
      end
      handle solidityPrepareLib.PreparationError (kind, message) =>
        output [("test", json_string (string_field test "test")),
                ("kind", json_string "preparation"),
                ("status", json_string (solidityPrepareLib.failure_name kind)),
                ("reason", json_string message)]
    val tests = array_field input "tests"
  in
    List.app run_test (ListPair.zip (List.tabulate (length tests, fn i => i), tests))
  end

(* Fuzz cases: generated calls in the corpus case format whose expectation is
 * what a screening EVM recorded. The source runs against that recording
 * (fuzz_verdict); every difference, and every case marked "confirm", is
 * then confirmed (confirm_verdict): the source against Verifereum's run of
 * the bytecode, and that run against the recording. So a reported
 * disagreement never rests on the recording. Results are "fuzz-result: "
 * lines; nothing is saved per case. *)

fun emit_fuzz fields = emit_result "fuzz-result: " fields

fun verdict_name tm = fst (dest_const (fst (strip_comb tm)))

(* A run_verdict's operands as JSON, named for the runs it compared. *)
fun verdict_fields (reference, run) verdict =
  case snd (strip_comb verdict) of
    [a, b] =>
      let
        val name = verdict_name verdict
        val json = if String.isPrefix "Storage" name then storage_json
                   else if String.isPrefix "Log" name then logs_json
                   else outcome_json
      in [(reference, json a), (run, json b)] end
  | [a] => [("outcome", outcome_json a)]
  | _ => []

fun diagnostic_reason verdict =
  case List.find (is_con "Diagnostic") (snd (strip_comb verdict)) of
    SOME d => fst (dest_const (rand d))
  | NONE => raise ERR "diagnostic_reason" "no diagnostic in the verdict"

(* A case's status, its verdict and the names of that verdict's runs. The
 * bytecode and the source differing is a disagreement; both agreeing but
 * the bytecode differing from the recording, the screening EVM was wrong. *)
fun fuzz_status screened confirmed =
  case confirmed of
    NONE =>
      if is_con "Agree" screened then ("agree", screened, ("recorded", "source"))
      else ("inconclusive", screened, ("recorded", "source"))
  | SOME (source, recording) =>
      if is_con "Inconclusive" source then ("inconclusive", source, ("bytecode", "source"))
      else if not (is_con "Agree" source) then ("disagree", source, ("bytecode", "source"))
      else if is_con "Agree" recording then ("agree", source, ("bytecode", "source"))
      else ("pyrevm-mismatch", recording, ("recorded", "bytecode"))

(* A case whose evaluation runs past this many seconds is inconclusive, with
 * reason "Timeout": cases take seconds, and one that keeps going sits at the
 * heap cap until it takes its contract's whole action down with it. An
 * evaluation interrupted before then (Poly/ML interrupts a thread when the
 * heap runs out) counts the same. A difference whose confirmation runs past
 * it is an error instead, so a disagreement is never filed as inconclusive. *)
val fuzz_case_seconds = 120.0

(* owed counts the "confirm" marks on cases that screened inconclusive or ran
 * out of time: each passes to the next case that doesn't, so a contract's
 * sample isn't lost to diagnostics. *)
fun run_fuzz_case {contract, code, unit, program, fuel, fixture, immutables} owed c =
  let
    val case_name = name_field c "name"
    fun emit fields =
      emit_fuzz ([("kind", json_string "case"), ("contract", json_string contract),
                  ("case", json_string case_name)] @ fields)
    val marked = case JSONUtil.findField c "confirm" of
                   SOME (JSON.BOOL b) => b | _ => false
  in
    let
      val no_initcode = fn () => fail "fuzz cases are calls, not creations"
      val case_tm = case_term fixture immutables (call_input no_initcode c) c
      fun evaluate name =
        Timeout.apply (Time.fromReal fuzz_case_seconds) (fn () =>
          rhs (concl (cv_eval (list_mk_comb
            (prim_mk_const {Thy = "solidityDifferential", Name = name},
             [code, unit, program, num_term fuel, case_tm]))))) ()
        handle Interrupt => raise Timeout.TIMEOUT Time.zeroTime
      val screened = evaluate "fuzz_verdict"
      val inconclusive = is_con "Inconclusive" screened
      val confirm = not inconclusive andalso
                    (marked orelse !owed > 0 orelse not (is_con "Agree" screened))
      val confirmed =
        if not confirm then NONE
        else SOME (pairSyntax.dest_pair (evaluate "confirm_verdict"))
             handle Timeout.TIMEOUT _ =>
               if is_con "Agree" screened then raise Timeout.TIMEOUT Time.zeroTime
               else raise ERR "run_fuzz_case"
                 ("confirming a difference ran past " ^ Real.toString fuzz_case_seconds ^ "s")
      val () = if marked andalso inconclusive then owed := !owed + 1
               else if confirm andalso not marked andalso !owed > 0 then owed := !owed - 1
               else ()
      val (status, verdict, runs) = fuzz_status screened confirmed
    in
      emit ([("status", json_string status), ("screen", json_string (verdict_name screened)),
             ("confirmed", if confirm then "true" else "false")] @
            (case confirmed of
               SOME (_, recording) =>
                 [("recording_matches", if is_con "Agree" recording then "true" else "false")]
             | NONE => []) @
            (if status = "inconclusive"
             then [("reason", json_string (diagnostic_reason verdict))] else []) @
            (if status = "agree" then [] else verdict_fields runs verdict))
    end
    handle Timeout.TIMEOUT _ =>
      (if marked then owed := !owed + 1 else ();
       emit [("status", json_string "inconclusive"), ("screen", json_string "Timeout"),
             ("confirmed", "false"), ("reason", json_string "Timeout")])
  end
  handle e =>
    emit_fuzz [("kind", json_string "case"), ("contract", json_string contract),
               ("case", json_string (string_field c "name" handle _ => "?")),
               ("status", json_string "error"),
               ("message", json_string (General.exnMessage e))]

fun run_fuzz_contract prepare root s =
  let
    val contract = name_field s "name"
    val fuel = integer (field s "fuel")
    val prefix = "fuzz_" ^ contract
    val source = string_field s "source"
    val contract_name = string_field s "contract"
    val input = prepare {root = root, path = root ^ "/" ^ string_field s "artifact"}
    val links = fixture_links s
    val checked = prepare_fixture input source (SOME contract_name) links
    val () = check_unit_contracts (#prepared checked) contract_name
    val (unit, program) = prepared_constants prefix (#prepared checked)
    val code = deployed_code_constant (prefix ^ "_code") links
                 (#artifact checked) source contract_name “contract_address”
    val env = {contract = contract, code = code, unit = unit, program = program,
               fuel = fuel, fixture = fixture_code root prefix s (#artifact checked) links,
               immutables = unit_immutables (#unit (#prepared checked))
                              (#artifact checked) source contract_name}
    val unsupported =
      List.mapPartial (fn {name, reason, ...} =>
        Option.map (fn r => json_object [("function", json_string name),
                                         ("reason", json_string r)]) reason)
        (#functions (#prepared checked))
  in
    emit_fuzz [("kind", json_string "contract"), ("contract", json_string contract),
               ("status", json_string "ok"), ("unsupported", json_array unsupported)];
    List.app (run_fuzz_case env (ref 0)) (array_field s "cases")
  end
  handle solidityPrepareLib.PreparationError (kind, message) =>
           emit_fuzz [("kind", json_string "contract"),
                      ("contract", json_string (string_field s "name" handle _ => "?")),
                      ("status", json_string (solidityPrepareLib.failure_name kind)),
                      ("message", json_string message)]
       | e =>
           emit_fuzz [("kind", json_string "contract"),
                      ("contract", json_string (string_field s "name" handle _ => "?")),
                      ("status", json_string "error"),
                      ("message", json_string (General.exnMessage e))]

fun run_fuzz_cases {root, manifest} =
  let
    val batch = JSONParser.parseFile manifest
    val prepare = manifest_reader NONE batch
  in List.app (run_fuzz_contract prepare root) (array_field batch "contracts") end

end
