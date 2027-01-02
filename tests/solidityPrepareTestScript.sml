(* The checked consumer boundary, including the generated-layout failure
 * previously hidden by elaborate_unit returning NONE.
 *)
Theory solidityPrepareTest
Ancestors
  solidityElaborate solidityImportTest solidityBytecode
Libs
  solidityPrepareLib solidityImportLib solidityLinkLib solidityBytecodeLib cv_transLib wordsLib

fun holbuild_extra_deps (_ : string list) = ()
val () = holbuild_extra_deps [
  "../SOLIDITY_PIN", "../profiles/ce47f2c8e97779e7df8b844648d3c14f6e4af292/unoptimized.json",
  "../testdata/frontend/expected/pure_core.json",
  "../testdata/frontend/expected/interface_only.json",
  "../testdata/frontend/expected/qualified_struct_event.json",
  "../testdata/frontend/expected/dropped_struct_bindings.json",
  "../testdata/frontend/expected/external_library.json",
  "../testdata/frontend/expected/library_mapping_results.json",
  "../testdata/differential/expected/contract_creation.json",
  "../testdata/differential/expected/contract_selection.json",
  "../testdata/differential/expected/contract_qualified_variables.json",
  "../testdata/differential/expected/function_values.json",
  "../testdata/differential/expected/imports.json",
  "../profiles/ce47f2c8e97779e7df8b844648d3c14f6e4af292/optimized.json",
  "../profiles/e1c1dafd1e6d72a1381810a75912492fea602ea1/unoptimized.json",
  "../profiles/e1c1dafd1e6d72a1381810a75912492fea602ea1/optimized.json",
  "../testdata/differential/profile-specific/solc09_stack_depth_expected.json",
  "../testdata/frontend/expected/stack_depth.json",
  "../testdata/frontend/expected/failed_modifier_invoker.json",
  "../testdata/frontend/expected/skipped_codegen.json",
  "../testdata/frontend/expected/prelinked_library.json",
  "../testdata/frontend/expected/link_names.json",
  "../testdata/differential/expected/open_library.json",
  "../testdata/differential/expected/parenthesized_selectors.json",
  "../testdata/differential/expected/function_references.json"
]

val compat_pin = "ce47f2c8e97779e7df8b844648d3c14f6e4af292";

fun read_compat {root, path} =
  solidityPrepareLib.read_artifact_for_pin {root = root, path = path, pin = compat_pin};

fun prepare_compat_contract {root, path, source, contract} =
  solidityPrepareLib.prepare_contract_artifact_for_pin
    {root = root, path = path, source = source, contract = contract, pin = compat_pin};

fun prepare_compat {root, path, source} =
  prepare_compat_contract {root = root, path = path, source = source, contract = NONE};

val checked_artifact = prepare_compat
  {root = "..", path = "../testdata/frontend/expected/pure_core.json",
   source = "testdata/frontend/pure_core.sol"};
val prepared = #prepared checked_artifact;

Definition prepared_program_def:
  prepared_program = ^(#program prepared)
End

val () = cv_auto_trans prepared_program_def;

Theorem prepared_program_checked:
  wf_core_program (core_program_environment prepared_program) prepared_program
Proof
  CONV_TAC cv_eval
QED

(* A library event with a struct parameter, emitted by its qualified name,
 * elaborates beside an unrelated function. *)
val qualified_event_artifact = prepare_compat
  {root = "..", path = "../testdata/frontend/expected/qualified_struct_event.json",
   source = "testdata/frontend/qualified_struct_event.sol"};
val qualified_event_functions = #functions (#prepared qualified_event_artifact);
val () =
  case List.find (fn {name, ...} => name = "supported") qualified_event_functions of
    SOME {reason = NONE, ...} => ()
  | _ => raise Fail "supported: rejected beside a qualified event";
val () =
  case List.find (fn {name, ...} => name = "emitsPayload") qualified_event_functions of
    SOME {reason = NONE, ...} => ()
  | _ => raise Fail "emitsPayload: qualified struct event not supported";

val () =
  let
    val source = "testdata/frontend/dropped_struct_bindings.sol"
    val artifact = read_compat
      {root = "..", path = "../testdata/frontend/expected/dropped_struct_bindings.json"}
    val nodes = map JSONUtil.SEL ["output", "sources", source, "ast", "nodes"]
    fun field decl index =
      nodes @ [JSONUtil.SUB decl, JSONUtil.SEL "members", JSONUtil.SUB index]
    val member = field 1 1
    val type_name = member @ [JSONUtil.SEL "typeName"]
    fun node_id path =
      IntInf.toString (JSONUtil.asIntInf (JSONUtil.get (artifact, path @ [JSONUtil.SEL "id"])))
    fun bad_type_id (member, input) = JSONUtil.replace
      (input, member @ map JSONUtil.SEL ["typeDescriptions", "typeIdentifier"],
       JSON.STRING "t_bool")
    fun field_reason member =
      "VariableDeclaration " ^ node_id member ^ ": unsupported struct field type"
    fun check_dependencies members =
      let
        val input = List.foldl bad_type_id artifact members
        val (_, blockers) = solidityImportLib.import_contract_artifact_unit_blockers
          input source (SOME "StructDependencies")
      in
        if blockers = map field_reason members then ()
        else raise Fail ("StructDependencies: " ^ String.concatWith "\n" blockers)
      end
    fun check input reason =
      let
        fun prepare contract =
          solidityPrepareLib.prepare_contract_source input source (SOME contract)
        fun check_function (prepared : solidityPrepareLib.prepared) (name, expected) =
          case List.find (fn f => #name f = name) (#functions prepared) of
            SOME {reason, ...} =>
              if expected = reason then ()
              else raise Fail (name ^ ": " ^ getOpt (reason, "admitted"))
          | NONE => raise Fail (name ^ ": missing function")
        fun check_unit (contract, functions, unit_rejections) =
          let
            val (_, blockers) = solidityImportLib.import_contract_artifact_unit_blockers
              input source (SOME contract)
          in
            case reason of
              NONE =>
                if null blockers then
                  List.app (check_function (prepare contract))
                    (map (fn name => (name, NONE)) functions)
                else raise Fail (contract ^ ": unexpected blockers")
            | SOME r =>
                (if not (null blockers) andalso List.all (fn b => b = r) blockers then ()
                 else raise Fail (contract ^ ": " ^ String.concatWith "\n" blockers);
                 (ignore (prepare contract); raise Fail (contract ^ ": admitted"))
                 handle solidityPrepareLib.PreparationError
                          (solidityPrepareLib.UnsupportedImport, message) =>
                   if message = String.concatWith "\n" (r :: unit_rejections) then ()
                   else raise Fail (contract ^ ": " ^ message))
          end
      in
        List.app (check_function (prepare "StructBindings"))
          [("local", reason), ("slotUses", reason), ("supported", NONE)];
        check_function (prepare "StructTry")
          ("read", Option.map (fn r => r ^ "\n198: unsupported external call") reason);
        List.app check_unit
          [("StructParameter", ["parameter", "supported"], ["130: parameter type"]),
           ("StructModifier", ["id", "invoke"], ["154: modifier parameter type"]),
           ("StructState", ["clear", "write", "read"],
            ["117: storage layout", "117: state variable type"]),
           ("StructImmutable", [], ["233: immutable"]),
           ("StructReturn", ["result"], ["273: return type"])]
      end
    val state = nodes @ [JSONUtil.SUB 4, JSONUtil.SEL "nodes", JSONUtil.SUB 0]
    val missing_struct = state @ map JSONUtil.SEL ["typeName", "referencedDeclaration"]
    val (_, missing_blockers) = solidityImportLib.import_contract_artifact_unit_blockers
      (JSONUtil.replace (artifact, missing_struct, JSON.INT 0)) source (SOME "StructState")
  in
    check artifact NONE;
    check (JSONUtil.replace (artifact, type_name @ [JSONUtil.SEL "nodeType"],
                            JSON.STRING "UnknownType"))
      (SOME ("UnknownType " ^ node_id type_name ^ ": unsupported type name UnknownType"));
    check (bad_type_id (member, artifact)) (SOME (field_reason member));
    if mem ("VariableDeclaration " ^ node_id state ^
            ": state variable of a struct the core cannot hold") missing_blockers then ()
    else raise Fail ("StructState: " ^ String.concatWith "\n" missing_blockers);
    ignore (solidityPrepareLib.prepare_contract_source artifact source (SOME "StructDependencies"));
    check_dependencies [field 1 0, member, field 10 0];
    check_dependencies [field 12 0, field 1 0, member, field 10 0]
  end;

fun rejects expected work =
  (work (); raise Fail "preparation unexpectedly accepted input")
  handle solidityPrepareLib.PreparationError (actual, _) =>
    if actual = expected then () else raise Fail "wrong preparation failure category";

(* The complete core checker validates that a struct field fits in the
 * struct's declared space. Move an otherwise valid field past that space. *)
val layout_unit = solidityImportLib.import_artifact
  "../testdata/differential/expected/function_values.json"
  "testdata/differential/function_values.sol";

val invalid_layout = rhs (concl (EVAL
  “let c = HD (^layout_unit).unit_contracts in
   let s = HD c.contract_structs in
   let (bytes, fields) = THE s.struct_layout in
   let bad = s with struct_layout :=
     SOME (bytes, (HD fields with storage_slot := bytes DIV 32) :: TL fields) in
   ^layout_unit with unit_contracts :=
     [c with contract_structs := bad :: TL c.contract_structs]”));

Definition invalid_generated_layout_def:
  invalid_generated_layout = ^invalid_layout
End

val () = cv_auto_trans invalid_generated_layout_def;

Theorem invalid_layout_source_still_valid:
  valid_src_unit invalid_generated_layout
Proof
  CONV_TAC cv_eval
QED

val () = rejects solidityPrepareLib.InvalidCore
  (fn () => ignore (solidityPrepareLib.prepare_unit “invalid_generated_layout”));

fun rejects_unselected source path matches =
  (ignore (prepare_compat
     {root = "..", path = path, source = source});
   raise Fail (source ^ ": preparation unexpectedly accepted unselected input"))
  handle solidityPrepareLib.PreparationError
           (solidityPrepareLib.UnsupportedLowering, msg) =>
    if matches msg then ()
    else raise Fail (source ^ ": wrong unit-level reason: " ^ msg);

val () = rejects_unselected "testdata/frontend/interface_only.sol"
  "../testdata/frontend/expected/interface_only.json"
  (fn msg => msg = "testdata/frontend/interface_only.sol: 8: no contract");

val () =
  let
    val source = "testdata/differential/contract_selection.sol"
    val path = "../testdata/differential/expected/contract_selection.json"
    val artifact = read_compat {root = "..", path = path}
    val unselected = solidityPrepareLib.import_unit artifact source
    (* The combined preparation error also gets this reason from the
     * per-contract failure scan. Check the unit-level guard directly. *)
    val unit_reasons = rhs (concl (EVAL
      “LENGTH (^unselected).unit_contracts = 3 ∧
       elaborate_unit_reason ^unselected =
         INR (MAP (λc. (c.contract_info.node_id, "more than one contract"))
                  (^unselected).unit_contracts)”))
    fun check_target name =
      let
        val {unit, program, functions, creation, ...} =
          #prepared (prepare_compat_contract
            {root = "..", path = path, source = source, contract = SOME name})
        val names = rhs (concl (EVAL
          “MAP (λc. c.contract_name) (^unit).unit_contracts”))
        val expected_names =
          listSyntax.mk_list ([stringSyntax.fromMLstring name], stringSyntax.string_ty)
        val has_creation = rhs (concl (EVAL “IS_SOME (^program).creation_procedure”))
      in
        if names ~~ expected_names andalso has_creation ~~ boolSyntax.T
           andalso null creation andalso not (null functions)
           andalso List.all (fn {reason, ...} => reason = NONE) functions
        then () else raise Fail (name ^ ": selected contract did not prepare completely")
      end
  in
    if unit_reasons ~~ boolSyntax.T then ()
    else raise Fail (source ^ ": wrong elaborator reasons for unselected contracts");
    rejects_unselected source path
      (List.exists (String.isSuffix ": more than one contract") o
       String.fields (fn c => c = #"\n"));
    List.app check_target ["SelectionStub", "SelectionProxy", "SelectionOther"]
  end;

(* A function header the source check rejects (here a parameter's scope or
 * type) rejects the unit: only a body is confined to its function. *)
fun edited_unit name =
  rhs (concl (DB.fetch "solidityImportTest" (name ^ "_def")));

fun prepare_linked_fixture source fixture library address =
  let
    val artifact = read_compat
      {root = "..", path = "../testdata/frontend/expected/" ^ fixture ^ ".json"}
    val template = solidityPrepareLib.prepare_contract_template artifact source NONE
  in
    solidityPrepareLib.prepare_bound template [(solidityLinkLib.key_term (source, library), address)]
  end;

val external_library = prepare_linked_fixture "testdata/frontend/external_library.sol"
  "external_library" "MixedLibrary" “0x100053w : address”;
val external_library_reasons =
  map (fn {name, reason, ...} => (name, reason)) (#functions external_library);
val () =
  if map (fn (name, reason) => (name, isSome reason)) external_library_reasons =
     [("supported", false), ("callsPublic", false), ("callsExternal", false),
      ("callsIndirect", false), ("callsCaller", false), ("linkedPublic", false),
      ("safePrivate", false), ("safeInternal", false), ("indirect", false)]
  then () else
    raise Fail ("library function admission differs: " ^
      String.concatWith "; "
        (map (fn (name, reason) => name ^ " " ^ getOpt (reason, "admitted"))
           external_library_reasons));
(* A library call can return a mapping alone or among several results. *)
val mapping_results = prepare_linked_fixture "testdata/frontend/library_mapping_results.sol"
  "library_mapping_results" "MappingResults" “0x100024w : address”;
val mapping_results_reasons =
  map (fn {name, reason, ...} => (name, reason)) (#functions mapping_results);
val () =
  case (Lib.assoc1 "loneMapping" mapping_results_reasons,
        Lib.assoc1 "mappingAmongResults" mapping_results_reasons) of
    (SOME (_, NONE), SOME (_, NONE)) => ()
  | _ =>
    raise Fail ("library mapping results differ: " ^
      String.concatWith "; "
        (map (fn (name, reason) => name ^ " " ^ getOpt (reason, "admitted"))
           mapping_results_reasons));
val () = rejects solidityPrepareLib.SourceRejected
  (fn () => ignore (solidityPrepareLib.prepare_unit (edited_unit "wrong_scope")));
val () = rejects solidityPrepareLib.SourceRejected
  (fn () => ignore (solidityPrepareLib.prepare_unit
                      (edited_unit "declaration_type_mismatch")));

(* A modifier whose body fails import makes its invokers unsupported with the
 * importer's reason, but its header is still checked with the unit. Elaborating
 * the invoker for further reasons finds the modifier imported. *)
val modifier_failed = solidityPrepareLib.prepare_unit
  (edited_unit "modifier_failed_body");
val () =
  case List.find (fn {name, ...} => name = "inverse")
         (#functions modifier_failed) of
    SOME {reason = SOME r, ...} =>
      if String.isSubstring "unsupported statement UnknownStatement" r andalso
         not (String.isSubstring "unknown modifier" r)
      then () else raise Fail ("inverse: " ^ r)
  | _ => raise Fail "inverse: not marked unsupported";
val () = rejects solidityPrepareLib.SourceRejected
  (fn () => ignore (solidityPrepareLib.prepare_unit
                      (edited_unit "modifier_failed_body_wrong_scope")));

(* Compiled unsupported functions invoking modifiers are elaborated for their
 * reasons with every invoked modifier imported: each reports its own reason,
 * never an unknown modifier. *)
val failed_invoker_functions = #functions (#prepared (prepare_compat
  {root = "..", path = "../testdata/frontend/expected/failed_modifier_invoker.json",
   source = "testdata/frontend/failed_modifier_invoker.sol"}));
fun failed_invoker_reason name =
  case List.find (fn {name = n, ...} => n = name) failed_invoker_functions of
    SOME {reason, ...} => reason
  | NONE => raise Fail (name ^ ": not prepared");
val () =
  if List.exists (fn {reason = SOME r, ...} => String.isSubstring "unknown modifier" r
                   | _ => false) failed_invoker_functions
  then raise Fail "failed_modifier_invoker: unknown modifier" else ();
val () =
  case failed_invoker_reason "supported" of
    NONE => ()
  | SOME r => raise Fail ("supported: " ^ r);
val () =
  List.app (fn (name, expected) =>
    case failed_invoker_reason name of
      SOME r => if String.isSubstring expected r then ()
                else raise Fail (name ^ ": " ^ r)
    | NONE => raise Fail (name ^ ": not marked unsupported"))
  [("failedModifier", "unsupported operator type"),
   ("doubled", "unsupported operator type")];
(* The override's super call reaches the unsupported base implementation, so
 * the override reports the original blocker. The base implementation, reached only
 * from the now unsupported override, is not among the reached functions. *)
val () =
  case List.filter (fn {name, ...} => name = "base") failed_invoker_functions of
    [{reason = SOME r, ...}] =>
      if r = "77: rational number value" then ()
      else raise Fail ("base: " ^ r)
  | _ => raise Fail "base: not one unsupported override";

val bad_artifact_path = OS.FileSys.tmpName ();
val bad_artifact_stream = TextIO.openOut bad_artifact_path;
val () = TextIO.output (bad_artifact_stream,
  "{\"format\":\"solidity-hol-solc-artifact-v1\",\"compiler\":{\"pin\":\"wrong\"}}");
val () = TextIO.closeOut bad_artifact_stream;
val () = (rejects solidityPrepareLib.MalformedInput
  (fn () => ignore (read_compat
    {root = "..", path = bad_artifact_path})))
  handle e => (OS.FileSys.remove bad_artifact_path; raise e);
val () = OS.FileSys.remove bad_artifact_path;

val artifact_stream = TextIO.openIn "../testdata/frontend/expected/pure_core.json";
val artifact_text = TextIO.inputAll artifact_stream;
val () = TextIO.closeIn artifact_stream;
(* The sorted fixture's first settings object is input.settings. *)
val settings_marker = "\"settings\": {";
val (settings_prefix, settings_suffix) =
  Substring.position settings_marker (Substring.full artifact_text);
val () = if Substring.isEmpty settings_suffix then raise Fail "missing settings" else ();

fun with_extra_settings extra check =
  let
    val path = OS.FileSys.tmpName ()
    val stream = TextIO.openOut path
    val () = TextIO.output (stream,
      Substring.string settings_prefix ^ settings_marker ^ extra ^
      Substring.string (Substring.triml (size settings_marker) settings_suffix))
    val () = TextIO.closeOut stream
    val () = check (fn () => read_compat {root = "..", path = path})
      handle e => (OS.FileSys.remove path; raise e)
  in
    OS.FileSys.remove path
  end;

val () = with_extra_settings "\"remappings\": [\"a/=b/\"],"
  (fn read =>
    case JSONUtil.get (read (), [JSONUtil.SEL "input", JSONUtil.SEL "settings",
                                 JSONUtil.SEL "remappings"]) of
      JSON.ARRAY [JSON.STRING "a/=b/"] => ()
    | _ => raise Fail "remappings not retained");
val () = with_extra_settings "\"remappings\": []," (fn read => ignore (read ()));
val () = List.app (fn extra => with_extra_settings extra
  (fn read => rejects solidityPrepareLib.MalformedInput (fn () => ignore (read ()))))
  ["\"remappings\": \"a/=b/\",",
   "\"remappings\": [1],",
   "\"remappings\": [\"a/b/\"],",
   "\"remappings\": [], \"remappings\": [],",
   "\"libraries\": {}, \"libraries\": {},",
   "\"remappings\": [\"a/=b/\"], \"unknownSetting\": true,",
   "\"remappings\": [\"a/=b/\"], \"viaIR\": false,"];

(* The source exporter reached this profile only after solc's unoptimized
 * 17-argument ABI/code generator failed with a stack-depth diagnostic. *)
val fallback_path = "../testdata/frontend/expected/stack_depth.json";
val fallback = prepare_compat
  {root = "..", path = fallback_path, source = "testdata/frontend/stack_depth.sol"};
val () = case #functions (#prepared fallback) of
    [{name = "sum", reason = NONE, ...}] => ()
  | _ => raise Fail "stack-depth fallback did not admit sum";
val () = case JSONUtil.get (#artifact fallback,
    map JSONUtil.SEL ["profile", "settings", "optimizer", "enabled"]) of
    JSON.BOOL true => ()
  | _ => raise Fail "fallback did not retain its optimized profile";

fun with_artifact_text text check =
  let
    val path = OS.FileSys.tmpName ()
    val stream = TextIO.openOut path
    val () = TextIO.output (stream, text)
    val () = TextIO.closeOut stream
    val () = check path
      handle e => (OS.FileSys.remove path; raise e)
  in
    OS.FileSys.remove path
  end;

fun replace_text old replacement text =
  let val (prefix, suffix) = Substring.position old (Substring.full text) in
    if Substring.isEmpty suffix then text
    else Substring.string prefix ^ replacement ^
         replace_text old replacement
           (Substring.string (Substring.triml (size old) suffix))
  end;

(* A normally compilable source cannot opt into optimization without a
 * recorded stack-depth failure. *)
val () = with_artifact_text
  (replace_text "\"enabled\": false" "\"enabled\": true" artifact_text)
  (fn path => rejects solidityPrepareLib.MalformedInput
     (fn () => ignore (read_compat {root = "..", path = path})));

val fallback_stream = TextIO.openIn fallback_path;
val fallback_text = TextIO.inputAll fallback_stream;
val () = TextIO.closeIn fallback_stream;
val (without_failure, _) = Substring.position ",\n  \"unoptimizedFailure\""
  (Substring.full fallback_text);
val () = List.app (fn text => with_artifact_text text
    (fn path => rejects solidityPrepareLib.MalformedInput
      (fn () => ignore (read_compat {root = "..", path = path}))))
  [Substring.string without_failure ^ "\n}\n",
   replace_text "\"type\": \"YulException\"" "\"type\": \"ParserError\"" fallback_text,
   replace_text "too deep in the stack" "unrelated compilation error" fallback_text];

val candidate_fallback =
  "../testdata/differential/profile-specific/solc09_stack_depth_expected.json";
val candidate_pin = "e1c1dafd1e6d72a1381810a75912492fea602ea1";
val primary_fallback = solidityPrepareLib.prepare_artifact
  {root = "..", path = candidate_fallback,
   source = "testdata/differential/profile-specific/solc09_stack_depth.sol"};
val () = case #functions (#prepared primary_fallback) of
    [{name = "product", reason = NONE, ...}] => ()
  | _ => raise Fail "primary stack-depth fallback did not admit product";
val () = rejects solidityPrepareLib.MalformedInput (fn () =>
  ignore (read_compat {root = "..", path = candidate_fallback}));
val () = rejects solidityPrepareLib.MalformedInput (fn () =>
  ignore (solidityPrepareLib.read_artifact {root = "..", path = fallback_path}));
val () = let
  val root = "sha-profile-root"
  val dir = "profiles/" ^ candidate_pin
  fun open_dir path = OS.FileSys.mkDir (OS.Path.concat (root, path))
  fun write path text =
    let val out = TextIO.openOut (OS.Path.concat (root, path))
    in TextIO.output (out, text) before TextIO.closeOut out end
  fun stage name =
    let val path = dir ^ "/" ^ name
        val input = TextIO.openIn ("../" ^ path)
    in write path (TextIO.inputAll input before TextIO.closeIn input) end
  val () = OS.FileSys.mkDir root
  val () = List.app open_dir ["profiles", dir]
  val () = write "SOLIDITY_PIN" (candidate_pin ^ "\n")
  val () = List.app stage ["unoptimized.json", "optimized.json"]
  val () = ignore (solidityPrepareLib.read_artifact {root = root, path = candidate_fallback})
  val () = rejects solidityPrepareLib.MalformedInput
    (fn () => ignore (solidityPrepareLib.read_artifact {root = root, path = fallback_path}))
  val () = List.app (OS.FileSys.remove o (fn path => OS.Path.concat (root, path)))
    ["SOLIDITY_PIN", dir ^ "/unoptimized.json", dir ^ "/optimized.json"]
  val () = List.app OS.FileSys.rmDir [OS.Path.concat (root, dir), root ^ "/profiles", root]
in () end;

val candidate_stream = TextIO.openIn candidate_fallback;
val candidate_text = TextIO.inputAll candidate_stream before TextIO.closeIn candidate_stream;
val (candidate_prefix, candidate_suffix) =
  Substring.position "\"unoptimizedFailure\"" (Substring.full candidate_text);
val () = if Substring.isEmpty candidate_suffix then raise Fail "no candidate fallback" else ();
val () = with_artifact_text
  (Substring.string candidate_prefix ^
   replace_text "0.9.0" "0.8.39" (Substring.string candidate_suffix))
  (fn path => rejects solidityPrepareLib.MalformedInput (fn () => ignore (solidityPrepareLib.read_artifact {root = "..", path = path})));

val () = let
  val target = "testdata/differential/imports.sol"
  val skipped = "testdata/differential/imports_base.sol"
  val stream = TextIO.openIn "../testdata/differential/expected/imports.json"
  val artifact = TextIO.inputAll stream before TextIO.closeIn stream
  val wildcard = "\"outputSelection\": {\n        \"*\":"
  val named = "\"outputSelection\": {\n        \"" ^ target ^ "\":"
  val (header, contracts) = Substring.position "\"contracts\":" (Substring.full artifact)
  val skipped_entry = "      \"" ^ skipped ^ "\": {"
  val (kept, removed) = Substring.position (",\n" ^ skipped_entry) contracts
  val (_, rest) = Substring.position "\n    }," removed
  val omitted = String.concat (map Substring.string [header, kept, rest])
  fun mark text = replace_text "{\n  \"compiler\":"
    ("{\n  \"skippedCodegenSource\": \"" ^ skipped ^ "\",\n  \"compiler\":") text
  val marked = mark (replace_text wildcard named omitted)
  fun with_contracts fields = mark (replace_text wildcard named
    (Substring.string header ^ "\"contracts\": {" ^ fields ^ Substring.string rest))
  fun read path = ignore (read_compat {root = "..", path = path})
  fun rejects_artifact text = with_artifact_text text (fn path =>
    rejects solidityPrepareLib.MalformedInput (fn () => read path))
  val (_, failure) = Substring.position ",\n  \"unoptimizedFailure\"" (Substring.full fallback_text)
  val optimized = replace_text "\"enabled\": false" "\"enabled\": true" marked
  val optimized = String.substring (optimized, 0, size optimized - 3) ^ Substring.string failure
in
  with_artifact_text marked (fn path => (
    read path;
    rejects solidityPrepareLib.MalformedInput (fn () =>
      ignore (prepare_compat {root = "..", path = path, source = skipped}))));
  List.app rejects_artifact
    [optimized,
     mark (replace_text wildcard named artifact),
     replace_text (skipped_entry ^ "\n        \"ast\":")
       (skipped_entry ^ "\n        \"missing\":") marked,
     replace_text "\"exportedSymbols\":" "\"missing\":" marked,
     replace_text ("\"" ^ target ^ "\"") "\"\"" marked,
     with_contracts "",
     with_contracts ("\"" ^ target ^ "\": {}"),
     with_contracts ("\"" ^ target ^ "\": null"),
     replace_text "\"Imports\": {" "\"Imports\": {\"abi\": []}, \"Imports\": {" marked,
     replace_text ("\"skippedCodegenSource\": \"" ^ skipped ^ "\"")
       "\"skippedCodegenSource\": \"absent.sol\"" marked,
     mark omitted,
     replace_text wildcard named omitted]
end;

(* A factory with a realistically sized child initcode must pass the same
 * preparation checks, with every byte retained in the resulting program. *)
val large_creation_artifact = JSONParser.parseFile
  "../testdata/differential/expected/contract_creation.json";
fun set_json_field key value (JSON.OBJECT fields) =
      JSON.OBJECT (map (fn (k, v) => (k, if k = key then value else v)) fields)
  | set_json_field _ _ _ = raise Fail "expected artifact object";
fun set_json_path [] value object = value
  | set_json_path (key :: keys) value object =
      set_json_field key
        (set_json_path keys value (JSONUtil.lookupField object key)) object;

val () = let
  val source = "testdata/differential/open_library.sol"
  val prelinked = "../testdata/frontend/expected/prelinked_library.json"
  val prelinked_source = "testdata/frontend/prelinked_library.sol"
  val skipped = "../testdata/frontend/expected/skipped_codegen.json"
  val unlinked = "../testdata/differential/expected/open_library.json"
  val read = fn path => read_compat {root = "..", path = path}
  fun get value keys = JSONUtil.get (value, map JSONUtil.SEL keys)
  fun contents path =
    let val stream = TextIO.openIn path in TextIO.inputAll stream before TextIO.closeIn stream end
  fun malformed artifact = with_artifact_text artifact
    (fn path => rejects solidityPrepareLib.MalformedInput (fn () => ignore (read path)))
  fun link_error expected work =
    (ignore (work ()); raise Fail ("accepted invalid bytecode: " ^ expected))
    handle solidityLinkLib.LinkError msg =>
      if String.isSubstring expected msg then () else raise Fail msg
  val () = rejects solidityPrepareLib.MalformedInput (fn () => ignore (read prelinked))
  val () = (ignore (solidityBytecodeLib.read_bytecode_artifact prelinked);
            raise Fail "bytecode reader accepted a preassigned v2 artifact")
    handle solidityBytecodeLib.CorpusError msg =>
      if String.isSubstring "records a library assignment" msg then () else raise Fail msg
  fun legacy path = contents path
    |> replace_text "solidity-hol-solc-artifact-v2" "solidity-hol-solc-artifact-v1"
    |> replace_text ",\n            \"evm.bytecode.linkReferences\",\n            \"evm.deployedBytecode.linkReferences\"" ""
  fun refuses_legacy_links artifact =
    List.app (fn contract => List.app (fn kind =>
      link_error "legacy bytecode may contain library links; regenerate the unlinked compiler artifact"
        (fn () => solidityImportLib.read_code_image artifact prelinked_source contract kind))
      ["bytecode", "deployedBytecode"]) ["User", "ViaConstant", "WithMemorySize"]
  val () = with_artifact_text (legacy prelinked) (fn path =>
    let
      val artifact = read path
      val () = ignore (solidityPrepareLib.prepare_contract_source artifact prelinked_source (SOME "Dbl"))
      val () = ignore (solidityImportLib.read_code_image artifact prelinked_source "Dbl" "bytecode")
      val () = ignore (solidityImportLib.read_code_image artifact prelinked_source
        "WithInternalUsing" "bytecode")
    in refuses_legacy_links artifact end)
  val legacy_without_assignment =
    replace_text ("      \"libraries\": {\n        \"" ^ prelinked_source ^
      "\": {\n          \"Dbl\": \"0x000000000000000000000000000000000010000d\"\n        }\n      },\n")
      "" (legacy prelinked)
  val () = with_artifact_text legacy_without_assignment (fn path =>
    let
      val artifact = read path
      val settings = get artifact ["input", "settings"]
      val () = if isSome (JSONUtil.findField settings "libraries") then
                 raise Fail "legacy fixture still has a library assignment" else ()
      fun explicit_empty kind =
        case get artifact ["output", "contracts", prelinked_source, "User", "evm", kind, "linkReferences"] of
          JSON.OBJECT [] => ()
        | _ => raise Fail "legacy prelinked image must carry an explicit empty map"
      val () = List.app explicit_empty ["bytecode", "deployedBytecode"]
    in refuses_legacy_links artifact end)
  val selector_source = "testdata/differential/parenthesized_selectors.sol"
  val () = with_artifact_text (legacy "../testdata/differential/expected/parenthesized_selectors.json")
    (fn path => ignore (solidityImportLib.read_code_image (read path)
      selector_source "ParenthesizedSelectors" "bytecode"))
  val old_source = "testdata/differential/function_references.sol"
  val old = read "../testdata/differential/expected/function_references.json"
  val () = ignore (solidityImportLib.read_code_image old old_source "FunctionReferences" "bytecode")
  val () = ignore (solidityPrepareLib.prepare_contract_source old old_source (SOME "FunctionReferences"))
  val no_ast = set_json_path ["output", "sources", old_source, "ast", "nodes"]
    (JSON.ARRAY []) old
  val () = (ignore (solidityImportLib.read_code_image no_ast old_source
              "FunctionReferences" "bytecode");
            raise Fail "accepted bytecode without a matching analyzed contract")
    handle solidityImportLib.ImportError msg =>
      if String.isPrefix "no analyzed declaration of " msg then () else raise Fail msg
  val linked = read unlinked
  val img_path = ["output", "contracts", source, "User", "evm", "deployedBytecode"]
  val img = get linked img_path
  val refs = get img ["linkReferences", source, "Dbl"]
  val first = hd (JSONUtil.arrayMap I refs)
  val () = List.app (fn (sites, reason) =>
    link_error reason (fn () => solidityImportLib.read_code_image
      (set_json_path (img_path @ ["linkReferences", source, "Dbl"]) (JSON.ARRAY sites) linked)
      source "User" "deployedBytecode"))
    [([first, first], "overlapping library sites"),
     ([set_json_field "start" (JSON.INT ~1) first], "invalid library site"),
     ([set_json_field "length" (JSON.INT 19) first], "invalid library site"),
     ([set_json_field "start" (JSON.INT 0) first], "library placeholder mismatch")]
  val () = malformed (replace_text "\"linkReferences\":" "\"missingLinkReferences\":"
    (contents unlinked))
  val joined = read skipped
  val () = ignore (solidityImportLib.read_code_image (solidityBytecodeLib.read_bytecode_artifact skipped)
                source "User" "deployedBytecode")
  val template = solidityPrepareLib.prepare_contract_template joined source (SOME "User")
  val () = if length (solidityPrepareLib.link_keys template) = 1 then ()
           else raise Fail "omitted-source record lost the selected contract's library binding"
  val (analysis, codegen) = Substring.position "  \"compiler\":" (Substring.full (contents skipped))
  fun malformed_analysis old edited =
    malformed (replace_text old edited (Substring.string analysis) ^ Substring.string codegen)
  val () = malformed_analysis "\"analysis\":" "\"missingAnalysis\":"
  val () = malformed_analysis "\"id\": 0\n" "\"id\": 7\n"
  val () = malformed_analysis "\"content\": \"pragma solidity" "\"content\": \"// omitted"
  val () = malformed_analysis "\"contractKind\": \"library\"" "\"contractKind\": \"contract\""
in () end;

val () = let
  val source = "testdata/frontend/link_names.sol"
  val other = "testdata/frontend/link_names_other.sol"
  val path = "testdata/frontend/expected/link_names.json"
  val artifact = read_compat {root = "..", path = "../" ^ path}
  val template = solidityPrepareLib.prepare_contract_template artifact source (SOME "LinkNames")
  val links = [((source, "L"), 0x13579), ((other, "L"), 0x24680)]
  val bindings = map (fn (key, address) =>
    (solidityLinkLib.key_term key, solidityBytecodeLib.word_term 160 address)) links
  val keys = solidityPrepareLib.link_keys template
  val () = if length keys = 2 andalso List.all (fn (key, _) => List.exists (aconv key) keys) bindings
           then () else raise Fail "qualified library keys were conflated"
  val () = List.app (fn invalid =>
    rejects solidityPrepareLib.MalformedInput
      (fn () => ignore (solidityPrepareLib.prepare_bound template invalid)))
    [tl bindings, hd bindings :: bindings,
     (fst (hd bindings), “library_address : address”) :: tl bindings]
  val {program, ...} = solidityPrepareLib.specialize template bindings
  val image = solidityImportLib.read_code_image artifact source "LinkNames" "deployedBytecode"
  val patched = solidityBytecodeLib.materialized_hex links image
  fun retains (key, address) =
    can (find_term (aconv (solidityBytecodeLib.word_term 160 address))) program andalso
    let
      val expected = String.map Char.toLower (IntInf.fmt StringCvt.HEX address)
      val sites = List.filter (fn {key = name, ...} => key = name) (solidityLinkLib.sites image)
    in not (null sites) andalso List.all (fn {offset, ...} =>
         String.substring (patched, 2 * offset, 40) = StringCvt.padLeft #"0" 40 expected) sites
    end
  val () = if List.all retains links then () else raise Fail "specialization lost a qualified library address"
  val main_path = "testdata/differential/expected/open_library.json"
  val main = solidityBytecodeLib.read_bytecode_artifact ("../" ^ main_path)
  val dbl = ("testdata/differential/open_library.sol", "Dbl")
  val suite = JSON.OBJECT [("artifact", JSON.STRING main_path), ("peer", JSON.OBJECT
    [("artifact", JSON.STRING path), ("source", JSON.STRING source), ("contract", JSON.STRING "LinkNames")])]
  val fixture = solidityBytecodeLib.fixture_code ".." "linked_peer" suite main ((dbl, 0x24680 + 1) :: links)
  val equal = [((source, "L"), 0x13579), ((other, "L"), 0x13579)]
  val aliased = solidityBytecodeLib.fixture_code ".." "linked_peer_alias" suite main equal
  val () = if length (fst (listSyntax.dest_list (#libraries fixture))) = 3 andalso
              length (fst (listSyntax.dest_list (#libraries aliased))) = 1
           then () else raise Fail "fixture missed peer libraries or installed aliases twice"
  val () = (ignore (solidityBytecodeLib.fixture_code ".." "linked_peer_conflict" suite main
               ((dbl, 0x13579) :: links)); raise Fail "fixture accepted conflicting code at one address")
    handle solidityBytecodeLib.CorpusError msg =>
      if String.isSubstring "conflicting library code" msg then () else raise Fail msg
  val () = List.app (fn address =>
    (ignore (solidityBytecodeLib.fixture_code ".." "linked_peer_occupied" suite main
       ((dbl, address) :: links)); raise Fail "fixture allowed a library to replace an occupied account")
    handle solidityBytecodeLib.CorpusError msg =>
      if String.isSubstring "occupied fixture address" msg then () else raise Fail msg)
    [0x1000, 0x5000]
in
  ()
end;
val large_creation_artifact = set_json_path
  ["output", "contracts", "testdata/differential/contract_creation_child.sol",
   "CreatedChild", "evm", "bytecode", "object"]
  (JSON.STRING (String.concat (List.tabulate (3000, fn _ => "00ff017e"))))
  large_creation_artifact;
val large_creation_unit = solidityPrepareLib.import_unit large_creation_artifact
  "testdata/differential/contract_creation.sol";

Definition large_creation_unit_def:
  large_creation_unit = ^large_creation_unit
End

val large_creation = solidityPrepareLib.prepare_unit “large_creation_unit”;
val () = if List.all (fn {reason, ...} => not (isSome reason))
    (#functions large_creation) then ()
  else raise Fail "large child initcode rejected a factory function";
val _ = save_thm ("large_creation_source_valid", #source_valid large_creation);
val _ = save_thm ("large_creation_elaborates", #elaborates large_creation);
val _ = save_thm ("large_creation_core_wf", #core_wf large_creation);
val create_operation = prim_mk_const
  {Thy = "solidityCore", Name = "CreateContractOperation"};
fun is_create_operation tm =
  let val (head, args) = strip_comb tm in
    head ~~ create_operation andalso length args = 5
  end;
val prepared_codes = map (hd o #2 o strip_comb)
  (find_terms is_create_operation (#program large_creation));
val expected_code = listSyntax.mk_list
  (List.concat (List.tabulate (3000, fn _ =>
     map (fn n => wordsSyntax.mk_wordii (n, 8)) [0, 255, 1, 126])), “:word8”);
fun unfold_code code =
  let val {Thy, Name, ...} = dest_thy_const code in
    rhs (concl (DB.fetch Thy (Name ^ "_def")))
  end;
val () = if List.exists (fn code => unfold_code code ~~ expected_code) prepared_codes
  then () else raise Fail "large child initcode changed during preparation";

(* Variables named through their contract elaborate everywhere, the creation
 * included (contract_qualified_variables.sol). With an initializer the
 * elaborator rejects, the functions still elaborate but the creation has no
 * procedure: preparation says why, so the unit is not taken as admitted. *)
val qualified = #prepared (prepare_compat
  {root = "..", path = "../testdata/differential/expected/contract_qualified_variables.json",
   source = "testdata/differential/contract_qualified_variables.sol"});
val () =
  if List.all (fn {reason, ...} => not (isSome reason)) (#functions qualified) andalso
     null (#creation qualified)
  then () else raise Fail "contract-qualified variables not supported";

Definition qualified_unit_def:
  qualified_unit = ^(#unit qualified)
End

val failed_initializer = rhs (concl (EVAL
  “qualified_unit with unit_contracts :=
     [HD qualified_unit.unit_contracts with contract_initializers :=
        MAP (λ(x, e). (x, SrcUnsupportedExpr
                            <| node_id := expr_id e;
                               node_location := <| loc_start := 0; loc_length := 0;
                                                   loc_source := 0 |> |>
                            "edited initializer" []))
          (HD qualified_unit.unit_contracts).contract_initializers]”));

Definition failed_initializer_unit_def:
  failed_initializer_unit = ^failed_initializer
End

val failed_creation = solidityPrepareLib.prepare_unit “failed_initializer_unit”;
val () =
  if List.all (fn {reason, ...} => not (isSome reason)) (#functions failed_creation) andalso
     List.exists (String.isSubstring "edited initializer") (#creation failed_creation)
  then () else raise Fail "a creation without a procedure was not reported";
