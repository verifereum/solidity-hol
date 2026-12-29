structure solidityPrepareLib :> solidityPrepareLib =
struct

open HolKernel boolLib solidityElaborateTheory solidityCoreWfTheory solidityLinkTheory cv_transLib

(* cv_eval sizes word literals (selectors, assembly numbers) with the rules
 * wordsLib adds to the compset when it loads; without it, it fails with
 * "non-cv constant: (:256)". *)
val _ = wordsLib.WORD_CONV

datatype failure = MalformedInput | UnsupportedImport | UnsupportedLowering
                   | SourceRejected | InvalidCore
exception PreparationError of failure * string

fun failure_name MalformedInput = "malformed-input"
  | failure_name UnsupportedImport = "unsupported-import"
  | failure_name UnsupportedLowering = "unsupported-lowering"
  | failure_name SourceRejected = "source-rejected"
  | failure_name InvalidCore = "invalid-core"

fun reject kind message = raise PreparationError (kind, message)

val field = JSONUtil.lookupField
fun string_field value key = JSONUtil.asString (field value key)
fun object (JSON.OBJECT fields) = fields
  | object value = raise JSONUtil.JSONError (JSONUtil.NotObject, value)

(* Object order is immaterial; duplicate keys are not an exact contract. *)
fun json_equal (JSON.OBJECT xs, JSON.OBJECT ys) =
      let
        fun sort fields = Listsort.sort (fn ((a, _), (b, _)) => String.compare (a, b)) fields
        fun equal _ [] [] = true
          | equal prev ((a, x) :: rest) ((b, y) :: others) =
              a = b andalso prev <> SOME a andalso json_equal (x, y) andalso
              equal (SOME a) rest others
          | equal _ _ _ = false
      in equal NONE (sort xs) (sort ys) end
  | json_equal (JSON.ARRAY xs, JSON.ARRAY ys) =
      length xs = length ys andalso ListPair.allEq json_equal (xs, ys)
  | json_equal (JSON.STRING x, JSON.STRING y) = x = y
  | json_equal (JSON.INT x, JSON.INT y) = x = y
  | json_equal (JSON.BOOL x, JSON.BOOL y) = x = y
  | json_equal (JSON.NULL, JSON.NULL) = true
  | json_equal _ = false

fun json_input work =
  work ()
  handle e as JSONUtil.JSONError _ => reject MalformedInput (JSONUtil.exnMessage e)
       | e as JSONUtil.FieldNotFound _ => reject MalformedInput (JSONUtil.exnMessage e)
       | e as JSONUtil.NotObject => reject MalformedInput (JSONUtil.exnMessage e)
       | e as JSONUtil.NotArray => reject MalformedInput (JSONUtil.exnMessage e)

fun read_json path =
  JSONParser.parseFile path
  handle Fail message => reject MalformedInput (path ^ ": " ^ message)
       | IO.Io {name, function, cause} =>
           reject MalformedInput (path ^ ": " ^ function ^ " " ^ name ^ ": " ^
                                  General.exnMessage cause)

fun read_pin root =
  let
    val stream = TextIO.openIn (OS.Path.concat (root, "SOLIDITY_PIN"))
    val text = TextIO.inputAll stream
    val () = TextIO.closeIn stream
  in
    String.concat (String.tokens Char.isSpace text)
  end

val output_selection = JSON.OBJECT [("*", JSON.OBJECT [
  ("", JSON.ARRAY [JSON.STRING "ast"]),
  ("*", JSON.ARRAY (map JSON.STRING ["abi", "storageLayout", "transientStorageLayout",
    "evm.bytecode.object", "evm.deployedBytecode.object",
    "evm.deployedBytecode.immutableReferences", "evm.methodIdentifiers"]))])]

val linked_output_selection =
  let
    val ordinary = field output_selection "*"
    val fields = JSONUtil.asArray (field ordinary "*") |> Vector.foldr (op ::) []
  in
    JSON.OBJECT [("*", JSON.OBJECT [("", field ordinary ""),
      ("*", JSON.ARRAY (fields @ map JSON.STRING
        ["evm.bytecode.linkReferences", "evm.deployedBytecode.linkReferences"]))])]
  end

fun names entries = JSON.OBJECT (map (fn (key, _) => (key, JSON.NULL)) entries)

fun node_ids ast =
  let
    fun collect (v as JSON.OBJECT fields) seen =
          let
            val next =
              case (JSONUtil.findField v "id", JSONUtil.findField v "nodeType") of
                (SOME (JSON.INT id), SOME (JSON.STRING _)) => id :: seen
              | _ => seen
          in
            List.foldl (fn ((_, child), acc) => collect child acc) next fields
          end
      | collect (JSON.ARRAY xs) seen = List.foldl (fn (x, acc) => collect x acc) seen xs
      | collect _ seen = seen
  in collect ast [] end

fun distinct_ids ids =
  let
    fun adjacent (first :: (rest as second :: _)) = first <> second andalso adjacent rest
      | adjacent _ = true
  in adjacent (Listsort.sort IntInf.compare ids) end

(* A skipped source leaves the compile inputs intact and removes its output
 * selection only. Preserve each invocation's record and join its AST view. *)
fun join_analysis require settings input_sources skipped analysis codegen =
  let
    val request = field analysis "input"
    val output = field analysis "output"
    val () = require (string_field request "language" = "Solidity" andalso
      json_equal (field request "sources", JSON.OBJECT input_sources) andalso
      json_equal (field request "settings", JSON.OBJECT (settings @
        [("outputSelection", JSON.OBJECT [("*", JSON.OBJECT
          [("", JSON.ARRAY [JSON.STRING "ast"])])])])))
      "analysis request differs from codegen inputs or analysis-only settings"
    val () = require (case JSONUtil.findField output "contracts" of
      NONE => true | SOME x => json_equal (x, JSON.OBJECT []))
      "analysis record has contract outputs"
    val () = case JSONUtil.findField output "errors" of
      NONE => ()
    | SOME errors => List.app (fn error =>
        require (string_field error "severity" <> "error") "analysis contains compiler errors")
        (JSONUtil.arrayMap I errors)
    val sources = field output "sources"
    val analysis_sources = object sources
    val generated = object (field codegen "sources")
    val () = require (json_equal (names input_sources, names analysis_sources) andalso
      json_equal (names input_sources, names generated))
      "analysis and codegen source names differ from the requests"
    fun validate_source (name, entry) =
      let
        val ast = field entry "ast"
        val () = require (string_field ast "nodeType" = "SourceUnit" andalso
          string_field ast "absolutePath" = name) "invalid analysis source AST"
        val _ = JSONUtil.asIntInf (field entry "id")
        val _ = JSONUtil.asIntInf (field ast "id")
        val _ = JSONUtil.asArray (field ast "nodes")
        val _ = object (field ast "exportedSymbols")
      in () end
    val () = List.app validate_source analysis_sources
    val () = require
      (distinct_ids (map (fn (_, entry) => JSONUtil.asIntInf (field entry "id")) analysis_sources)
      andalso distinct_ids (List.concat (map (fn (_, entry) => node_ids (field entry "ast")) analysis_sources)))
      "analysis reuses source or AST node IDs"
    val () = List.app (fn (name, entry) =>
      let
        val analysis_source = field sources name
        val () = require (json_equal (field entry "id", field analysis_source "id"))
          ("analysis/codegen source ID differs for " ^ name)
      in
        if name = skipped then
          require (not (Option.isSome (JSONUtil.findField entry "ast")))
            "omitted codegen source unexpectedly carries a codegen AST"
        else
          require (json_equal (field entry "ast", field analysis_source "ast"))
            ("analysis and codegen ASTs differ for " ^ name)
      end) generated
    val combined = (skipped, field sources skipped) ::
      List.filter (fn (name, _) => name <> skipped) generated
  in
    JSON.OBJECT (map (fn ("sources", _) => ("sources", JSON.OBJECT combined)
                      | other => other) (object codegen))
  end

fun skipped_codegen_source artifact =
  case List.filter (fn (key, _) => key = "skippedCodegenSource") (object artifact) of
    [] => NONE
  | [(_, JSON.STRING source)] => SOME source
  | _ => reject MalformedInput "invalid skippedCodegenSource marker"

fun valid_pin pin = size pin = 40 andalso
  CharVector.all (fn c => Char.isDigit c orelse (#"a" <= c andalso c <= #"f")) pin

fun scoped_profiles root pin =
  let val dir = OS.Path.concat (root, "profiles/" ^ pin)
  in (OS.Path.concat (dir, "unoptimized.json"), OS.Path.concat (dir, "optimized.json")) end

fun read_checked_artifact pin (unoptimized, optimized) path = json_input (fn () =>
  let
    val artifact = read_json path
    val default_profile = read_json unoptimized
    val profile = field artifact "profile"
    fun require condition message =
      if condition then () else reject MalformedInput (path ^ ": " ^ message)
    val format = string_field artifact "format"
    val unlinked = format = "solidity-hol-solc-artifact-v2"
    val () = require (unlinked orelse format = "solidity-hol-solc-artifact-v1")
      ("unsupported artifact format " ^ format)
    val compiler = field artifact "compiler"
    val () = require (string_field compiler "pin" = pin) "compiler pin differs from selected profile"
    val prefix = string_field default_profile "compilerVersion" ^ "+commit."
    fun identity token =
      String.isPrefix prefix token andalso
      let
        val suffix = String.extract (token, size prefix, NONE)
        val commit = hd (String.fields (fn c => c = #".") suffix)
      in
        size commit >= 8 andalso String.isPrefix (String.map Char.toLower commit) (String.map Char.toLower pin)
      end
    fun reported_identity ("Version:" :: version :: rest) =
          identity version orelse reported_identity rest
      | reported_identity (_ :: rest) = reported_identity rest
      | reported_identity [] = false
    val () = require (reported_identity
      (String.tokens Char.isSpace (string_field compiler "reportedVersion")))
      "reported compiler version/commit differs from pinned profile"
    val optimizer_enabled = map JSONUtil.SEL ["settings", "optimizer", "enabled"]
    val () = require (json_equal (JSONUtil.get (default_profile, optimizer_enabled),
                                  JSON.BOOL false))
      "initial profile must disable the optimizer"
    val () =
      if json_equal (profile, default_profile) then
        require (not (Option.isSome (JSONUtil.findField artifact "unoptimizedFailure")))
          "unoptimized profile must not record a fallback"
      else
        let
          val optimized_profile = read_json optimized
          val () = require (json_equal
            (JSONUtil.replace (default_profile, optimizer_enabled, JSON.BOOL true),
             optimized_profile))
            "optimized profile changes settings other than optimizer.enabled"
          val () = require (json_equal (profile, optimized_profile))
            "recorded profile differs from pinned profiles"
          val failure = field artifact "unoptimizedFailure"
          val () = require (json_equal (field failure "profile", default_profile))
            "fallback did not start with the pinned unoptimized profile"
          fun stack_depth_error error =
            let
              val kind = string_field error "type"
              val message = String.map Char.toLower (string_field error "message")
            in
              string_field error "severity" = "error" andalso
              (kind = "YulException" orelse kind = "CompilerError") andalso
              (String.isSubstring "stack too deep" message orelse
               String.isSubstring "too deep in the stack" message)
            end
          val errors = JSONUtil.asArray (field failure "errors") |> Vector.foldr (op ::) []
        in
          require (not (null errors) andalso List.all stack_depth_error errors)
            "optimized profile requires unoptimized stack-depth errors only"
        end
    val settings = object (field profile "settings")
    val input = field artifact "input"
    val () = require (string_field input "language" = "Solidity") "input language must be Solidity"
    val (remappings, input_settings) = List.partition
      (fn (key, _) => key = "remappings") (object (field input "settings"))
    val () = require (not (List.exists (fn (key, _) => key = "libraries") input_settings))
      "artifact records a library assignment; regenerate the unlinked compiler artifact"
    val () = require (case remappings of
        [] => true
      | [(_, JSON.ARRAY entries)] => List.all
          (fn JSON.STRING entry => String.isSubstring "=" entry | _ => false) entries
      | _ => false)
      "input remappings must be a single array of strings containing '='"
    val input_sources = object (field input "sources")
    val raw = field artifact "output"
    val skipped = skipped_codegen_source artifact
    val output =
      case (unlinked, skipped, JSONUtil.findField artifact "analysis") of
        (true, SOME name, SOME analysis) =>
          join_analysis require (settings @ remappings) input_sources name analysis raw
      | (true, SOME _, NONE) => reject MalformedInput "missing separate analysis record"
      | (_, _, SOME _) => reject MalformedInput "unexpected analysis record"
      | _ => raw
    val sources = field output "sources"
    val output_sources = object sources
    val stock_selection = if unlinked then linked_output_selection else output_selection
    val expected_selection =
      case skipped of
        NONE => stock_selection
      | SOME skipped =>
          let
            fun has_source fields name = List.exists (fn (key, _) => key = name) fields
            val () = require (json_equal (profile, default_profile))
              "skipped code generation requires the unoptimized profile"
            val () = require (has_source input_sources skipped andalso
                              json_equal (names input_sources, names output_sources))
              "skipped code generation requires matching input and output source names"
            val skipped_output = field sources skipped
            val ast = field skipped_output "ast"
            val () = require (string_field ast "nodeType" = "SourceUnit" andalso
                              string_field ast "absolutePath" = skipped)
              "skipped source requires an analysis AST"
            val _ = JSONUtil.asArray (field ast "nodes")
            val _ = object (field ast "exportedSymbols")
            val _ = JSONUtil.asIntInf (field ast "id")
            val _ = JSONUtil.asIntInf (field skipped_output "id")
            val retained = List.filter (fn (name, _) => name <> skipped) input_sources
            val () = require (List.all (fn (name, _) => name <> "*" andalso name <> "") retained)
              "skipped code generation requires named outputs for remaining sources"
            fun contract_table (_, JSON.OBJECT entries) =
                  not (null entries) andalso
                  length (Lib.mk_set (map #1 entries)) = length entries andalso
                  List.all (fn (_, JSON.OBJECT fields) => not (null fields) | _ => false) entries
              | contract_table _ = false
            val () = require (case List.filter (fn (key, _) => key = "contracts") (object output) of
                [(_, JSON.OBJECT contracts)] =>
                  not (null contracts) andalso List.all contract_table contracts andalso
                  json_equal (names contracts,
                    names (List.filter (fn (name, _) => has_source contracts name) retained))
              | _ => false) "contract outputs must belong to remaining sources"
            val stock = field stock_selection "*"
          in
            JSON.OBJECT (map (fn (name, _) => (name, stock)) retained)
          end
    val () = require (json_equal (JSON.OBJECT input_settings,
      JSON.OBJECT (settings @ [("outputSelection", expected_selection)])))
      "input settings differ from pinned profile/output selection"
    val () = require (not (null output_sources)) "artifact has no source units"
    val () = if unlinked then
      require (json_equal (names input_sources, names output_sources))
        "unlinked artifact input and output sources differ"
      else ()
    val () = case JSONUtil.findField output "errors" of
      NONE => ()
    | SOME errors => List.app (fn error =>
        require (string_field error "severity" <> "error") "artifact contains compiler errors")
        (JSONUtil.asArray errors |> Vector.foldr (op ::) [])
    val () = if unlinked then
      let
        fun descriptors (_, contract) =
          let val evm = field contract "evm" in
            List.app (fn kind =>
              let val image = field evm kind
                  val _ = string_field image "object"
                  val _ = object (field image "linkReferences")
              in () end) ["bytecode", "deployedBytecode"]
          end
      in
        case JSONUtil.findField output "contracts" of
          NONE => ()
        | SOME files => List.app (fn (_, cs) =>
            List.app descriptors (object cs)) (object files)
      end
      else ()
  in
    JSON.OBJECT (map (fn ("output", _) => ("output", output)
                      | other => other) (object artifact))
  end)

fun read_artifact_for_pin {root, path, pin} =
  if valid_pin pin then read_checked_artifact pin (scoped_profiles root pin) path
  else reject MalformedInput (path ^ ": compiler pin must be a lowercase 40-character SHA")

fun read_artifact {root, path} =
  let
    val pin = read_pin root
    val () = if valid_pin pin then ()
      else reject MalformedInput "SOLIDITY_PIN must contain a lowercase 40-character SHA"
  in
    read_checked_artifact pin (scoped_profiles root pin) path
  end

type function_outcome = {id : int, name : string, reason : string option}
type prepared = {unit : term, program : term, source_valid : thm,
                 elaborates : thm, core_wf : thm,
                 unit_def : thm, program_def : thm,
                 functions : function_outcome list, creation : string list}

(* A predicate evaluated to T, or a rejection with the message rejection
 * computes. *)
fun checked_predicate kind rejection tm =
  let val evaluated = cv_eval tm in
    if rhs (concl evaluated) ~~ T then EQT_ELIM evaluated
    else if rhs (concl evaluated) ~~ F then reject kind (rejection ())
    else raise mk_HOL_ERR "solidityPrepareLib" "checked_predicate" "non-boolean cv result"
  end

val elaborate_unit_tm = prim_mk_const {Thy = "solidityElaborate", Name = "elaborate_unit"}
fun import_const name = prim_mk_const {Thy = "solidityImport", Name = name}

fun cv_value tm = rhs (concl (cv_eval tm))

(* A record literal, as TypeBase.mk_record builds it (an update of every
 * field, in the caller's order, over ARB), equals its constructor applied to
 * the values. One equation per type and field order, proved on first use;
 * NONE for an update that isn't such a literal. *)
val literal_equations = ref ([] : (string * thm option) list)
fun literal_equation lit =
  let
    val (ty, fields) = TypeBase.dest_record lit
    val key = type_to_string ty ^ String.concatWith "," (map #1 fields)
  in
    case List.find (fn (k, _) => k = key) (!literal_equations) of
      SOME (_, th) => th
    | NONE =>
        let
          val generic = TypeBase.mk_record (ty,
            map (fn (name, v) => (name, mk_var ("v_" ^ name, type_of v))) fields)
          val cases = ISPEC (mk_arb ty) (TypeBase.nchotomy_of ty)
          val updates = combinTheory.K_THM :: TypeBase.updates_of ty
          val constructed = rhs (concl ((PURE_ONCE_REWRITE_CONV
              [ASSUME (snd (strip_exists (concl cases)))] THENC
            PURE_REWRITE_CONV updates) generic))
          val th = SOME (TAC_PROOF (([], mk_eq (generic, constructed)),
              STRUCT_CASES_TAC cases THEN PURE_REWRITE_TAC updates THEN REFL_TAC))
            handle HOL_ERR _ => NONE
        in
          literal_equations := (key, th) :: !literal_equations; th
        end
  end
  handle HOL_ERR _ => NONE

fun is_update tm =
  is_comb tm andalso
  let val (head, args) = strip_comb tm in
    length args = 2 andalso is_const head andalso
    String.isSuffix "_fupd" (#1 (dest_const head))
  end

(* tm with its record literals replaced by constructor applications, outside
 * in, so that EVAL can take them apart. cv_eval would instead prove two
 * lemmas per literal on every evaluation. *)
fun literals_conv tm =
  case if is_update tm then literal_equation tm else NONE of
    SOME eq => (REWR_CONV eq THENC SUB_CONV literals_conv) tm
  | NONE => SUB_CONV literals_conv tm

(* from_<ty> v = its cv form, when v is built from constructors and the
 * constants with the given cv equations (from_<ty> c = c_cv (Num 0)): EVAL
 * with integers' rules, then those equations and b2c's on literals, which
 * EVAL leaves in place. v's record literals are taken apart first. This is
 * much cheaper than cv_eval's own translation, which proves a cv_rep theorem
 * per node. *)
fun cv_form_conv cv_thms =
  let
    val compset =
      intReduce.add_int_compset (computeLib.copy (computeLib.the_compset ()))
  in
    RAND_CONV literals_conv THENC computeLib.CBV_CONV compset THENC
    PURE_REWRITE_CONV (cv_primTheory.cv_rep_T :: cv_primTheory.cv_rep_F :: cv_thms)
  end

(* A fresh constant defined as tm, deep-embedded with conv computing its cv
 * form, so that cv_eval reads that form from one equation instead of
 * translating tm node by node. *)
val embedding_counters = ref ([] : (string * int) list)
fun embed name conv tm =
  let
    val n = case List.find (fn (k, _) => k = name) (!embedding_counters) of
              SOME (_, n) => n | NONE => 0
    val () = embedding_counters :=
      (name, n + 1) :: List.filter (fn (k, _) => k <> name) (!embedding_counters)
    val name = name ^ "_" ^ Int.toString n
    val def = new_definition (name ^ "_def", mk_eq (mk_var (name, type_of tm), tm))
    val () = cv_trans_deep_embedding conv def
  in
    def
  end

(* The cv equation (from_<ty> c = c_cv (Num 0)) of the constant embed
 * defined by def. *)
fun cv_thm def =
  DB.fetch "-" (#1 (dest_const (lhs (concl def))) ^ "_cv_thm")

(* th with the embedded constant of def, at the position conv selects,
 * replaced by its definition. *)
fun unembed conv def = CONV_RULE (conv (REWR_CONV def))

fun dedup xs = rev (List.foldl (fn (x, seen) => if mem x seen then seen else x :: seen) [] xs)

(* A blocker (id, reason) as a line: the importer's reasons already name
 * their node ("<node type> <id>: ..."), HOL's tags don't contain ": ". *)
fun blocker_line t =
  case pairSyntax.strip_pair t of
    [id, reason] =>
      let val reason = stringSyntax.fromHOLstring reason in
        if String.isSubstring ": " reason then reason
        else Arbnum.toString (numSyntax.dest_numeral id) ^ ": " ^ reason
      end
  | _ => raise mk_HOL_ERR "solidityPrepareLib" "blocker_line" "bad blocker"

fun record_field r name =
  snd (valOf (List.find (fn (n, _) => n = name) (#2 (TypeBase.dest_record r))))

fun function_id f =
  numSyntax.int_of_term (record_field (record_field f "fn_info") "node_id")

fun unit_record unit =
  if TypeBase.is_record unit then unit else rhs (concl (computeLib.EVAL_CONV unit))

(* The functions and library functions of a unit's contracts. *)
fun unit_function_terms unit =
  List.concat (map (fn c =>
      List.concat (map (fn name => #1 (listSyntax.dest_list (record_field c name)))
        ["contract_functions", "contract_library_functions"]))
    (#1 (listSyntax.dest_list (record_field (unit_record unit) "unit_contracts"))))

(* The unit with the functions of the given ids marked unsupported, each
 * with its reason. *)
fun mark_unsupported reasons unit0 =
  let
    val unit = unit_record unit0
    fun mark_function f =
      case List.find (fn (x, _) => function_id f = x) reasons of
        NONE => f
      | SOME (_, reason) =>
          TypeBase.mk_record (type_of f,
            map (fn ("fn_unsupported", _) =>
                      ("fn_unsupported", optionSyntax.mk_some (stringSyntax.fromMLstring reason))
                  | field => field) (#2 (TypeBase.dest_record f)))
    fun mark_list tm =
      listSyntax.mk_list (map mark_function (listSyntax.dest_list tm |> #1),
                          listSyntax.dest_list tm |> #2)
    fun mark_contract c =
      TypeBase.mk_record (type_of c,
        map (fn (name, value) =>
               if name = "contract_functions" orelse name = "contract_library_functions"
               then (name, mark_list value) else (name, value))
          (#2 (TypeBase.dest_record c)))
  in
    TypeBase.mk_record (type_of unit,
      map (fn ("unit_contracts", cs) =>
                ("unit_contracts",
                 listSyntax.mk_list (map mark_contract (#1 (listSyntax.dest_list cs)),
                                     #2 (listSyntax.dest_list cs)))
            | field => field) (#2 (TypeBase.dest_record unit)))
  end

(* What fails to elaborate, by function, constant or contract id, with
 * its blocker lines. The loose pass admits calls to unsupported functions. *)
fun elaboration_failures strict unit =
  map (fn t =>
         case pairSyntax.strip_pair t of
           [x, blockers] =>
             (numSyntax.int_of_term x,
              List.concat (map (String.fields (fn c => c = #"\n") o blocker_line)
                (#1 (listSyntax.dest_list blockers))))
         | _ => raise mk_HOL_ERR "solidityPrepareLib" "elaboration_failures" "bad entry")
    (#1 (listSyntax.dest_list
      (cv_value (list_mk_comb (prim_mk_const
         {Thy = "solidityElaborate", Name = "unit_elaboration_failures"},
         [if strict then T else F, unit])))))

(* Mark unsupported the supported functions that fail to elaborate, with
 * their blockers, including blockers propagated from an unsupported function,
 * until none does. Each round marks at least one function or ends. The unit comes
 * with the definition of its embedded constant, and so does the result.
 * loose is what fails to elaborate non-strictly in the imported unit: a
 * function's non-strict blockers don't depend on what is marked. *)
fun mark_failures embed_unit loose (unit, def) =
  let
    val supported = List.mapPartial (fn f =>
        if optionSyntax.is_none (record_field f "fn_unsupported")
        then SOME (function_id f) else NONE) (unit_function_terms unit)
  in
    case List.filter (fn (x, _) => mem x supported)
           (elaboration_failures true (lhs (concl def))) of
      [] => (unit, def)
    | failing =>
        let
          fun reason (x, strict) =
            case List.find (fn (y, _) => x = y) (loose ()) of
              SOME (_, blockers as _ :: _) => String.concatWith "\n" (dedup blockers)
            | _ => if null strict then "uses an unsupported declaration"
                   else String.concatWith "\n" (dedup strict)
          val marked = mark_unsupported (map (fn f => (#1 f, reason f)) failing) unit
        in
          mark_failures embed_unit loose (marked, embed_unit marked)
        end
  end

(* The elaboration blockers to add to the reasons of the functions the
 * importer marked unsupported, so a reason lists every blocker of its
 * function: the new reasons, by function id. *)
fun elaboration_reasons loose unit =
  let
    val marked = List.mapPartial (fn f =>
        let val r = record_field f "fn_unsupported" in
          if optionSyntax.is_none r then NONE
          else SOME (function_id f,
                     String.fields (fn c => c = #"\n")
                       (stringSyntax.fromHOLstring (optionSyntax.dest_some r)))
        end) (unit_function_terms unit)
    val loose = if null marked then [] else loose ()
  in
    List.mapPartial (fn (x, lines) =>
        case List.find (fn (y, _) => x = y) loose of
          NONE => NONE
        | SOME (_, bs) =>
            let val all = dedup (lines @ bs) in
              if length all = length lines then NONE
              else SOME (x, String.concatWith "\n" all)
            end) marked
  end

(* What elaborate_unit_reason reports for the unit as a whole when it
 * rejects it (no contract, say), as lines. *)
fun unit_reason_lines unit =
  let
    val result = cv_value (mk_comb (prim_mk_const
      {Thy = "solidityElaborate", Name = "elaborate_unit_reason"}, unit))
  in
    if sumSyntax.is_inr result then
      List.concat (map (String.fields (fn c => c = #"\n") o blocker_line)
        (#1 (listSyntax.dest_list (#1 (sumSyntax.dest_inr result)))))
    else []
  end

(* Every blocker of a unit that is rejected: the whole-unit checks', the
 * importer's in its functions, what fails to elaborate, and the unit's own
 * elaboration blockers. The unit comes with its embedded constant and its
 * non-strict failures. *)
fun rejection_lines (unit, constant, loose) =
  dedup
    (map blocker_line (#1 (listSyntax.dest_list
       (cv_value (mk_comb (import_const "unit_rejections", constant))))) @
     List.concat (map (fn f =>
         let val reason = record_field f "fn_unsupported" in
           if optionSyntax.is_none reason then []
           else String.fields (fn c => c = #"\n")
                  (stringSyntax.fromHOLstring (optionSyntax.dest_some reason))
         end) (unit_function_terms unit)) @
     List.concat (map #2 loose) @
     unit_reason_lines constant)

fun function_outcomes unit =
  map (fn t =>
         case pairSyntax.strip_pair t of
           [x, name, reason] =>
             {id = numSyntax.int_of_term x,
              name = stringSyntax.fromHOLstring name,
              reason = if optionSyntax.is_some reason
                       then SOME (stringSyntax.fromHOLstring (optionSyntax.dest_some reason))
                       else NONE}
         | _ => raise mk_HOL_ERR "solidityPrepareLib" "function_outcomes" "bad entry")
    (#1 (listSyntax.dest_list
      (cv_value (mk_comb (import_const "unit_functions", unit)))))

(* The code byte lists of a unit (creations, type(C).creationCode and
 * runtimeCode) and its byte-sequence literals of at least long_literal bytes
 * as constants, so that
 * the certificates keep them folded: input abbreviates the unit, whose
 * elaboration has the literals' byte lists, which output folds back. *)
val long_literal = 1024
fun creation_code_definitions unit =
  let
    fun applications name arity tm =
      let val (head, args) = strip_comb tm in
        head ~~ import_const name andalso length args = arity
      end
    fun code tm = record_field (List.nth (#2 (strip_comb tm), 1)) "create_bytecode"
    fun contract_code tm = List.nth (#2 (strip_comb tm), 1)
    val literals = List.filter (fn s => size (stringSyntax.fromHOLstring s) >= long_literal)
      (map (fn tm => List.nth (#2 (strip_comb tm), 2))
         (find_terms (applications "SrcLiteral" 4) unit))
    fun bytes s =
      listSyntax.mk_list
        (map (fn c => wordsSyntax.mk_wordii (Char.ord c, 8))
           (String.explode (stringSyntax.fromHOLstring s)),
         wordsSyntax.mk_int_word_type 8)
    fun distinct tms = List.foldl (fn (tm, seen) =>
        if List.exists (aconv tm) seen then seen else tm :: seen) [] tms
    val byte_defs = map (embed "embedded_creation_code" computeLib.EVAL_CONV)
      (distinct (map code (find_terms (applications "SrcCreate" 6) unit) @
                 map contract_code (find_terms (applications "SrcContractCode" 3) unit) @
                 map (rand o rator o contract_code)
                   (find_terms (applications "SrcLinkedContractCode" 3) unit) @
                 map bytes literals))
    val literal_defs = map (embed "embedded_literal" computeLib.EVAL_CONV)
      (distinct literals)
  in
    {input = byte_defs @ literal_defs, output = byte_defs}
  end

(* The unit with its large literals abbreviated, the definitions that do it
 * and those that fold them back into its elaboration. *)
fun abbreviate_literals imported =
  let val {input, output} = creation_code_definitions imported in
    (subst (map (fn def => rhs (concl def) |-> lhs (concl def)) input) imported,
     input, output)
  end

(* A computation done at most once, when first asked for. *)
fun once f =
  let val result = ref NONE in
    fn () => case !result of
               SOME x => x
             | NONE => let val x = f () in result := SOME x; x end
  end

(* Why the program has no procedure for the creation (elaborate_contract
 * lists it unsupported) when every constructor is supported, whose reasons
 * would say why: the contracts' own blockers in loose, which include the
 * creation's. A creation that fails only strictly, by calling an unsupported
 * function, has none there and gets its contract's id alone. *)
(* A field of an elaborated program. The program is a constructor
 * application, which TypeBase.dest_record does not take: its accessors read
 * it. *)
fun program_field program tm =
  rhs (concl (PURE_REWRITE_CONV (TypeBase.accessors_of (type_of program)) tm))

fun creation_blockers unit program loose =
  let
    val program_field = program_field program
    val creation = program_field “(^program).creation_procedure”
    val unsupported =
      #1 (listSyntax.dest_list (program_field “(^program).unsupported_procedures”))
    val contracts =
      #1 (listSyntax.dest_list (record_field (unit_record unit) "unit_contracts"))
    val ids = map (fn c =>
        numSyntax.int_of_term (record_field (record_field c "contract_info") "node_id"))
      contracts
    val constructor_unsupported = List.exists (fn f =>
        optionSyntax.is_some (record_field f "fn_unsupported") andalso
        term_eq (record_field f "fn_kind")
          (import_const "ConstructorKind"))
      (unit_function_terms unit)
  in
    if optionSyntax.is_none creation orelse constructor_unsupported orelse
       not (List.exists (term_eq (#1 (pairSyntax.dest_pair
                                       (optionSyntax.dest_some creation))))
              unsupported)
    then []
    else
      case List.concat (map #2 (List.filter (fn (x, _) => mem x ids) (loose ()))) of
        [] => map (fn x => Int.toString x ^ ": creation calls an unsupported function") ids
      | lines => dedup lines
  end

(* The public constants whose getters the program leaves unsupported, as
 * their initializers fail to elaborate, as function outcomes. *)
fun dropped_getters unit program loose =
  let
    val unsupported = List.mapPartial (fn t =>
        case strip_comb t of
          (c, [x]) => if c ~~ prim_mk_const {Thy = "solidityAST", Name = "AstId"}
                      then SOME (numSyntax.int_of_term x) else NONE
        | _ => NONE)
      (#1 (listSyntax.dest_list
        (program_field program “(^program).unsupported_procedures”)))
    fun node_id r = numSyntax.int_of_term (record_field (record_field r "var_info") "node_id")
    fun contract_getters c =
      let
        val getters = map (numSyntax.int_of_term o #1 o pairSyntax.dest_pair)
          (#1 (listSyntax.dest_list (record_field c "contract_getters")))
        val constants = map (#1 o pairSyntax.dest_pair)
          (#1 (listSyntax.dest_list (record_field c "contract_constants")))
        fun outcome v =
          let val id = node_id v in
            if mem id getters andalso mem id unsupported then
              let val reason =
                case List.find (fn (x, _) => x = id) (loose ()) of
                  SOME (_, lines as _ :: _) => String.concatWith "\n" (dedup lines)
                | _ => "unsupported constant"
              in SOME {id = id,
                       name = stringSyntax.fromHOLstring (record_field v "var_name"),
                       reason = SOME reason} end
            else NONE
          end
      in
        List.mapPartial outcome constants
      end
  in
    List.concat (map contract_getters
      (#1 (listSyntax.dest_list (record_field (unit_record unit) "unit_contracts"))))
  end

type preparation_template =
  {unit : term, program : term, source_valid : thm, elaborates : thm,
   unit_def : thm, functions : function_outcome list, creation : string list,
   literal_defs : thm list, keys : term list, links : bool}

fun distinct_terms terms =
  rev (List.foldl (fn (tm, seen) =>
    if List.exists (aconv tm) seen then seen else tm :: seen) [] terms)

fun prepare_unit_template imported =
  let
    val (imported, literal_defs, code_defs) = abbreviate_literals (unit_record imported)
    val cv_form_conv = cv_form_conv (map cv_thm literal_defs)
    val embed_unit = embed "embedded_unit" cv_form_conv
    val imported_def = once (fn () => embed_unit imported)
    val imported_constant = lhs o concl o imported_def
    val loose = once (fn () => elaboration_failures false (imported_constant ()))
    fun rejection_message fallback () =
      case rejection_lines (imported, imported_constant (), loose ()) of
        [] => fallback
      | lines => String.concatWith "\n" lines
    val (unit, unit_def) = mark_failures embed_unit loose
      (case elaboration_reasons loose imported of
         [] => (imported, imported_def ())
       | reasons => let val unit = mark_unsupported reasons imported in
                      (unit, embed_unit unit)
                    end)
    val constant = lhs (concl unit_def)
    val source_valid = checked_predicate SourceRejected
      (rejection_message "valid_src_unit failed (source validation/subset restriction)")
      (mk_comb (import_const "valid_src_unit", constant))
    val elaborates = (REWRITE_CONV [elaborate_unit_def, source_valid] THENC cv_eval)
      (mk_comb (elaborate_unit_tm, constant))
    val elaborates = PURE_REWRITE_RULE (map SYM code_defs) elaborates
    val result = rhs (concl elaborates)
    val program = if optionSyntax.is_none result then
      reject UnsupportedLowering
        (rejection_message "elaborate_unit returned NONE (unsupported lowering)" ())
      else optionSyntax.dest_some result
    val link_address = prim_mk_const {Thy = "solidityCore", Name = "LinkAddressOperation"}
    val link_image = prim_mk_const {Thy = "solidityCore", Name = "LinkImage"}
    fun applications c n = find_terms (fn tm =>
      let val (head, args) = strip_comb tm in head ~~ c andalso length args = n end) program
    fun image_keys tm = map (snd o pairSyntax.dest_pair)
      (#1 (listSyntax.dest_list (rand tm)))
    val images = applications link_image 2
    val keys = distinct_terms
      (map rand (applications link_address 1) @ List.concat (map image_keys images))
  in
    {unit = unit, program = program,
     source_valid = unembed RAND_CONV unit_def source_valid,
     elaborates = unembed (LAND_CONV o RAND_CONV) unit_def elaborates,
     unit_def = unit_def,
     functions = function_outcomes constant @ dropped_getters unit program loose,
     creation = creation_blockers unit program loose,
     literal_defs = literal_defs, keys = keys, links = not (null keys andalso null images)}
  end

fun link_keys (template : preparation_template) = #keys template

fun certify_closed (template : preparation_template) program =
  let
    val program_def = embed "embedded_program"
      (cv_form_conv (map cv_thm (#literal_defs template))) program
    val embedded_program = lhs (concl program_def)
    val core_wf = checked_predicate InvalidCore
      (fn () => "generated program fails wf_core_program")
      “wf_core_program (core_program_environment ^embedded_program) ^embedded_program”
  in
    {unit = #unit template, program = program, source_valid = #source_valid template,
     elaborates = #elaborates template,
     core_wf = unembed (fn c => RAND_CONV c THENC LAND_CONV (RAND_CONV c))
                 program_def core_wf,
     unit_def = #unit_def template, program_def = program_def,
     functions = #functions template, creation = #creation template}
  end

fun key_name key =
  case #2 (strip_comb key) of
    [unit, name] => stringSyntax.fromHOLstring unit ^ ":" ^ stringSyntax.fromHOLstring name
  | _ => raise mk_HOL_ERR "solidityPrepareLib" "key_name" "invalid library key"

fun bind_template (template : preparation_template) addresses =
  let
    val keys = link_keys template
    val supplied = map #1 addresses
    val () = case List.filter (fn key => not (List.exists (aconv key) supplied)) keys of
      [] => ()
    | missing => reject InvalidCore
        ("missing library address: " ^ String.concatWith ", " (map key_name missing))
    val () = if length (distinct_terms supplied) = length supplied then ()
             else reject InvalidCore "duplicate library address binding"
    val bindings = listSyntax.mk_list (map pairSyntax.mk_pair addresses,
      pairSyntax.mk_prod (mk_thy_type {Thy = "solidityAST", Tyop = "library_key", Args = []},
                          wordsSyntax.mk_int_word_type 160))
    val input = #program template
    val updates = combinTheory.K_THM ::
      (TypeBase.updates_of (type_of input) @ TypeBase.updates_of (type_of “p : core_procedure”))
    val linker = prim_mk_const {Thy = "solidityLink", Name = "link_program"}
    val application = list_mk_comb (linker, [bindings, input])
    val specialization =
      if null (free_vars application) then cv_eval application
      else (RAND_CONV (PURE_REWRITE_CONV (#literal_defs template))
        THENC computeLib.RESTR_EVAL_CONV [“num_to_bytes”]
        THENC PURE_REWRITE_CONV updates) application
    val result = rhs (concl specialization)
    val program = if optionSyntax.is_some result then optionSyntax.dest_some result
      else if optionSyntax.is_none result then reject InvalidCore "invalid linked preparation template"
      else raise mk_HOL_ERR "solidityPrepareLib" "bind_template"
        ("incomplete linker evaluation: " ^ term_to_string (fst (strip_comb result)))
  in
    {program = program, specialization = specialization}
  end

fun specialize template addresses =
  let
    val {program, specialization} = bind_template template addresses
    val core_wf = if null (free_vars program) then #core_wf (certify_closed template program)
      else
        let val th = computeLib.RESTR_EVAL_CONV [“num_to_bytes”]
          “wf_core_program (core_program_environment ^program) ^program”
        in if rhs (concl th) ~~ T then EQT_ELIM th
           else reject InvalidCore "generated linked program fails wf_core_program"
        end
  in
    {program = program, specialization = specialization, core_wf = core_wf}
  end

fun prepare_bound (template : preparation_template) addresses =
  let
    val () = if List.all (null o free_vars o #2) addresses then ()
             else reject InvalidCore "concrete library address binding required"
    val program = if #links template orelse not (null addresses)
                  then #program (bind_template template addresses)
                  else #program template
  in certify_closed template program end

fun template_certificates (template : preparation_template) =
  {source_valid = #source_valid template, elaborates = #elaborates template,
   unit = #unit template, program = #program template}

fun template_outcomes (template : preparation_template) =
  {functions = #functions template, creation = #creation template}

fun prepare_no_links template = prepare_bound template []

fun prepare_unit unit = prepare_no_links (prepare_unit_template unit)

(* A source of an artifact already checked by read_artifact, imported, with
 * the blockers outside its functions. *)
fun import_unit_blockers artifact source contract =
  json_input (fn () => (
    if skipped_codegen_source artifact = SOME source then
      reject MalformedInput "source skipped code generation"
    else ();
    solidityImportLib.import_contract_artifact_unit_blockers artifact source contract))
  handle solidityImportLib.ImportError message => reject UnsupportedImport message
       | solidityImportLib.MalformedInput message => reject MalformedInput message

fun import_unit artifact source =
  (case import_unit_blockers artifact source NONE of
     (unit, []) => unit
   | (_, blockers) => reject UnsupportedImport (String.concatWith "\n" blockers))
  handle PreparationError (kind, message) => reject kind (source ^ ": " ^ message)

fun prepare_contract_template artifact source contract =
  case import_unit_blockers artifact source contract of
    (unit, []) => prepare_unit_template unit
  | (unit, blockers) =>
      let
        val (unit, literal_defs, _) = abbreviate_literals (unit_record unit)
        val constant = lhs (concl (embed "embedded_unit"
          (cv_form_conv (map cv_thm literal_defs)) unit))
      in
        reject UnsupportedImport (String.concatWith "\n" (dedup (blockers @
          rejection_lines (unit, constant, elaboration_failures false constant))))
      end

fun prepare_contract_source artifact source contract =
  prepare_no_links (prepare_contract_template artifact source contract)

fun prepare_source artifact source = prepare_contract_source artifact source NONE

fun prepare_checked_artifact artifact source contract =
  let
    val prepared = prepare_contract_source artifact source contract
      handle PreparationError (kind, message) => reject kind (source ^ ": " ^ message)
  in
    {artifact = artifact, prepared = prepared}
  end

fun prepare_contract_artifact {root, path, source, contract} =
  prepare_checked_artifact (read_artifact {root = root, path = path}) source contract

fun prepare_contract_artifact_for_pin {root, path, source, contract, pin} =
  prepare_checked_artifact (read_artifact_for_pin {root = root, path = path, pin = pin})
    source contract

fun prepare_artifact {root, path, source} =
  prepare_contract_artifact {root = root, path = path, source = source, contract = NONE}

end
