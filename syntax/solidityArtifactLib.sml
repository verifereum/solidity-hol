structure solidityArtifactLib :> solidityArtifactLib =
struct

open Lib

exception ArtifactError of string
fun fail message = raise ArtifactError message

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
  handle e as JSONUtil.JSONError _ => fail (JSONUtil.exnMessage e)
       | e as JSONUtil.FieldNotFound _ => fail (JSONUtil.exnMessage e)
       | e as JSONUtil.NotObject => fail (JSONUtil.exnMessage e)
       | e as JSONUtil.NotArray => fail (JSONUtil.exnMessage e)

fun read_json path =
  JSONParser.parseFile path
  handle Fail message => fail (path ^ ": " ^ message)
       | IO.Io {name, function, cause} =>
           fail (path ^ ": " ^ function ^ " " ^ name ^ ": " ^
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
  | _ => fail "invalid skippedCodegenSource marker"

fun validate_output require artifact =
  let
    val format = string_field artifact "format"
    val unlinked = format = "solidity-hol-solc-artifact-v2"
    val () = require (unlinked orelse format = "solidity-hol-solc-artifact-v1")
      ("unsupported artifact format " ^ format)
    val profile = field artifact "profile"
    val settings = object (field profile "settings")
    val input = field artifact "input"
    val () = require (string_field input "language" = "Solidity") "input language must be Solidity"
    val (libraries, settings_without_libraries) = List.partition
      (fn (key, _) => key = "libraries") (object (field input "settings"))
    val () = require (not unlinked orelse null libraries)
      "artifact records a library assignment; regenerate the unlinked compiler artifact"
    val () = require (case libraries of [] => true | [(_, JSON.OBJECT _)] => true | _ => false)
      "legacy artifact has an invalid library assignment record"
    val (remappings, input_settings) = List.partition
      (fn (key, _) => key = "remappings") settings_without_libraries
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
      | (true, SOME _, NONE) => fail "missing separate analysis record"
      | (_, _, SOME _) => fail "unexpected analysis record"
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
            val () = require (not (JSONUtil.asBool (field (field (field profile "settings") "optimizer") "enabled")))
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
  end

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
      if condition then () else fail (path ^ ": " ^ message)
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
  in validate_output require artifact end)

fun read_output path = json_input (fn () =>
  validate_output (fn condition => fn message => if condition then () else fail (path ^ ": " ^ message))
    (read_json path))

fun read_for_pin {root, path, pin} =
  if valid_pin pin then read_checked_artifact pin (scoped_profiles root pin) path
  else fail (path ^ ": compiler pin must be a lowercase 40-character SHA")

fun read {root, path} =
  let
    val pin = read_pin root
    val () = if valid_pin pin then ()
      else fail "SOLIDITY_PIN must contain a lowercase 40-character SHA"
  in
    read_checked_artifact pin (scoped_profiles root pin) path
  end

end
