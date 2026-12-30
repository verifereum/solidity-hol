(* The importer's read of the pinned compiler's own Yul, and what it refuses.
 * See syntax/yulImportLib.sml.
 *
 * The fixture is a real artifact of the pinned compiler, of the corpus's
 * smallest suite, so the admitted shape is one solc really emits rather than
 * one written to suit the importer. Its two stages cover both keys the
 * importer reads (irAst and irOptimizedAst).
 *
 * The refusal cases below are built here as JSON values, each differing from
 * an admitted minimal object in exactly one place; the build fails if the
 * importer admits one of them, or refuses it for the wrong reason.
 *)
Theory yulImportTest
Ancestors
  yulAST yulDialect yulState yulEvaluator cv_string_fmap vfmCompute
Libs
  yulImportLib cv_transLib wordsLib

(* Read by holbuild's dependency scanner, which stages the fixture. *)
fun holbuild_extra_deps (_ : string list) = ()
val () = holbuild_extra_deps [
  "../testdata/yul/expected/shadowed_builtins.json",
  "../testdata/yul/expected/shadowed_builtins-optimized.json",
  "../testdata/differential/shadowed_builtins.sol"
]

val fixture = "../testdata/yul/expected/shadowed_builtins.json"
val optimized_fixture = "../testdata/yul/expected/shadowed_builtins-optimized.json"
val source = "testdata/differential/shadowed_builtins.sol"
val contract = "ShadowedBuiltins"

Definition shadowed_builtins_ir_def:
  shadowed_builtins_ir =
    ^(yulImportLib.import_runtime_artifact fixture source contract
        yulImportLib.Ir)
End

Definition shadowed_builtins_ir_optimized_def:
  shadowed_builtins_ir_optimized =
    ^(yulImportLib.import_runtime_artifact fixture source contract
        yulImportLib.IrOptimized)
End

(* The optimizer's own output, which is the third stage the harness runs. *)
Definition shadowed_builtins_optimized_def:
  shadowed_builtins_optimized =
    ^(yulImportLib.import_runtime_artifact optimized_fixture source contract
        yulImportLib.IrOptimized)
End

(* The imported tree is a concrete term, and cv can translate it: what the
 * harness runs is the object, not a re-reading of the file.
 *)
val () = cv_auto_trans shadowed_builtins_ir_def;

(* A contract the artifact has no output for has no Yul. *)
val () =
  (ignore (yulImportLib.import_runtime_artifact fixture source "Missing" yulImportLib.Ir);
   raise Fail "missing contract imported")
  handle yulImportLib.ImportError msg =>
    if String.isSubstring "no irAst for Missing" msg then () else raise Fail msg

(* What the importer refuses *)

fun obj fields = JSON.OBJECT fields
fun str s = JSON.STRING s
fun arr vs = JSON.ARRAY vs

fun identifier name = obj [("nodeType", str "YulIdentifier"), ("name", str name)]
fun number value =
  obj [("nodeType", str "YulLiteral"), ("kind", str "number"),
       ("value", str value), ("type", str "")]
fun call name args =
  obj [("nodeType", str "YulFunctionCall"), ("functionName", identifier name),
       ("arguments", arr args)]
fun expression_statement e = obj [("nodeType", str "YulExpressionStatement"),
                                  ("expression", e)]

fun block statements = obj [("nodeType", str "YulBlock"), ("statements", arr statements)]

fun object_node name statements subobjects =
  obj [("nodeType", str "YulObject"), ("name", str name),
       ("code", obj [("nodeType", str "YulCode"), ("block", block statements)]),
       ("subObjects", arr subobjects)]

val data_section = obj [("nodeType", str "YulData"), ("value", str "")]
val creation_code = [expression_statement (call "pop" [number "0"])]

fun output_with subobjects code =
  obj [("contracts", obj [("s.sol", obj [("C", obj
    [("irAst", object_node "C" code subobjects)])])])]

fun runtime_object statements = object_node "C_deployed" statements [data_section]

fun minimal_output () = output_with [runtime_object creation_code] creation_code

fun import v = yulImportLib.import_runtime v "s.sol" "C" yulImportLib.Ir

fun expect_unknown what v =
  (ignore (import v);
   raise ERR "yulImportTest"
     (what ^ ": the importer admitted an object it must refuse"))
  handle yulImportLib.ImportError _ => ()
       | yulImportLib.MalformedInput msg =>
           raise ERR "yulImportTest"
             (what ^ ": refused, but as malformed rather than as unknown: " ^ msg)

fun expect_malformed what v =
  (ignore (import v);
   raise ERR "yulImportTest"
     (what ^ ": the importer admitted an object it must refuse"))
  handle yulImportLib.MalformedInput _ => ()
       | yulImportLib.ImportError msg =>
           raise ERR "yulImportTest"
             (what ^ ": refused, but as unknown rather than as malformed: " ^ msg)

(* The base is admitted, so a refusal below is the change, not a typo here. *)
val () = ignore (import (minimal_output ()));

(* A string literal, as the compiler emits one: the bytes in `hexValue`, which
 * is hex without the 0x the numbers carry, and the decoded text in `value`,
 * which is null when the literal is written in hex and has no text at all. What
 * the importer must read is the bytes, so this fixture is a hex literal whose
 * text is not there and whose bytes are not text.
 *)
val () =
  let
    val literal = obj [("nodeType", str "YulLiteral"), ("kind", str "string"),
                       ("value", JSON.NULL), ("hexValue", str "00ff"),
                       ("type", str "")]
    val imported =
      import (output_with
                [runtime_object [expression_statement
                                   (call "mstore" [number "0", literal])]]
                creation_code)
    val expected = listSyntax.mk_list
      (map (fn i => wordsSyntax.mk_wordii (i, 8)) [0x00, 0xff],
       wordsSyntax.mk_int_word_type 8)
  in
    if List.exists (fn t => aconv t expected) (find_terms (fn _ => true) imported)
    then ()
    else raise ERR "yulImportTest"
           "a string literal did not import as its bytes"
  end

val () = expect_unknown "unknown node kind"
  (output_with [runtime_object [obj [("nodeType", str "YulNonsense")]]]
     creation_code)

val () = expect_unknown "unknown builtin"
  (output_with
     [runtime_object [expression_statement (call "not_a_builtin" [])]] creation_code)

val () = expect_unknown "call to an undefined function"
  (output_with
     [runtime_object [expression_statement (call "helper" [])]] creation_code)

(* The runtime is selected by name, independent of child position. *)
val () = ignore (import (output_with
  [object_node "Child" [] [],
   object_node "C_deployed" creation_code [object_node "Other" [] []]]
  creation_code))

val () = expect_unknown "duplicate runtime object"
  (output_with [runtime_object creation_code, runtime_object creation_code]
     creation_code)

val () = expect_unknown "no runtime subobject" (output_with [] creation_code)

val () = expect_unknown "empty runtime code"
  (output_with [runtime_object []] creation_code)

val () = expect_malformed "expression statement without an expression"
  (output_with
     [runtime_object [obj [("nodeType", str "YulExpressionStatement")]]]
     creation_code)

val () = expect_unknown "unsupported literal kind"
  (output_with
     [runtime_object
        [expression_statement
           (call "pop" [obj [("nodeType", str "YulLiteral"),
                             ("kind", str "address"), ("value", str "0")]])]]
     creation_code)

(* The import goes on past an unknown node: each is a line of the refusal,
 * also one under another. *)
val () =
  (ignore (import
     (output_with
        [runtime_object
           [expression_statement (call "first_unknown" [call "nested_unknown" []]),
            expression_statement (call "second_unknown" [])]]
        creation_code));
   raise ERR "yulImportTest" "three unknown calls: admitted")
  handle yulImportLib.ImportError msg =>
    (case String.fields (fn c => c = #"\n") msg of
       [a, b, c] =>
         if String.isSubstring "nested_unknown" a andalso
            String.isSubstring "first_unknown" b andalso
            String.isSubstring "second_unknown" c then ()
         else raise ERR "yulImportTest" ("three unknown calls: " ^ msg)
     | _ => raise ERR "yulImportTest" ("three unknown calls: " ^ msg))

(* The refusal of v, line by line, each with the text expected in it. *)
fun expect_lines what v expected =
  (ignore (import v); raise ERR "yulImportTest" (what ^ ": admitted"))
  handle yulImportLib.ImportError msg =>
    let val lines = String.fields (fn c => c = #"\n") msg in
      if length lines = length expected andalso
         ListPair.all (fn (l, e) => String.isSubstring e l) (lines, expected)
      then ()
      else raise ERR "yulImportTest" (what ^ ": " ^ msg)
    end

val symbol = obj [("nodeType", str "YulLiteral"), ("kind", str "string"),
                  ("value", str "lib.sol:L"), ("hexValue", str "6c69622e736f6c3a4c"),
                  ("type", str "")]
fun library_output args = output_with [runtime_object
  [expression_statement (call "pop" [call "linkersymbol" args])]] creation_code

val () = expect_lines "linkersymbol" (library_output [symbol])
  ["linkersymbol, the address of a linked library"]

fun linked lookup output =
  yulImportLib.import_runtime_with lookup output "s.sol" "C" yulImportLib.Ir

fun resolve "lib.sol:L" = SOME (wordsSyntax.mk_wordii (42, 160))
  | resolve _ = NONE

val () = if aconv (rhs (concl (EVAL (linked resolve (library_output [symbol])))))
                  (import (output_with [runtime_object
                    [expression_statement (call "pop" [number "42"])]] creation_code))
         then () else raise Fail "wrong linked address"

fun reject_link lookup args =
  (ignore (linked lookup (library_output args)); raise Fail "bad link admitted")
  handle yulImportLib.ImportError _ => ()

val () = reject_link (fn _ => NONE) [symbol]
val () = reject_link resolve [symbol, symbol]
val () = reject_link (fn _ => SOME (wordsSyntax.mk_wordii (42, 256))) [symbol]
val () = reject_link resolve [obj [("nodeType", str "YulLiteral"),
  ("kind", str "string"), ("hexValue", str "4c"), ("value", str "lib.sol:L")]]
val () = expect_lines "invalid library argument" (library_output [call "unknown" []])
  ["call to unknown", "linkersymbol, the address of a linked library"]

val missing_value = obj [("nodeType", str "YulLiteral"), ("kind", str "number")]
val () =
  (ignore (linked resolve (library_output [missing_value])); raise Fail "missing literal value")
  handle yulImportLib.MalformedInput _ => ()

val () = expect_lines "bad boolean argument" (library_output
  [obj [("nodeType", str "YulLiteral"), ("kind", str "bool"), ("value", str "maybe")]])
  ["invalid boolean literal maybe", "linkersymbol, the address of a linked library"]
val () = expect_lines "odd hex argument" (library_output
  [obj [("nodeType", str "YulLiteral"), ("kind", str "string"), ("hexValue", str "a")]])
  ["odd number of hex digits", "linkersymbol, the address of a linked library"]

fun nested name = (ignore (import (minimal_output ())); resolve name)
val () =
  (ignore (linked nested (output_with [runtime_object
    [expression_statement (call "unknown" []),
     expression_statement (call "pop" [call "linkersymbol" [symbol]])]] creation_code));
   raise Fail "nested import erased an earlier rejection")
  handle yulImportLib.ImportError _ => ()
val () = reject_link resolve [number "1"]
val () = reject_link (fn _ => SOME T) [symbol]

fun function name body = obj [("nodeType", str "YulFunctionDefinition"),
  ("name", str name), ("body", block body)]

fun stmt_call name args = expression_statement (call name args)

val shadow = output_with [runtime_object
  [function "linkersymbol" [], stmt_call "linkersymbol" []]] creation_code
val () = if aconv (linked resolve shadow) (import shadow) then ()
         else raise Fail "linker shadowed a local function"

val () = expect_lines "nested blockers and out-of-scope function"
  (output_with [runtime_object
    [block [function "inner" [stmt_call "inner_unknown" [], stmt_call "inner" []]],
     stmt_call "inner" []]] creation_code)
  ["call to inner_unknown", "call to inner,"]

(* Two sibling declarations with the same source name bind independently.
 * Calls precede the declarations and the first helper calls a sibling. *)
val scoped_functions = import (output_with [runtime_object
  [block [stmt_call "helper" [],
          function "helper" [stmt_call "later" []],
          function "later" [stmt_call "sstore" [number "0", number "41"]]],
   block [stmt_call "helper" [],
          function "helper" [stmt_call "sstore" [number "1", number "42"]]]]]
  creation_code)

val scoped_execution = “run_yul 100 ^scoped_functions
  <| accounts := empty_accounts; self_address := 0w; static_context := F; scopes := [] |>”

Theorem nested_functions_resolve_forward_and_in_sibling_blocks:
  (^scoped_execution).completion = YulNormal ∧
  yul_sload (^scoped_execution).machine 0w = 41w ∧
  yul_sload (^scoped_execution).machine 1w = 42w
Proof
  EVAL_TAC
QED

(* A case literal the importer refuses does not hide the blockers of the
 * cases after it. *)
val () = expect_lines "refused case literal"
  (output_with
     [runtime_object
        [obj [("nodeType", str "YulSwitch"), ("expression", number "0"),
              ("cases", arr
                 [obj [("nodeType", str "YulCase"),
                       ("value", obj [("nodeType", str "YulLiteral"), ("kind", str "bool"),
                                      ("value", str "maybe"), ("type", str "")]),
                       ("body", block [])],
                  obj [("nodeType", str "YulCase"), ("value", str "default"),
                       ("body", block [expression_statement (call "case_unknown" [])])]])]]]
     creation_code)
  ["invalid boolean literal maybe", "call to case_unknown"]

val () = expect_unknown "unknown subobject kind"
  (output_with [object_node "C_deployed" creation_code
     [obj [("nodeType", str "YulNonsense")]]] creation_code)

(* The same artifact's creation code must be imported, not its runtime body. *)
val () =
  let
    val artifact = JSONParser.parseFile fixture
    val (name, deployed, code) = yulImportLib.import_creation
      (JSONUtil.lookupField artifact "output") source contract yulImportLib.Ir
    val runtime = yulImportLib.import_runtime_artifact fixture source contract
                    yulImportLib.Ir
  in
    if name <> deployed andalso not (aconv code runtime) andalso
       not (null (fst (listSyntax.dest_list code))) then ()
    else raise ERR "yulImportTest" "creation import did not retain distinct code"
  end

(* These names must travel through the same dialect-derived table as every
 * other compiler-emitted builtin. *)
val () =
  if aconv
    (import (output_with
      [runtime_object
        [expression_statement (call "pop" [call "balance" [number "119"]]),
         expression_statement (call "pop" [call "selfbalance" []]),
         expression_statement (call "datacopy" [number "0", number "1", number "2"])]]
      creation_code))
    “[(YulExprStmt (YulBuiltin YPop
         [YulBuiltin YBalance [YulLit (LitNumber 119w)]]));
       YulExprStmt (YulBuiltin YPop [YulBuiltin YSelfBalance []]);
       YulExprStmt (YulBuiltin YDataCopy
         [YulLit (LitNumber 0w); YulLit (LitNumber 1w); YulLit (LitNumber 2w)])]”
  then () else raise ERR "yulImportTest" "balance/selfbalance/datacopy import";

val () =
  if aconv
    (import (output_with
      [runtime_object
        [expression_statement (call "extcodecopy"
           [number "119", number "0", number "1", number "2"]),
         expression_statement (call "pop" [call "blockhash" [number "3"]])]]
      creation_code))
    “[YulExprStmt (YulBuiltin YExtCodeCopy
         [YulLit (LitNumber 119w); YulLit (LitNumber 0w); YulLit (LitNumber 1w);
          YulLit (LitNumber 2w)]);
       YulExprStmt (YulBuiltin YPop [YulBuiltin YBlockHash [YulLit (LitNumber 3w)]])]”
  then () else raise ERR "yulImportTest" "extcodecopy/blockhash import";
