(* Import of the pinned compiler's Yul into yulASTTheory's tree.
 *
 * The compiler emits its Yul as a JSON AST alongside the text form: irAst is
 * the code generator's output and irOptimizedAst is what the Yul
 * transformations leave, but only under settings.experimental. The JSON is
 * the tree the compiler's own converter walks, so importing it needs neither
 * a parser for the surface syntax nor a re-derivation of what the text means.
 *
 * Runtime and creation code are imported separately. Creation import also
 * retains the root and runtime object names for the caller's object layout.
 *
 * The import fails closed on unknown nodes, calls outside their lexical
 * scope, and unsupported object forms or literals. Missing or ill-typed
 * fields raise MalformedInput.
 * import_code goes on past an unknown node, so that its ImportError names
 * every one, a line each.
 *)
structure yulImportLib :> yulImportLib =
struct

open HolKernel boolLib bossLib yulASTTheory yulDialectTheory

datatype stage = Ir | IrOptimized

exception ImportError of string
exception MalformedInput of string

fun fail msg = raise ImportError msg

(* JSON access, with JSONUtil errors reported against the enclosing node. *)

val field = JSONUtil.lookupField
fun string_field v k = JSONUtil.asString (field v k)
fun array_field v k = JSONUtil.arrayMap I (field v k)

fun node_type v = string_field v "nodeType"

fun describe v = node_type v handle _ => "node"

fun within v f =
  f v
  handle ImportError msg => raise ImportError msg
       | e as JSONUtil.JSONError _ => raise MalformedInput (describe v ^ ": " ^ JSONUtil.exnMessage e)
       | e as JSONUtil.FieldNotFound _ => raise MalformedInput (describe v ^ ": " ^ JSONUtil.exnMessage e)
       | e as JSONUtil.NotObject => raise MalformedInput (describe v ^ ": " ^ JSONUtil.exnMessage e)
       | e as JSONUtil.NotArray => raise MalformedInput (describe v ^ ": " ^ JSONUtil.exnMessage e)

fun require v cond msg = if cond then () else fail (describe v ^ ": " ^ msg)

fun expect v ty = require v (node_type v = ty) ("expected " ^ ty)

(* An unknown node is recorded and stands as dummy, which import_code never
 * returns. *)
fun recorded blockers dummy import v =
  import v handle ImportError msg => (blockers := !blockers @ [msg]; dummy)

fun optional_field v k =
  case JSONUtil.findField v k of
    NONE => NONE
  | SOME JSON.NULL => NONE
  | SOME x => SOME x

(* Terms *)

fun yul name args =
  list_mk_comb (prim_mk_const {Thy = "yulAST", Name = name}, args)

val builtin_ty = mk_thy_type {Thy = "yulAST", Tyop = "yul_builtin", Args = []}
val literal_ty = mk_thy_type {Thy = "yulAST", Tyop = "yul_literal", Args = []}
val expr_ty = mk_thy_type {Thy = "yulAST", Tyop = "yul_expr", Args = []}
val stmt_ty = mk_thy_type {Thy = "yulAST", Tyop = "yul_stmt", Args = []}
val byte_ty = wordsSyntax.mk_int_word_type 8

val mk_str = stringSyntax.fromMLstring

fun stmt_list ss = listSyntax.mk_list (ss, stmt_ty)
fun expr_list es = listSyntax.mk_list (es, expr_ty)
fun name_list ns = listSyntax.mk_list (map mk_str ns, stringSyntax.string_ty)

fun bytes_term bs =
  listSyntax.mk_list (map (fn b => wordsSyntax.mk_wordii (b, 8)) bs, byte_ty)

(* Numbers are the compiler's decimal or 0x-prefixed hex, and must fit the
 * word the AST stores them in. IntInf throughout: a 256-bit number does not
 * fit an SML int.
 *)
fun hex_digit c =
  if Char.isDigit c then ord c - ord #"0"
  else if #"a" <= c andalso c <= #"f" then ord c - ord #"a" + 10
  else if #"A" <= c andalso c <= #"F" then ord c - ord #"A" + 10
  else fail ("not a hex digit: " ^ String.str c)

(* The digits of a hex string, with the 0x the compiler's numbers carry and
 * without it where it leaves it off: a string literal's `hexValue` is the same
 * hex, unprefixed.
 *)
fun hex_digits s =
  if String.isPrefix "0x" s then String.extract (s, 2, NONE) else s

fun hex_number s =
  let val digits = hex_digits s in
    if size digits = 0 then fail ("empty hex literal " ^ s)
    else List.foldl (fn (c, acc) => acc * 16 + IntInf.fromInt (hex_digit c)) 0
           (explode digits)
  end

fun decimal_number s =
  case IntInf.fromString s of
    SOME n => n
  | NONE => fail ("not an integer: " ^ s)

fun word_term value =
  let
    val n = if String.isPrefix "0x" value then hex_number value
            else decimal_number value
    val () = if 0 <= n andalso n < IntInf.pow (2, 256) then ()
             else fail ("literal does not fit 256 bits: " ^ value)
  in
    wordsSyntax.mk_word (Arbnum.fromString (IntInf.toString n), Arbnum.fromInt 256)
  end

fun hex_bytes s =
  let
    fun go [] = []
      | go (h :: l :: rest) = (16 * hex_digit h + hex_digit l) :: go rest
      | go [_] = fail ("odd number of hex digits: " ^ s)
  in
    go (explode (hex_digits s))
  end

(* The dialect's own name-to-builtin table, so it cannot drift from
 * builtin_of_name: every constructor of yul_builtin is named by builtin_name
 * and looked back up, and a name that does not come back is a build failure
 * here rather than a wrong import later.
 *)
val builtin_table : (string * term) list =
  let
    val name_of = prim_mk_const {Thy = "yulDialect", Name = "builtin_name"}
    val of_name = prim_mk_const {Thy = "yulDialect", Name = "builtin_of_name"}
    fun lookup name =
      let
        val result =
          rhs (concl (EVAL (mk_comb (of_name, stringSyntax.fromMLstring name))))
      in
        if can dest_comb result andalso
           same_const (fst (dest_comb result)) optionSyntax.some_tm
        then snd (dest_comb result)
        else fail ("the dialect does not know the builtin " ^ name)
      end
  in
    map (fn c =>
           let val name = stringSyntax.fromHOLstring
                            (rhs (concl (EVAL (mk_comb (name_of, c)))))
           in (name, lookup name) end)
        (TypeBase.constructors_of builtin_ty)
  end

fun builtin_of name =
  case List.find (fn (n, _) => n = name) builtin_table of
    SOME (_, b) => SOME b
  | NONE => NONE

(* Nodes *)

fun import_literal v = within v (fn v =>
  case string_field v "kind" of
    "number" => yul "LitNumber" [word_term (string_field v "value")]
  | "bool" =>
      (case string_field v "value" of
         "true" => yul "LitBool" [T]
       | "false" => yul "LitBool" [F]
       | value => fail (describe v ^ ": invalid boolean literal " ^ value))
  | "string" =>
      (* Both the decoded text (`value`) and the bytes (`hexValue`) are there;
       * the bytes are what the literal holds, and a literal written in hex has
       * no text to read.
       *)
      yul "LitBytes" [bytes_term (hex_bytes (string_field v "hexValue"))]
  | kind => fail (describe v ^ ": unsupported literal kind " ^ kind))

fun import_name v = within v (fn v =>
  (expect v "YulIdentifier"; string_field v "name"))

(* A list of YulTypedName nodes, as a string list. *)
fun import_names vs = JSONUtil.arrayMap (fn v => within v (fn v =>
  (expect v "YulTypedName"; string_field v "name"))) vs

(* The compiler omits a function's parameter and result lists when they are
 * empty, so both are optional fields. *)
fun optional_names v key =
  case optional_field v key of
    NONE => []
  | SOME vs => import_names vs

val dummy_literal = yul "LitNumber" [wordsSyntax.mk_wordii (0, 256)]
val dummy_expr = yul "YulLit" [dummy_literal]
val dummy_stmt = yul "YulBlock" [listSyntax.mk_nil stmt_ty]

type resolver = string -> term option
type hoisting = {next : int ref, functions : term list ref,
                 resolve : resolver, blockers : string list ref}

fun import_symbol resolve v args =
  let
    fun refused () =
      fail (describe v ^ ": linkersymbol, the address of a linked library")
    fun malformed () = (ignore (args ()); refused ())
    val arg = case array_field v "arguments" of [a] => a | _ => malformed ()
    val () = if node_type arg = "YulLiteral" then () else malformed ()
    val () = if string_field arg "kind" = "string" then () else refused ()
    val name = String.implode (map Char.chr (hex_bytes (string_field arg "hexValue")))
    val () = case optional_field arg "value" of
               NONE => ()
             | SOME text => if JSONUtil.asString text = name then () else refused ()
    val addr = case resolve name of SOME w => w | NONE => refused ()
    val () = if type_of addr = wordsSyntax.mk_int_word_type 160 then ()
             else refused ()
  in
    yul "YulLit" [yul "LitNumber" [wordsSyntax.mk_w2w (addr, wordsSyntax.dim_of (word_term "0"))]]
  end

fun import_call (state : hoisting) defined v =
  let
    val name = import_name (field v "functionName")
    fun args () =
      expr_list (map (import_expr state defined) (array_field v "arguments"))
  in
    case List.find (fn (source, _) => source = name) defined of
      SOME (_, target) => yul "YulApply" [mk_str target, args ()]
    | NONE =>
        if name = "linkersymbol" then import_symbol (#resolve state) v args
        else
          let val arguments = args () in
            case builtin_of name of
              SOME b => yul "YulBuiltin" [b, arguments]
            | NONE =>
                fail (describe v ^ ": call to " ^ name ^ ", which is neither a \
                      \builtin nor a function in scope")
          end
  end

and import_expr state defined v = recorded (#blockers state) dummy_expr (fn v => within v (fn v =>
  case node_type v of
    "YulFunctionCall" => import_call state defined v
  | "YulIdentifier" => yul "YulName" [mk_str (import_name v)]
  | "YulLiteral" => yul "YulLit" [import_literal v]
  | other => fail (describe v ^ ": unsupported expression " ^ other))) v

fun is_function v =
  (case JSONUtil.findField v "nodeType" of
     SOME (JSON.STRING s) => s = "YulFunctionDefinition"
   | _ => false)

(* Resolve calls before hoisting definitions to the object's function table.
 * The counter is shared across the object, including sibling blocks. A
 * colon cannot occur in a compiler-emitted Yul identifier.
 *)


fun import_block (state : hoisting) top defined v = within v (fn v =>
  let
    val () = expect v "YulBlock"
    val statements = array_field v "statements"
    fun bind (node, scope) =
      let
        val name = within node (fn node => string_field node "name")
        val () = require node (not (List.exists (fn (n, _) => n = name) scope))
                   ("duplicate function name " ^ name)
        val target = if top then name else
          let val next = #next state
              val id = !next
          in next := id + 1; Int.toString id ^ ":" ^ name end
      in (name, target) :: scope end
    val scope = List.foldl bind defined (List.filter is_function statements)
    fun statement node =
      if is_function node then
        let
          val name = string_field node "name"
          val target = #2 (valOf (List.find (fn (n, _) => n = name) scope))
          val definition = import_function state scope target node
          val functions = #functions state
        in
          if top then SOME definition
          else (functions := definition :: !functions; NONE)
        end
      else SOME (import_statement state scope node)
  in
    (scope, List.mapPartial statement statements)
  end)

and import_body state defined v =
  stmt_list (#2 (import_block state false defined v))

and import_statement state defined v = recorded (#blockers state) dummy_stmt (fn v => within v (fn v =>
  case node_type v of
    "YulBlock" => yul "YulBlock" [import_body state defined v]
  | "YulExpressionStatement" =>
      yul "YulExprStmt" [import_expr state defined (field v "expression")]
  | "YulVariableDeclaration" =>
      let
        val value = case optional_field v "value" of
                      NONE => optionSyntax.mk_none expr_ty
                    | SOME e => optionSyntax.mk_some (import_expr state defined e)
        val names = import_names (field v "variables")
      in
        yul "YulLet" [name_list names, value]
      end
  | "YulAssignment" =>
      let val value = import_expr state defined (field v "value") in
        yul "YulAssign" [name_list (map import_name (array_field v "variableNames")),
                         value]
      end
  | "YulIf" =>
      yul "YulIf" [import_expr state defined (field v "condition"),
                   import_body state defined (field v "body")]
  | "YulSwitch" => import_switch state defined v
  | "YulForLoop" =>
      let val (loop_scope, pre) = import_block state false defined (field v "pre") in
        yul "YulFor" [stmt_list pre,
                      import_expr state loop_scope (field v "condition"),
                      import_body state loop_scope (field v "post"),
                      import_body state loop_scope (field v "body")]
      end
  | "YulBreak" => yul "YulBreak" []
  | "YulContinue" => yul "YulContinue" []
  | "YulLeave" => yul "YulLeave" []
  | other => fail (describe v ^ ": unsupported statement " ^ other))) v

and import_switch state defined v =
  let
    val cases = array_field v "cases"
    (* The compiler writes its default case as the JSON string "default" where
     * every other case has a literal. *)
    fun is_default c =
      (case JSONUtil.findField c "value" of
         SOME (JSON.STRING s) => s = "default"
       | _ => false)
    fun import_case c = within c (fn c =>
      (expect c "YulCase";
       let val body = import_body state defined (field c "body") in
         pairSyntax.mk_pair (recorded (#blockers state) dummy_literal import_literal (field c "value"), body)
       end))
    val defaults = List.filter is_default cases
    val cases_ty =
      pairSyntax.mk_prod (literal_ty, listSyntax.mk_list_type stmt_ty)
    val expression = import_expr state defined (field v "expression")
    val imported =
      map import_case (List.filter (fn c => not (is_default c)) cases)
    val default_bodies =
      map (fn d => import_body state defined (field d "body")) defaults
  in
    yul "YulSwitch"
      [expression, listSyntax.mk_list (imported, cases_ty),
       case default_bodies of
         [] => stmt_list []
       | [d] => d
       | _ => fail (describe v ^ ": more than one default case")]
  end

and import_function state defined target v = recorded (#blockers state) dummy_stmt (fn v => within v (fn v =>
  yul "YulFunction"
    [mk_str target,
     name_list (optional_names v "parameters"),
     name_list (optional_names v "returnVariables"),
     import_body state defined (field v "body")])) v

(* The object *)

fun runtime_ast output source contract stage =
  let
    val key = case stage of Ir => "irAst" | IrOptimized => "irOptimizedAst"
  in
    JSONUtil.get (output, [JSONUtil.SEL "contracts", JSONUtil.SEL source,
                           JSONUtil.SEL contract, JSONUtil.SEL key])
      handle e => fail ("no " ^ key ^ " for " ^ contract ^ ": " ^
                        JSONUtil.exnMessage e)
  end

fun import_code_with resolve block =
  let
    val blockers = ref []
    val functions = ref []
    val (_, body) = import_block {next = ref 0, functions = functions,
                                  resolve = resolve, blockers = blockers} true [] block
  in
    case !blockers of
      [] => stmt_list (body @ rev (!functions))
    | lines => fail (String.concatWith "\n" lines)
  end

(* Data sections have no code to import. Keep only object children, in the
 * order the backend assigns their sub-assembly IDs.
 *)
fun child_objects ast = within ast (fn ast =>
  let
    fun child node = within node (fn node =>
      case node_type node of
        "YulObject" => SOME node
      | "YulData" => NONE
      | kind => fail (describe node ^ ": unsupported subobject " ^ kind))
    val children = List.mapPartial child (array_field ast "subObjects")
    fun check names [] = children
      | check names (node :: rest) =
          let
            val name = within node (fn node => string_field node "name")
            val () = require node (not (List.exists (fn n => n = name) names))
                       ("duplicate object name " ^ name)
          in check (name :: names) rest end
  in check [string_field ast "name"] children end)

fun contract_objects output source contract stage =
  within (runtime_ast output source contract stage) (fn ast =>
    let
      val () = expect ast "YulObject"
      val name = string_field ast "name" ^ "_deployed"
      val runtime = List.find (fn node => string_field node "name" = name)
                      (child_objects ast)
    in
      case runtime of
        NONE => fail (describe ast ^ ": missing runtime object " ^ name)
      | SOME node => (ast, node)
    end)

fun object_block obj = within obj (fn obj =>
  let
    val code = field obj "code"
  in within code (fn code => (expect code "YulCode"; field code "block")) end)

fun import_runtime_with resolve output source contract stage =
  let
    val (_, runtime) = contract_objects output source contract stage
    val block = object_block runtime
    val () = within block (fn block =>
      (expect block "YulBlock";
       require block (not (null (array_field block "statements")))
         "the runtime object's code block is empty"))
    val imported = import_code_with resolve block
    val _ = child_objects runtime
  in imported end

fun import_creation_with resolve output source contract stage =
  let
    val (creation, runtime) = contract_objects output source contract stage
  in
    (string_field creation "name", string_field runtime "name",
     import_code_with resolve (object_block creation))
  end

fun unresolved _ = NONE
val import_code = import_code_with unresolved
val import_runtime = import_runtime_with unresolved
val import_creation = import_creation_with unresolved

fun import_runtime_artifact path source contract stage =
  let
    val artifact = JSONParser.parseFile path
      handle e => fail (path ^ ": " ^ General.exnMessage e)
    val format = string_field artifact "format"
      handle e => fail (path ^ ": " ^ JSONUtil.exnMessage e)
  in
    if format <> "solidity-hol-solc-artifact-v1" then
      fail (path ^ ": unsupported artifact format " ^ format)
    else import_runtime (field artifact "output") source contract stage
  end

end
