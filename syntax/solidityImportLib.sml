structure solidityImportLib :> solidityImportLib =
struct

open HolKernel boolLib solidityImportTheory

exception ImportError of string
exception MalformedInput of string

fun fail msg = raise ImportError msg

(* JSON access, with JSONUtil errors reported against the enclosing node. *)

val field = JSONUtil.lookupField
fun string_field v k = JSONUtil.asString (field v k)
fun bool_field v k = JSONUtil.asBool (field v k)
fun int_field v k = JSONUtil.asIntInf (field v k)
fun object (JSON.OBJECT fields) = fields
  | object v = raise JSONUtil.JSONError (JSONUtil.NotObject, v)

(* An optional field: absent or null. *)
fun optional_field v k =
  case JSONUtil.findField v k of
    NONE => NONE
  | SOME JSON.NULL => NONE
  | SOME x => SOME x

fun node_type v = string_field v "nodeType"

fun describe v =
  (node_type v handle _ => "node") ^
  (case JSONUtil.findField v "id" handle _ => NONE of
     SOME (JSON.INT i) => " " ^ IntInf.toString i
   | _ => "")

fun within v f =
  f v
  handle ImportError msg => raise ImportError msg
       | e as JSONUtil.JSONError _ => raise MalformedInput (describe v ^ ": " ^ JSONUtil.exnMessage e)
       | e as JSONUtil.FieldNotFound _ => raise MalformedInput (describe v ^ ": " ^ JSONUtil.exnMessage e)
       | e as JSONUtil.NotObject => raise MalformedInput (describe v ^ ": " ^ JSONUtil.exnMessage e)
       | e as JSONUtil.NotArray => raise MalformedInput (describe v ^ ": " ^ JSONUtil.exnMessage e)

fun require v cond msg = if cond then () else fail (describe v ^ ": " ^ msg)

fun expect v ty = require v (node_type v = ty) ("expected " ^ ty)

(* Blockers: the reasons, one per line, of the nodes the importer cannot
 * represent, of the function or modifier being imported, or else of the
 * unit. Each line names its node ("Literal 12: why"); a reason that does not
 * is put after the name of the node it was raised for. *)
val blockers : string list ref = ref []

fun distinct_blockers lines =
  rev (List.foldl (fn (line, seen) => Lib.insert line seen) [] lines)

(* Record the reason msg, raised for v, and return it as recorded. *)
fun note v msg =
  let
    val lines =
      map (fn l => if String.isSubstring ": " l then l else describe v ^ ": " ^ l)
        (String.fields (fn c => c = #"\n") msg)
  in
    blockers := !blockers @ lines;
    String.concatWith "\n" lines
  end

(* f (), with an ImportError it raises recorded against v. *)
fun recover v f = f () handle ImportError msg => ignore (note v msg)

(* f v, or NONE with the ImportError recorded: an item the importer cannot
 * represent is left out. *)
fun keep f v = SOME (f v) handle ImportError msg => (ignore (note v msg); NONE)
fun keep_all f vs = List.mapPartial (keep f) vs

(* f () and the blockers it records, apart from the current ones. Should f
 * raise, its blockers join the current ones. *)
fun with_blockers f =
  let val outer = !blockers in
    (blockers := [];
     (f (), !blockers) before blockers := outer)
    handle e => (blockers := outer @ !blockers; raise e)
  end

(* Terms *)

fun mk_num i =
  if i < 0 then fail ("negative number " ^ IntInf.toString i)
  else numSyntax.mk_numeral (Arbnum.fromString (IntInf.toString i))

val mk_str = stringSyntax.fromMLstring

fun mk_opt ty NONE = optionSyntax.mk_none ty
  | mk_opt _ (SOME tm) = optionSyntax.mk_some tm

fun import_type name = mk_thy_type {Thy = "solidityImport", Tyop = name, Args = []}
val expr_ty = import_type "src_expr"
val type_name_ty = import_type "src_type_name"
val stmt_ty = import_type "src_stmt"
val variable_ty = import_type "src_variable"
val function_ty = import_type "src_function"
val contract_ty = import_type "src_contract"
val struct_ty = import_type "src_struct"
val storage_entry_ty = import_type "src_storage_entry"
val event_ty = import_type "src_event"

fun con name args =
  list_mk_comb (prim_mk_const {Thy = "solidityImport", Name = name}, args)

fun record name fields = TypeBase.mk_record (import_type name, fields)

fun mk_bool b = if b then T else F

(* The constant table gives the compiler's string s, read as what. *)
fun decode v what table s =
  case List.find (fn (k, _) => k = s) table of
    SOME (_, tm) => tm
  | NONE => fail (describe v ^ ": unsupported " ^ what ^ " " ^ s)

fun constants thy table =
  map (fn (s, name) => (s, prim_mk_const {Thy = thy, Name = name})) table

val mutabilities = constants "solidityAST"
  [("pure", "PureMut"), ("view", "ViewMut"), ("nonpayable", "NonpayableMut"),
   ("payable", "PayableMut")]

val payabilities = constants "solidityAST"
  [("nonpayable", "NonpayableAddress"), ("payable", "PayableAddress")]

val locations = constants "solidityAST"
  [("storage", "StorageLoc"), ("memory", "MemoryLoc"), ("calldata", "CalldataLoc")]

val function_kinds = constants "solidityImport"
  [("function", "FunctionKind"), ("freeFunction", "FunctionKind"),
   ("constructor", "ConstructorKind"),
   ("receive", "ReceiveKind"), ("fallback", "FallbackKind")]

val visibilities = constants "solidityImport"
  [("public", "PublicVisibility"), ("external", "ExternalVisibility"),
   ("internal", "InternalVisibility"), ("private", "PrivateVisibility")]

val literal_kinds = constants "solidityImport"
  [("number", "NumberLiteral"), ("bool", "BoolLiteral"), ("string", "StringLiteral"),
   ("unicodeString", "UnicodeStringLiteral"), ("hexString", "HexStringLiteral")]

val unary_operators = constants "solidityImport"
  [("++", "SrcIncrement"), ("--", "SrcDecrement"), ("-", "SrcNegate"), ("!", "SrcNot"),
   ("~", "SrcBitNot"), ("delete", "SrcDelete")]

val binary_operators = constants "solidityImport"
  [("+", "SrcAdd"), ("-", "SrcSub"), ("*", "SrcMul"), ("/", "SrcDiv"), ("%", "SrcMod"),
   ("**", "SrcExp"), ("<<", "SrcShl"), (">>", "SrcShr"), ("&", "SrcBitAnd"),
   ("|", "SrcBitOr"), ("^", "SrcBitXor"), ("==", "SrcEq"), ("!=", "SrcNe"),
   ("<", "SrcLt"), ("<=", "SrcLe"), (">", "SrcGt"), (">=", "SrcGe"), ("&&", "SrcAnd"),
   ("||", "SrcOr")]

val binary_operator_ty = import_type "src_binary_operator"

(* "=" or a compound assignment "op=" *)
val assignment_operators =
  ("=", optionSyntax.mk_none binary_operator_ty) ::
  map (fn (s, tm) => (s ^ "=", optionSyntax.mk_some tm))
      (List.filter (fn (s, _) => List.exists (fn k => k = s)
                      ["+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^"])
         binary_operators)

(* The declaration ids the pinned compiler gives its built-ins. *)
val abi_id : IntInf.int = ~1
val addmod_id : IntInf.int = ~2
val assert_id : IntInf.int = ~3
val block_id : IntInf.int = ~4
val msg_id : IntInf.int = ~15
val mulmod_id : IntInf.int = ~16
val require_id : IntInf.int = ~18
val revert_id : IntInf.int = ~19
val selfdestruct_id : IntInf.int = ~21
val tx_id : IntInf.int = ~26
val this_id : IntInf.int = ~28

(* The global functions that are builtin_op rows: declaration id, the
   constructor, the number of arguments and the message for another number. *)
val builtin_functions : (IntInf.int * string * int * string) list =
  [(~5, "BlockhashBuiltin", 1, "blockhash takes one argument"),
   (~6, "EcrecoverBuiltin", 4, "ecrecover takes four arguments"),
   (~8, "Keccak256Builtin", 1, "keccak256 takes one argument"),
   (~20, "Ripemd160Builtin", 1, "ripemd160 takes one argument"),
   (~22, "Sha256Builtin", 1, "sha256 takes one argument"),
   (~29, "BlobhashBuiltin", 1, "blobhash takes one argument"),
   (~30, "Erc7201Builtin", 1, "erc7201 takes one argument")]

(* The bytes of a hex string without prefix. *)
fun hex_bytes v hex =
  let
    fun digit c =
      if c >= #"0" andalso c <= #"9" then Char.ord c - 48
      else if c >= #"a" andalso c <= #"f" then Char.ord c - 87
      else if c >= #"A" andalso c <= #"F" then Char.ord c - 55
      else fail (describe v ^ ": invalid hex string " ^ hex)
    val () = require v (size hex mod 2 = 0) ("odd hex string length " ^ hex)
  in
    List.tabulate (size hex div 2, fn i =>
      16 * digit (String.sub (hex, 2*i)) + digit (String.sub (hex, 2*i+1)))
  end

fun mk_bytes v hex =
  listSyntax.mk_list
    (map (fn b => wordsSyntax.mk_wordii (b, 8)) (hex_bytes v hex),
     wordsSyntax.mk_int_word_type 8)

(* The members of msg, tx and block, by the built-in declaration ids of the
 * pinned compiler. *)
fun environment_field v base member =
  let
    val fields =
      [((msg_id, "sender"), "MsgSender"), ((msg_id, "value"), "MsgValue"),
       ((msg_id, "data"), "MsgData"), ((msg_id, "sig"), "MsgSig"), ((tx_id, "origin"), "TxOrigin"),
       ((tx_id, "gasprice"), "TxGasPrice"), ((block_id, "number"), "BlockNumber"),
       ((block_id, "timestamp"), "BlockTimestamp"), ((block_id, "chainid"), "BlockChainId"),
       ((block_id, "coinbase"), "BlockCoinbase"), ((block_id, "basefee"), "BlockBaseFee"),
       ((block_id, "blobbasefee"), "BlockBlobBaseFee"),
       ((block_id, "gaslimit"), "BlockGasLimit"),
       ((block_id, "prevrandao"), "BlockPrevRandao"),
       ((block_id, "difficulty"), "BlockPrevRandao")]
  in
    case List.find (fn (k, _) => k = (base, member)) fields of
      SOME (_, name) => prim_mk_const {Thy = "solidityCore", Name = name}
    | NONE => fail (describe v ^ ": unsupported built-in member " ^ member)
  end

fun builtin_identifier v id =
  node_type v = "Identifier" andalso int_field v "referencedDeclaration" = id

(* "start:length:source" *)
fun location v =
  case String.fields (fn c => c = #":") (string_field v "src") of
    [s, l, f] =>
      (case (IntInf.fromString s, IntInf.fromString l, IntInf.fromString f) of
         (SOME s, SOME l, SOME f) =>
           record "src_location"
             [("loc_start", mk_num s), ("loc_length", mk_num l),
              ("loc_source", mk_num f)]
       | _ => fail (describe v ^ ": malformed src"))
  | _ => fail (describe v ^ ": malformed src")

fun info v =
  record "node_info"
    [("node_id", mk_num (int_field v "id")), ("node_location", location v)]

val compilation_max_id : IntInf.int ref = ref 0

(* The info of a node the importer adds for the compiler node v: a fresh
 * id, above every compiler node id, at v's location. *)
fun fresh_info v =
  record "node_info"
    [("node_id", mk_num (!compilation_max_id + int_field v "id" + 1)),
     ("node_location", location v)]

fun greatest_node_id (JSON.OBJECT fields) =
      List.foldl (fn (("id", JSON.INT i), n) => IntInf.max (i, n)
                   | ((_, v), n) => IntInf.max (greatest_node_id v, n)) 0 fields
  | greatest_node_id (JSON.ARRAY vs) =
      List.foldl (fn (v, n) => IntInf.max (greatest_node_id v, n)) 0 vs
  | greatest_node_id _ = 0

(* Placeholders. The expressions and statements imported directly under the
 * node being imported, kept by its placeholder if it turns out unsupported:
 * a node imports its children before its own checks, so that their blockers
 * are recorded too. *)
datatype child = ExprChild of term | StmtChild of term
val children : child list ref = ref []

(* import v, or, when it raises ImportError, v's placeholder with the
 * recorded reason and the children imported so far; wrap says what the
 * result is as a child of v's parent. *)
fun guarded wrap placeholder import v =
  let val outer = !children in
    (children := [];
     let
       val result =
         import v handle ImportError msg => placeholder v (note v msg) (!children)
     in
       children := outer @ wrap result; result
     end)
    handle e => (children := outer; raise e)
  end

fun child_exprs cs =
  listSyntax.mk_list
    (List.mapPartial (fn ExprChild e => SOME e | _ => NONE) cs, expr_ty)

fun child_stmts cs =
  listSyntax.mk_list
    (List.mapPartial (fn StmtChild st => SOME st | _ => NONE) cs, stmt_ty)

fun unsupported_type_name v reason _ =
  con "SrcUnsupportedTypeName" [info v, mk_str reason]
fun unsupported_expr v reason cs =
  con "SrcUnsupportedExpr" [info v, mk_str reason, child_exprs cs]
fun unsupported_stmt v reason cs =
  con "SrcUnsupportedStmt" [info v, mk_str reason, child_exprs cs, child_stmts cs]

val value_type_declarations : (IntInf.int * JSON.value) list ref = ref []

fun value_type_underlying id =
  case List.find (fn (i, _) => i = id) (!value_type_declarations) of
    SOME (_, d) => field d "underlyingType"
  | NONE => fail ("unknown user-defined value type " ^ IntInf.toString id)

fun raw_type_id v = string_field (field v "typeDescriptions") "typeIdentifier"

(* Use a declaration's elementary type at the use's own source node. *)
fun type_at v ty =
  JSON.OBJECT (map (fn ("id", _) => ("id", field v "id")
                    | ("src", _) => ("src", field v "src")
                    | kv => kv) (object ty))

(* f{gas: g, value: v} has f's function type, its identifier marked with
 * the options set ("$gas", "$value", "$gasvalue", ...); the options don't
 * change the value, so the mark is dropped. *)
fun without_call_options s =
  if String.isPrefix "t_function_external" s then
    let
      val fields = String.fields (fn c => c = #"$") s
      val mark = List.last fields
    in
      if List.exists (fn m => m = mark)
           ["gas", "value", "salt", "gasvalue", "gassalt", "valuesalt", "gasvaluesalt"]
      then String.substring (s, 0, size s - size mark)
      else s
    end
  else s

(* A contract or interface type is an address at run time, stored and ABI
 * encoded as one: its type identifier, t_contract$_C_$n in the AST and
 * t_contract(C)n in a storage layout, is read as t_address. An enum's,
 * t_enum$_E_$n or t_enum(E)n, is read as t_enum_n, which names the enum by
 * its id alone. UDVTs are their elementary underlying types, including
 * inside array, mapping and tuple identifiers. *)
fun normalize_type_id s =
  let
    val s = without_call_options s
    val n = size s
    fun at i p = String.isPrefix p (String.extract (s, i, NONE))
    fun digits i =
      if i < n andalso Char.isDigit (String.sub (s, i)) then digits (i + 1) else i
    (* The id ending "C_$n", where a "$" in C is escaped as "$$$". *)
    fun name_id i =
      if i + 2 >= n then fail ("malformed type identifier " ^ s)
      else if at i "_$" andalso Char.isDigit (String.sub (s, i + 2))
      then (i + 2, digits (i + 2))
      else name_id (i + 1)
    fun paren_id i =
      if i >= n then fail ("malformed type identifier " ^ s)
      else if String.sub (s, i) = #")" then (i + 1, digits (i + 1))
      else paren_id (i + 1)
    fun id (start, stop) = String.substring (s, start, stop - start)
    fun underlying r =
      case IntInf.fromString (id r) of
        SOME i => raw_type_id (value_type_underlying i)
      | NONE => fail ("malformed type identifier " ^ s)
    fun go i acc =
      if i >= n then String.concat (rev acc)
      else if at i "t_struct$_" then
        let val stop = #2 (name_id (i + 10)) in
          go stop (String.substring (s, i, stop - i) :: acc)
        end
      else if at i "t_struct(" then
        let val stop = #2 (paren_id (i + 9)) in
          go stop (String.substring (s, i, stop - i) :: acc)
        end
      else if at i "t_contract$_" then go (#2 (name_id (i + 12))) ("t_address" :: acc)
      else if at i "t_contract(" then go (#2 (paren_id (i + 11))) ("t_address" :: acc)
      else if at i "t_enum$_" then
        let val r = name_id (i + 8) in go (#2 r) (("t_enum_" ^ id r) :: acc) end
      else if at i "t_enum(" then
        let val r = paren_id (i + 7) in go (#2 r) (("t_enum_" ^ id r) :: acc) end
      else if at i "t_userDefinedValueType$_" then
        let val r = name_id (i + 24) in go (#2 r) (underlying r :: acc) end
      else if at i "t_userDefinedValueType(" then
        let val r = paren_id (i + 23) in go (#2 r) (underlying r :: acc) end
      else if at i "_calldata_ptr_slice" then go (i + 19) ("_calldata_ptr" :: acc)
      else go (i + 1) (String.str (String.sub (s, i)) :: acc)
  in
    go 0 []
  end

fun type_id v = mk_str (normalize_type_id (raw_type_id v))

(* The builtin call or member v, named by the node callee if it has one, on
   the imported operands. *)
(* The builtin_functions row of the global function callee names, if any. *)
fun builtin_function callee =
  if node_type callee = "Identifier" then
    let val id = int_field callee "referencedDeclaration" in
      List.find (fn (i, _, _, _) => i = id) builtin_functions
    end
  else NONE

fun builtin_operation v callee name operands =
  con "SrcBuiltinOperation"
    [info v, mk_opt (import_type "node_info") (Option.map info callee),
     prim_mk_const {Thy = "solidityCore", Name = name},
     listSyntax.mk_list (operands, expr_ty), type_id v]

fun address_type_name v =
  con "SrcElementaryTypeName"
    [info v, mk_str "address",
     optionSyntax.mk_some (decode v "address mutability" payabilities "nonpayable")]

(* Type names *)

(* The length of a fixed array type v, a nonnegative integer constant: the
 * length's rational number type, or for a constant's name, the last
 * dimension "_$<n>" of v's own type identifier, such as
 * t_array$_t_uint256_$2_storage_ptr, as solc evaluated it. A "$" in a name
 * is escaped as "$$$", so it is never "_$" followed by a digit. *)
fun array_dimension v length =
  let
    fun rational s =
      case String.fields (fn c => c = #"_") s of
        ["t", "rational", n, "by", "1"] =>
          if size n > 0 andalso CharVector.all Char.isDigit n
          then IntInf.fromString n else NONE
      | _ => NONE
    val tid = raw_type_id v
    val n = size tid
    fun digits i =
      if i < n andalso Char.isDigit (String.sub (tid, i)) then digits (i + 1) else i
    fun last i found =
      if i + 2 >= n then found
      else if String.substring (tid, i, 2) = "_$" andalso
              Char.isDigit (String.sub (tid, i + 2))
      then
        let val stop = digits (i + 2) in
          if stop = n orelse String.sub (tid, stop) = #"_"
          then last stop (IntInf.fromString (String.substring (tid, i + 2, stop - i - 2)))
          else last stop found
        end
      else last (i + 1) found
    val length_type = string_field (field length "typeDescriptions") "typeIdentifier"
    val dimension =
      if String.isPrefix "t_rational_" length_type then rational length_type
      else last 0 NONE
  in
    case dimension of
      SOME d => d
    | NONE => fail (describe v ^ ": array length is not a positive integer constant")
  end

fun type_name v = guarded (fn _ => []) unsupported_type_name (fn v => within v (fn v =>
  case node_type v of
    "UserDefinedTypeName" =>
      let
        val declaration = int_field v "referencedDeclaration"
        val tid = raw_type_id v
      in
        if String.isPrefix "t_contract$_" tid then address_type_name v
        else if String.isPrefix "t_enum$_" tid then
          con "SrcEnumTypeName" [info v, mk_num declaration]
        else if String.isPrefix "t_userDefinedValueType$_" tid then
          let val ty = value_type_underlying declaration in
            require v (String.isSuffix ("_$" ^ IntInf.toString declaration) tid)
              "user-defined value type annotation mismatch";
            type_name (type_at v ty)
          end
        else
          (require v (declaration >= 0 andalso String.isPrefix "t_struct$_" tid)
             "only struct user-defined types are supported";
           con "SrcStructTypeName" [info v, mk_num declaration, mk_str tid])
      end
  | "Mapping" => con "SrcMappingTypeName"
      [info v, type_name (field v "keyType"), type_name (field v "valueType")]
  | "ElementaryTypeName" =>
      let
        val name = string_field v "name"
        (* solc omits this on address keys and conversion type names. *)
        val mutability =
          case optional_field v "stateMutability" of
            SOME m => SOME (JSONUtil.asString m)
          | NONE => if name = "address" then SOME "nonpayable" else NONE
      in
        con "SrcElementaryTypeName"
          [info v, mk_str name,
           mk_opt (mk_thy_type {Thy = "solidityAST", Tyop = "address_payability", Args = []})
             (Option.map (decode v "address mutability" payabilities) mutability)]
      end
  | "ArrayTypeName" =>
      (case optional_field v "length" of
         NONE => con "SrcDynamicArrayTypeName" [info v, type_name (field v "baseType")]
       | SOME length =>
           let val dimension = array_dimension v length in
             require v (dimension > 0) "nonpositive array length";
             con "SrcArrayTypeName"
               [info v, type_name (field v "baseType"), mk_num dimension]
           end)
  | "FunctionTypeName" =>
      (require v (List.exists (fn vis => vis = string_field v "visibility")
                     ["internal", "external"])
         "unsupported function type visibility";
       con "SrcFunctionTypeName" [info v, type_id v])
  | other => fail (describe v ^ ": unsupported type name " ^ other))) v

(* Declarations *)

(* Set only while importing a contract's bindings. *)
val struct_binding_blockers : (JSON.value -> string list) ref = ref (K [])

fun binding_type_name v =
  case (!struct_binding_blockers) v of
    [] => type_name v
  | lines => unsupported_type_name v (note v (String.concatWith "\n" lines)) ()

fun variable_record read_type_name v =
  record "src_variable"
    [("var_info", info v), ("var_name", mk_str (string_field v "name")),
     ("var_scope", mk_num (int_field v "scope")),
     ("var_type_name", read_type_name (field v "typeName")),
     ("var_type_id", type_id v),
     ("var_transient", mk_bool (string_field v "storageLocation" = "transient")),
     ("var_location",
      case string_field v "storageLocation" of
        "default" => mk_opt (mk_thy_type {Thy = "solidityAST", Tyop = "data_location", Args = []}) NONE
      | "transient" => mk_opt (mk_thy_type {Thy = "solidityAST", Tyop = "data_location", Args = []}) NONE
      | l => optionSyntax.mk_some (decode v "storage location" locations l))]

(* A local, parameter or return variable, or, given state, a state variable
 * or an immutable. *)
fun declaration read_type_name state v = within v (fn v =>
  let
    val () = expect v "VariableDeclaration"
    val imported = variable_record read_type_name v
  in
    recover v (fn () =>
      (require v (not (bool_field v "constant")) "constants are not supported";
       require v (bool_field v "stateVariable" = state)
         (if state then "expected a state variable"
          else "expected a local variable");
       require v (state orelse string_field v "storageLocation" <> "transient")
         "transient location on a non-state variable";
       require v (string_field v "mutability" = "mutable" orelse
                  state andalso string_field v "mutability" = "immutable")
         "immutable variables are not supported";
       require v (state orelse not (isSome (optional_field v "value")))
         "declaration values are not supported";
       require v (not (isSome (optional_field v "overrides")) orelse
                  state andalso string_field v "visibility" = "public")
         "only public state variables can override functions"));
    imported
  end)

val variable = declaration binding_type_name false
val raw_variable = declaration type_name false


fun read_parameters read_variable v = within v (fn v =>
  (expect v "ParameterList";
   (mk_num (int_field v "id"),
    listSyntax.mk_list
      (JSONUtil.arrayMap read_variable (field v "parameters"), variable_ty))))

val parameter_list = read_parameters raw_variable
val binding_parameters = read_parameters variable

(* The function declarations of the compilation, by id: the targets
 * of high-level calls. *)
val function_declarations : (IntInf.int * JSON.value) list ref = ref []

fun function_declaration v id =
  case List.find (fn (i, _) => i = id) (!function_declarations) of
    SOME (_, d) => d
  | NONE => fail (describe v ^ ": calls only functions declared in the compilation")

(* The error declarations of the compilation, by id: the errors revert
 * statements name. *)
val error_declarations : (IntInf.int * JSON.value) list ref = ref []

(* The error a revert statement names. *)
fun error_declaration v id =
  case List.find (fn (i, _) => i = id) (!error_declarations) of
    SOME (_, d) =>
      within d (fn d =>
        record "src_error"
          [("error_selector", mk_bytes d (string_field d "errorSelector")),
           ("error_parameters", #2 (parameter_list (field d "parameters")))])
  | NONE => fail (describe v ^ ": reverts only with errors declared in the compilation")

fun has_external_function_type e =
  String.isPrefix "t_function_external_" (raw_type_id e)

(* A declared external member of a contract or interface receiver. *)
fun is_external_member callee =
  node_type callee = "MemberAccess" andalso
  has_external_function_type callee andalso
  String.isPrefix "t_contract$_" (raw_type_id (field callee "expression"))

fun has_dynamic_selector base =
  has_external_function_type base andalso not (is_external_member base)

(* The parameter type identifiers of a function type identifier, as the
 * semantics splits it. *)
fun function_parameter_ids tid =
  let
    val parts =
      prim_mk_const {Thy = "solidityImport", Name = "function_identifier_parts"}
    val r = rhs (concl (cv_transLib.cv_eval
              (mk_comb (parts, stringSyntax.fromMLstring tid))))
  in
    if optionSyntax.is_some r then
      case pairSyntax.strip_pair (optionSyntax.dest_some r) of
        [_, _, ps, _] => SOME (map stringSyntax.fromHOLstring (#1 (listSyntax.dest_list ps)))
      | _ => NONE
    else NONE
  end

(* a.call, a.staticcall or a.delegatecall, as a callee: the address member,
 * not a function attached to addresses by using for. Its low_level_kind. *)
fun low_level_kind callee =
  if node_type callee = "MemberAccess" andalso
     not (isSome (optional_field callee "referencedDeclaration")) andalso
     List.exists (fn t => t = raw_type_id (field callee "expression"))
       ["t_address", "t_address_payable"]
  then
    case string_field callee "memberName" of
      "call" => SOME "LowLevelCall"
    | "staticcall" => SOME "LowLevelStaticCall"
    | "delegatecall" => SOME "LowLevelDelegateCall"
    | _ => NONE
  else NONE

(* The function a callee with call options {...} applies them to. *)
fun options_target callee =
  if node_type callee = "FunctionCallOptions" then field callee "expression"
  else callee

val call_option_ty = import_type "call_option"

(* bytes.concat or string.concat, as a callee: kind is "bytes" or "string". *)
fun is_concat kind callee =
  node_type callee = "MemberAccess" andalso
  String.isPrefix ("t_function_" ^ kind ^ "concat_")
    (string_field (field callee "typeDescriptions") "typeIdentifier")

(* The compiler reads address.code.length directly, without allocating bytes. *)
fun is_address_code v =
  node_type v = "MemberAccess" andalso
  not (isSome (optional_field v "referencedDeclaration")) andalso
  string_field v "memberName" = "code" andalso
  List.exists (fn ty => ty = normalize_type_id
    (string_field (field (field v "expression") "typeDescriptions") "typeIdentifier"))
    ["t_address", "t_address_payable"]

(* super.f, as a callee. *)
fun is_super_member callee =
  node_type callee = "MemberAccess" andalso
  (let val base = field callee "expression" in
     node_type base = "Identifier" andalso
     String.isPrefix "t_type$_t_super"
       (string_field (field base "typeDescriptions") "typeIdentifier")
   end)

(* A super member's implementation can differ between deployed contracts. *)
val super_functions = ref ([] : (IntInf.int * IntInf.int) list)

(* Whether a modifier's body is being imported: its returns name no return
 * parameters, so only there may a return lack functionReturnParameters. *)
val in_modifier = ref false

(* The enums of the compilation, wherever declared: their ids and member
 * counts, and each member's id with its enum's id and its index. *)
val enum_declarations : (IntInf.int * int) list ref = ref []
val enum_values : (IntInf.int * (IntInf.int * int)) list ref = ref []

fun enum_value id = List.find (fn (i, _) => i = id) (!enum_values)

(* The functions, events, errors and state variables of the compilation, by
 * id, for the selectors their member accesses name. *)
val selector_declarations : (IntInf.int * JSON.value) list ref = ref []

(* The contracts of the compilation and their compiler outputs, by id. *)
val contract_declarations : (IntInf.int * JSON.value) list ref = ref []
val creation_outputs : (IntInf.int * (string -> solidityLinkLib.image)) list ref = ref []

fun contract_declaration v id =
  case List.find (fn (i, _) => i = id) (!contract_declarations) of
    SOME (_, c) => c
  | NONE => fail (describe v ^ ": unknown contract " ^ IntInf.toString id)

fun contract_code kind v id =
  let
    val name = if kind = "bytecode" then "creation bytecode" else "runtime bytecode"
    val image = case List.find (fn (i, _) => i = id) (!creation_outputs) of
                  SOME (_, read) => read kind
                | NONE => fail (describe v ^ ": no " ^ name)
    val () = require v (not (null (solidityLinkLib.bytes image))) ("empty " ^ name)
  in
    image
  end
  handle solidityLinkLib.LinkError msg => fail (describe v ^ ": " ^ msg)

fun code_bytes image = listSyntax.mk_list
  (map (fn b => wordsSyntax.mk_wordii (b, 8)) (solidityLinkLib.bytes image),
   wordsSyntax.mk_int_word_type 8)

(* type(I).interfaceId, which solc has only for an interface or an abstract
 * contract: the XOR of the selectors of the external functions and public
 * state variables I declares itself, overrides included, not those it
 * inherits. solc gives exactly those a functionSelector, not a fallback,
 * receive or constructor. *)
fun interface_id v id =
  let
    val c = contract_declaration v id
    val selectors =
      List.mapPartial
        (fn m => if List.exists (fn k => k = node_type m)
                      ["FunctionDefinition", "VariableDeclaration"]
                 then Option.map (hex_bytes m o JSONUtil.asString)
                        (optional_field m "functionSelector")
                 else NONE)
        (JSONUtil.arrayMap I (field c "nodes"))
    val xor = ListPair.map (fn (a, b) =>
                Word.toInt (Word.xorb (Word.fromInt a, Word.fromInt b)))
  in
    listSyntax.mk_list
      (map (fn b => wordsSyntax.mk_wordii (b, 8)) (foldl xor [0, 0, 0, 0] selectors),
       wordsSyntax.mk_int_word_type 8)
  end

(* Getter keys retain the names solc records on mapping type names; array
 * indices are unnamed. Only names are read here: getter_shape owns types. *)
fun getter_parameter_names ty =
  case node_type ty of
    "Mapping" => string_field ty "keyName" :: getter_parameter_names (field ty "valueType")
  | "ArrayTypeName" => "" :: getter_parameter_names (field ty "baseType")
  | _ => []

(* A call's parameter order: for each parameter of the declaration id, the
 * index of the argument the call names for it; [] for a call without names.
 * The first skip parameters (a bound call's receiver) are passed
 * positionally, before the named arguments, so they keep their indices.
 * The arguments stay in the call's order, the order they are evaluated in. *)
fun argument_order call id skip =
  case JSONUtil.arrayMap JSONUtil.asString (field call "names") of
    [] => listSyntax.mk_nil numSyntax.num
  | names =>
      let
        val d = case List.find (fn (i, _) => i = id) (!selector_declarations) of
                  SOME (_, d) => d
                | NONE => fail (describe call ^
                                ": named arguments of a declaration outside the compilation")
        val params =
          List.drop
            (if node_type d = "VariableDeclaration" then
               getter_parameter_names (field d "typeName")
             else JSONUtil.arrayMap (fn p => string_field p "name")
               (if node_type d = "StructDefinition" then field d "members"
                else field (field d "parameters") "parameters"), skip)
        val indexed = ListPair.zip (List.tabulate (length names, fn i => i), names)
        fun index p =
          case List.find (fn (_, n) => n = p) indexed of
            SOME (i, _) => mk_num (IntInf.fromInt (skip + i))
          | NONE => fail (describe call ^ ": no argument named " ^ p)
      in
        require call (length params = length names) "named arguments must name every parameter";
        listSyntax.mk_list
          (List.tabulate (skip, fn i => mk_num (IntInf.fromInt i)) @ map index params,
           numSyntax.num)
      end

(* Whether a node is f.selector, a member the compiler declares. *)
fun is_selector v =
  let fun is k x = case optional_field v k of SOME (JSON.STRING y) => x = y | _ => false
  in is "nodeType" "MemberAccess" andalso is "memberName" "selector" andalso
     not (isSome (optional_field v "referencedDeclaration"))
  end

(* Whether a receiver is this or a name the compiler does not evaluate: a
 * contract, interface or library name, or an imported module's, possibly
 * qualified by a module. *)
fun unevaluated_receiver r =
  let val named = String.isPrefix "t_type$_t_contract$_" (raw_type_id r) orelse
                  String.isPrefix "t_type$_t_super$_" (raw_type_id r) orelse
                  String.isPrefix "t_module_" (raw_type_id r)
  in
    case node_type r of
      "Identifier" => int_field r "referencedDeclaration" = this_id orelse named
    | "MemberAccess" => named andalso unevaluated_receiver (field r "expression")
    | _ => false
  end

fun is_delegate_call_reference v =
  case optional_field v "typeDescriptions" of
    SOME d =>
      (case optional_field d "typeIdentifier" of
         SOME (JSON.STRING s) => String.isPrefix "t_function_delegatecall_" s
       | _ => false)
  | NONE => false

(* A bound external function's receiver is evaluated even though its selector
 * is fixed by the declaration. Contract/module names and this need no work. *)
fun selector_receiver base =
  if node_type base = "MemberAccess" andalso
     not (unevaluated_receiver (field base "expression")) then
    SOME (field base "expression")
  else NONE

(* What a .selector member v evaluates: a function value whose selector it
 * reads, or a declared function's receiver when the compiler evaluates it. *)
fun selector_operand v =
  let val base = field v "expression" in
    if has_dynamic_selector base then SOME base
    else case selector_receiver base of
           SOME r => SOME (if is_delegate_call_reference base then base else r)
         | NONE => NONE
  end

(* The selector the compiler records on the named declaration, including a
 * public state variable's getter through a contract receiver. *)
fun selector_bytes v base =
  let
    val id =
      case node_type base of
        "Identifier" => int_field base "referencedDeclaration"
      | "MemberAccess" =>
          (require v (unevaluated_receiver (field base "expression") orelse
                      has_external_function_type base orelse
                      is_delegate_call_reference base)
             "selectors of function values are not supported";
           case optional_field base "referencedDeclaration" of
             SOME d => JSONUtil.asIntInf d
           | NONE => fail (describe v ^ ": unsupported selector"))
      | _ => fail (describe v ^ ": selectors of computed values are not supported")
    val d =
      case List.find (fn (i, _) => i = id) (!selector_declarations) of
        SOME (_, d) => d
      | NONE => fail (describe v ^ ": unsupported selector")
    (* x.selector and C.x.selector for a variable x name its function value;
     * this.x and value.x name the getter. *)
    val () = require v (node_type d <> "VariableDeclaration" orelse
                        (node_type base = "MemberAccess" andalso
                         (isSome (selector_receiver base) orelse
                          (node_type (field base "expression") = "Identifier" andalso
                           int_field (field base "expression") "referencedDeclaration" = this_id))))
               "selectors of function values are not supported"
    val key =
      case node_type d of
        "EventDefinition" => "eventSelector"
      | "ErrorDefinition" => "errorSelector"
      | _ => "functionSelector"
  in
    case optional_field d key of
      SOME _ => mk_bytes d (string_field d key)
    | NONE => fail (describe v ^ ": unsupported selector")
  end

(* The members of the libraries of the compilation, by id: their internal
 * functions and constants are imported with the contracts that use them. *)
val library_members : (IntInf.int * JSON.value) list ref = ref []

(* The using directives of the libraries of the compilation, by library id. *)
val library_directives : (IntInf.int * JSON.value) list ref = ref []

fun check_using d = within d (fn d =>
  require d (isSome (optional_field d "libraryName") orelse
             (case optional_field d "functionList" of
                SOME fs => not (null (JSONUtil.arrayMap I fs))
              | NONE => false))
    "using directive has no library or nonempty function list")

(* A parenthesized expression is a one-component tuple around its operand. *)
fun unparenthesized v =
  if node_type v = "TupleExpression" andalso not (bool_field v "isInlineArray") then
    case JSONUtil.arrayMap I (field v "components") of
      [JSON.NULL] => v
    | [c] => unparenthesized c
    | _ => v
  else v

(* A receiver that denotes no value: a contract, library, super, type,
 * module or magic name, whose members solc lowers by its type alone. *)
fun denotes_no_value v =
  case Option.mapPartial (fn d => optional_field d "typeIdentifier")
         (optional_field v "typeDescriptions") of
    SOME (JSON.STRING t) =>
      List.exists (fn p => String.isPrefix p t) ["t_type$", "t_magic_", "t_module_"]
  | _ => false

(* solc lowers a member of a parenthesized receiver that denotes no value,
 * and call options on a parenthesized target, exactly as without the
 * parentheses. Around a value receiver they stay: solc picks some lowerings
 * by the receiver's syntax ((a.code).length allocates the code, a.code.length
 * does not). A parenthesized function name as a callee changes lowering (a
 * value call), so the callee of a call is left as written. .selector is
 * lowered by its operand's type, which parentheses keep. The units are
 * read without the parentheses that change nothing. *)
fun without_receiver_parentheses (v as JSON.OBJECT fields) =
      let
        fun is kind = List.exists (fn ("nodeType", JSON.STRING k) => k = kind
                                    | _ => false) fields
        fun strip x = within x (fn x =>
          if is "FunctionCallOptions" orelse is_selector v then unparenthesized x
          else if is "MemberAccess" andalso denotes_no_value (unparenthesized x)
          then unparenthesized x
          else x)
      in
        JSON.OBJECT (map (fn (k, x) =>
          let val x = without_receiver_parentheses x in
            (k, if k = "expression" then strip x else x)
          end) fields)
      end
  | without_receiver_parentheses (JSON.ARRAY xs) =
      JSON.ARRAY (map without_receiver_parentheses xs)
  | without_receiver_parentheses x = x

(* A named UDVT used as a type-valued expression. *)
fun value_type_expression v =
  let val tid = raw_type_id v in
    if not (String.isPrefix "t_type$_t_userDefinedValueType$_" tid) then NONE
    else
      let
        val () = require v (node_type v = "Identifier" orelse
                    (node_type v = "MemberAccess" andalso
                     unevaluated_receiver (field v "expression")))
                   "unsupported user-defined value type name"
        val id = int_field v "referencedDeclaration"
        val () = require v (String.isSuffix ("_$" ^ IntInf.toString id ^ "_$") tid)
                   "user-defined value type annotation mismatch"
      in
        SOME (String.substring (tid, 8, size tid - 10), value_type_underlying id)
      end
  end

(* The compiler resolves an overloaded operator to a pure free function.
 * Its synthetic callee has a fresh id. *)
fun operator_call v args =
  let
    val id = int_field v "function"
    val f = function_declaration v id
    val () = require v (string_field f "kind" = "freeFunction" andalso
                        string_field f "stateMutability" = "pure")
               "an overloaded operator must name a pure free function"
    fun types key = JSONUtil.arrayMap raw_type_id
      (field (field f key) "parameters")
    val tid = "t_function_internal_pure$_" ^ String.concatWith "_$_" (types "parameters") ^
              "_$returns$_" ^ String.concatWith "_$_" (types "returnParameters") ^ "_$"
  in
    con "SrcFunctionCall"
      [info v, F, con "SrcIdentifier"
         [fresh_info v, mk_str (string_field f "name"), mk_num id,
          mk_str (normalize_type_id tid)],
       listSyntax.mk_list (args, expr_ty), listSyntax.mk_nil numSyntax.num, type_id v]
  end

(* L.f or L.c, or x.f with f attached to the type of x by a using directive,
 * naming a member of library L. *)
fun is_library_member v =
  node_type v = "MemberAccess" andalso
  (case optional_field v "referencedDeclaration" of
     SOME d =>
       List.exists (fn (i, _) => i = JSONUtil.asIntInf d) (!library_members)
   | NONE => false)

(* C.v names the variable v through a contract name: it is v itself, as
 * variables are not virtual, and its receiver has no runtime evaluation. *)
fun contract_variable_member v id =
  let val receiver = field v "expression" in
    if String.isPrefix "t_type$_t_contract$_" (raw_type_id receiver) andalso
       unevaluated_receiver receiver then
      Option.map #2 (List.find (fn (i, d) =>
        i = id andalso node_type d = "VariableDeclaration") (!selector_declarations))
    else NONE
  end

(* Base.f names a function declaration; its receiver has no runtime
 * evaluation. C.v of a function-typed variable is the variable. *)
fun is_base_member v =
  node_type v = "MemberAccess" andalso
  String.isPrefix "t_function_internal_" (raw_type_id v) andalso
  String.isPrefix "t_type$_t_contract$_" (raw_type_id (field v "expression")) andalso
  unevaluated_receiver (field v "expression") andalso
  not (is_library_member v) andalso
  (case optional_field v "referencedDeclaration" of
     SOME d => not (isSome (contract_variable_member v (JSONUtil.asIntInf d)))
   | NONE => true)

fun is_static_function v = is_base_member v orelse is_super_member v

fun static_function v =
  if is_super_member v then
    let val id = int_field v "id" in
      Option.map #2 (List.find (fn (node, _) => node = id) (!super_functions))
    end
  else SOME (int_field v "referencedDeclaration")

fun static_function_id v =
  case static_function v of
    SOME id => id
  | NONE => fail (describe v ^ ": unresolved super call")

fun is_attached v =
  String.isSubstring "_$attached_to$_"
    (string_field (field v "typeDescriptions") "typeIdentifier")

fun is_library_declaration id =
  List.exists (fn (i, c) => i = id andalso string_field c "contractKind" = "library")
    (!contract_declarations)

fun library_name v =
  if (node_type v = "Identifier" orelse node_type v = "MemberAccess") andalso
     String.isPrefix "t_type$_t_contract$_" (raw_type_id v) then
    case optional_field v "referencedDeclaration" of
      SOME r =>
        let val id = JSONUtil.asIntInf r
        in if is_library_declaration id then SOME id else NONE end
    | NONE => NONE
  else NONE

val library_keys : (IntInf.int * (string * string)) list ref = ref []

fun library_address v id =
  case List.find (fn (decl, _) => decl = id) (!library_keys) of
    SOME (_, (source, name)) =>
      con "SrcLibraryAddress" [info v, solidityLinkLib.key_term (source, name)]
  | NONE => fail (describe v ^ ": missing qualified library declaration")

fun is_external_library_call callee =
  is_library_member callee andalso
  String.isPrefix "t_function_delegatecall_" (raw_type_id callee)

fun library_function_declaration member =
  let
    val d = function_declaration member (int_field member "referencedDeclaration")
    val scope = int_field d "scope"
    val () = require member
      (is_library_declaration scope andalso
       List.exists (fn x => x = string_field d "visibility") ["public", "external"])
      "delegate call must name a public or external library function"
  in d end

fun is_attached_function v =
  is_library_member v andalso
  let val tid = raw_type_id v in
    (String.isPrefix "t_function_internal_" tid orelse
     String.isPrefix "t_function_delegatecall_" tid) andalso is_attached v
  end

(* Expressions *)

(* The kinds of expression node, whose children an unknown one imports. *)
val expression_kinds =
  ["Identifier", "MemberAccess", "Literal", "UnaryOperation", "BinaryOperation",
   "Conditional", "Assignment", "IndexAccess", "IndexRangeAccess",
   "TupleExpression", "FunctionCall"]

fun is_expression v =
  List.exists (fn k => k = node_type v) expression_kinds handle _ => false

fun embedded_code v id kind =
  let val image = contract_code kind v id in
    if null (solidityLinkLib.sites image)
    then con "SrcContractCode" [info v, code_bytes image, type_id v]
    else con "SrcLinkedContractCode"
      [info v, list_mk_comb (prim_mk_const {Thy = "solidityCore", Name = "LinkImage"},
         [code_bytes image, solidityLinkLib.sites_term image]), type_id v]
  end

(* type(C).interfaceId, a selector; type(C).name, a string literal converted
 * to memory, as solc copies it there; type(C).creationCode and runtimeCode,
 * the code. *)
fun contract_type_member v base arg =
  let
    val id = int_field arg "referencedDeclaration"
    fun literal kind value element =
      con "SrcTypeConversion"
        [info v,
         con "SrcElementaryTypeName"
           [info base, mk_str element,
            mk_opt (mk_thy_type {Thy = "solidityAST", Tyop = "address_payability", Args = []})
              NONE],
         con "SrcLiteral"
           [info arg, decode arg "literal kind" literal_kinds kind, mk_str value,
            mk_str "t_stringliteral_"],
         type_id v]
  in
    case string_field v "memberName" of
      "interfaceId" =>
        con "SrcSelector" [info v, interface_id v id, mk_opt expr_ty NONE, type_id v]
    | "name" => literal "string" (string_field (contract_declaration v id) "name") "string"
    | "creationCode" => embedded_code v id "bytecode"
    | "runtimeCode" => embedded_code v id "deployedBytecode"
    | member => fail (describe v ^ ": unsupported contract type member " ^ member)
  end

(* An expression with no standalone value: a contract, library, module,
 * magic, super or type name, a bound function, or a function of a kind
 * other than internal or external (such as abi.encode, a.pop or U.wrap). *)
fun has_no_value v =
  let val t = raw_type_id v in
    denotes_no_value v orelse is_attached_function v orelse
    (String.isPrefix "t_function_" t andalso
     not (String.isPrefix "t_function_internal_" t) andalso
     not (String.isPrefix "t_function_external_" t))
  end

fun tuple_expression v components =
  con "SrcTupleExpression"
    [info v, listSyntax.mk_list (components, optionSyntax.mk_option expr_ty), type_id v]

fun expr v = guarded (fn e => [ExprChild e]) unsupported_expr (fn v => within v (fn v =>
  case library_name v of
    SOME id => library_address v id
  | NONE =>
  case node_type v of
    "Identifier" =>
      if builtin_identifier v this_id then
        (* this, the contract's own address *)
        con "SrcEnvironment"
          [info v, prim_mk_const {Thy = "solidityCore", Name = "SelfAddress"},
           type_id v]
      else
      let val declaration = int_field v "referencedDeclaration" in
        require v (declaration >= 0)
          ("built-in " ^ string_field v "name" ^ " is not supported");
        con "SrcIdentifier"
          [info v, mk_str (string_field v "name"), mk_num declaration,
           type_id v]
      end
  | "MemberAccess" =>
      (case optional_field v "referencedDeclaration" of
         SOME declaration =>
           (case enum_value (JSONUtil.asIntInf declaration) of
              SOME (_, (enum, index)) =>
                (* E.A, the enum's member at index *)
                con "SrcEnumValue"
                  [info v, con "SrcEnumTypeName" [info (field v "expression"), mk_num enum],
                   mk_num (IntInf.fromInt index), type_id v]
            | NONE =>
              let
                val id = JSONUtil.asIntInf declaration
                val qualified_variable = contract_variable_member v id
                val () = Option.app (fn d =>
                  require v (has_external_function_type d = has_external_function_type v)
                    "contract variable function type annotation mismatch") qualified_variable
              in
                if is_external_member v then
                  con "SrcExternalFunction"
                    [info v, expr (field v "expression"), selector_bytes v v, type_id v]
                else if is_static_function v then
                  con "SrcStaticFunction"
                    [info v, mk_num (static_function_id v), type_id v]
                else if is_attached_function v then
                  let
                    val receiver = expr (field v "expression")
                    val target =
                      if is_external_library_call v then
                        let
                          val d = library_function_declaration v
                          val param = JSONUtil.get (d,
                            [JSONUtil.SEL "parameters", JSONUtil.SEL "parameters", JSONUtil.SUB 0])
                        in sumSyntax.mk_inl (variable param, numSyntax.num) end
                      else sumSyntax.mk_inr (mk_num id, variable_ty)
                  in con "SrcAttachedFunction" [info v, receiver, target] end
                else if is_library_member v orelse isSome qualified_variable then
                  con "SrcIdentifier"
                    [info v, mk_str (string_field v "memberName"), mk_num id, type_id v]
                else
                  con "SrcMemberAccess"
                    [info v, expr (field v "expression"), mk_num id, type_id v]
              end)
       | NONE =>
           let val base = field v "expression" in
           if node_type base = "Identifier" andalso
              int_field base "referencedDeclaration" < 0 then
             con "SrcEnvironment"
               [info v,
                environment_field v (int_field base "referencedDeclaration")
                  (string_field v "memberName"),
                type_id v]
           else if node_type base = "FunctionCall" andalso
                   (let val callee = unparenthesized (field base "expression") in
                      node_type callee = "Identifier" andalso
                      string_field callee "name" = "type" andalso
                      int_field callee "referencedDeclaration" < 0
                    end)
           then
             (case map unparenthesized (JSONUtil.arrayMap I (field base "arguments")) of
                [arg] =>
                  if String.isPrefix "t_type$_t_contract$_" (raw_type_id arg) then
                    contract_type_member v base arg
                  else if String.isPrefix "t_type$_t_enum$_" (raw_type_id arg) then
                    let
                      val declaration = int_field arg "referencedDeclaration"
                      val member = string_field v "memberName"
                      val () = require v (member = "min" orelse member = "max")
                                 "unsupported enum type member"
                      val members =
                        case List.find (fn (id, _) => id = declaration) (!enum_declarations) of
                          SOME (_, n) => n
                        | NONE => fail (describe arg ^ ": unknown enum declaration")
                      val () = require v (0 < members) "empty enum declaration"
                    in
                      con "SrcEnumValue"
                        [info v, con "SrcEnumTypeName" [info arg, mk_num declaration],
                         mk_num (IntInf.fromInt (if member = "min" then 0 else members - 1)),
                         type_id v]
                    end
                  else
                  (within arg (fn a => expect a "ElementaryTypeNameExpression");
                   con "SrcTypeMember"
                     [info v, mk_str (string_field v "memberName"),
                      type_name (field arg "typeName"), type_id v])
              | _ => fail (describe v ^ ": type takes one argument"))
           else if String.isPrefix "t_struct$_"
                 (string_field (field (field v "expression") "typeDescriptions") "typeIdentifier")
            then raise MalformedInput (describe v ^ ": missing struct field declaration")
            else if (string_field v "memberName" = "address" andalso
                     has_external_function_type base) orelse
                    (is_selector v andalso has_dynamic_selector base) then
              con "SrcFunctionMember"
                [info v, prim_mk_const {Thy = "solidityCore", Name =
                   if string_field v "memberName" = "address"
                   then "FunctionAddress" else "FunctionSelector"},
                 expr base, type_id v]
            else if string_field v "memberName" = "selector" then
              con "SrcSelector"
                [info v,
                 (* a base that is not admitted is imported for its blockers *)
                 (selector_bytes v base
                  handle ImportError msg => (ignore (expr base); raise ImportError msg)),
                 mk_opt expr_ty (Option.map expr (selector_operand v)), type_id v]
            else
            let
              (* a.balance or a.codehash: a builtin of the address a *)
              fun address_builtin member name =
                (require v (List.exists (fn t => t = raw_type_id base)
                              ["t_address", "t_address_payable"])
                   (member ^ " of a non-address");
                 builtin_operation v NONE name [expr base])
            in
              case string_field v "memberName" of
                "length" =>
                  if is_address_code base then
                    builtin_operation v (SOME base) "CodeLengthBuiltin"
                      [expr (field base "expression")]
                  else con "SrcArrayLength" [info v, expr base, type_id v]
              | "balance" => address_builtin "balance" "BalanceBuiltin"
              | "codehash" => address_builtin "codehash" "CodeHashBuiltin"
              | "code" =>
                  if is_address_code v then
                    builtin_operation v NONE "CodeBuiltin" [expr base]
                  else fail (describe v ^ ": unsupported built-in member code")
              | member =>
                  let val receiver = expr (field v "expression") in
                    require v (member = "push" orelse member = "pop")
                      ("unsupported built-in member " ^ member);
                    con "SrcArrayMember" [info v, mk_str member, receiver, type_id v]
                  end
            end
           end)
  | "Literal" =>
      let
        val kind = string_field v "kind"
        val tid = raw_type_id v
        val () = case optional_field v "subdenomination" of
          NONE => ()
        | SOME unit =>
            require v (kind = "number" andalso String.isPrefix "t_rational_" tid andalso
                       List.exists (fn u => u = JSONUtil.asString unit)
                         ["wei", "gwei", "ether", "seconds", "minutes", "hours", "days", "weeks"])
              "unsupported literal subdenomination"
        val value =
          if kind = "number" andalso tid = "t_address" then
            let
              val spelling = string_field v "value"
              val normalized = String.translate (fn #"_" => "" | c => str c) spelling
              val () = require v
                (size normalized = 42 andalso String.isPrefix "0x" spelling andalso
                 not (String.isPrefix "0x_" spelling orelse
                      String.isSuffix "_" spelling orelse
                      String.isSubstring "__" spelling))
                "invalid address literal"
            in
              IntInf.toString
                (foldl (fn (b, n) => 256 * n + IntInf.fromInt b) 0
                  (hex_bytes v (String.extract (normalized, 2, NONE))))
            end
          else if List.exists (fn k => k = kind)
                       ["string", "unicodeString", "hexString"] then
            String.implode (map Char.chr (hex_bytes v (string_field v "hexValue")))
          else string_field v "value"
      in
        con "SrcLiteral"
          [info v, decode v "literal kind" literal_kinds kind, mk_str value, type_id v]
      end
  | "UnaryOperation" =>
      let val operand = expr (field v "subExpression") in
        if isSome (optional_field v "function") then operator_call v [operand]
        else con "SrcUnaryOperation"
          [info v, decode v "unary operator" unary_operators (string_field v "operator"),
           (if bool_field v "prefix" then T else F), operand, type_id v]
      end
  | "BinaryOperation" =>
      let
        val left = expr (field v "leftExpression")
        val right = expr (field v "rightExpression")
      in
        if isSome (optional_field v "function") then operator_call v [left, right]
        else con "SrcBinaryOperation"
          [info v, decode v "binary operator" binary_operators (string_field v "operator"),
           left, right,
           mk_str (normalize_type_id (string_field (field v "commonType") "typeIdentifier")),
           type_id v]
      end
  | "Conditional" =>
      con "SrcConditional"
        [info v, expr (field v "condition"), expr (field v "trueExpression"),
         expr (field v "falseExpression"), type_id v]
  | "Assignment" =>
      let
        val left = expr (field v "leftHandSide")
        val right = expr (field v "rightHandSide")
      in
        con "SrcAssignment"
          [info v, decode v "assignment operator" assignment_operators (string_field v "operator"),
           left, right, type_id v]
      end
  | "IndexAccess" =>
      let val base = expr (field v "baseExpression") in
        require v (isSome (optional_field v "indexExpression"))
          "array type expressions are not supported";
        con "SrcIndexAccess"
          [info v, base, expr (field v "indexExpression"), type_id v]
      end
  | "FunctionCallOptions" =>
      let
        val f = expr (field v "expression")
        val options = call_options false v
      in
        con "SrcCallOptions"
          [info v, f, listSyntax.mk_list (map #1 options, call_option_ty),
           listSyntax.mk_list (map #2 options, expr_ty)]
      end
  | "IndexRangeAccess" =>
      con "SrcIndexRangeAccess"
        [info v, expr (field v "baseExpression"),
         mk_opt expr_ty (Option.map expr (optional_field v "startExpression")),
         mk_opt expr_ty (Option.map expr (optional_field v "endExpression")), type_id v]
  | "TupleExpression" =>
      if bool_field v "isInlineArray" then
        con "SrcInlineArray"
          [info v, listSyntax.mk_list (JSONUtil.arrayMap expr (field v "components"), expr_ty),
           type_id v]
      else
      let
        val components = JSONUtil.arrayMap I (field v "components")
        val read_component = case components of [_] => expr | _ => statement_expr
      in
        tuple_expression v
          (map (fn JSON.NULL => optionSyntax.mk_none expr_ty
                 | c => optionSyntax.mk_some (read_component c)) components)
      end
  | "FunctionCall" =>
      let
        val written_callee = field v "expression"
        val callee = unparenthesized written_callee
        (* A parenthesized declaration still resolves the target and names
         * its parameters, but solc invokes it through the dispatch. *)
        val through_value =
          if int_field written_callee "id" = int_field callee "id" then F else T
        val abi_member =
          node_type callee = "MemberAccess" andalso
          node_type (field callee "expression") = "Identifier" andalso
          int_field (field callee "expression") "referencedDeclaration" = abi_id
        val abi_decode = abi_member andalso string_field callee "memberName" = "decode"
        val require_error =
          if node_type callee = "Identifier" andalso
             int_field callee "referencedDeclaration" = require_id then
            (case map unparenthesized (JSONUtil.arrayMap I (field v "arguments")) of
               [condition, call] =>
                 if node_type call = "FunctionCall" andalso
                    (node_type (field call "expression") = "Identifier" orelse
                     node_type (field call "expression") = "MemberAccess") andalso
                    (case optional_field (field call "expression") "referencedDeclaration" of
                       SOME ref_id => List.exists (fn (id, _) =>
                         id = JSONUtil.asIntInf ref_id) (!error_declarations)
                     | NONE => false)
                 then SOME (condition, call) else NONE
             | _ => NONE)
          else NONE
        (* abi.decode's second argument names types, which abi_decode reads;
         * abi.encodeCall reads its arguments itself *)
        val args =
          case (abi_decode, JSONUtil.arrayMap I (field v "arguments")) of
            (true, data :: _) => [expr data]
          | (_, raw) =>
              if isSome require_error orelse
                 (abi_member andalso string_field callee "memberName" = "encodeCall") then []
              else map expr raw
        val no_names = null (JSONUtil.arrayMap I (field v "names"))
        fun positional () = require v no_names "named arguments are not supported here"
      in
        require v (not (bool_field v "tryCall")) "try calls are not supported";
        case string_field v "kind" of
          "functionCall" =>
            if isSome require_error then
              let
                val () = positional ()
                val (condition, call) = valOf require_error
                val err = int_field (field call "expression") "referencedDeclaration"
              in
                con "SrcRequireError"
                  [info v, info callee, expr condition, error_declaration call err,
                   listSyntax.mk_list (JSONUtil.arrayMap expr (field call "arguments"), expr_ty),
                   argument_order call err 0, type_id v]
              end
            else if isSome (low_level_kind (options_target callee)) then
              (positional (); low_level_call v callee args)
            else if node_type (options_target callee) = "NewExpression" andalso
                    node_type (field (options_target callee) "typeName") = "UserDefinedTypeName" then
              creation_call v callee args
            else if node_type callee = "MemberAccess" andalso
               (String.isPrefix "t_function_wrap_" (raw_type_id callee) orelse
                String.isPrefix "t_function_unwrap_" (raw_type_id callee)) then
              (positional (); wrap_call v callee args)
            else if is_external_library_call callee then
              library_call v callee args
            else if is_external_member (unparenthesized (options_target callee)) then
              external_call v callee args
            else if has_external_function_type (unparenthesized (options_target callee)) then
              function_value_call v callee args
            else if node_type callee = "FunctionCallOptions" then
              external_call v callee args
            else if isSome (builtin_function callee) then
              let val (_, name, arity, msg) = valOf (builtin_function callee) in
                positional ();
                require v (length args = arity) msg;
                builtin_operation v (SOME callee) name args
              end
            else if node_type callee = "MemberAccess" andalso
                    mem (string_field callee "memberName") ["transfer", "send"] andalso
                    not (isSome (optional_field callee "referencedDeclaration")) andalso
                    raw_type_id (field callee "expression") = "t_address_payable" then
              (positional ();
               require v (length args = 1) "transfer and send take one argument";
               con "SrcTransfer"
                 [info v, info callee,
                  mk_bool (string_field callee "memberName" = "transfer"),
                  expr (field callee "expression"), hd args, type_id v])
            else if abi_decode then
              (positional (); abi_decode_call v callee args)
            else if node_type callee = "Identifier" andalso
               (int_field callee "referencedDeclaration" = addmod_id orelse
                int_field callee "referencedDeclaration" = mulmod_id) then
              (positional ();
               require v (length args = 3) "addmod and mulmod take three arguments";
               con "SrcModular"
                 [info v, info callee,
                  prim_mk_const
                    {Thy = "solidityCore",
                     Name = if int_field callee "referencedDeclaration" = addmod_id
                            then "AddModOp" else "MulModOp"},
                  listSyntax.mk_list (args, expr_ty), type_id v])
            else if is_concat "bytes" callee orelse is_concat "string" callee then
              (* bytes.concat is abi.encodePacked; string.concat is too, as a string *)
              (positional ();
               con "SrcAbiEncode"
                 [info v, info callee,
                  con (if is_concat "string" callee then "AbiStringConcat" else "AbiPacked") [],
                  listSyntax.mk_list (args, expr_ty), type_id v])
            else if abi_member then
              (positional (); abi_encode v callee args)
            else if node_type callee = "Identifier" andalso
               int_field callee "referencedDeclaration" = selfdestruct_id then
              (positional ();
               require v (length args = 1) "selfdestruct takes one argument";
               con "SrcBuiltinCall"
                 [info v, info callee,
                  prim_mk_const {Thy = "solidityImport", Name = "SelfDestructBuiltin"},
                  optionSyntax.mk_some (hd args),
                  optionSyntax.mk_none expr_ty, type_id v])
            else if node_type callee = "Identifier" andalso
               int_field callee "referencedDeclaration" = ~7 then
              (positional ();
               require v (null args) "gasleft takes no arguments";
               con "SrcEnvironment"
                 [info v, prim_mk_const {Thy = "solidityCore", Name = "GasLeft"},
                  type_id v])
            else if node_type callee = "Identifier" andalso
               int_field callee "referencedDeclaration" < 0 then
              let
                val () = positional ()
                val id = int_field callee "referencedDeclaration"
                val builtin = if id = require_id then "RequireBuiltin"
                              else if id = assert_id then "AssertBuiltin"
                              else if id = revert_id then "RevertBuiltin"
                              else fail (describe callee ^ ": built-in " ^
                                         string_field callee "name" ^ " is not supported")
                val (condition, message) =
                  case (builtin, args) of
                    ("AssertBuiltin", [c]) => (SOME c, NONE)
                  | ("RequireBuiltin", [c]) => (SOME c, NONE)
                  | ("RequireBuiltin", [c, m]) => (SOME c, SOME m)
                  | ("RevertBuiltin", []) => (NONE, NONE)
                  | ("RevertBuiltin", [m]) => (NONE, SOME m)
                  | _ => fail (describe v ^ ": unsupported built-in arguments")
              in
                con "SrcBuiltinCall" [info v, info callee, con builtin [],
                  mk_opt expr_ty condition, mk_opt expr_ty message, type_id v]
              end
            else if node_type callee = "NewExpression" then
              (positional ();
               require v (node_type (field callee "typeName") <> "UserDefinedTypeName")
                 "contract creation (new C) is not supported";
               require v (length args = 1) "new takes one argument";
               con "SrcNew"
                 [info v, type_name (field callee "typeName"), hd args,
                  type_id v])
            else if is_static_function callee then
              let val r = int_field callee "referencedDeclaration" in
                con "SrcBaseCall"
                  [info v, through_value, mk_num (static_function_id callee),
                   listSyntax.mk_list (args, expr_ty),
                   argument_order v r 0, type_id v]
              end
            else if is_library_member callee andalso is_attached callee then
              (* The attached type annotation retains the receiver's early
               * evaluation/conversion schedule after it becomes argument 0. *)
              let val receiver = expr (field callee "expression") in
                con "SrcFunctionCall"
                  [info v, through_value,
                   con "SrcIdentifier"
                     [info callee, mk_str (string_field callee "memberName"),
                      mk_num (int_field callee "referencedDeclaration"),
                      type_id callee],
                   listSyntax.mk_list (receiver :: args, expr_ty),
                   argument_order v (int_field callee "referencedDeclaration") 1,
                   type_id v]
              end
            else con "SrcFunctionCall"
              [info v, through_value, expr callee, listSyntax.mk_list (args, expr_ty),
               case optional_field callee "referencedDeclaration" of
                 SOME _ => argument_order v (int_field callee "referencedDeclaration") 0
               | NONE => (positional (); listSyntax.mk_nil numSyntax.num),
               type_id v]
        | "typeConversion" =>
            let val callee = unparenthesized callee in
            (positional ();
             require v (length args = 1) "a conversion takes one argument";
             (* T(x), with T an elementary, array, enum or contract type *)
             case type_expression callee of
               SOME target => con "SrcTypeConversion" [info v, target, hd args, type_id v]
             | NONE => fail (describe callee ^ ": expected a type expression"))
            end
        | "structConstructorCall" =>
            let val s = int_field (unparenthesized callee) "referencedDeclaration" in
              con "SrcStructConstructor"
                [info v, mk_num s, listSyntax.mk_list (args, expr_ty),
                 argument_order v s 0, type_id v]
            end
        | kind => fail (describe v ^ ": unsupported call kind " ^ kind)
      end
  | other =>
      (List.app (fn (_, c) => if is_expression c then ignore (expr c) else ())
         (object v);
       fail (describe v ^ ": unsupported expression " ^ other)))) v

and wrap_call v callee args =
  let
    val (nominal, ty) =
      case value_type_expression (unparenthesized (field callee "expression")) of
        SOME pair => pair
      | NONE => fail (describe v ^ ": wrap/unwrap requires a user-defined value type")
    val member = string_field callee "memberName"
    val () = require v (member = "wrap" orelse member = "unwrap")
               "unsupported user-defined value type member"
    val underlying = raw_type_id ty
    (* The source AST erases the user-defined type, so this conversion
     * between it and a fixed-point type would look like the identity; the
     * compiler refuses it. *)
    val () = require v (not (String.isPrefix "t_fixed" underlying orelse
                             String.isPrefix "t_ufixed" underlying))
               "wrap/unwrap of a fixed-point type"
    val (input, output) = if member = "wrap" then (underlying, nominal)
                          else (nominal, underlying)
    val expected = "t_function_" ^ member ^ "_pure$_" ^ input ^
                   "_$returns$_" ^ output ^ "_$"
  in
    require v (length args = 1) "wrap/unwrap takes one argument";
    require v (raw_type_id callee = expected andalso raw_type_id v = output)
      "wrap/unwrap type annotation mismatch";
    con "SrcTypeConversion"
      [info v, type_name (type_at callee ty), hd args, type_id v]
  end

(* abi.encode, abi.encodePacked, abi.encodeWithSelector and
 * abi.encodeWithSignature; the selector or signature is the first argument. *)
and abi_encode v callee args =
  if string_field callee "memberName" = "encodeCall" then abi_encode_call v callee else
  let
    val form =
      case string_field callee "memberName" of
        "encode" => con "AbiPlain" []
      | "encodePacked" => con "AbiPacked" []
      | "encodeWithSelector" => con "AbiWithSelector" []
      | "encodeWithSignature" => con "AbiWithSignature" []
      | member => fail (describe v ^ ": unsupported abi." ^ member)
  in
    con "SrcAbiEncode"
      [info v, info callee, form, listSyntax.mk_list (args, expr_ty), type_id v]
  end

(* A type written as an expression: an elementary type, a struct, enum,
 * contract or user-defined value type name, or an array of one. *)
and type_expression c =
  case c of
    JSON.NULL => NONE
  | _ =>
    let val c = unparenthesized c in
    case node_type c of
      "ElementaryTypeNameExpression" => SOME (type_name (field c "typeName"))
    | "IndexAccess" =>
        Option.map (fn base =>
            case optional_field c "indexExpression" of
              NONE => con "SrcDynamicArrayTypeName" [info c, base]
            | SOME length =>
                con "SrcArrayTypeName" [info c, base, mk_num (array_dimension c length)])
          (type_expression (field c "baseExpression"))
    | _ =>
      case value_type_expression c of
        SOME (_, ty) => SOME (type_name (type_at c ty))
      | NONE =>
        let val tid = raw_type_id c in
          if String.isPrefix "t_type$_t_struct$_" tid then
            SOME (con "SrcStructTypeName"
                    [info c, mk_num (int_field c "referencedDeclaration"),
                     mk_str (String.substring (tid, 8, size tid - 10))])
          else if String.isPrefix "t_type$_t_enum$_" tid then
            SOME (con "SrcEnumTypeName"
                    [info c, mk_num (int_field c "referencedDeclaration")])
          else if String.isPrefix "t_type$_t_contract$_" tid then
            SOME (address_type_name c)
          else NONE
        end
    end

(* abi.decode(data, (T1, ..., Tk)) of elementary types; the parenthesised
 * types are a tuple expression even for one type. *)
and abi_decode_call v callee args =
  let
    val components =
      case JSONUtil.arrayMap I (field v "arguments") of
        [_, types] =>
          if node_type types = "TupleExpression" andalso
             not (bool_field types "isInlineArray")
          then JSONUtil.arrayMap I (field types "components")
          else [types]
      | _ => fail (describe v ^ ": abi.decode takes data and a list of types")
    val types = map type_expression components
  in
    require v (List.all isSome types)
      "abi.decode of this type is not supported";
    con "SrcAbiDecode"
      [info v, info callee, hd args,
       listSyntax.mk_list (map valOf types, type_name_ty), type_id v]
  end

(* abi.encodeCall(f, args) encodes the selector and converts the arguments
 * to f's parameter types. A single argument may stand without parentheses.
 * Like .selector, it evaluates the function value or the declared member's
 * receiver before the arguments, even if the selector is known. *)
and abi_encode_call v callee =
  let
    val (f, values) =
      case JSONUtil.arrayMap I (field v "arguments") of
        [f, values] => (f, values)
      | _ => fail (describe v ^ ": encodeCall takes a function and its arguments")
    val arguments =
      if node_type values = "TupleExpression" andalso not (bool_field values "isInlineArray")
      then JSONUtil.arrayMap I (field values "components")
      else [values]
    val imported = map expr arguments
    val f = unparenthesized f
    val (selector, declared_parameters) =
      if has_dynamic_selector f then
        (con "SrcFunctionMember"
           [fresh_info v, prim_mk_const {Thy = "solidityCore", Name = "FunctionSelector"},
            expr f, mk_str "t_bytes4"],
         NONE)
      else declared_encode_call v f
    val parameters =
      case declared_parameters of
        SOME ids => ids
      | NONE =>
          (case function_parameter_ids (normalize_type_id (raw_type_id f)) of
             SOME ids => ids
           | NONE => fail (describe v ^ ": abi.encodeCall of a function of this type"))
    val () = require v (length arguments = length parameters)
               "abi.encodeCall takes one argument per parameter"
  in
    con "SrcAbiEncode"
      [info v, info callee,
       con "AbiCall" [listSyntax.mk_list (map mk_str parameters, stringSyntax.string_ty)],
       listSyntax.mk_list (selector :: imported, expr_ty), type_id v]
  end

(* The selector and parameter type identifiers of a declared function f
 * named in abi.encodeCall. *)
and declared_encode_call v f =
  let
    val () = require v (node_type f = "MemberAccess") "abi.encodeCall of an unnamed function"
    val receiver = Option.map expr (selector_receiver f)
    val d =
      case optional_field f "referencedDeclaration" of
        SOME id =>
          (case List.find (fn (i, _) => i = JSONUtil.asIntInf id) (!selector_declarations) of
             SOME (_, d) => d
           | NONE => fail (describe v ^ ": encodeCall of a function outside the compilation"))
      | NONE => fail (describe v ^ ": unsupported encodeCall function")
    val parameters =
      case node_type d of
        "FunctionDefinition" =>
          SOME (JSONUtil.arrayMap (normalize_type_id o raw_type_id)
                  (field (field d "parameters") "parameters"))
      | "VariableDeclaration" =>
          (* solc annotates the member with the getter's synthesized signature. *)
          (require v (is_external_member f andalso
                      isSome (optional_field d "functionSelector"))
             "unsupported encodeCall function";
           NONE)
      | _ => fail (describe v ^ ": unsupported encodeCall function")
  in
    (con "SrcSelector" [info f, mk_bytes d (string_field d "functionSelector"),
                        mk_opt expr_ty receiver, mk_str "t_bytes4"],
     parameters)
  end

(* A callee's call options {value: v, gas: g}, in source order. Their
 * expressions are imported before their names are checked, so an unsupported
 * option does not hide the blockers of its value. *)
and call_options creation callee =
  if node_type callee = "FunctionCallOptions" then
    within callee (fn opts =>
      let
        val values = JSONUtil.arrayMap expr (field opts "options")
        val names = JSONUtil.arrayMap JSONUtil.asString (field opts "names")
        fun distinct [] = true
          | distinct (n :: ns) = not (List.exists (fn m => m = n) ns) andalso distinct ns
        val () = require opts (distinct names) "duplicate call options"
      in
        ListPair.zipEq
          (map (fn "value" => con "ValueOption" []
                 | "gas" => con "GasOption" []
                 | "salt" => if creation then con "SaltOption" []
                             else fail (describe opts ^ ": unsupported call options")
                 | _ => fail (describe opts ^ ": unsupported call options"))
             names,
           values)
      end)
  else []

(* A contract declaration selects bytecode by id, including imported sources. *)
and creation_call v callee args =
  let
    val target = options_target callee
    val id = int_field (field target "typeName") "referencedDeclaration"
    val c = contract_declaration target id
    val image = contract_code "bytecode" target id
    val ctor = List.find (fn m => node_type m = "FunctionDefinition" andalso
                           string_field m "kind" = "constructor")
                 (JSONUtil.arrayMap I (field c "nodes"))
    val options = call_options true callee
    val metadata = record "src_create"
      [("create_bytecode", code_bytes image),
       ("create_links", solidityLinkLib.sites_term image),
       ("create_mutability", case ctor of NONE =>
            decode c "constructor mutability" mutabilities "nonpayable"
          | SOME f => decode f "constructor mutability" mutabilities
                        (string_field f "stateMutability")),
       ("create_parameters", case ctor of
          NONE => listSyntax.mk_nil variable_ty
        | SOME f => #2 (parameter_list (field f "parameters")))]
    val order = case ctor of
                  NONE => (require v (null args) "implicit constructor arguments";
                           listSyntax.mk_nil numSyntax.num)
                | SOME f => argument_order v (int_field f "id") 0
  in
    con "SrcCreate" [info v, metadata,
      listSyntax.mk_list (map #1 options, call_option_ty),
      listSyntax.mk_list (map #2 options @ args, expr_ty), order, type_id v]
  end

(* a.call{value: v, gas: g}(data), a.staticcall{gas: g}(data) or
 * a.delegatecall{gas: g}(data), with a of an address type. *)
and low_level_call v callee args =
  let
    val member = options_target callee
    val target = expr (field member "expression")
    val options = call_options false callee
    val () = require v (length args = 1)
               (string_field member "memberName" ^ " takes one argument")
  in
    con "SrcLowLevelCall"
      [info v, info member, con (valOf (low_level_kind member)) [],
       listSyntax.mk_list (map #1 options, call_option_ty),
       listSyntax.mk_list (target :: map #2 options @ args, expr_ty),
       type_id v]
  end

(* c.f{value: v, gas: g}(args), with c of a contract type. *)
and external_call v callee args =
  let
    val member = unparenthesized (options_target callee)
    val direct = is_external_member member
    val target = expr (if direct then field member "expression" else member)
    val options = call_options false callee
    val () = require member direct "unsupported call options"
  in
    con "SrcExternalCall"
      [info v,
       external_function false false
         (case List.find (fn (i, _) => i = int_field member "referencedDeclaration")
                         (!selector_declarations) of
            SOME (_, d) => d
          | NONE => fail (describe member ^ ": calls only declarations in the compilation")),
       listSyntax.mk_list (map #1 options, call_option_ty),
       listSyntax.mk_list (target :: map #2 options @ args, expr_ty),
       argument_order v (int_field member "referencedDeclaration") 0,
       type_id v]
  end

(* f{value: v, gas: g}(args), with f a value of an external function type. *)
and function_value_call v callee args =
  let
    val () = require v (null (JSONUtil.arrayMap I (field v "names")))
               "named arguments are not supported here"
    val options = call_options false callee
  in
    con "SrcExternalFunctionCall"
      [info v, expr (unparenthesized (options_target callee)),
       listSyntax.mk_list (map #1 options, call_option_ty),
       listSyntax.mk_list (map #2 options @ args, expr_ty), type_id v]
  end

(* Library bodies execute as linked bytecode. A bound receiver is argument 0
 * and is converted while the callee is formed, before the other arguments. *)
and library_call v member args =
  let
    val bound = not (isSome (library_name (field member "expression")))
    val receiver = if bound then [expr (field member "expression")] else []
    val d = library_function_declaration member
    val scope = int_field d "scope"
  in
    con "SrcExternalCall"
      [info v, external_function true bound d, listSyntax.mk_nil call_option_ty,
       listSyntax.mk_list (library_address member scope :: receiver @ args, expr_ty),
       argument_order v (int_field d "id") (if bound then 1 else 0), type_id v]
  end

(* The declaration a high-level call refers to. *)
and external_function delegate bound v = within v (fn v =>
  let
    val (call_signature, mutability_name) =
      case node_type v of
        "FunctionDefinition" =>
          (con "FunctionSignature"
             [#2 (parameter_list (field v "parameters")),
              #2 (parameter_list (field v "returnParameters"))],
           string_field v "stateMutability")
      | "VariableDeclaration" =>
          (require v (bool_field v "stateVariable" andalso
                      string_field v "visibility" = "public")
             "external getter must name a public state variable";
           (con "GetterSignature" [variable_record type_name v], "view"))
      | _ => fail (describe v ^ ": unsupported external declaration")
  in
    record "src_external"
      [("ext_selector", mk_bytes v (string_field v "functionSelector")),
       ("ext_mutability", decode v "state mutability" mutabilities mutability_name),
       ("ext_kind", prim_mk_const {Thy = "solidityCore", Name =
          (if delegate then "ExternalDelegateCall"
           else if mutability_name = "view" orelse mutability_name = "pure"
           then "ExternalStaticCall" else "ExternalCall")}),
       ("ext_bound", mk_bool bound), ("ext_signature", call_signature)]
  end)

(* A discarded expression still evaluates its value-producing parts. Names,
 * uncalled new expressions and type(T) have no effects. *)
and statement_expr v =
  let val w = unparenthesized v in
  if not (has_no_value w) then expr v
  else guarded (fn e => [ExprChild e]) unsupported_expr (fn w => within w (fn w =>
    case node_type w of
      "IndexAccess" => statement_expr (field w "baseExpression")
    | "MemberAccess" =>
        if is_attached_function w then expr w
        else statement_expr (field w "expression")
    | "FunctionCallOptions" =>
        let
          val base = field w "expression"
          val target = statement_expr base
          val opts = call_options (node_type (unparenthesized base) = "NewExpression") w
        in
          tuple_expression w (map optionSyntax.mk_some (target :: map #2 opts))
        end
    | "Conditional" =>
        con "SrcConditional"
          [info w, expr (field w "condition"), statement_expr (field w "trueExpression"),
           statement_expr (field w "falseExpression"), mk_str "t_bool"]
    | k =>
        if List.exists (fn n => n = k)
             ["Identifier", "ElementaryTypeNameExpression", "NewExpression"] orelse
           (k = "FunctionCall" andalso
            String.isPrefix "t_magic_meta_type_" (raw_type_id w))
        then con "SrcLiteral" [info w, con "BoolLiteral" [], mk_str "false", mk_str "t_bool"]
        else expr w)) w
  end

fun optional_expr v k =
  mk_opt expr_ty (Option.map expr (optional_field v k))

(* Statements *)

(* An inline assembly block's code, and the Solidity variables it names. The
 * compiler lists each use of one in externalReferences, by the source range
 * of the identifier naming it, so the name comes from the identifier at that
 * range.
 *)
fun yul_identifiers v =
  case v of
    JSON.OBJECT fields =>
      (if node_type v = "YulIdentifier" handle _ => false then
         [(string_field v "src", string_field v "name")]
       else []) @ List.concat (map (yul_identifiers o #2) fields)
  | JSON.ARRAY vs => List.concat (map yul_identifiers vs)
  | _ => []

val assembly_reference_ty = import_type "src_assembly_reference"

(* Every Yul node the semantics does not read is a line of the block's
 * reason, and so is a reference it does not. *)
fun inline_assembly v =
  let
    val ast = field v "AST"
    val (code, yul_failures) =
      (SOME (yulImportLib.import_code ast), [])
      handle yulImportLib.ImportError msg =>
               (NONE, map (fn l => describe v ^ ": " ^ l)
                        (String.fields (fn c => c = #"\n") msg))
           | yulImportLib.MalformedInput msg =>
               raise MalformedInput (describe v ^ ": " ^ msg)
    val names = yul_identifiers ast
    fun reference r =
      let
        val decl = int_field r "declaration"
        val src = string_field r "src"
        val name =
          case List.find (fn (s, _) => s = src) names of
            SOME (_, n) => n
          | NONE => fail (describe v ^ ": no identifier at " ^ src)
        val kind =
          case optional_field r "suffix" of
            NONE =>
              if is_library_declaration decl then
                fail (describe v ^ ": bare library reference in inline assembly")
              else "SrcAssemblyValue"
          | SOME (JSON.STRING "slot") => "SrcAssemblySlot"
          | SOME (JSON.STRING "offset") => "SrcAssemblyOffset"
          | SOME (JSON.STRING "length") => "SrcAssemblyLength"
          | SOME (JSON.STRING "address") => "SrcAssemblyFunctionAddress"
          | SOME (JSON.STRING "selector") => "SrcAssemblyFunctionSelector"
          | SOME _ => fail (describe v ^ ": unsupported reference " ^ name)
      in
        (name, con kind [mk_num decl])
      end
    (* one entry per name, however often the code uses it *)
    fun add (name, r) refs =
      case List.find (fn (n, _) => n = name) refs of
        NONE => refs @ [(name, r)]
      | SOME (_, r') =>
          if aconv r r' then refs
          else fail (describe v ^ ": " ^ name ^ " names two declarations")
    (* each reference is read whatever the others' blockers, a reason once
     * however often the code repeats it *)
    val (refs, reference_failures) =
      foldl (fn (r, (refs, fs)) =>
               (add (reference r) refs, fs)
               handle ImportError msg =>
                 (refs, if List.exists (fn f => f = msg) fs then fs else fs @ [msg]))
        ([], []) (JSONUtil.arrayMap I (field v "externalReferences"))
    val failures = yul_failures @ reference_failures
  in
    case (code, failures) of
      (SOME code, []) =>
        con "SrcInlineAssembly"
          [info v, code,
           listSyntax.mk_list
             (map (fn (n, r) => pairSyntax.mk_pair (mk_str n, r)) refs,
              pairSyntax.mk_prod (stringSyntax.string_ty, assembly_reference_ty))]
    | _ => fail (String.concatWith "\n" failures)
  end

fun stmt v = guarded (fn st => [StmtChild st]) unsupported_stmt (fn v => within v (fn v =>
  case node_type v of
    "Block" => con "SrcBlock" [info v, stmts (field v "statements")]
  | "UncheckedBlock" =>
      con "SrcUncheckedBlock" [info v, stmts (field v "statements")]
  | "ExpressionStatement" =>
      con "SrcExpressionStatement" [info v, statement_expr (field v "expression")]
  | "VariableDeclarationStatement" =>
      con "SrcVariableDeclarationStatement"
        [info v,
         listSyntax.mk_list
           (JSONUtil.arrayMap
              (fn JSON.NULL => optionSyntax.mk_none numSyntax.num
                | i => optionSyntax.mk_some (mk_num (JSONUtil.asIntInf i)))
              (field v "assignments"),
            optionSyntax.mk_option numSyntax.num),
         listSyntax.mk_list
           (JSONUtil.arrayMap
              (fn JSON.NULL => optionSyntax.mk_none variable_ty
                | d => optionSyntax.mk_some (variable d))
              (field v "declarations"),
            optionSyntax.mk_option variable_ty),
         optional_expr v "initialValue"]
  | "IfStatement" =>
      con "SrcIfStatement"
        [info v, expr (field v "condition"), stmt (field v "trueBody"),
         optional_stmt v "falseBody"]
  | "WhileStatement" =>
      con "SrcWhileStatement"
        [info v, expr (field v "condition"), stmt (field v "body")]
  | "DoWhileStatement" =>
      con "SrcDoWhileStatement"
        [info v, stmt (field v "body"), expr (field v "condition")]
  | "ForStatement" =>
      con "SrcForStatement"
        [info v, optional_stmt v "initializationExpression",
         optional_expr v "condition", optional_stmt v "loopExpression",
         stmt (field v "body")]
  | "InlineAssembly" => inline_assembly v
  | "TryStatement" =>
      let
        val call = field v "externalCall"
        val clauses = JSONUtil.arrayMap I (field v "clauses")
        val args = case optional_field call "arguments" of
                     SOME args => JSONUtil.arrayMap expr args
                   | NONE => []
        (* each part is imported whatever the others' blockers, and the
         * checks on the clauses come after *)
        fun attempt f = (SOME (f ()), []) handle ImportError msg => (NONE, [msg])
        val (try_call, kind_failure) = attempt (fn () =>
          require call
            (node_type call = "FunctionCall" andalso
             string_field call "kind" = "functionCall" andalso bool_field call "tryCall")
            "try supports only external function calls")
        val (imported, call_failure) =
          if isSome try_call
          then attempt (fn () =>
            let val callee = unparenthesized (field call "expression") in
              if node_type (options_target callee) = "NewExpression"
              then creation_call call callee args
              else if is_external_library_call callee
              then library_call call callee args
              else if not (is_external_member (unparenthesized (options_target callee))) andalso
                      has_external_function_type (unparenthesized (options_target callee))
              then function_value_call call callee args
              else external_call call callee args
            end)
          else (NONE, [])
        fun clause_parameters c =
          case optional_field c "parameters" of
            SOME ps => JSONUtil.arrayMap variable (field ps "parameters")
          | NONE => []
        val parameters = map (fn c => attempt (fn () => clause_parameters c)) clauses
        val blocks = map (fn c => stmt (field c "block")) clauses
        val (_, clause_failure) = attempt (fn () =>
          (require v (length clauses >= 2 andalso length clauses <= 4)
             "try requires one to three catch clauses";
           require v (string_field (hd clauses) "errorName" = "")
             "success clause has an error name";
           require v (length (Lib.mk_set (map (fn c => string_field c "errorName") (tl clauses))) =
                      length clauses - 1)
             "duplicate catch clauses"))
        fun catch_clause (c, ((ps, _), block)) =
          attempt (fn () =>
            let
              val name = string_field c "errorName"
              val kind = case name of
                  "Error" => "ErrorCatch"
                | "Panic" => "PanicCatch"
                | "" => "GenericCatch"
                | _ => fail (describe c ^ ": unknown catch name " ^ name)
              val vars = case ps of SOME vs => vs | NONE => []
              val expected = case name of "Error" => "t_string_memory_ptr"
                           | "Panic" => "t_uint256" | _ => "t_bytes_memory_ptr"
              val json_ps = case optional_field c "parameters" of
                  SOME ps => JSONUtil.arrayMap I (field ps "parameters")
                | NONE => []
              val () = require c
                (not (isSome ps) orelse (name = "" andalso null vars) orelse
                 (length vars = 1 andalso length json_ps = 1 andalso
                  raw_type_id (hd json_ps) = expected))
                (if name = "Error" then "Error catch requires one string memory parameter"
                 else if name = "Panic" then "Panic catch requires one uint256 parameter"
                 else "generic catch requires zero parameters or one bytes memory parameter")
            in
              (name = "", con "SrcCatchClause"
                [info c, prim_mk_const {Thy = "solidityCore", Name = kind},
                 listSyntax.mk_list (vars, variable_ty), block])
            end)
        val catches = if null clauses then [] else
          ListPair.map catch_clause
            (tl clauses, ListPair.zip (tl parameters, tl blocks))
        val failures = kind_failure @ call_failure @
          List.concat (map #2 parameters) @ clause_failure @ List.concat (map #2 catches)
      in
        case (failures, imported, parameters, blocks, clauses) of
          ([], SOME imported, (SOME returns, _) :: _, ok_block :: _, ok :: _) =>
            let
              val cs = map (valOf o #1) catches
              val ordered = List.filter (not o #1) cs @ List.filter #1 cs
            in
              con "SrcTryStatement"
                [info v, imported, info ok, listSyntax.mk_list (returns, variable_ty),
                 ok_block, listSyntax.mk_list (map #2 ordered, import_type "src_catch")]
            end
        | _ => fail (String.concatWith "\n" failures)
      end
  | "Break" => con "SrcBreak" [info v]
  | "Continue" => con "SrcContinue" [info v]
  | "Return" =>
      (* a return in a modifier has no return parameters *)
      con "SrcReturn"
        [info v,
         mk_num (case optional_field v "functionReturnParameters" of
                   SOME x => JSONUtil.asIntInf x
                 | NONE =>
                     if !in_modifier then 0
                     else fail (describe v ^ ": return without return parameters outside a modifier")),
         optional_expr v "expression"]
  | "PlaceholderStatement" => con "SrcPlaceholder" [info v]
  | "EmitStatement" =>
      let val call = field v "eventCall" in
        within call (fn call =>
          let
            val args = JSONUtil.arrayMap expr (field call "arguments")
            val ev = int_field (field call "expression") "referencedDeclaration"
          in
            within (field call "expression") (fn e =>
              require e (node_type e = "Identifier" orelse
                         (node_type e = "MemberAccess" andalso
                          unevaluated_receiver (field e "expression")))
                "unsupported event name");
            con "SrcEmit"
              [info v, mk_num ev, listSyntax.mk_list (args, expr_ty),
               argument_order call ev 0]
          end)
      end
  | "RevertStatement" =>
      let val call = field v "errorCall" in
        within call (fn call =>
          let
            val args = JSONUtil.arrayMap expr (field call "arguments")
            val err = int_field (field call "expression") "referencedDeclaration"
          in
            (* E, or a qualified I.E, which names a declaration only *)
            within (field call "expression") (fn e =>
              require e (node_type e = "Identifier" orelse
                         node_type e = "MemberAccess")
                "unsupported error name");
            con "SrcRevertError"
              [info v, error_declaration call err, listSyntax.mk_list (args, expr_ty),
               argument_order call err 0]
          end)
      end
  | other => fail (describe v ^ ": unsupported statement " ^ other))) v
and stmts v = listSyntax.mk_list (JSONUtil.arrayMap stmt v, stmt_ty)
and optional_stmt v k = mk_opt stmt_ty (Option.map stmt (optional_field v k))

(* Functions, contracts and source units *)

(* The declarations a function overrides: those it names, and those they
 * override in turn, so that a call naming a declaration without a body
 * reaches the function implementing it however many declarations lie
 * between them. *)
fun overridden v =
  let
    fun direct d =
      case optional_field d "baseFunctions" of
        SOME ids => JSONUtil.arrayMap JSONUtil.asIntInf ids
      | NONE => []
    fun close [] = []
      | close (id :: ids) = id :: close (direct (function_declaration v id) @ ids)
  in
    close (direct v)
  end

(* The modifiers whose bodies have blockers, with those, which make a
 * function invoking one unsupported. *)
val failed_modifiers : (IntInf.int * string list) list ref = ref []

(* A function is imported whole: header, modifier invocations and body, with
 * placeholders for what the importer cannot represent. One with blockers, or
 * invoking a modifier with some, is unsupported, with the blockers as its
 * reason: it keeps its place, so that calls, overrides and super calls
 * resolve to it. Blockers in its header reject the unit too, and so does a
 * header the importer cannot represent at all. A fallback with parameters or
 * returns is unsupported likewise: the core's fallback takes neither. *)
fun function modifier_target function_statics v = within v (fn v =>
  let
    val ((params_id, params, returns_id, returns), header) = with_blockers (fn () =>
      let
        val (params_id, params) = binding_parameters (field v "parameters")
        val (returns_id, returns) = binding_parameters (field v "returnParameters")
      in
        (params_id, params, returns_id, returns)
      end)
    (* the modifier invocations; base constructor arguments are imported with
     * the contract *)
    fun invocation m = within m (fn m =>
      if string_field m "kind" = "baseConstructorSpecifier" then NONE
      else
        let
          val () = require m (string_field m "kind" = "modifierInvocation")
                     ("unsupported modifier invocation kind " ^ string_field m "kind")
          val id = modifier_target (field m "modifierName")
          val args = case optional_field m "arguments" of
                       SOME args => JSONUtil.arrayMap expr args
                     | NONE => []
        in
          case List.find (fn (i, _) => i = id) (!failed_modifiers) of
            SOME (_, lines) => blockers := !blockers @ lines
          | NONE => ();
          SOME (pairSyntax.mk_pair (mk_num id, listSyntax.mk_list (args, expr_ty)))
        end)
    val ((modifiers, body), lines) = with_blockers (fn () =>
      (List.mapPartial I (keep_all invocation (JSONUtil.arrayMap I (field v "modifiers"))),
       stmt (field v "body")))
    val () = blockers := !blockers @ header
    val reasons = distinct_blockers (header @ lines)
  in
    (expect v "FunctionDefinition";
    record "src_function"
      [("fn_info", info v), ("fn_name", mk_str (string_field v "name")),
       ("fn_scope", mk_num (int_field v "scope")),
       ("fn_kind", decode v "function kind" function_kinds (string_field v "kind")),
       ("fn_visibility", decode v "visibility" visibilities (string_field v "visibility")),
       ("fn_mutability", decode v "state mutability" mutabilities (string_field v "stateMutability")),
       ("fn_selector",
        mk_opt (listSyntax.mk_list_type (wordsSyntax.mk_int_word_type 8))
          (Option.map (mk_bytes v o JSONUtil.asString)
             (optional_field v "functionSelector"))),
       ("fn_base_functions",
        listSyntax.mk_list (map mk_num (overridden v), numSyntax.num)),
       ("fn_parameters_id", params_id), ("fn_parameters", params),
       ("fn_returns_id", returns_id), ("fn_returns", returns),
       ("fn_modifiers", listSyntax.mk_list
          (modifiers, pairSyntax.mk_prod
                        (numSyntax.num, listSyntax.mk_list_type expr_ty))),
       ("fn_static_calls", listSyntax.mk_list
          (map mk_num (function_statics v), numSyntax.num)),
       ("fn_body", body),
       ("fn_unsupported",
        mk_opt stringSyntax.string_ty
          (if null reasons then NONE
           else SOME (mk_str (String.concatWith "\n" reasons))))])
    (* a function that cannot be represented is left out, with its blockers *)
    handle ImportError msg => (blockers := !blockers @ lines; raise ImportError msg)
  end)

(* Only invoked implementations are imported. A failed body makes the
 * functions invoking it unsupported; parameter blockers reject the unit. *)
fun modifier scope v = within v (fn v =>
  let
    val (params_id, params) = binding_parameters (field v "parameters")
    val () = expect v "ModifierDefinition"
    val (body, lines) = with_blockers (fn () =>
      (in_modifier := true;
       (case optional_field v "body" of
          SOME b => stmt b
        | NONE => unsupported_stmt v (note v "modifier without a body") [])
       before in_modifier := false)
      handle e => (in_modifier := false; raise e))
    val () =
      if null lines then ()
      else failed_modifiers := !failed_modifiers @ [(int_field v "id", lines)]
  in
    record "src_modifier"
      [("modifier_info", info v), ("modifier_scope", mk_num scope),
       ("modifier_parameters_id", params_id),
       ("modifier_parameters", params),
       ("modifier_body", body)]
  end)

fun event v = within v (fn v =>
  (expect v "EventDefinition";
   record "src_event"
     [("event_info", info v),
      ("event_anonymous", mk_bool (bool_field v "anonymous")),
      ("event_selector", mk_bytes v (string_field v "eventSelector")),
      ("event_parameters", listSyntax.mk_list
         (JSONUtil.arrayMap
            (fn p => pairSyntax.mk_pair (raw_variable p, mk_bool (bool_field p "indexed")))
            (field (field v "parameters") "parameters"),
          pairSyntax.mk_prod (variable_ty, bool)))]))

(* An entry of a contract's storageLayout. *)
fun storage_entry backend v = within v (fn v =>
  record "src_storage_entry"
    [("storage_id", mk_num (int_field v "astId")),
     ("storage_backend", prim_mk_const {Thy = "solidityCore", Name = backend}),
     ("storage_slot",
      case IntInf.fromString (string_field v "slot") of
        SOME i => mk_num i
      | NONE => fail "malformed storage slot"),
     ("storage_offset", mk_num (int_field v "offset")),
     ("storage_type_id", mk_str (normalize_type_id (string_field v "type")))])

fun struct_declaration types v = within v (fn v =>
  let
    val () = expect v "StructDefinition"
    val members = JSONUtil.arrayMap raw_variable (field v "members")
    val key = "t_struct(" ^ string_field v "name" ^ ")" ^
              IntInf.toString (int_field v "id") ^ "_storage"
    val layout =
      case (case types of JSON.NULL => NONE | _ => JSONUtil.findField types key) of
        NONE => NONE
      | SOME desc =>
          (require v (string_field desc "encoding" = "inplace")
             "struct layout encoding must be inplace";
           SOME (pairSyntax.mk_pair
             (case IntInf.fromString (string_field desc "numberOfBytes") of
                SOME bytes => mk_num bytes
              | NONE => fail "malformed struct layout size",
              listSyntax.mk_list
                (JSONUtil.arrayMap (storage_entry "PersistentStorage") (field desc "members"),
                 storage_entry_ty))))
  in
    record "src_struct"
      [("struct_info", info v),
       ("struct_scope", mk_num (int_field v "scope")),
       ("struct_members", listSyntax.mk_list (members, variable_ty)),
       ("struct_layout", mk_opt
         (pairSyntax.mk_prod (numSyntax.num, listSyntax.mk_list_type storage_entry_ty))
         layout)]
  end)

(* The super.f member accesses within a JSON value. *)
fun super_members (v as JSON.OBJECT fields) =
      if is_selector v then
        (case selector_operand v of
           SOME x => super_members x
         | NONE => [])
      else
        (if List.exists (fn (k, _) => k = "nodeType") fields andalso
            is_super_member v then [v] else []) @
        List.concat (map (super_members o #2) fields)
  | super_members (JSON.ARRAY vs) = List.concat (map super_members vs)
  | super_members _ = []

(* Implementations named by Base.f and super.f, called or as a value. A
 * declared selector names none and evaluates only its receiver, as
 * in declaration_references. *)
fun static_references (v as JSON.OBJECT fields) =
      if is_selector v then
        case selector_operand v of
          SOME x => static_references x
        | NONE => []
      else
        (if JSONUtil.testField "nodeType"
              (fn JSON.STRING s => s = "MemberAccess" | _ => false) v andalso
            is_static_function v
         then (case static_function v of SOME id => [id] | NONE => [])
         else []) @
        List.concat (map (static_references o #2) fields)
  | static_references (JSON.ARRAY vs) = List.concat (map static_references vs)
  | static_references _ = []

fun is_using_directive v =
  JSONUtil.testField "nodeType" (fn JSON.STRING s => s = "UsingForDirective" | _ => false) v

(* The declarations the nodes of v refer to; when internal, without the
 * callee of a delegate call, which runs as the linked library's code. *)
fun declaration_references internal (v as JSON.OBJECT fields) =
      (* A function value is evaluated to read its selector. A declared
       * selector comes from the declaration and only evaluates its receiver. *)
      if is_selector v then
        case selector_operand v of
          SOME x => declaration_references internal x
        | NONE => []
      else if is_using_directive v then [] else
      let val delegated = internal andalso is_delegate_call_reference v in
        List.concat
          (map (fn ("referencedDeclaration", JSON.INT i) => if delegated then [] else [i]
                 (* an inline assembly block's reference *)
                 | ("declaration", JSON.INT i) => [i]
                 | ("function", JSON.INT i) => [i]
                 | (_, w) => declaration_references internal w) fields)
      end
  | declaration_references internal (JSON.ARRAY vs) =
      List.concat (map (declaration_references internal) vs)
  | declaration_references _ _ = []

fun references v = declaration_references false v
fun internal_references v = declaration_references true v

(* A contract's constant with its value. *)
fun constant_declaration v = within v (fn v =>
  let
    val () = expect v "VariableDeclaration"
    val () = require v (bool_field v "constant")
               "expected a constant"
    val imported = variable_record type_name v
    val value = expr (field v "value")
  in
    recover v (fn () =>
      (require v (not (isSome (optional_field v "overrides")) orelse
                  bool_field v "stateVariable" andalso
                  string_field v "visibility" = "public")
         "only public state variables can override functions"));
    pairSyntax.mk_pair (imported, value)
  end)

fun struct_member_blockers s tm =
  let
    val members =
      case Lib.assoc1 "struct_members" (#2 (TypeBase.dest_record tm)) of
        SOME (_, ms) => #1 (listSyntax.dest_list ms)
      | NONE => raise Fail "a struct record without members"
    val field_type =
      prim_mk_const {Thy = "solidityImport", Name = "field_variable_type"}
    fun representable m =
      optionSyntax.is_some (rhs (concl (cv_transLib.cv_eval (mk_comb (field_type, m)))))
  in
    List.mapPartial (fn (member, tm) =>
      if representable tm then NONE
      else SOME (describe member ^ ": unsupported struct field type"))
      (ListPair.zip (JSONUtil.arrayMap I (field s "members"), members))
  end

(* The structs the type names within v name. *)
fun struct_references (v as JSON.OBJECT fields) =
      if JSONUtil.testField "nodeType"
           (fn JSON.STRING s => s = "UserDefinedTypeName" | _ => false) v andalso
         String.isPrefix "t_struct$_" (raw_type_id v)
      then [int_field v "referencedDeclaration"]
      else List.concat (map (struct_references o #2) fields)
  | struct_references (JSON.ARRAY vs) = List.concat (map struct_references vs)
  | struct_references _ = []

(* Whether every struct a type name within v names is among the structs. *)
fun structs_present structs v =
  List.all (fn i => List.exists (fn (s, _) => int_field s "id" = i) structs)
    (struct_references v)

fun dropped_struct_blockers [] v = []
  | dropped_struct_blockers dropped v =
      let
        fun visit (id, (seen, lines)) =
          if mem id seen then (seen, lines)
          else case Lib.assoc1 id dropped of
                 NONE => (seen, lines)
               | SOME (_, (own, references)) =>
                   List.foldl visit (id :: seen, List.revAppend (own, lines)) references
        val (_, lines) = List.foldl visit ([], []) (struct_references v)
      in
        distinct_blockers (rev lines)
      end

(* Retain the dependency edges of pruned structs so a binding can find
 * the original member blocker through any number of pruned layouts. *)
fun importable_structs types ss =
  let
    fun import (s, (kept, dropped)) =
      let
        val (tm, lines) = with_blockers (fn () => keep (struct_declaration types) s)
        val lines = case (tm, lines) of
          (SOME t, []) => struct_member_blockers s t
        | _ => lines
      in
        case (tm, lines) of
          (SOME t, []) => ((s, t) :: kept, dropped)
        | _ => (kept, (s, lines) :: dropped)
      end
    fun close (kept, dropped) =
      let
        val (retained, removed) =
          List.partition (fn (s, _) => structs_present kept (field s "members")) kept
      in
        if null removed then (kept, dropped)
        else close (retained, map (fn (s, _) => (s, [])) removed @ dropped)
      end
    val (kept, dropped) = close (foldr import ([], []) ss)
  in
    (kept, map (fn (s, lines) =>
      (int_field s "id", (lines, struct_references (field s "members")))) dropped)
  end

(* A deployable contract, flattened along its linearization (most derived
 * first), whose contracts declared lists by id: the implemented functions of
 * its bases, most derived first, their events and structs, their state
 * variables base first, the order of the storage layout, their immutables,
 * the initializers of both in declaration order, base first, their constants
 * with their values, and the base
 * constructor arguments each base gives, most derived base first. The
 * file-level structs it refers to come first, and the layout also describes
 * those referenced by its state variables. The library functions and
 * constants it refers to, also through each other, come with it, the
 * constants after its own.
 *)
fun contract external_structs contracts declared v = within v (fn v =>
  (let
    val name = string_field v "name"
    val linearization =
      JSONUtil.arrayMap JSONUtil.asIntInf (field v "linearizedBaseContracts")
    val () =
      recover v (fn () =>
        require v (case linearization of
                     id :: _ => id = int_field v "id"
                   | [] => false)
          "the linearization does not start with the contract itself")
    val bases =
      map (fn id =>
             case List.find (fn (i, _) => i = id) declared of
               SOME (_, c) => c
             | NONE => fail (describe v ^ ": base contract " ^
                             IntInf.toString id ^ " is not in the compilation"))
        linearization
    val is_library = string_field v "contractKind" = "library"
    fun nodes c = JSONUtil.arrayMap I (field c "nodes")
    val other_library_members =
      if is_library then
        let val ids = map (fn m => int_field m "id") (nodes v)
        in List.filter (fn (id, _) => not (List.exists (fn i => i = id) ids))
             (!library_members)
        end
      else !library_members
    fun members_of ty cs =
      List.concat
        (map (fn c => List.filter (fn m => node_type m = ty) (nodes c)) cs)
    (* The base constructor arguments base x gives: those of its inheritance
     * specifiers and its constructor's base constructor specifiers, in the
     * order of x's own linearization. *)
    fun base_argument_groups x =
      let
        val specifiers =
          map (fn b => (field b "baseName", optional_field b "arguments"))
            (JSONUtil.arrayMap I (field x "baseContracts")) @
          List.concat
            (map (fn f =>
                    if string_field f "kind" = "constructor" then
                      List.mapPartial
                        (fn m => if string_field m "kind" = "baseConstructorSpecifier"
                                 then SOME (field m "modifierName", optional_field m "arguments")
                                 else NONE)
                        (JSONUtil.arrayMap I (field f "modifiers"))
                    else [])
               (members_of "FunctionDefinition" [x]))
        val given =
          List.mapPartial
            (fn (n, SOME args) => SOME (int_field n "referencedDeclaration", args)
              | (_, NONE) => NONE)
            specifiers
      in
        List.mapPartial
          (fn b => case List.find (fn (i, _) => i = b) given of
                   SOME (_, args) => SOME (int_field x "id", b, args)
                   | NONE => NONE)
          (JSONUtil.arrayMap JSONUtil.asIntInf (field x "linearizedBaseContracts"))
      end
    val base_args = List.concat (map base_argument_groups bases)
    val initializers =
      List.mapPartial
        (fn d => if bool_field d "constant" then NONE else
                   Option.map (fn e => (d, e)) (optional_field d "value"))
        (members_of "VariableDeclaration" (rev bases))
    (* A getter can replace only external functions, so no internal or super
     * call can reach the replaced implementation. *)
    val getter_overrides =
      List.concat
        (map (fn d =>
                if string_field d "visibility" <> "public" then [] else
                let val ids = overridden d in
                  List.app (fn id =>
                    require d (string_field (function_declaration d id) "visibility" = "external")
                      "a getter can only override external functions") ids;
                  ids
                end)
          (members_of "VariableDeclaration" bases))
    val functions =
      List.filter (fn f => not (List.exists (fn id => id = int_field f "id") getter_overrides))
        (members_of "FunctionDefinition" bases)
    val overriders = List.concat (map overridden functions)
    fun same_id f g = int_field f "id" = int_field g "id"
    fun is_overridden f = List.exists (fn i => i = int_field f "id") overriders
    fun parameter_types f =
      JSONUtil.arrayMap
        (fn p => string_field (field p "typeDescriptions") "typeIdentifier")
        (field (field f "parameters") "parameters")
    fun later_bases id [] = []
      | later_bases id (c :: cs) =
          if int_field c "id" = id then cs else later_bases id cs
    (* Start after the lexical owner, including for modifier and creation code. *)
    fun super_targets base =
      let
        val later = map (fn c => int_field c "id") (later_bases (int_field base "id") bases)
        val candidates =
          List.filter (fn f => List.exists (fn id => id = int_field f "scope") later andalso
                               bool_field f "implemented" andalso
                               string_field f "kind" = "function") functions
        fun target m =
          let
            val d = function_declaration m (int_field m "referencedDeclaration")
            val name = string_field d "name"
            val params = parameter_types d
          in
            Option.map (fn g => (int_field m "id", int_field g "id"))
              (List.find (fn g => string_field g "name" = name andalso
                                  parameter_types g = params) candidates)
          end
      in
        List.mapPartial target (super_members base)
      end
    val () = super_functions := List.concat (map super_targets bases)
    val modifier_definitions = members_of "ModifierDefinition" bases
    fun modifier_scope m =
      case List.find (fn (_, c) => List.exists (same_id m) (nodes c)) declared of
        SOME (scope, _) => scope
      | NONE => fail (describe m ^ ": modifier has no declaring contract")
    fun overridden_modifiers m =
      case optional_field m "baseModifiers" of
        NONE => []
      | SOME ids =>
          List.concat (map (fn id =>
            id :: (case List.find (fn d => int_field d "id" = id) modifier_definitions of
                     SOME d => overridden_modifiers d
                   | NONE => []))
            (JSONUtil.arrayMap JSONUtil.asIntInf ids))
    val modifier_targets =
      List.concat (map (fn m =>
        map (fn id => (id, int_field m "id"))
          (int_field m "id" :: overridden_modifiers m)) modifier_definitions)
    fun modifier_target m =
      let val id = int_field m "referencedDeclaration" in
        if String.isSubstring "." (string_field m "name") then id
        else case List.find (fn (i, _) => i = id) modifier_targets of
               SOME (_, target) => target
             | NONE => id
      end
    fun invoked_modifiers f =
      List.mapPartial
        (fn i => case optional_field i "kind" of
                   SOME (JSON.STRING "modifierInvocation") =>
                     let val id = modifier_target (field i "modifierName") in
                       List.find (fn m => int_field m "id" = id) modifier_definitions
                     end
                 | _ => NONE)
        (JSONUtil.arrayMap I (field f "modifiers"))
    fun function_statics f =
      static_references f @ List.concat (map static_references (invoked_modifiers f))
    val root_statics =
      List.concat (map static_references
        (List.concat (map (fn c =>
           List.filter (fn m => node_type m <> "FunctionDefinition" andalso
                               node_type m <> "ModifierDefinition") (nodes c) @
           JSONUtil.arrayMap I (field c "baseContracts")) bases)))
    fun static_targets ids =
      List.filter (fn f => List.exists (fn id => id = int_field f "id") ids) functions
    fun close live [] = live
      | close live (f :: fs) =
          let
            val new = List.foldl
                        (fn (g, acc) =>
                           if List.exists (same_id g) (live @ acc) then acc else acc @ [g])
                        [] (static_targets (function_statics f))
          in close (live @ new) (fs @ new) end
    val live =
      let val start = List.filter (not o is_overridden) functions @ static_targets root_statics
      in close start start end
    val invoked =
      List.concat
        (map (fn f => List.mapPartial
                        (fn i => case optional_field i "kind" of
                                   SOME (JSON.STRING "modifierInvocation") =>
                                     SOME (modifier_target (field i "modifierName"))
                                 | _ => NONE)
                        (JSONUtil.arrayMap I (field f "modifiers")))
           live)
    fun reachable n =
      case node_type n of
        "FunctionDefinition" => List.exists (same_id n) live
      | "ModifierDefinition" =>
          List.exists (fn i => i = int_field n "id") invoked
      | _ => true
    val reachable_bases =
      map (fn JSON.OBJECT kvs =>
                JSON.OBJECT
                  (map (fn ("nodes", JSON.ARRAY ns) =>
                             ("nodes", JSON.ARRAY (List.filter reachable ns))
                         | kv => kv) kvs)
            | c => c) bases
    (* The library members those bases refer to, also through other library
     * members. A public library function is a member when called
     * internally, as from its own library; a delegate call runs it as the
     * linked library's code. *)
    fun reached picked =
      let
        val ids = List.concat (map internal_references (reachable_bases @ picked))
        val picked' =
          map #2 (List.filter (fn (i, m) => List.exists (fn j => j = i) ids andalso
                      (node_type m <> "FunctionDefinition" orelse
                       string_field m "visibility" <> "external"))
                    other_library_members)
      in
        if length picked' = length picked then picked else reached picked'
      end
    val used_members = reached []
    val library_functions =
      List.filter (fn m => node_type m = "FunctionDefinition") used_members
    val () =
      List.app (fn m => recover m (fn () => within m (fn m =>
        case node_type m of
          "FunctionDefinition" =>
            require m (string_field m "visibility" <> "external")
              "external library functions are called only through delegate calls"
        | "VariableDeclaration" =>
            require m (bool_field m "constant")
              "library variables are not supported"
        | "ModifierDefinition" => ()
        | "ErrorDefinition" => ()
        | "EventDefinition" => ()
        | "EnumDefinition" => ()
        | "StructDefinition" => ()
        | "UserDefinedValueTypeDefinition" => ()
        | other => fail (describe m ^ ": unsupported library member " ^ other))))
        used_members
    val () =
      List.app (fn (l, d) =>
                  if List.exists (fn f => int_field f "scope" = l) library_functions
                  then recover d (fn () => check_using d)
                  else ())
        (!library_directives)
    (* The file-level structs and those of libraries, interfaces and other
     * contracts that the bases and library members refer to, also through
     * other structs. A struct's scope joins the libraries, so the source
     * check admits it. *)
    val library_structs =
      List.filter (fn m => node_type m = "StructDefinition")
        (map #2 other_library_members) @
      List.concat
        (map (fn (_, c) =>
                if string_field c "contractKind" = "library" orelse
                   List.exists (fn b => int_field b "id" = int_field c "id") bases
                then []
                else List.filter (fn m => node_type m = "StructDefinition") (nodes c))
           declared)
    (* The signatures of the functions, events and errors of other contracts
     * that the code names: a struct may appear only in a call's parameter
     * or return types. *)
    val named = List.concat (map references (bases @ used_members))
    val constructor_ids =
      List.concat (List.mapPartial (fn (id, c) =>
        if List.exists (fn i => i = id) named then
          SOME (List.concat (List.mapPartial (fn f =>
            if node_type f = "FunctionDefinition" andalso
               string_field f "kind" = "constructor"
            then SOME (references (field f "parameters")) else NONE) (nodes c)))
        else NONE) declared)
    val signature_ids = constructor_ids @
      List.concat (List.mapPartial
        (fn (id, d) =>
           if List.exists (fn i => i = id) named andalso
              List.exists (fn k => k = node_type d)
                ["FunctionDefinition", "EventDefinition", "ErrorDefinition", "VariableDeclaration"]
           then SOME (if node_type d = "VariableDeclaration" then references (field d "typeName")
                      else references (field d "parameters") @
                      (case optional_field d "returnParameters" of
                         SOME r => references r
                       | NONE => []))
           else NONE)
        (!selector_declarations))
    fun used picked =
      let
        val ids = signature_ids @ List.concat (map references (bases @ used_members @ picked))
        val picked' =
          List.filter (fn s => List.exists (fn i => i = int_field s "id") ids)
            (external_structs @ library_structs)
      in
        if length picked' = length picked then picked else used picked'
      end
    val used_structs = used []
    val libraries =
      List.foldr (fn (m, ls) =>
                    if List.exists (fn l => l = int_field m "scope") ls then ls
                    else int_field m "scope" :: ls)
        [] (List.filter (fn m => node_type m = "FunctionDefinition" orelse
                                 node_type m = "VariableDeclaration") used_members @
            List.filter (fn s => List.exists (fn l => int_field l "id" = int_field s "id")
                                   library_structs) used_structs)
    val () =
      List.app (fn c => within c (fn c =>
        (recover c (fn () =>
           require c (string_field c "contractKind" = "contract" orelse
                      string_field c "contractKind" = "interface" orelse
                      (is_library andalso same_id c v))
             ("unsupported contract kind " ^ string_field c "contractKind"));
         List.app (fn m => recover m (fn () => within m (fn m =>
                    (require m (node_type m = "FunctionDefinition" orelse
                                node_type m = "VariableDeclaration" orelse
                                node_type m = "StructDefinition" orelse
                                node_type m = "UserDefinedValueTypeDefinition" orelse
                                node_type m = "EnumDefinition" orelse
                                node_type m = "EventDefinition" orelse
                                node_type m = "ErrorDefinition" orelse
                                node_type m = "ModifierDefinition" orelse
                                node_type m = "UsingForDirective")
                       "unsupported contract member";
                     if node_type m = "UsingForDirective" then check_using m
                     else ()))))
           (nodes c))))
        bases
    val layout =
      JSONUtil.get (contracts,
        [JSONUtil.SEL name, JSONUtil.SEL "storageLayout"])
    val variables = members_of "VariableDeclaration" (rev bases)
    (* The state variables and immutables, in declaration order, base first. *)
    val assigned =
      List.filter (fn d => not (bool_field d "constant")) variables
    fun immutable d = string_field d "mutability" = "immutable"
    val state_variables = List.filter (not o immutable) assigned
    val transient_layout = JSONUtil.get (contracts,
      [JSONUtil.SEL name, JSONUtil.SEL "transientStorageLayout"])
    (* Interleave the two layouts without repairing reordered or extra entries:
     * the formal layout check must still reject malformed metadata. *)
    fun merge_layout [] persistent transient =
          map (fn e => ("PersistentStorage", e)) persistent @
          map (fn e => ("TransientStorage", e)) transient
      | merge_layout (d :: ds) persistent transient =
          case (string_field d "storageLocation" = "transient", persistent, transient) of
            (true, _, e :: es) => ("TransientStorage", e) :: merge_layout ds persistent es
          | (false, e :: es, _) => ("PersistentStorage", e) :: merge_layout ds es transient
          | _ => merge_layout ds persistent transient
    val ordered_entries = merge_layout state_variables
      (JSONUtil.arrayMap I (field layout "storage"))
      (JSONUtil.arrayMap I (field transient_layout "storage"))
    val candidate_structs = used_structs @ members_of "StructDefinition" (rev bases)
    val (structs, dropped) = importable_structs (field layout "types") candidate_structs
    val () = struct_binding_blockers := dropped_struct_blockers dropped
    val imported_state_variables =
      keep_all (fn d =>
        let
          val ty = field d "typeName"
          val () = recover d (fn () =>
            require d (not (null ((!struct_binding_blockers) ty)) orelse structs_present structs ty)
              "state variable of a struct the core cannot hold")
        in
          declaration binding_type_name true d
        end) state_variables
    val inherited_events = members_of "EventDefinition" bases
    val event_ids = List.concat (map references (reachable_bases @ used_members))
    val external_events =
      List.mapPartial
        (fn (id, d) =>
           if node_type d = "EventDefinition" andalso
              List.exists (fn i => i = id) event_ids andalso
              not (List.exists (same_id d) inherited_events)
           then SOME d else NONE)
        (!selector_declarations)
    (* before the functions, which need the modifiers that failed *)
    val imported_modifiers =
      (failed_modifiers := [];
       keep_all (fn m => modifier (modifier_scope m) m)
         (List.filter reachable modifier_definitions @
          List.filter (fn m => node_type m = "ModifierDefinition") used_members))
    val imported_initializers =
      map (fn (d, e) => pairSyntax.mk_pair (mk_num (int_field d "id"), expr e)) initializers
    val imported_base_args =
      map (fn (x, b, args) => pairSyntax.list_mk_pair
        [mk_num x, mk_num b, listSyntax.mk_list (JSONUtil.arrayMap expr args, expr_ty)]) base_args
  in
    recover v (fn () => expect v "ContractDefinition");
    record "src_contract"
      [("contract_info", info v),
       ("contract_name", mk_str name),
       ("contract_is_library", if is_library then T else F),
       ("contract_scope", mk_num (int_field v "scope")),
       ("contract_bases", listSyntax.mk_list
          (JSONUtil.arrayMap (mk_num o JSONUtil.asIntInf)
             (field v "linearizedBaseContracts"), numSyntax.num)),
       ("contract_state_variables",
        listSyntax.mk_list (imported_state_variables, variable_ty)),
       ("contract_immutables",
        listSyntax.mk_list
          (keep_all (declaration binding_type_name true) (List.filter immutable assigned), variable_ty)),
       ("contract_initializers", listSyntax.mk_list
          (imported_initializers, pairSyntax.mk_prod (numSyntax.num, expr_ty))),
       ("contract_libraries", listSyntax.mk_list
          (map mk_num libraries, numSyntax.num)),
       ("contract_constants", listSyntax.mk_list
          (keep_all constant_declaration
             (List.filter (fn d => bool_field d "constant") variables @
              List.filter (fn d => node_type d = "VariableDeclaration")
                used_members),
           pairSyntax.mk_prod (variable_ty, expr_ty))),
       ("contract_static_calls", listSyntax.mk_list (map mk_num root_statics, numSyntax.num)),
       ("contract_base_arguments", listSyntax.mk_list
          (imported_base_args,
           pairSyntax.list_mk_prod
             [numSyntax.num, numSyntax.num, listSyntax.mk_list_type expr_ty])),
       ("contract_storage",
        listSyntax.mk_list
          (List.mapPartial (fn (backend, e) => keep (storage_entry backend) e) ordered_entries,
           storage_entry_ty)),
       ("contract_structs", listSyntax.mk_list (map #2 structs, struct_ty)),
       ("contract_enums", listSyntax.mk_list
          (map (fn (i, k) => pairSyntax.mk_pair (mk_num i, mk_num (IntInf.fromInt k)))
             (!enum_declarations),
           pairSyntax.mk_prod (numSyntax.num, numSyntax.num))),
       ("contract_events", listSyntax.mk_list
          (keep_all event (inherited_events @ external_events), event_ty)),
       ("contract_modifiers", listSyntax.mk_list
          (imported_modifiers, import_type "src_modifier")),
       ("contract_functions",
        listSyntax.mk_list
          (keep_all (function modifier_target function_statics)
             (List.filter (fn f => bool_field f "implemented")
                functions),
           function_ty)),
       ("contract_library_functions",
        listSyntax.mk_list (keep_all (function modifier_target function_statics) library_functions, function_ty)),
       ("contract_getters", listSyntax.mk_list
          (List.mapPartial
             (fn d => if string_field d "visibility" = "public" then
                        keep (fn d => pairSyntax.mk_pair
                          (mk_num (int_field d "id"),
                           mk_bytes d (string_field d "functionSelector"))) d
                      else NONE)
             variables,
           pairSyntax.mk_prod (numSyntax.num,
             listSyntax.mk_list_type (wordsSyntax.mk_int_word_type 8)))),
       ("contract_function_ids", listSyntax.mk_list
          (case optional_field v "internalFunctionIDs" of
             NONE => []
           | SOME ids =>
               map (fn (k, n) =>
                      if size k > 0 andalso CharVector.all Char.isDigit k then
                        pairSyntax.mk_pair (mk_num (valOf (IntInf.fromString k)),
                                            mk_num (JSONUtil.asIntInf n))
                      else raise MalformedInput
                        (describe v ^ ": internalFunctionIDs key " ^ k))
                 (object ids),
           pairSyntax.mk_prod (numSyntax.num, numSyntax.num)))]
  end before struct_binding_blockers := K [])
  handle e => (struct_binding_blockers := K []; raise e))

(* File-level structs, of any source unit of the compilation, accompany each
 * contract that refers to them, and revert statements carry the errors
 * they name; pragmas and import directives carry no semantics for the pinned
 * profile, since declarations are referred to by id.
 * Interfaces, abstract contracts and the bases of other contracts of the unit
 * are imported only as bases, which may come from any unit.
 *)
fun import_unit units v contracts selected = within v (fn v =>
  let
    val units = v :: List.filter (fn u => int_field u "id" <> int_field v "id") units
    val members = JSONUtil.arrayMap I (field v "nodes")
    fun all_members ty =
      List.concat
        (map (fn u => List.filter (fn m => node_type m = ty)
                        (JSONUtil.arrayMap I (field u "nodes"))) units)
    val () = compilation_max_id := greatest_node_id (JSON.ARRAY units)
    val structs = all_members "StructDefinition"
    val declared =
      map (fn c => (int_field c "id", c)) (all_members "ContractDefinition")
    val () = value_type_declarations :=
      map (fn d => (int_field d "id", d))
        (all_members "UserDefinedValueTypeDefinition" @
         List.concat (map (fn (_, c) =>
           List.filter (fn m => node_type m = "UserDefinedValueTypeDefinition")
             (JSONUtil.arrayMap I (field c "nodes"))) declared))
    val enums =
      all_members "EnumDefinition" @
      List.concat
        (map (fn (_, c) =>
                List.filter (fn m => node_type m = "EnumDefinition")
                  (JSONUtil.arrayMap I (field c "nodes")))
           declared)
    val () =
      enum_declarations :=
        map (fn e => (int_field e "id", length (JSONUtil.arrayMap I (field e "members"))))
          enums
    val () =
      enum_values :=
        List.concat
          (map (fn e =>
                  ListPair.zip
                    (JSONUtil.arrayMap (fn m => int_field m "id") (field e "members"),
                     List.tabulate (length (JSONUtil.arrayMap I (field e "members")),
                                    fn i => (int_field e "id", i))))
             enums)
    val () = contract_declarations := declared
    val () =
      selector_declarations :=
        List.mapPartial
          (fn d => if List.exists (fn k => k = node_type d)
                        ["FunctionDefinition", "EventDefinition", "ErrorDefinition",
                         "VariableDeclaration", "StructDefinition"]
                   then SOME (int_field d "id", d) else NONE)
          (List.concat (map (fn u => JSONUtil.arrayMap I (field u "nodes")) units) @
           List.concat (map (fn (_, c) => JSONUtil.arrayMap I (field c "nodes")) declared))
    val () =
      function_declarations :=
        map (fn f => (int_field f "id", f)) (all_members "FunctionDefinition") @
        List.concat
          (map (fn (_, c) =>
                  List.mapPartial
                    (fn f => if node_type f = "FunctionDefinition"
                             then SOME (int_field f "id", f) else NONE)
                    (JSONUtil.arrayMap I (field c "nodes")))
             declared)
    val () =
      library_members :=
        map (fn f => (int_field f "id", f))
          (all_members "FunctionDefinition" @ all_members "VariableDeclaration") @
        List.concat
          (map (fn (_, c) =>
                  if string_field c "contractKind" = "library" then
                    map (fn m => (int_field m "id", m))
                      (JSONUtil.arrayMap I (field c "nodes"))
                  else [])
             declared)
    val () =
      library_directives :=
        List.concat
          (map (fn (_, c) =>
                  if string_field c "contractKind" = "library" then
                    map (fn m => (int_field c "id", m))
                      (List.filter (fn m => node_type m = "UsingForDirective")
                         (JSONUtil.arrayMap I (field c "nodes")))
                  else [])
             declared)
    val () =
      error_declarations :=
        map (fn e => (int_field e "id", e))
          (all_members "ErrorDefinition" @
           List.concat
             (map (fn (_, c) =>
                     List.filter (fn m => node_type m = "ErrorDefinition")
                       (JSONUtil.arrayMap I (field c "nodes")))
                declared))
    (* Without a selected contract, the unit's contracts are those of the file
     * no concrete contract of the file inherits and whose code no other
     * concrete contract of it (not a library or interface) embeds (solc's
     * contractDependencies: new, also in the free functions it calls,
     * creationCode and runtimeCode, and those of its bases). *)
    val defined = List.filter (fn m => node_type m = "ContractDefinition") members
    val inherited =
      List.concat
        (map (fn c =>
                case JSONUtil.arrayMap JSONUtil.asIntInf
                       (field c "linearizedBaseContracts") of
                  _ :: bases => bases
                | [] => [])
           (List.filter (fn c => not (bool_field c "abstract")) defined))
    val created =
      List.concat
        (map (fn c => List.filter (fn i => i <> int_field c "id")
                        (JSONUtil.arrayMap JSONUtil.asIntInf (field c "contractDependencies")))
           (List.filter (fn c => string_field c "contractKind" = "contract" andalso
                                 not (bool_field c "abstract")) defined))
    val () =
      case selected of
        NONE => ()
      | SOME name =>
          require v (List.exists (fn c => string_field c "name" = name) defined)
            ("no contract " ^ name ^ " in the source")
    (* A file-level directive applies to the code of its own file, which the
     * contracts may reach through any unit of the compilation. *)
    val () =
      List.app (fn d => recover d (fn () => check_using d))
        (all_members "UsingForDirective")
    fun member m =
      case node_type m of
        "PragmaDirective" => NONE
      | "ImportDirective" => NONE
      | "StructDefinition" => NONE
      | "UserDefinedValueTypeDefinition" => NONE
      | "FunctionDefinition" => NONE
      | "VariableDeclaration" => NONE
      | "EnumDefinition" => NONE
      | "ErrorDefinition" => NONE
      | "EventDefinition" => NONE
      | "UsingForDirective" => NONE
      | "ContractDefinition" =>
          let val kind = string_field m "contractKind" in
            if kind = "interface" orelse (kind = "library" andalso not (isSome selected))
            then NONE
            else
              (recover m (fn () =>
                 require m (kind = "contract" orelse kind = "library")
                   ("unsupported contract kind " ^ kind));
               if (case selected of
                     SOME name => string_field m "name" <> name
                   | NONE => bool_field m "abstract" orelse
                             List.exists (fn i => i = int_field m "id")
                               (inherited @ created))
               then NONE
               else
                 (recover m (fn () =>
                    require m (not (bool_field m "abstract"))
                      "abstract contract has no bytecode");
                  keep (contract structs contracts declared) m))
          end
      | other => (ignore (note m ("unsupported source unit member " ^ other)); NONE)
    val contracts = List.mapPartial (fn m => within m member) members
  in
    recover v (fn () => expect v "SourceUnit");
    record "src_unit"
      [("unit_info", info v),
       ("unit_path", mk_str (string_field v "absolutePath")),
       ("unit_sources", listSyntax.mk_list
          (map (fn u => mk_num (int_field u "id")) units, numSyntax.num)),
       ("unit_contracts", listSyntax.mk_list (contracts, contract_ty))]
  end)

(* The unit, and the blockers outside its functions and modifiers, which
 * reject it. *)
fun import_with_creation units v contracts outputs selected =
  let
    val () = library_keys := List.concat (map (fn (path, ast) =>
      List.mapPartial (fn c =>
        if node_type c = "ContractDefinition" andalso string_field c "contractKind" = "library"
        then SOME (int_field c "id", (path, string_field c "name"))
        else NONE) (JSONUtil.arrayMap I (field ast "nodes"))) units)
  in
  (blockers := [];
   children := [];
   creation_outputs := outputs;
   (import_unit (map (without_receiver_parentheses o #2) units)
      (without_receiver_parentheses v) contracts selected, !blockers))
  end

fun legacy_image_reader units contract =
  let
    fun add_nodes (v as JSON.OBJECT fields) index =
          let val next =
            case (optional_field v "nodeType", optional_field v "id") of
              (SOME (JSON.STRING _), SOME (JSON.INT id)) => Binarymap.insert (index, id, v)
            | _ => index
          in List.foldl (fn ((_, child), acc) => add_nodes child acc) next fields end
      | add_nodes (JSON.ARRAY xs) index = List.foldl (fn (x, acc) => add_nodes x acc) index xs
      | add_nodes _ index = index
    fun is_library by_id (SOME (JSON.INT id)) =
          (case Binarymap.peek (by_id, id) of
             SOME node => node_type node = "ContractDefinition" andalso
               string_field node "contractKind" = "library"
           | NONE => false)
      | is_library _ _ = false
    fun library_reference by_id v = is_library by_id (optional_field v "referencedDeclaration")
    fun exists_node predicate (v as JSON.OBJECT fields) =
          not (is_using_directive v) andalso
          (predicate v orelse List.exists (exists_node predicate o #2) fields)
      | exists_node predicate (JSON.ARRAY xs) = List.exists (exists_node predicate) xs
      | exists_node _ _ = false
    fun calls_msize v =
      JSONUtil.testField "nodeType" (fn JSON.STRING s => s = "YulFunctionCall" | _ => false) v
      andalso string_field (field v "functionName") "name" = "msize"
    fun uses_link by_id (v as JSON.OBJECT fields) =
          if is_selector v then
            let val base = field v "expression" in
              (* A bound library selector may emit a link even when the
               * compiler need not evaluate its receiver. *)
              (is_delegate_call_reference base andalso
               (node_type base <> "MemberAccess" orelse
                not (library_reference by_id (field base "expression")))) orelse
              (case selector_operand v of
                 NONE => false
               | SOME operand => uses_link by_id operand)
            end
          else (case optional_field v "nodeType" of
             SOME (JSON.STRING "MemberAccess") =>
               library_reference by_id v orelse is_delegate_call_reference v orelse
               (not (library_reference by_id (field v "expression")) andalso
                 uses_link by_id (field v "expression"))
           | SOME (JSON.STRING "Identifier") => library_reference by_id v
           | _ => is_library by_id (optional_field v "declaration") orelse
                  List.exists (uses_link by_id o #2) fields)
      | uses_link by_id (JSON.ARRAY xs) = List.exists (uses_link by_id) xs
      | uses_link _ _ = false
    fun declaration v =
      case optional_field v "referencedDeclaration" of SOME (JSON.INT id) => [id] | _ => []
    fun type_code_target v =
      let
        val base = unparenthesized (field v "expression")
        val member = string_field v "memberName"
      in
        if (member = "creationCode" orelse member = "runtimeCode") andalso
           node_type base = "FunctionCall" then
          let val callee = unparenthesized (field base "expression") in
            if node_type callee = "Identifier" andalso string_field callee "name" = "type"
               andalso int_field callee "referencedDeclaration" < 0 then
              List.concat (map (declaration o unparenthesized)
                (JSONUtil.arrayMap I (field base "arguments")))
            else []
          end
        else []
      end
    (* solc's call graph can omit embedded code used by constant getters. *)
    fun code_targets (v as JSON.OBJECT fields) =
          (case optional_field v "nodeType" of
             SOME (JSON.STRING "MemberAccess") => type_code_target v
           | SOME (JSON.STRING "NewExpression") => declaration (field v "typeName")
           | _ => []) @ List.concat (map (code_targets o #2) fields)
      | code_targets (JSON.ARRAY xs) = List.concat (map code_targets xs)
      | code_targets _ = []
    fun dependencies node name = case optional_field node name of
        NONE => NONE
      | SOME xs => SOME (JSONUtil.arrayMap JSONUtil.asIntInf xs)
    fun link_free () =
      let
        val by_id = add_nodes (JSON.ARRAY (map without_receiver_parentheses units))
          (Binarymap.mkDict IntInf.compare)
        fun visit _ [] nodes = SOME nodes
          | visit seen (id :: rest) nodes =
              if id < 0 orelse Lib.mem id seen then visit seen rest nodes
              else
                case Binarymap.peek (by_id, id) of
                  NONE => NONE
                | SOME node =>
                    let
                      val more =
                        if node_type node = "ContractDefinition" then
                          case (dependencies node "linearizedBaseContracts",
                                dependencies node "contractDependencies") of
                            (SOME bases, SOME children) => SOME (bases @ children)
                          | _ => NONE
                        else SOME []
                      fun code_ref decl =
                        case Binarymap.peek (by_id, decl) of
                          SOME target => node_type target <> "ContractDefinition"
                        | NONE => true
                    in
                      if uses_link by_id node then NONE
                      else case more of
                        NONE => NONE
                      | SOME edges =>
                          visit (id :: seen)
                            (edges @ code_targets node @ List.filter code_ref (references node) @ rest)
                            (node :: nodes)
                    end
        fun mentions_library v = library_reference by_id v orelse is_delegate_call_reference v orelse
          is_library by_id (optional_field v "declaration")
      in
        case visit [] [int_field contract "id"] [] of
          NONE => false
        | SOME nodes =>
            (* msize() makes solc skip the minimal Yul pass that removes
             * otherwise-unused linkersymbol calls in this object and its children. *)
            not (List.exists (exists_node calls_msize) nodes andalso
                 List.exists (exists_node mentions_library) nodes)
      end
  in
    fn obj =>
      if link_free () andalso
         (case optional_field obj "linkReferences" of
            NONE => true
          | SOME refs => null (object refs))
      then solidityLinkLib.read_plain_image obj
      else raise solidityLinkLib.LinkError
        "legacy bytecode may contain library links; regenerate the unlinked compiler artifact"
  end

fun image_reader read output kind = read (field (field output "evm") kind)

fun import_source_unit_blockers units v contracts =
  let val asts = v :: units in
    import_with_creation (map (fn u => (string_field u "absolutePath", u)) asts)
      v contracts
      (List.mapPartial (fn c =>
         if node_type c = "ContractDefinition" then
           Option.map (fn out =>
             (int_field c "id", image_reader (legacy_image_reader asts c) out))
             (optional_field contracts (string_field c "name"))
         else NONE) (JSONUtil.arrayMap I (field v "nodes"))) NONE
  end

(* All compilation outputs are needed when new names an imported contract. *)
fun import_contract_artifact_unit_blockers artifact source selected =
  let
    val output = field artifact "output"
    val sources = object (field output "sources")
    val all = case optional_field output "contracts" of
                NONE => JSON.OBJECT [] | SOME cs => cs
    fun contracts path = case optional_field all path of
                          NONE => JSON.OBJECT [] | SOME cs => cs
    val asts = map (fn (path, s) => (path, field s "ast")) sources
    val unlinked = case optional_field artifact "format" of
        SOME (JSON.STRING "solidity-hol-solc-artifact-v2") => true
      | SOME (JSON.STRING "solidity-hol-solc-artifact-v1") => false
      | _ => fail "unsupported Solidity artifact format"
    val declared = if unlinked then map #1 (solidityLinkLib.library_declarations output) else []
    fun reader c =
      if unlinked then solidityLinkLib.read_image declared else legacy_image_reader (map #2 asts) c
    val outputs = List.concat (map (fn (path, s) =>
      List.mapPartial (fn c =>
        if node_type c = "ContractDefinition" then
          Option.map (fn out => (int_field c "id", image_reader (reader c) out))
            (optional_field (contracts path) (string_field c "name"))
        else NONE) (JSONUtil.arrayMap I (field (field s "ast") "nodes"))) sources)
  in
    import_with_creation asts
      (JSONUtil.get (output, map JSONUtil.SEL ["sources", source, "ast"]))
      (contracts source) outputs selected
  end

fun read_code_image artifact source contract kind =
  let
    val output = field artifact "output"
    val object_code = JSONUtil.get (output,
      map JSONUtil.SEL ["contracts", source, contract, "evm", kind])
  in
    case string_field artifact "format" of
      "solidity-hol-solc-artifact-v2" =>
        solidityLinkLib.read_image (map #1 (solidityLinkLib.library_declarations output)) object_code
    | "solidity-hol-solc-artifact-v1" =>
        let
          val sources = field output "sources"
          val asts = map (fn (_, unit) => field unit "ast") (object sources)
          val ast = field (field sources source) "ast"
          val nodes = JSONUtil.arrayMap I (field ast "nodes")
          val declaration = List.find (fn node => node_type node = "ContractDefinition" andalso
            string_field node "name" = contract) nodes
        in
          case declaration of
            SOME c => legacy_image_reader asts c object_code
          | NONE => fail ("no analyzed declaration of " ^ source ^ ":" ^ contract)
        end
    | format => fail ("unsupported Solidity artifact format " ^ format)
  end

fun import_artifact_unit_blockers artifact source =
  import_contract_artifact_unit_blockers artifact source NONE

fun import_source_unit units v contracts =
  case import_source_unit_blockers units v contracts of
    (unit, []) => unit
  | (_, lines) => fail (String.concatWith "\n" lines)

fun read_artifact path =
  let
    val artifact = JSONParser.parseFile path
      handle e => fail (path ^ ": " ^ General.exnMessage e)
    val format = string_field artifact "format"
      handle e => fail (path ^ ": " ^ JSONUtil.exnMessage e)
  in
    if format <> "solidity-hol-solc-artifact-v1" andalso
       format <> "solidity-hol-solc-artifact-v2" then
      fail (path ^ ": unsupported artifact format " ^ format)
    else artifact
  end

fun artifact_deployed_bytecode path source contract =
  JSONUtil.asString
    (JSONUtil.get (read_artifact path,
       [JSONUtil.SEL "output", JSONUtil.SEL "contracts", JSONUtil.SEL source,
        JSONUtil.SEL contract, JSONUtil.SEL "evm",
        JSONUtil.SEL "deployedBytecode", JSONUtil.SEL "object"]))
  handle ImportError msg => raise ImportError msg
       | e => fail (path ^ ": no deployed bytecode for " ^ contract ^ ": " ^
                    JSONUtil.exnMessage e)

fun import_artifact path source =
  case import_artifact_unit_blockers (read_artifact path) source of
    (unit, []) => unit
  | (_, lines) => fail (String.concatWith "\n" lines)

end
