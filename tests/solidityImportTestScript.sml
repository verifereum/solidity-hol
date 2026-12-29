(* Import of the pinned compiler's AST for testdata/frontend/pure_core.sol,
 * testdata/differential/storage.sol and other differential fixtures, and
 * negative fixtures derived from them by edits to the JSON.
 *)
Theory solidityImportTest
Ancestors
  solidityImport
Libs
  solidityImportLib cv_transLib intLib wordsLib

(* Read by holbuild's dependency scanner, which stages the fixture. *)
fun holbuild_extra_deps (_ : string list) = ()
val () = holbuild_extra_deps [
  "../testdata/frontend/expected/pure_core.json",
  "../testdata/frontend/expected/struct_state.json",
  "../testdata/frontend/expected/helper_contracts.json",
  "../testdata/differential/expected/storage.json",
  "../testdata/differential/expected/mappings.json",
  "../testdata/differential/expected/storage_arrays.json",
  "../testdata/differential/expected/dynamic_storage_arrays.json",
  "../testdata/differential/expected/builtins.json",
  "../testdata/differential/expected/storage_structs.json",
  "../testdata/differential/expected/inheritance.json",
  "../testdata/differential/expected/imports.json",
  "../testdata/differential/expected/errors.json",
  "../testdata/differential/expected/type_bounds.json",
  "../testdata/differential/expected/enum_bounds.json",
  "../testdata/differential/expected/using_for.json",
  "../testdata/differential/expected/hashes.json",
  "../testdata/differential/expected/conditionals.json",
  "../testdata/differential/expected/encode_calls.json",
  "../testdata/differential/expected/abi_signatures.json",
  "../testdata/differential/expected/bytes_constants.json",
  "../testdata/differential/expected/try_calls.json",
  "../testdata/differential/expected/inline_assembly.json",
  "../testdata/differential/expected/external.json",
  "../testdata/differential/expected/low_level_calls.json",
  "../testdata/differential/expected/udvt.json",
  "../testdata/differential/expected/override_getters.json",
  "../testdata/differential/expected/transient_values.json",
  "../testdata/differential/expected/byte_mapping_keys.json",
  "../testdata/differential/expected/virtual_modifiers.json",
  "../testdata/differential/expected/modifiers.json",
  "../testdata/differential/expected/super_contexts.json",
  "../testdata/differential/expected/literals.json",
  "../testdata/differential/expected/contract_creation.json",
  "../testdata/differential/expected/abstract_child_unit.json",
  "../testdata/differential/expected/contract_selection.json",
  "../testdata/differential/expected/type_members.json",
  "../testdata/differential/expected/immutable_kinds.json",
  "../testdata/differential/expected/modifier_reach.json",
  "../testdata/differential/expected/parenthesized_selectors.json",
  "../testdata/frontend/expected/failed_modifier_invoker.json"
]

val fixture = "../testdata/frontend/expected/pure_core.json"
val source = "testdata/frontend/pure_core.sol"

Definition pure_core_def:
  pure_core = ^(import_artifact fixture source)
End

val () = cv_auto_trans pure_core_def;

Theorem pure_core_valid:
  valid_src_unit pure_core
Proof
  CONV_TAC cv_eval
QED

Theorem pure_core_signatures:
  MAP (λf. (f.fn_name, OPT_MMAP variable_type f.fn_parameters,
            OPT_MMAP variable_type f.fn_returns))
    (HD pure_core.unit_contracts).contract_functions =
  [("add", SOME [UintT 8; UintT 8], SOME [UintT 8]);
   ("wrappingAdd", SOME [UintT 8; UintT 8], SOME [UintT 8]);
   ("count", SOME [UintT 256], SOME [UintT 256; UintT 256]);
   ("sum", SOME [UintT 256], SOME [UintT 256]);
   ("doubleUntil", SOME [UintT 256], SOME [UintT 256]);
   ("fact", SOME [UintT 256], SOME [UintT 256]);
   ("divmod", SOME [UintT 256; UintT 256], SOME [UintT 256; UintT 256]);
   ("swap", SOME [], SOME [UintT 256; UintT 256]);
   ("locals", SOME [UintT 256], SOME [UintT 256]);
   ("narrow", SOME [UintT 256], SOME [UintT 8; BoolT]);
   ("negate", SOME [IntT 8], SOME [IntT 8]);
   ("identity", SOME [AddressT NonpayableAddress; FixedBytesT 4],
    SOME [AddressT NonpayableAddress; FixedBytesT 4]);
   ("guardedDivide", SOME [UintT 256], SOME [BoolT]);
   ("badDivide", SOME [UintT 256], SOME [BoolT]);
   ("shortCircuit", SOME [UintT 256], SOME [BoolT; UintT 256]);
   ("panicOrder", SOME [UintT 256], SOME [UintT 256]);
   ("argumentOrder", SOME [UintT 256], SOME [UintT 256; UintT 256]);
   ("compoundOrder", SOME [UintT 256], SOME [UintT 256]);
   ("checkedBranchOverwrite", SOME [UintT 8; BoolT], SOME [UintT 8])]
Proof
  EVAL_TAC
QED

Theorem type_name_normalization:
  normalize_type_name (SrcElementaryTypeName i "uint" NONE) =
    SOME (UintT 256) ∧
  normalize_type_name (SrcElementaryTypeName i "uint7" NONE) = NONE ∧
  normalize_type_name (SrcElementaryTypeName i "bytes33" NONE) = NONE ∧
  normalize_type_name (SrcElementaryTypeName i "bytes" NONE) = SOME BytesT ∧
  normalize_type_name (SrcElementaryTypeName i "string" NONE) = SOME StringT ∧
  normalize_type_name (SrcElementaryTypeName i "address" (SOME PayableAddress)) =
    SOME (AddressT PayableAddress) ∧
  normalize_type_name (SrcElementaryTypeName i "address" NONE) = NONE ∧
  normalize_type_name (SrcElementaryTypeName i "bool" (SOME PayableAddress)) = NONE
Proof
  EVAL_TAC
QED

Theorem type_identifier_decoding:
  decode_type_identifier "t_rational_minus_7_by_2" =
    SOME (SrcRational (-7) 2) ∧
  decode_type_identifier "t_rational_1_by_0" = NONE ∧
  decode_type_identifier "t_tuple$_t_uint256_$_t_bool_$" =
    SOME (SrcTupleType [UintT 256; BoolT]) ∧
  decode_type_identifier "t_tuple$__$" = SOME (SrcTupleType []) ∧
  decode_type_identifier "t_tuple$_t_bool_$_t_rational_0_by_1_$" =
    SOME (SrcTupleType [BoolT; UintT 256]) ∧
  decode_type_identifier "t_tuple$_t_rational_minus_1_by_1_$_t_bool_$" =
    SOME (SrcTupleType [IntT 256; BoolT]) ∧
  decode_type_identifier "t_tuple$_t_rational_1_by_2_$_t_bool_$" = NONE ∧
  decode_type_identifier "t_address_payable" =
    SOME (SrcType (AddressT PayableAddress)) ∧
  decode_type_identifier "t_uint7" = NONE ∧
  decode_type_identifier "t_uint" = NONE ∧
  decode_type_identifier "t_string_memory_ptr" = SOME (SrcType (LocatedT MemoryLoc StringT)) ∧
  decode_type_identifier "t_bytes_memory_ptr" = SOME (SrcType (LocatedT MemoryLoc BytesT))
Proof
  EVAL_TAC
QED

(* Fixed-point type names, with solc's widths and decimals; "fixed" and
 * "ufixed" are 128x18, and type identifiers always spell the canonical form. *)
Theorem fixed_point_type_names:
  normalize_type_name (SrcElementaryTypeName i "fixed" NONE) =
    SOME (FixedPointT T 128 18) ∧
  normalize_type_name (SrcElementaryTypeName i "ufixed" NONE) =
    SOME (FixedPointT F 128 18) ∧
  normalize_type_name (SrcElementaryTypeName i "fixed8x0" NONE) =
    SOME (FixedPointT T 8 0) ∧
  normalize_type_name (SrcElementaryTypeName i "ufixed256x80" NONE) =
    SOME (FixedPointT F 256 80) ∧
  normalize_type_name (SrcElementaryTypeName i "ufixed64x81" NONE) = NONE ∧
  normalize_type_name (SrcElementaryTypeName i "fixed7x1" NONE) = NONE ∧
  normalize_type_name (SrcElementaryTypeName i "fixed128" NONE) = NONE ∧
  decode_type_identifier "t_fixed128x18" = SOME (SrcType (FixedPointT T 128 18)) ∧
  decode_type_identifier "t_ufixed64x10" = SOME (SrcType (FixedPointT F 64 10)) ∧
  decode_type_identifier "t_fixed" = NONE ∧
  decode_type_identifier "t_ufixed" = NONE ∧
  storage_type_identifier (FixedPointT T 128 18) = "t_fixed128x18" ∧
  storage_type_identifier (MappingT (FixedPointT F 64 10) (UintT 256)) =
    "t_mapping$_t_ufixed64x10_$_t_uint256_$"
Proof
  EVAL_TAC
QED

Theorem array_identifier_locations:
  decode_type_identifier "t_tuple$_t_array$_t_enum_37_$dyn_storage_$_t_rational_7_by_1_$" =
    SOME (SrcTupleType [ArrayT (EnumT (AstId 37)) NONE; UintT 256]) ∧
  decode_type_identifier "t_array$_t_enum_37_$dyn_memory_ptr" =
    SOME (SrcType (LocatedT MemoryLoc (ArrayT (EnumT (AstId 37)) NONE))) ∧
  decode_type_identifier "t_array$_t_uint256_$0_memory_ptr" =
    SOME (SrcType (LocatedT MemoryLoc (ArrayT (UintT 256) (SOME 0)))) ∧
  decode_type_identifier "t_array$_t_uint256_$0_calldata_ptr" = NONE ∧
  decode_type_identifier "t_array$_t_uint256_$0_storage" = NONE ∧
  decode_type_identifier "t_array$_t_bytes_storage_$dyn_memory_ptr" = NONE ∧
  decode_type_identifier "t_array$_t_string_storage_$dyn_calldata_ptr" = NONE ∧
  decode_type_identifier "t_array$_t_struct$_S_$1_storage_$dyn_memory_ptr" = NONE ∧
  decode_type_identifier "t_array$_t_bytes_storage_ptr_$dyn_storage" = NONE ∧
  decode_type_identifier "t_array$_t_struct$_S_$1_storage_ptr_$dyn_storage" = NONE ∧
  decode_type_identifier "t_array$_t_bytes_$dyn_storage" = NONE ∧
  decode_type_identifier "t_array$_t_string_$dyn_storage" = NONE ∧
  decode_type_identifier "t_array$_t_enum_37_$dyn_calldata_ptr" =
    SOME (SrcType (LocatedT CalldataLoc (ArrayT (EnumT (AstId 37)) NONE)))
Proof
  EVAL_TAC
QED

Theorem struct_names_in_type_identifier_components:
  decode_type_identifier "t_array$_t_struct$_t_function_internal_pure_$4_memory_ptr_$dyn_memory_ptr" =
    SOME (SrcType (LocatedT MemoryLoc (ArrayT (StructT (AstId 4)) NONE))) ∧
  decode_type_identifier "t_tuple$_t_struct$_t_array_$4_memory_ptr_$_t_uint256_$" =
    SOME (SrcTupleType [LocatedT MemoryLoc (StructT (AstId 4)); UintT 256]) ∧
  function_type_identifier "t_function_internal_pure$_t_struct$_A$$$B_$4_memory_ptr_$returns$__$" =
    SOME (FunctionT InternalFn PureMut [LocatedT MemoryLoc (StructT (AstId 4))] [])
Proof
  EVAL_TAC
QED

(* Negative fixtures: the fixture's AST with one edit to the first node, in
 * document order, of a given nodeType.
 *)

fun artifact_part path keys =
  JSONUtil.get (JSONParser.parseFile path,
    [JSONUtil.SEL "output"] @ map JSONUtil.SEL keys)

val ast = artifact_part fixture ["sources", source, "ast"]
val contracts = artifact_part fixture ["contracts", source]

fun is_node ty =
  JSONUtil.testField "nodeType" (fn JSON.STRING s => s = ty | _ => false)

fun edit_first_where p what f v =
  let
    val edited = ref false
    fun go v =
      if !edited then v
      else case v of
             JSON.OBJECT kvs =>
               if p v then (edited := true; f v)
               else JSON.OBJECT (map (fn (k, x) => (k, go x)) kvs)
           | JSON.ARRAY vs => JSON.ARRAY (map go vs)
           | _ => v
    val result = go v
  in
    if !edited then result else raise Fail ("no " ^ what)
  end

fun edit_first ty = edit_first_where (is_node ty) (ty ^ " node")

fun set_field k x (JSON.OBJECT kvs) =
      JSON.OBJECT (map (fn (k', y) => if k' = k then (k', x) else (k', y)) kvs)
  | set_field _ _ v = v

fun drop_field k (JSON.OBJECT kvs) =
      JSON.OBJECT (List.filter (fn (k', _) => k' <> k) kvs)
  | drop_field _ v = v

fun type_identifier tid =
  set_field "typeDescriptions"
    (JSON.OBJECT [("typeIdentifier", JSON.STRING tid),
                  ("typeString", JSON.STRING "")])

(* How an edited unit fails import: Unsupported when an import error rejects
 * the unit, UnsupportedFunction when it imports with a function marked
 * unsupported (an unsupported construct in a body or a modifier rejects that
 * function only), Malformed when the compiler JSON is malformed. *)
datatype import_failure = Unsupported | UnsupportedFunction | Malformed

(* The reason of an unsupported function. *)
fun function_reason t =
  if type_of t <> ``:src_function`` then NONE else
  case Lib.total TypeBase.dest_record t of
    SOME (_, fields) =>
      (case Lib.assoc1 "fn_unsupported" fields of
         SOME (_, r) =>
           if optionSyntax.is_some r
           then SOME (stringSyntax.fromHOLstring (optionSyntax.dest_some r))
           else NONE
       | NONE => NONE)
  | NONE => NONE

(* The distinct reasons of the unsupported functions of a unit; each layer
 * of a function's record term gives its reason again. *)
fun function_reasons tm =
  foldl (fn (r, rs) => if List.exists (fn x => x = r) rs then rs else rs @ [r]) []
    (List.mapPartial function_reason (find_terms (isSome o function_reason) tm))

(* How an edited unit fails import, with the reason; NONE when everything
 * imports. *)
fun import_rejection units v contracts =
  let
    val tm = import_source_unit units v contracts
  in
    case function_reasons tm of
      r :: _ => SOME (UnsupportedFunction, r)
    | [] => NONE
  end
  handle ImportError msg => SOME (Unsupported, msg)
       | MalformedInput msg => SOME (Malformed, msg)

fun failure_name Unsupported = "unit rejection"
  | failure_name UnsupportedFunction = "unsupported function"
  | failure_name Malformed = "malformed input"

fun import_units_error_with expected units contracts name v =
  case import_rejection units v contracts of
    NONE => raise Fail (name ^ ": imported")
  | SOME (actual, msg) =>
      if actual = expected then ()
      else raise Fail (name ^ ": expected " ^ failure_name expected ^ ", got " ^
                       failure_name actual ^ ": " ^ msg)

fun import_error_with expected = import_units_error_with expected []

val import_error = import_error_with Unsupported contracts
val function_error = import_error_with UnsupportedFunction contracts
val malformed_input = import_error_with Malformed contracts

(* An edited unit that imports, as a cv-translated constant. *)
fun edited_unit_with contracts name v =
  let
    val tm = import_source_unit [] v contracts
    val def = new_definition (name ^ "_def", mk_eq (mk_var (name, type_of tm), tm))
  in
    cv_auto_trans def
  end

val edited_unit = edited_unit_with contracts

(* Unknown forms, missing annotations and unsupported features fail import. *)

val () = function_error "unknown statement"
  (edit_first "Break" (set_field "nodeType" (JSON.STRING "UnknownStatement")) ast)
val () = function_error "unknown expression"
  (edit_first "Literal" (set_field "nodeType" (JSON.STRING "FutureUnsupportedExpression")) ast)
val () = malformed_input "missing type annotation"
  (edit_first "Identifier" (drop_field "typeDescriptions") ast)
val () = malformed_input "missing declaration reference"
  (edit_first "Identifier" (drop_field "referencedDeclaration") ast)
val () = malformed_input "missing common type"
  (edit_first "BinaryOperation" (drop_field "commonType") ast)
val () = malformed_input "function as state variable"
  (edit_first "FunctionDefinition"
     (set_field "nodeType" (JSON.STRING "VariableDeclaration")) ast)
val () = function_error "modifier invocation of unknown kind"
  (edit_first "FunctionDefinition"
     (set_field "modifiers"
        (JSON.ARRAY [JSON.OBJECT [("kind", JSON.STRING "unknownInvocation")]]))
     ast)
val () = function_error "a named argument naming no parameter"
  (edit_first "FunctionCall"
     (set_field "names" (JSON.ARRAY [JSON.STRING "noSuchParameter"])) ast)
(* (fact)({n: ...}) takes the parameter name from the same declaration as
 * fact({n: ...}). *)
val () =
  let
    fun parenthesize (callee as JSON.OBJECT kvs) =
          JSON.OBJECT
            ([("nodeType", JSON.STRING "TupleExpression"),
              ("id", JSON.INT 999999),
              ("isInlineArray", JSON.BOOL false),
              ("components", JSON.ARRAY [callee])] @
             List.filter (fn (k, _) => k = "src" orelse k = "typeDescriptions") kvs)
      | parenthesize v = v
    fun edit call =
      case JSONUtil.findField call "expression" of
        SOME callee =>
          set_field "names" (JSON.ARRAY [JSON.STRING "n"])
            (set_field "expression" (parenthesize callee) call)
      | NONE => raise Fail "a call without a callee"
  in
    case import_rejection [] (edit_first "FunctionCall" edit ast) contracts of
      NONE => ()
    | SOME (_, msg) =>
        raise Fail ("named arguments of a parenthesized callee: " ^ msg)
  end
val () = import_error "base outside the compilation"
  (edit_first "ContractDefinition"
     (fn c => set_field "linearizedBaseContracts"
                (JSON.ARRAY [JSONUtil.lookupField c "id", JSON.INT 999999]) c)
     ast)

(* Builtin references outside call position remain unsupported; the rejection
 * names the identifier's node.
 *)
val () =
  case import_rejection []
         (edit_first "Identifier"
            (set_field "referencedDeclaration" (JSON.INT ~18)) ast) contracts of
    NONE => raise Fail "built-in: imported"
  | SOME (k, msg) =>
      if k = UnsupportedFunction andalso String.isPrefix "Identifier " msg andalso
         String.isSubstring ": built-in " msg
      then ()
      else raise Fail ("built-in: " ^ msg)

(* The import goes on past an unsupported node: a body with two unsupported
 * statements gives its function a line of reason for each, in order. *)
fun in_function name f =
  edit_first_where
    (fn v => is_node "FunctionDefinition" v andalso
             JSONUtil.testField "name" (fn JSON.STRING s => s = name | _ => false) v)
    name f

val () =
  case import_rejection []
         (in_function "count"
            (edit_first "Break" (set_field "nodeType" (JSON.STRING "UnknownBreak")) o
             edit_first "Continue" (set_field "nodeType" (JSON.STRING "UnknownContinue")))
            ast)
         contracts of
    SOME (UnsupportedFunction, msg) =>
      (case String.fields (fn c => c = #"\n") msg of
         [a, b] =>
           if String.isSubstring ": unsupported statement UnknownContinue" a andalso
              String.isSubstring ": unsupported statement UnknownBreak" b then ()
           else raise Fail ("two unsupported statements: " ^ msg)
       | _ => raise Fail ("two unsupported statements: " ^ msg))
  | _ => raise Fail "two unsupported statements: no unsupported function"

(* A blocker of the unit and one of a function: import_source_unit_blockers
 * gives the unit, with the function unsupported, and the unit's blocker,
 * which import_source_unit raises. *)
val unknown_member_line =
  "UnknownMember 999997: unsupported source unit member UnknownMember"
val unit_and_function_blockers =
  case in_function "count"
         (edit_first "Break" (set_field "nodeType" (JSON.STRING "UnknownBreak"))) ast of
    JSON.OBJECT kvs =>
      JSON.OBJECT
        (map (fn ("nodes", JSON.ARRAY ns) =>
                   ("nodes",
                    JSON.ARRAY (ns @ [JSON.OBJECT
                                        [("nodeType", JSON.STRING "UnknownMember"),
                                         ("id", JSON.INT 999997),
                                         ("src", JSON.STRING "0:0:0")]]))
               | kv => kv) kvs)
  | _ => raise Fail "ast: not an object"
val () =
  let
    val (tm, lines) =
      import_source_unit_blockers [] unit_and_function_blockers contracts
  in
    if lines = [unknown_member_line] andalso
       (case function_reasons tm of
          [r] => String.isSubstring ": unsupported statement UnknownBreak" r andalso
                 not (String.isSubstring "\n" r)
        | _ => false)
    then ()
    else raise Fail ("unit and function blockers: " ^ String.concatWith "\n" lines)
  end
val () =
  (ignore (import_source_unit [] unit_and_function_blockers contracts);
   raise Fail "unit and function blockers: imported")
  handle ImportError msg =>
    if msg = unknown_member_line then ()
    else raise Fail ("unit and function blockers: " ^ msg)

(* The reason of the function name of the unit at fixture, edited by f, has
 * a line for each of expected, in order, containing it. *)
fun expect_function_lines what fixture source name f expected =
  let
    val unit = artifact_part fixture ["sources", source, "ast"]
    val units_contracts = artifact_part fixture ["contracts", source]
  in
    case import_rejection [] (in_function name f unit) units_contracts of
      SOME (UnsupportedFunction, msg) =>
        let val lines = String.fields (fn c => c = #"\n") msg in
          if length lines = length expected andalso
             ListPair.all (fn (l, e) => String.isSubstring e l) (lines, expected)
          then ()
          else raise Fail (what ^ ": " ^ msg)
        end
    | _ => raise Fail (what ^ ": no unsupported function")
  end

(* A typed catch does not hide the blockers of the call it tries. *)
val () =
  let
    fun typed_catch (JSON.OBJECT kvs) =
          JSON.OBJECT
            (map (fn ("clauses", JSON.ARRAY [ok, err]) =>
                       ("clauses",
                        JSON.ARRAY [ok, set_field "errorName" (JSON.STRING "Error") err])
                   | kv => kv) kvs)
      | typed_catch v = v
    fun in_call f (JSON.OBJECT kvs) =
          JSON.OBJECT
            (map (fn ("externalCall", c) => ("externalCall", f c) | kv => kv) kvs)
      | in_call _ v = v
    val unknown_target =
      edit_first_where
        (fn v => is_node "Identifier" v andalso
                 JSONUtil.testField "name" (fn JSON.STRING s => s = "target" | _ => false) v)
        "target" (set_field "nodeType" (JSON.STRING "UnknownTarget"))
  in
    expect_function_lines "typed catch of an unsupported call"
      "../testdata/differential/expected/try_calls.json" "testdata/differential/try_calls.sol"
      "attempt" (edit_first "TryStatement" (typed_catch o in_call unknown_target))
      [": unsupported expression UnknownTarget", "Error catch requires one string memory parameter"]
  end

(* A struct can hold an external function. If a member type cannot be
 * imported, its state variable still rejects the unit. *)
val () =
  let
    val fixture = "../testdata/frontend/expected/struct_state.json"
    val source = "testdata/frontend/struct_state.sol"
    val _ = import_artifact fixture source
    val unit = artifact_part fixture ["sources", source, "ast"]
    val artifact_contracts = artifact_part fixture ["contracts", source]
    val unsupported = edit_first "FunctionTypeName"
      (set_field "nodeType" (JSON.STRING "UnknownType")) unit
  in
    (ignore (import_source_unit [] unsupported artifact_contracts);
     raise Fail "state variable of a left-out struct: imported")
    handle ImportError msg =>
      if String.isSubstring "unsupported type name UnknownType" msg then ()
      else raise Fail ("state variable of a left-out struct: " ^ msg)
  end

(* An unsupported call option does not hide the blockers of the receiver. *)
val () =
  expect_function_lines "salt option on an unsupported receiver"
    "../testdata/differential/expected/external.json" "testdata/differential/external.sol"
    "forward"
    (edit_first "FunctionCallOptions"
       (set_field "names" (JSON.ARRAY [JSON.STRING "salt"]) o
        edit_first_where
          (fn v => is_node "Identifier" v andalso
                   JSONUtil.testField "name" (fn JSON.STRING s => s = "this" | _ => false) v)
          "this" (set_field "nodeType" (JSON.STRING "UnknownThis"))))
    [": unsupported expression UnknownThis", ": unsupported call options"]

(* A call option given twice is rejected, not reduced to one of its values. *)
val () =
  expect_function_lines "duplicate call options"
    "../testdata/differential/expected/low_level_calls.json"
    "testdata/differential/low_level_calls.sol" "rawCallGas"
    (edit_first "FunctionCallOptions" (fn v =>
       case (JSONUtil.findField v "options") of
         SOME (JSON.ARRAY [g]) =>
           set_field "options" (JSON.ARRAY [g, g])
             (set_field "names" (JSON.ARRAY [JSON.STRING "gas", JSON.STRING "gas"]) v)
       | _ => raise Fail "duplicate call options: no single option"))
    [": duplicate call options"]

(* Every unsupported reference of an inline assembly block is a line. *)
val () =
  let
    fun unknown_suffix (JSON.OBJECT kvs) =
          JSON.OBJECT
            (map (fn ("externalReferences", JSON.ARRAY rs) =>
                       ("externalReferences",
                        JSON.ARRAY (map (set_field "suffix" (JSON.STRING "unknown")) rs))
                   | kv => kv) kvs)
      | unknown_suffix v = v
  in
    expect_function_lines "unsupported assembly references"
      "../testdata/differential/expected/inline_assembly.json"
      "testdata/differential/inline_assembly.sol"
      "locations" (edit_first "InlineAssembly" unknown_suffix)
      ["unsupported reference packedHigh.offset", "unsupported reference packedHigh.slot",
       "unsupported reference total.offset", "unsupported reference total.slot"]
  end

(* Duplicate and dangling ids and inconsistent types import but are invalid. *)

val unit_id = JSONUtil.lookupField ast "id"

val () = edited_unit "duplicate_id"
  (edit_first "Literal" (set_field "id" unit_id) ast)

val () = edited_unit "dangling_reference"
  (edit_first "Identifier"
     (set_field "referencedDeclaration" (JSON.INT 999999)) ast)

(* The first identifier is the uint8 parameter x of add. *)
val () = edited_unit "identifier_type_mismatch"
  (edit_first "Identifier" (type_identifier "t_uint256") ast)

(* A reference to the function add used as a value. *)
val add_id =
  JSONUtil.get (ast, [JSONUtil.SEL "nodes", JSONUtil.SUB 1,
                      JSONUtil.SEL "nodes", JSONUtil.SUB 0, JSONUtil.SEL "id"])

val () = edited_unit "function_as_value"
  (edit_first "Identifier" (set_field "referencedDeclaration" add_id) ast)

val () = edited_unit "declaration_type_mismatch"
  (edit_first "VariableDeclaration" (type_identifier "t_bool") ast)

val () = edited_unit "wrong_scope"
  (edit_first "VariableDeclaration" (set_field "scope" (JSON.INT 999999)) ast)

val () = edited_unit "unlinked_declaration"
  (edit_first "VariableDeclarationStatement"
     (set_field "assignments" (JSON.ARRAY [JSON.NULL])) ast)

(* The first comparison, ++i < n in count, annotated as a uint256. *)
val () = edited_unit "comparison_type_mismatch"
  (edit_first_where
     (fn v => is_node "BinaryOperation" v andalso
              JSONUtil.testField "operator" (fn JSON.STRING s => s = "<" | _ => false) v)
     "comparison" (type_identifier "t_uint256") ast)

(* The first call is fact(n - 1). *)
val () = edited_unit "call_arity"
  (edit_first "FunctionCall" (set_field "arguments" (JSON.ARRAY [])) ast)

Theorem duplicate_id_rejected:
  ¬valid_src_unit duplicate_id
Proof
  CONV_TAC cv_eval
QED

Theorem duplicate_id_rejections:
  MAP SND (unit_rejections duplicate_id) = ["duplicate node ids"]
Proof
  CONV_TAC cv_eval
QED

Theorem declaration_type_mismatch_rejected:
  ¬valid_src_unit declaration_type_mismatch
Proof
  CONV_TAC cv_eval
QED

Theorem wrong_scope_rejected:
  ¬valid_src_unit wrong_scope
Proof
  CONV_TAC cv_eval
QED

(* State variables and the storage layout *)

val storage_fixture = "../testdata/differential/expected/storage.json"
val storage_source = "testdata/differential/storage.sol"

Definition storage_unit_def:
  storage_unit = ^(import_artifact storage_fixture storage_source)
End

val () = cv_auto_trans storage_unit_def;

Theorem storage_unit_layout:
  MAP (λe. (e.storage_slot, e.storage_offset, e.storage_type_id))
    (HD storage_unit.unit_contracts).contract_storage =
  [(0, 0, "t_uint256"); (1, 0, "t_uint8"); (1, 1, "t_int16");
   (1, 3, "t_bool"); (1, 4, "t_address"); (1, 24, "t_bytes4");
   (2, 0, "t_uint128"); (2, 16, "t_uint128"); (3, 0, "t_int256")]
Proof
  EVAL_TAC
QED

val storage_ast =
  artifact_part storage_fixture ["sources", storage_source, "ast"]
val storage_contracts =
  artifact_part storage_fixture ["contracts", storage_source]

(* The first variable declaration is the state variable total. A public
 * one needs its getter's selector. *)
val () = import_error_with Malformed storage_contracts "public state variable without a selector"
  (edit_first "VariableDeclaration"
     (set_field "visibility" (JSON.STRING "public")) storage_ast)
val () = import_error_with Unsupported storage_contracts "overriding state variable"
  (edit_first "VariableDeclaration"
     (fn v => case drop_field "overrides" v of
                JSON.OBJECT kvs =>
                  JSON.OBJECT (("overrides",
                    JSON.OBJECT [("nodeType", JSON.STRING "OverrideSpecifier"),
                                 ("id", JSON.INT 100000),
                                 ("overrides", JSON.ARRAY [])]) :: kvs)
              | v' => v')
     storage_ast)
val () = import_error_with Malformed storage_contracts "constant without a value"
  (edit_first "VariableDeclaration" (set_field "constant" (JSON.BOOL true))
     storage_ast)
(* An immutable is imported apart from the state variables. *)
val () =
  let
    val tm = import_source_unit []
      (edit_first "VariableDeclaration"
         (set_field "mutability" (JSON.STRING "immutable")) storage_ast)
      storage_contracts
    fun field name t = Lib.assoc name (snd (TypeBase.dest_record t))
    fun names t =
      map (stringSyntax.fromHOLstring o field "var_name")
        (fst (listSyntax.dest_list t))
    val c = hd (fst (listSyntax.dest_list (field "unit_contracts" tm)))
    val immutables = names (field "contract_immutables" c)
  in
    if length immutables = 1 andalso
       not (List.exists (fn n => n = hd immutables)
              (names (field "contract_state_variables" c)))
    then () else raise Fail "immutable state variable: not imported apart"
  end

(* An immutable of external function type is rejected, as the compiler
 * rejects it; one of internal function type is not. *)
local
  val path = "../testdata/differential/expected/immutable_kinds.json"
  val source = "testdata/differential/immutable_kinds.sol"
  val ast = artifact_part path ["sources", source, "ast"]
  val contracts = artifact_part path ["contracts", source]
in
  val () = edited_unit_with contracts "internal_function_immutable" ast
  val () = edited_unit_with contracts "external_function_immutable"
    (edit_first "FunctionTypeName"
       (type_identifier "t_function_external_pure$_t_uint256_$returns$_t_uint256_$") ast)
end

Theorem external_function_immutable_rejected:
  unit_rejections internal_function_immutable = [] ∧
  MEM "immutable" (MAP SND (unit_rejections external_function_immutable))
Proof
  CONV_TAC cv_eval
QED
val () = import_error_with Malformed (JSON.OBJECT []) "missing storage layout" storage_ast

(* The contracts output with an edit to the layout entries; the first is
 * total's. *)
fun edit_layout f =
  case storage_contracts of
    JSON.OBJECT [(name, contract)] =>
      let
        val layout = JSONUtil.lookupField contract "storageLayout"
        val entries =
          JSON.ARRAY (f (JSONUtil.arrayMap I (JSONUtil.lookupField layout "storage")))
      in
        JSON.OBJECT [(name, set_field "storageLayout"
                              (set_field "storage" entries layout) contract)]
      end
  | _ => raise Fail "expected one contract"

fun edit_first_entry f = edit_layout (fn e :: es => f e :: es | [] => [])

val () = edited_unit_with
  (edit_first_entry (set_field "type" (JSON.STRING "t_uint8")))
  "layout_type_mismatch" storage_ast
val () = edited_unit_with
  (edit_first_entry (set_field "astId" (JSON.INT 999999)))
  "layout_id_mismatch" storage_ast
val () = edited_unit_with (edit_layout tl) "layout_missing_entry" storage_ast
val () = edited_unit_with (edit_layout (fn e :: es => es @ [e] | [] => []))
  "layout_reordered" storage_ast

(* The first function is setTotal, which writes total. *)
val () = edited_unit_with storage_contracts "pure_writes_state"
  (edit_first "FunctionDefinition"
     (set_field "stateMutability" (JSON.STRING "pure")) storage_ast)
val () = edited_unit_with storage_contracts "payable_function"
  (edit_first "FunctionDefinition"
     (set_field "stateMutability" (JSON.STRING "payable")) storage_ast)
val () = import_error_with Unsupported storage_contracts "unknown mutability"
  (edit_first "FunctionDefinition"
     (set_field "stateMutability" (JSON.STRING "constant")) storage_ast)

Theorem layout_type_mismatch_rejected:
  ¬valid_src_unit layout_type_mismatch
Proof
  CONV_TAC cv_eval
QED

Theorem layout_type_mismatch_rejections:
  MAP SND (unit_rejections layout_type_mismatch) = ["storage layout"]
Proof
  CONV_TAC cv_eval
QED

Theorem layout_id_mismatch_rejected:
  ¬valid_src_unit layout_id_mismatch
Proof
  CONV_TAC cv_eval
QED

Theorem layout_missing_entry_rejected:
  ¬valid_src_unit layout_missing_entry
Proof
  CONV_TAC cv_eval
QED

Theorem layout_reordered_rejected:
  ¬valid_src_unit layout_reordered
Proof
  CONV_TAC cv_eval
QED

Theorem payable_function_valid:
  valid_src_unit payable_function
Proof
  CONV_TAC cv_eval
QED


(* Mapping AST and layout identifiers have different encodings. Both must
 * agree with the normalized key/value types, including nested declarations.
 *)
val mapping_fixture = "../testdata/differential/expected/mappings.json"
val mapping_source = "testdata/differential/mappings.sol"
val mapping_ast = artifact_part mapping_fixture ["sources", mapping_source, "ast"]
val mapping_contracts = artifact_part mapping_fixture ["contracts", mapping_source]

Definition mapping_unit_def:
  mapping_unit = ^(import_artifact mapping_fixture mapping_source)
End

val () = cv_auto_trans mapping_unit_def;

val () = edited_unit_with mapping_contracts "mapping_key_metadata_mismatch"
  (edit_first "VariableDeclaration"
     (type_identifier "t_mapping$_t_int256_$_t_uint8_$") mapping_ast)

val () = edited_unit_with mapping_contracts "mapping_leaf_metadata_mismatch"
  (edit_first "IndexAccess" (type_identifier "t_uint256") mapping_ast)

Theorem mapping_key_metadata_rejected:
  ¬valid_src_unit mapping_key_metadata_mismatch
Proof
  CONV_TAC cv_eval
QED

(* The compiler uses different array encodings in AST types and storageLayout;
 * changing only the resolved dimension or the indexed leaf must be rejected. *)
val array_fixture = "../testdata/differential/expected/storage_arrays.json"
val array_source = "testdata/differential/storage_arrays.sol"
val array_ast = artifact_part array_fixture ["sources", array_source, "ast"]
val array_contracts = artifact_part array_fixture ["contracts", array_source]

(* A null index is a valid array type expression, not malformed compiler JSON. *)
val () =
  case import_rejection []
         (edit_first "IndexAccess" (set_field "indexExpression" JSON.NULL) array_ast)
         array_contracts of
    NONE => raise Fail "array type expression imported"
  | SOME (Malformed, msg) =>
      raise Fail ("array type expression: malformed input: " ^ msg)
  | SOME _ => ();

Definition array_unit_def:
  array_unit = ^(import_artifact array_fixture array_source)
End
val () = cv_auto_trans array_unit_def;

val () = edited_unit_with array_contracts "array_dynamic_dimension_mismatch"
  (edit_first "ArrayTypeName" (set_field "length" JSON.NULL) array_ast)

Theorem array_dynamic_dimension_metadata_rejected:
  ¬valid_src_unit array_dynamic_dimension_mismatch
Proof
  CONV_TAC cv_eval
QED

val () = import_error_with Unsupported array_contracts "malformed resolved array dimension"
  (edit_first "ArrayTypeName"
     (fn v => set_field "length"
       (type_identifier "t_rational_35x_by_1" (JSONUtil.lookupField v "length")) v)
     array_ast)

(* A zero-length declaration is rejected even if present in the input AST. *)
val () =
  case import_rejection []
         (edit_first "ArrayTypeName"
           (fn v => set_field "length"
             (type_identifier "t_rational_0_by_1" (JSONUtil.lookupField v "length")) v)
           array_ast)
         array_contracts of
    SOME (Unsupported, msg) =>
      if List.exists (String.isSuffix "nonpositive array length")
           (String.fields (fn c => c = #"\n") msg)
      then ()
      else raise Fail ("zero-length declaration: " ^ msg)
  | _ => raise Fail "expected rejection of a zero-length declaration"

val () = edited_unit_with array_contracts "array_dimension_mismatch"
  (edit_first "ArrayTypeName"
     (fn v => set_field "length"
       (type_identifier "t_rational_34_by_1" (JSONUtil.lookupField v "length")) v)
     array_ast)

Theorem array_dimension_metadata_rejected:
  ¬valid_src_unit array_dimension_mismatch
Proof
  CONV_TAC cv_eval
QED

val () = edited_unit_with array_contracts "array_leaf_mismatch"
  (edit_first "IndexAccess" (type_identifier "t_uint16") array_ast)

Definition dynamic_array_unit_def:
  dynamic_array_unit =
    ^(import_artifact "../testdata/differential/expected/dynamic_storage_arrays.json"
                      "testdata/differential/dynamic_storage_arrays.sol")
End
val () = cv_auto_trans dynamic_array_unit_def;

(* Builtin identity is solc's declaration reference; spelling is diagnostic. *)
val builtins_fixture = "../testdata/differential/expected/builtins.json"
val builtins_source = "testdata/differential/builtins.sol"
val builtins_ast = artifact_part builtins_fixture ["sources", builtins_source, "ast"]
val builtins_contracts = artifact_part builtins_fixture ["contracts", builtins_source]

Definition builtins_unit_def:
  builtins_unit = ^(import_artifact builtins_fixture builtins_source)
End

val () = cv_auto_trans builtins_unit_def;

fun edit_callee f = edit_first "FunctionCall" (fn call =>
  set_field "expression" (f (JSONUtil.lookupField call "expression")) call)

val () = edited_unit_with builtins_contracts "renamed_builtin"
  (edit_callee (set_field "name" (JSON.STRING "assert")) builtins_ast)

Theorem renamed_builtin_valid:
  valid_src_unit renamed_builtin
Proof
  CONV_TAC cv_eval
QED

val () = import_error_with UnsupportedFunction builtins_contracts "unknown builtin declaration"
  (edit_callee (set_field "referencedDeclaration" (JSON.INT ~999)) builtins_ast)

(* A nonliteral message must not be silently ignored on success. *)
val () = edited_unit_with builtins_contracts "nonliteral_builtin_message"
  (edit_first "FunctionCall" (fn call =>
     set_field "arguments" (JSON.ARRAY
       [hd (JSONUtil.arrayMap I (JSONUtil.lookupField call "arguments")),
        set_field "id" (JSON.INT 999999)
          (hd (JSONUtil.arrayMap I (JSONUtil.lookupField call "arguments")))]) call)
     builtins_ast)

val struct_fixture = "../testdata/differential/expected/storage_structs.json"
val struct_source = "testdata/differential/storage_structs.sol"
val struct_ast = artifact_part struct_fixture ["sources", struct_source, "ast"]
val struct_contracts = artifact_part struct_fixture ["contracts", struct_source]

Definition struct_unit_def:
  struct_unit = ^(import_artifact struct_fixture struct_source)
End
val () = cv_auto_trans struct_unit_def;

(* A member type naming another struct than its annotation leaves the struct
 * out, and the state variables of that struct then reject the unit. *)
val () = import_error_with Unsupported struct_contracts "struct type identity mismatch"
  (edit_first "UserDefinedTypeName"
    (set_field "referencedDeclaration" (JSON.INT 999999)) struct_ast)

val () = edited_unit_with struct_contracts "struct_field_identity_mismatch"
  (edit_first "MemberAccess"
    (set_field "referencedDeclaration" (JSON.INT 999999)) struct_ast)

val () = edited_unit_with struct_contracts "struct_field_type_mismatch"
  (edit_first "MemberAccess" (type_identifier "t_uint16") struct_ast)

(* A public struct has a getter when each member it returns is a value, a
 * byte sequence or a struct: item's members are values, nested's include a
 * struct. *)
fun public_state_variable name selector =
  edit_first_where
    (fn v => is_node "VariableDeclaration" v andalso
             JSONUtil.testField "name" (fn JSON.STRING s => s = name | _ => false) v)
    ("state variable " ^ name)
    (fn v => case set_field "visibility" (JSON.STRING "public") v of
                JSON.OBJECT kvs =>
                  JSON.OBJECT (kvs @ [("functionSelector", JSON.STRING selector)])
              | v' => v')

val () = edited_unit_with struct_contracts "struct_getter"
  (public_state_variable "item" "f2a4a82e" struct_ast)
val () = edited_unit_with struct_contracts "nested_struct_getter"
  (public_state_variable "nested" "4ce2d543" struct_ast)

(* A member naming a struct the unit does not declare, with an annotation
 * that agrees, leaves its struct out too. *)
val () = import_error_with Unsupported struct_contracts "undeclared struct member type"
  (edit_first "UserDefinedTypeName"
    (set_field "referencedDeclaration" (JSON.INT 999999) o
     type_identifier "t_struct$_Packed_$999999_storage_ptr") struct_ast)

Theorem nested_struct_getter_valid:
  valid_src_unit struct_getter ∧ valid_src_unit nested_struct_getter
Proof
  CONV_TAC cv_eval
QED

val () = import_error_with Malformed struct_contracts "missing field identity"
  (edit_first "MemberAccess" (drop_field "referencedDeclaration") struct_ast)

(* Receiver normalization reads the receiver before import does. *)
val () = import_error_with Malformed struct_contracts "receiver tuple without components"
  (edit_first "MemberAccess"
     (set_field "expression"
        (JSON.OBJECT [("nodeType", JSON.STRING "TupleExpression"),
                      ("id", JSON.INT 100001), ("isInlineArray", JSON.BOOL false)]))
     struct_ast)

val () = import_error_with Malformed struct_contracts "missing struct type identity"
  (edit_first "UserDefinedTypeName" (drop_field "referencedDeclaration") struct_ast)

(* Inheritance: only the deployable contract is imported, flattened along its
 * linearization; calls through the bases reach the most derived overrides. *)

val inheritance_fixture = "../testdata/differential/expected/inheritance.json"
val inheritance_source = "testdata/differential/inheritance.sol"

Definition inheritance_unit_def:
  inheritance_unit = ^(import_artifact inheritance_fixture inheritance_source)
End

val () = cv_auto_trans inheritance_unit_def;

(* Counter._scale has no body and is left out; Counter.peek, Counter._sender
 * and Context._sender are overridden. *)
Theorem inheritance_unit_flattened:
  MAP (λc. c.contract_name) inheritance_unit.unit_contracts = ["Doubling"] ∧
  MAP (λf. f.fn_name)
    (HD inheritance_unit.unit_contracts).contract_functions =
  ["peek"; "_scale"; "_sender"; "bump"; "peek"; "_sender"; "_update";
   "_sender"; "_who"] ∧
  MAP (λf. f.fn_name)
    (live_functions (HD inheritance_unit.unit_contracts).contract_functions) =
  ["peek"; "_scale"; "_sender"; "bump"; "_update"; "_who"] ∧
  MAP (λv. v.var_name)
    (HD inheritance_unit.unit_contracts).contract_state_variables =
  ["total"; "counts"; "calls"]
Proof
  EVAL_TAC
QED

(* Every _sender, Context's too, resolves to Doubling's. *)
Theorem inheritance_overrides_resolve:
  EVERY (λf. f.fn_name = "_sender" ⇒
             OPTION_MAP (λg. g.fn_scope)
               (ALOOKUP (call_table
                  (HD inheritance_unit.unit_contracts).contract_functions)
                  f.fn_info.node_id) =
             SOME (HD inheritance_unit.unit_contracts).contract_info.node_id)
    (HD inheritance_unit.unit_contracts).contract_functions
Proof
  EVAL_TAC
QED

val inheritance_ast =
  artifact_part inheritance_fixture ["sources", inheritance_source, "ast"]
val inheritance_contracts =
  artifact_part inheritance_fixture ["contracts", inheritance_source]

fun map_nodes f (JSON.OBJECT kvs) =
      f (JSON.OBJECT (map (fn (k, x) => (k, map_nodes f x)) kvs))
  | map_nodes f (JSON.ARRAY vs) = JSON.ARRAY (map (map_nodes f) vs)
  | map_nodes _ v = v

(* Without Doubling._scale's baseFunctions, Counter.bump's call of the
 * unimplemented Counter._scale reaches no function. *)
val () = edited_unit_with inheritance_contracts "unresolved_override"
  (map_nodes
     (fn v => if is_node "FunctionDefinition" v andalso
                 JSONUtil.asString (JSONUtil.lookupField v "name") = "_scale"
              then drop_field "baseFunctions" v else v)
     inheritance_ast)

(* Imports: the contract's base, the interface it implements and calls
 * through, their event and the struct it stores all come from
 * imports_base.sol, and resolve by id across the compilation. *)

val imports_fixture = "../testdata/differential/expected/imports.json"
val imports_source = "testdata/differential/imports.sol"

Definition imports_unit_def:
  imports_unit = ^(import_artifact imports_fixture imports_source)
End

val () = cv_auto_trans imports_unit_def;

(* Counter.bump is overridden; ICounter.count has no body. Only Point, of
 * imports_base.sol's two structs, is referred to. *)
Theorem imports_unit_resolved:
  LENGTH imports_unit.unit_sources = 2 ∧
  MAP (λc. c.contract_name) imports_unit.unit_contracts = ["Imports"] ∧
  LENGTH (HD imports_unit.unit_contracts).contract_bases = 3 ∧
  MAP (λf. f.fn_name) (HD imports_unit.unit_contracts).contract_functions =
  ["count"; "bump"; "lastSum"; "countOf"; "bump"] ∧
  LENGTH (HD imports_unit.unit_contracts).contract_events = 1 ∧
  EVERY (λs. s.struct_scope ≠ imports_unit.unit_info.node_id ∧
             MEM s.struct_scope imports_unit.unit_sources)
    (HD imports_unit.unit_contracts).contract_structs ∧
  LENGTH (HD imports_unit.unit_contracts).contract_structs = 1
Proof
  EVAL_TAC
QED

(* Without the other file, the base is out of reach. *)
val () = import_error_with Unsupported
  (artifact_part imports_fixture ["contracts", imports_source])
  "imports without the imported file"
  (artifact_part imports_fixture ["sources", imports_source, "ast"])

(* Custom errors: each revert carries the selector and parameters of the
 * error it names, wherever that is declared: at file level or in an
 * interface base, both in errors_base.sol, or in the contract. *)

val errors_fixture = "../testdata/differential/expected/errors.json"
val errors_source = "testdata/differential/errors.sol"

Definition errors_unit_def:
  errors_unit = ^(import_artifact errors_fixture errors_source)
End

val () = cv_auto_trans errors_unit_def;

(* The errors a body reverts with, in order: selector, parameter count and
 * argument count. *)
Definition revert_errors_def:
  (revert_errors (SrcBlock _ ss) = revert_errors_list ss) ∧
  (revert_errors (SrcIfStatement _ _ t NONE) = revert_errors t) ∧
  (revert_errors (SrcRevertError _ err args _) =
    [(err.error_selector, LENGTH err.error_parameters, LENGTH args)]) ∧
  (revert_errors _ = []) ∧
  (revert_errors_list [] = []) ∧
  (revert_errors_list (s :: ss) = revert_errors s ++ revert_errors_list ss)
End

Theorem errors_reverts_resolved:
  FLAT (MAP (λf. revert_errors f.fn_body)
          (HD errors_unit.unit_contracts).contract_functions) =
  [([0xdbw; 0x42w; 0x14w; 0x4dw], 3, 3); ([0x8ew; 0x4aw; 0x23w; 0xd6w], 1, 1);
   ([0x3dw; 0xb2w; 0xa1w; 0x2aw], 0, 0); ([0x05w; 0x6ew; 0xe4w; 0xfaw], 3, 3)]
Proof
  EVAL_TAC
QED

(* type(T).max and type(T).min: integer types only. *)

Definition type_bounds_unit_def:
  type_bounds_unit = ^(import_artifact
    "../testdata/differential/expected/type_bounds.json"
    "testdata/differential/type_bounds.sol")
End

val () = cv_auto_trans type_bounds_unit_def;

Theorem type_bound_values:
  type_bound "min" (UintT 8) = SOME 0 ∧
  type_bound "max" (UintT 8) = SOME 255 ∧
  type_bound "min" (IntT 8) = SOME (-128) ∧
  type_bound "max" (IntT 8) = SOME 127 ∧
  type_bound "max" (UintT 256) = SOME (&(2 ** 256) - 1) ∧
  type_bound "min" (IntT 256) = SOME (-&(2 ** 255)) ∧
  type_bound "max" BoolT = NONE ∧
  type_bound "interfaceId" (UintT 8) = NONE
Proof
  EVAL_TAC
QED

Definition enum_bounds_unit_def:
  enum_bounds_unit = ^(import_artifact
    "../testdata/differential/expected/enum_bounds.json"
    "testdata/differential/enum_bounds.sol")
End

val () = cv_auto_trans enum_bounds_unit_def;

Theorem enum_bounds_valid:
  valid_src_unit enum_bounds_unit
Proof
  CONV_TAC cv_eval
QED

val () = expect_function_lines "unknown enum type member"
  "../testdata/differential/expected/enum_bounds.json"
  "testdata/differential/enum_bounds.sol" "fileBounds"
  (edit_first "MemberAccess" (set_field "memberName" (JSON.STRING "middle")))
  ["unsupported enum type member"]

val () = expect_function_lines "unknown enum bound declaration"
  "../testdata/differential/expected/enum_bounds.json"
  "testdata/differential/enum_bounds.sol" "fileBounds"
  (edit_first "Identifier" (set_field "referencedDeclaration" (JSON.INT 999999)))
  ["unknown enum declaration"]

(* Internal library functions are plain calls with an attached receiver
 * retained as argument 0, including receivers that change data location. *)

val using_fixture = "../testdata/differential/expected/using_for.json"
val using_source = "testdata/differential/using_for.sol"
val using_ast = artifact_part using_fixture ["sources", using_source, "ast"]
val using_contracts = artifact_part using_fixture ["contracts", using_source]

(* A virtual modifier with no override still runs its own body. *)
val () = ignore (import_source_unit []
  (edit_first "ModifierDefinition" (set_field "virtual" (JSON.BOOL true)) using_ast)
  using_contracts)

val virtual_fixture = "../testdata/differential/expected/virtual_modifiers.json"
val virtual_source = "testdata/differential/virtual_modifiers.sol"
val virtual_ast = artifact_part virtual_fixture ["sources", virtual_source, "ast"]
val virtual_contracts = artifact_part virtual_fixture ["contracts", virtual_source]

fun in_modifier owner name change =
  edit_first_where
    (fn v => is_node "ContractDefinition" v andalso
             JSONUtil.asString (JSONUtil.get (v, [JSONUtil.SEL "name"])) = owner) owner
    (edit_first_where
      (fn v => is_node "ModifierDefinition" v andalso
               JSONUtil.asString (JSONUtil.get (v, [JSONUtil.SEL "name"])) = name) name change)

(* An unused overridden body must not reject its derived implementation. *)
val () =
  if import_rejection []
       (in_modifier "ModifierRight" "stamp"
          (edit_first "Block" (set_field "nodeType" (JSON.STRING "UnknownStatement")))
          virtual_ast) virtual_contracts = NONE
  then () else raise Fail "unused overridden modifier rejected"

(* Failure follows the resolved override, including calls declared in a base. *)
val () =
  case import_rejection []
    (in_modifier "VirtualModifiers" "stamp"
       (edit_first "Block" (set_field "nodeType" (JSON.STRING "UnknownStatement")))
       virtual_ast) virtual_contracts of
    SOME (UnsupportedFunction, reason) =>
      if String.isSubstring "unsupported statement UnknownStatement" reason then ()
      else raise Fail reason
  | _ => raise Fail "failed modifier override not propagated"

val () =
  case import_rejection []
    (in_modifier "VirtualModifiers" "gate" (set_field "body" JSON.NULL)
       virtual_ast) virtual_contracts of
    SOME (UnsupportedFunction, reason) =>
      if String.isSubstring "modifier without a body" reason then ()
      else raise Fail reason
  | _ => raise Fail "unresolved bodyless modifier not rejected"

(* Only a modifier's returns may lack functionReturnParameters (the compiler
 * gives them none); a function's must have it. *)
val modifiers_fixture = "../testdata/differential/expected/modifiers.json"
val modifiers_source = "testdata/differential/modifiers.sol"
val modifiers_ast = artifact_part modifiers_fixture ["sources", modifiers_source, "ast"]
val modifiers_contracts = artifact_part modifiers_fixture ["contracts", modifiers_source]

val () = ignore (import_source_unit [] modifiers_ast modifiers_contracts)

(* Root.selected has a modifier used only by its overridden body.
 * The declaration selector should record no static call and leave that
 * modifier out of the import. *)
val () =
  let
    fun field name t = Lib.assoc name (snd (TypeBase.dest_record t))
    fun items name t = fst (listSyntax.dest_list (field name t))
    val unit = import_artifact "../testdata/differential/expected/super_contexts.json"
      "testdata/differential/super_contexts.sol"
    val [contract] = items "unit_contracts" unit
    val selectors = List.filter
      (fn f => stringSyntax.fromHOLstring (field "fn_name" f) = "selector")
      (items "contract_functions" contract)
  in
    case (selectors, items "contract_modifiers" contract) of
      ([f], [_]) =>
        if null (items "fn_static_calls" f) then ()
        else raise Fail "super selector recorded a static call"
    | _ => raise Fail "super selector imported an unused modifier"
  end

val () =
  case import_rejection []
    (edit_first_where
       (fn v => is_node "FunctionDefinition" v andalso
                JSONUtil.asString (JSONUtil.get (v, [JSONUtil.SEL "name"])) = "early")
       "early"
       (edit_first "Return" (drop_field "functionReturnParameters")) modifiers_ast)
    modifiers_contracts of
    SOME (UnsupportedFunction, reason) =>
      if String.isSubstring "return without return parameters outside a modifier" reason
      then () else raise Fail reason
  | _ => raise Fail "return without return parameters outside a modifier imported"

(* A modifier whose body fails import keeps its header, so the source check
 * still sees it (here a parameter's scope); the functions invoking it are
 * unsupported. *)
fun failed_modifier_body v =
  edit_first "ModifierDefinition"
    (edit_first "ExpressionStatement"
       (set_field "nodeType" (JSON.STRING "UnknownStatement"))) v
val () = edited_unit_with using_contracts "modifier_failed_body"
  (failed_modifier_body using_ast)
val () = edited_unit_with using_contracts "modifier_failed_body_wrong_scope"
  (failed_modifier_body
     (edit_first "ModifierDefinition"
        (edit_first "VariableDeclaration"
           (set_field "scope" (JSON.INT 999999))) using_ast))

Definition using_unit_def:
  using_unit = ^(import_artifact using_fixture using_source)
End

val () = cv_auto_trans using_unit_def;

(* The library functions the contract reaches, and only those: Arith.triple,
 * which only a super call past an interface's declaration reaches, but not
 * Linked's public identity, which only the overridden Hooked.hook calls. *)
Theorem using_unit_library_functions:
  MAP (λc. (c.contract_name, LENGTH c.contract_library_functions))
    using_unit.unit_contracts = [("UsingFor", 10)]
Proof
  EVAL_TAC
QED

(* Contracts of a unit may share library functions and constants, and so
 * their node ids. *)
Definition shared_library_unit_def:
  shared_library_unit =
    using_unit with unit_contracts :=
      using_unit.unit_contracts ++ using_unit.unit_contracts
End

val () = cv_auto_trans shared_library_unit_def;

(* Two contracts share the library's node ids, which the corpus cannot
 * exercise: its units have one contract each. *)
Theorem shared_library_unit_valid:
  valid_src_unit shared_library_unit
Proof
  CONV_TAC cv_eval
QED

fun named ty name v =
  is_node ty v andalso
  JSONUtil.testField "name" (fn JSON.STRING s => s = name | _ => false) v

val () = import_error_with Unsupported using_contracts "file-level using with functions"
  (edit_first "UsingForDirective" (drop_field "libraryName") using_ast)
val () = import_error_with Unsupported using_contracts "contract using with functions"
  (edit_first_where
     (fn v => is_node "UsingForDirective" v andalso
              JSONUtil.testField "libraryName" (named "IdentifierPath" "Arrays") v)
     "using Arrays" (drop_field "libraryName") using_ast)
(* A compilation of two files: the library Arith moves to a file of its own,
 * whose file-level directives the contract reaches through Arith. *)
fun using_unit_split directives =
  case using_ast of
    JSON.OBJECT kvs =>
      let
        val ns = JSONUtil.arrayMap I (JSONUtil.lookupField using_ast "nodes")
        val (arith, rest) = List.partition (named "ContractDefinition" "Arith") ns
      in
        (JSON.OBJECT
           [("nodeType", JSON.STRING "SourceUnit"), ("id", JSON.INT 999990),
            ("src", JSON.STRING "0:0:1"), ("absolutePath", JSON.STRING "arith.sol"),
            ("nodes", JSON.ARRAY (arith @ directives))],
         JSON.OBJECT
           (map (fn ("nodes", _) => ("nodes", JSON.ARRAY rest) | kv => kv) kvs))
      end
  | _ => raise Fail "using_ast: not an object"

val using_functions_directive =
  JSON.OBJECT [("nodeType", JSON.STRING "UsingForDirective"),
               ("id", JSON.INT 999998), ("src", JSON.STRING "0:0:1"),
               ("functionList", JSON.ARRAY []), ("global", JSON.BOOL false)]

val _ =
  let val (arith_unit, rest) = using_unit_split []
  in import_source_unit [arith_unit] rest using_contracts end

val () =
  let val (arith_unit, rest) = using_unit_split [using_functions_directive]
  in
    import_units_error_with Unsupported [arith_unit] using_contracts
      "using with functions in another file" rest
  end

val () = import_error_with Unsupported using_contracts "reached library using functions"
  (edit_first_where (named "ContractDefinition" "Arith") "Arith"
     (fn JSON.OBJECT kvs =>
           JSON.OBJECT
             (map (fn ("nodes", JSON.ARRAY ns) =>
                        ("nodes",
                         JSON.ARRAY
                           (ns @ [JSON.OBJECT
                                    [("nodeType", JSON.STRING "UsingForDirective"),
                                     ("id", JSON.INT 999998),
                                     ("src", JSON.STRING "0:0:0"),
                                     ("functionList", JSON.ARRAY []),
                                     ("global", JSON.BOOL false)]]))
                    | kv => kv) kvs)
       | v => v)
     using_ast)
val () = edited_unit_with using_contracts "library_receive"
  (edit_first_where (named "FunctionDefinition" "addBonus") "addBonus"
     (set_field "kind" (JSON.STRING "receive")) using_ast)

Theorem library_receive_rejected:
  ¬valid_src_unit library_receive
Proof
  CONV_TAC cv_eval
QED

(* Selectors retain computed contract receivers. A bare state variable's
 * selector is a function value's, rather than its getter's. *)

val hashes_fixture = "../testdata/differential/expected/hashes.json"
val hashes_source = "testdata/differential/hashes.sol"
val hashes_ast = artifact_part hashes_fixture ["sources", hashes_source, "ast"]
val hashes_base = artifact_part hashes_fixture ["sources", "testdata/differential/hashes_base.sol", "ast"]
val hashes_contracts = artifact_part hashes_fixture ["contracts", hashes_source]

fun member name v =
  is_node "MemberAccess" v andalso
  JSONUtil.testField "memberName" (fn JSON.STRING s => s = name | _ => false) v

fun declaration_id ty name v =
  let
    fun find v =
      if named ty name v then SOME (JSONUtil.lookupField v "id")
      else case v of
             JSON.OBJECT kvs => List.foldl (fn ((_, x), r) => if isSome r then r else find x) NONE kvs
           | JSON.ARRAY vs => List.foldl (fn (x, r) => if isSome r then r else find x) NONE vs
           | _ => NONE
  in
    valOf (find v)
  end

(* The modifiers each fixture imports, by name. modifier_reach leaves out
 * neverRuns, which only an overridden function no call reaches invokes, and
 * brings the library modifier the reached library function names qualified.
 * failed_modifier_invoker imports baseOnly, which only the base implementation
 * that the override's super call runs invokes. *)
local
  fun field name t = Lib.assoc name (snd (TypeBase.dest_record t))
  fun items name t = fst (listSyntax.dest_list (field name t))
  fun node_id m = numSyntax.int_of_term (field "node_id" (field "modifier_info" m))
  fun imports fixture source expected =
    let
      val ast = artifact_part fixture ["sources", source, "ast"]
      val unit = import_artifact fixture source
      val imported = List.concat
        (map (map node_id o items "contract_modifiers") (items "unit_contracts" unit))
      val wanted = map (fn name =>
        JSONUtil.asInt (declaration_id "ModifierDefinition" name ast)) expected
    in
      if length imported = length wanted andalso
         List.all (fn i => mem i imported) wanted then ()
      else raise Fail (source ^ ": imported modifiers differ")
    end
in
  val () = imports "../testdata/differential/expected/modifier_reach.json"
    "testdata/differential/modifier_reach.sol"
    ["viaSuper", "viaStatic", "viaInitializer", "callsStatic", "positive"]
  val () = imports "../testdata/frontend/expected/failed_modifier_invoker.json"
    "testdata/frontend/failed_modifier_invoker.sol" ["mark", "baseOnly", "fixedBody"]
end

fun hashes_error name v = import_units_error_with UnsupportedFunction [hashes_base] hashes_contracts name v

val _ = import_source_unit [hashes_base] hashes_ast hashes_contracts

val _ = import_source_unit [hashes_base]
  (edit_first_where (named "Identifier" "IReceiver") "IReceiver"
     (type_identifier "t_contract$_IReceiver_$1") hashes_ast) hashes_contracts

val () = hashes_error "selector of a state variable through a contract name"
  (edit_first_where (member "total") "this.total"
     (fn m => set_field "expression"
                (type_identifier "t_type$_t_contract$_Hashes_$1"
                   (set_field "referencedDeclaration" (JSON.INT 1)
                      (JSONUtil.lookupField m "expression"))) m) hashes_ast)

val () = hashes_error "selector of a state variable by name"
  (edit_first_where (named "Identifier" "Denied") "Denied"
     (set_field "referencedDeclaration"
        (declaration_id "VariableDeclaration" "total" hashes_ast)) hashes_ast)

(* Every function of the fixture imports, and a parenthesized declaration's
 * selector records no static call. An operand other than a name or a member,
 * here an inline array, still fails closed. *)
local
  val fixture = "../testdata/differential/expected/parenthesized_selectors.json"
  val source = "testdata/differential/parenthesized_selectors.sol"
  val ast = artifact_part fixture ["sources", source, "ast"]
  fun field name t = Lib.assoc name (snd (TypeBase.dest_record t))
  fun items name t = fst (listSyntax.dest_list (field name t))
  val [contract] = items "unit_contracts" (import_artifact fixture source)
  val [declarations] = List.filter
    (fn f => stringSyntax.fromHOLstring (field "fn_name" f) = "declarations")
    (items "contract_functions" contract)
  val computed = edit_first_where (member "selector") "(g).selector"
    (fn m => set_field "expression"
               (set_field "isInlineArray" (JSON.BOOL true)
                  (JSONUtil.lookupField m "expression")) m) ast
in
  val () = if null (function_reasons contract) then ()
           else raise Fail "parenthesized selector rejected"
  val () = if null (items "fn_static_calls" declarations) then ()
           else raise Fail "parenthesized selector recorded a static call"
  val () =
    if List.exists (String.isSubstring "selectors of computed values are not supported")
         (function_reasons (import_source_unit [] computed
            (artifact_part fixture ["contracts", source])))
    then () else raise Fail "inline array selector operand imported"
end

(* Conditionals: the checker takes one whose type is a value or a memory
 * reference. The first conditional is c ? 1 : 300, typed uint16. *)

val conditionals_fixture = "../testdata/differential/expected/conditionals.json"
val conditionals_source = "testdata/differential/conditionals.sol"
val conditionals_ast = artifact_part conditionals_fixture ["sources", conditionals_source, "ast"]
val conditionals_contracts = artifact_part conditionals_fixture ["contracts", conditionals_source]

Definition conditionals_unit_def:
  conditionals_unit = ^(import_artifact conditionals_fixture conditionals_source)
End

val () = cv_auto_trans conditionals_unit_def;

val () = edited_unit_with conditionals_contracts "storage_conditional"
  (edit_first "Conditional" (type_identifier "t_bytes_storage_ptr") conditionals_ast)

(* a storage bytes variable's own type, which decodes unlocated *)
val () = edited_unit_with conditionals_contracts "stored_bytes_conditional"
  (edit_first "Conditional" (type_identifier "t_bytes_storage") conditionals_ast)

val () = edited_unit_with conditionals_contracts "tuple_conditional"
  (edit_first "Conditional" (type_identifier "t_tuple$_t_uint16_$_t_uint16_$") conditionals_ast)

val () = edited_unit_with conditionals_contracts "calldata_conditional"
  (edit_first "Conditional" (type_identifier "t_bytes_calldata_ptr") conditionals_ast)

val () = edited_unit_with conditionals_contracts "function_conditional"
  (edit_first "Conditional" (type_identifier "t_function_internal_pure$__$returns$__$") conditionals_ast)

(* abi.encodeCall imports declared functions and simple receivers. *)

val encode_calls_fixture = "../testdata/differential/expected/encode_calls.json"
val encode_calls_source = "testdata/differential/encode_calls.sol"
val encode_calls_ast = artifact_part encode_calls_fixture ["sources", encode_calls_source, "ast"]
val encode_calls_contracts = artifact_part encode_calls_fixture ["contracts", encode_calls_source]

val _ = import_source_unit [] encode_calls_ast encode_calls_contracts

(* Constants: a number literal initializes a bytes32 constant. *)

val bytes_constants_fixture = "../testdata/differential/expected/bytes_constants.json"
val bytes_constants_source = "testdata/differential/bytes_constants.sol"
val bytes_constants_ast =
  artifact_part bytes_constants_fixture ["sources", bytes_constants_source, "ast"]
val bytes_constants_contracts =
  artifact_part bytes_constants_fixture ["contracts", bytes_constants_source]

Definition bytes_constants_unit_def:
  bytes_constants_unit = ^(import_artifact bytes_constants_fixture bytes_constants_source)
End

val () = cv_auto_trans bytes_constants_unit_def;

(* UDVT signatures are erased, while resolved built-ins are checked against
 * the nominal declaration before lowering. *)
val udvt_fixture = "../testdata/differential/expected/udvt.json"
val udvt_source = "testdata/differential/udvt.sol"
val udvt_ast = artifact_part udvt_fixture ["sources", udvt_source, "ast"]
val udvt_types = artifact_part udvt_fixture
  ["sources", "testdata/differential/udvt_types.sol", "ast"]
val udvt_contracts = artifact_part udvt_fixture ["contracts", udvt_source]

Definition udvt_imported_def:
  udvt_imported = ^(import_source_unit [udvt_types] udvt_ast udvt_contracts)
End
val () = cv_auto_trans udvt_imported_def

Theorem udvt_imported_valid:
  valid_src_unit udvt_imported
Proof
  CONV_TAC cv_eval
QED

val () = import_units_error_with Unsupported [udvt_types] udvt_contracts
  "unknown UDVT declaration"
  (edit_first "UserDefinedTypeName"
     (set_field "referencedDeclaration" (JSON.INT 999999)) udvt_ast)

val () = import_units_error_with UnsupportedFunction [udvt_types] udvt_contracts
  "wrap signature mismatch"
  (edit_first_where (named "FunctionDefinition" "identity") "identity"
     (edit_first_where (member "wrap") "wrap"
       (type_identifier "t_function_wrap_pure$_t_uint256_$returns$_t_uint256_$")) udvt_ast)

val () = import_units_error_with UnsupportedFunction [udvt_types] udvt_contracts
  "operator must be resolved to a pure free function"
  (edit_first_where
     (fn v => is_node "BinaryOperation" v andalso
              isSome (JSONUtil.findField v "function")) "overloaded operator"
     (set_field "function" (declaration_id "FunctionDefinition" "bump" udvt_ast)) udvt_ast)

(* wrap/unwrap between a user-defined value type and a fixed-point type,
 * which the compiler admits only in functions it generates no code for,
 * rejects the function using it. *)
val () =
  let
    fun retype d =
      case JSONUtil.findField d "underlyingType" of
        SOME u => set_field "underlyingType"
                    (type_identifier "t_ufixed64x10"
                       (set_field "name" (JSON.STRING "ufixed64x10") u)) d
      | NONE => raise Fail "Code: no underlying type"
    val edited =
      edit_first_where (named "UserDefinedValueTypeDefinition" "Code") "Code"
        retype udvt_ast
    val reasons =
      function_reasons (import_source_unit [udvt_types] edited udvt_contracts)
  in
    if List.exists (String.isSubstring "wrap/unwrap of a fixed-point type") reasons
    then () else raise Fail "fixed-point wrap: not refused"
  end

(* A getter may replace only an external function, and its references must
 * resolve to function declarations. *)
val override_getters_fixture = "../testdata/differential/expected/override_getters.json"
val override_getters_source = "testdata/differential/override_getters.sol"
val override_getters_ast =
  artifact_part override_getters_fixture ["sources", override_getters_source, "ast"]
val override_getters_contracts =
  artifact_part override_getters_fixture ["contracts", override_getters_source]

val () = import_error_with Unsupported override_getters_contracts "getter overrides a public function"
  (edit_first "FunctionDefinition"
     (set_field "visibility" (JSON.STRING "public")) override_getters_ast)
val () = import_error_with Unsupported override_getters_contracts "getter override reference is missing"
  (edit_first_where
     (fn v => is_node "VariableDeclaration" v andalso
              JSONUtil.testField "name" (fn JSON.STRING s => s = "value" | _ => false) v)
     "overriding variable"
     (set_field "baseFunctions" (JSON.ARRAY [JSON.INT 999999])) override_getters_ast)

Definition transient_unit_def:
  transient_unit = ^(import_artifact
    "../testdata/differential/expected/transient_values.json"
    "testdata/differential/transient_values.sol")
End

Definition byte_mapping_unit_def:
  byte_mapping_unit = ^(import_artifact
    "../testdata/differential/expected/byte_mapping_keys.json"
    "testdata/differential/byte_mapping_keys.sol")
End

val () = cv_auto_trans transient_unit_def;
val () = cv_auto_trans byte_mapping_unit_def;

Theorem transient_and_byte_key_units_valid:
  valid_src_unit transient_unit ∧ valid_src_unit byte_mapping_unit
Proof
  CONV_TAC cv_eval
QED

Theorem transient_and_persistent_layouts_keep_declaration_order:
  MAP (λe. (e.storage_backend, e.storage_slot, e.storage_offset))
    (HD transient_unit.unit_contracts).contract_storage =
  [(PersistentStorage, 42, 0); (TransientStorage, 0, 0);
   (PersistentStorage, 42, 1); (TransientStorage, 0, 1);
   (TransientStorage, 0, 2); (TransientStorage, 0, 4);
   (TransientStorage, 0, 24); (TransientStorage, 0, 28);
   (TransientStorage, 1, 0); (PersistentStorage, 43, 0)]
Proof
  EVAL_TAC
QED

Theorem wrong_storage_backend_rejected:
  ¬storage_layout_ok F (HD transient_unit.unit_contracts).contract_state_variables
    ((HD (HD transient_unit.unit_contracts).contract_storage with
       storage_backend := TransientStorage) ::
     TL (HD transient_unit.unit_contracts).contract_storage) ∧
  ¬storage_layout_ok F (HD transient_unit.unit_contracts).contract_state_variables
    (MAP (λe. e with storage_backend := PersistentStorage)
      (HD transient_unit.unit_contracts).contract_storage)
Proof
  EVAL_TAC
QED

Theorem transient_mapping_and_local_rejected:
  state_variable (HD byte_mapping_unit.unit_contracts).contract_bases
    (HD (HD byte_mapping_unit.unit_contracts).contract_state_variables with
      var_transient := T) = NONE ∧
  variable_type (EL 3 (HD transient_unit.unit_contracts).contract_state_variables) = NONE
Proof
  EVAL_TAC
QED
val literals_fixture = "../testdata/differential/expected/literals.json"
val literals_source = "testdata/differential/literals.sol"
val literals_ast = artifact_part literals_fixture ["sources", literals_source, "ast"]
val literals_contracts = artifact_part literals_fixture ["contracts", literals_source]

fun literal_error name fn_name edit =
  import_error_with UnsupportedFunction literals_contracts name
    (edit_first_where (named "FunctionDefinition" fn_name) fn_name
       (edit_first "Literal" edit) literals_ast)

val () = literal_error "unknown subdenomination" "units"
  (set_field "subdenomination" (JSON.STRING "years"))

val () = literal_error "subdenomination on a boolean" "units"
  (set_field "kind" (JSON.STRING "bool"))

val () = literal_error "subdenomination on an address" "units"
  (type_identifier "t_address")

val () = literal_error "short address literal" "addressValue"
  (set_field "value" (JSON.STRING "0x1234"))

val () = literal_error "nonhex address literal" "addressValue"
  (set_field "value" (JSON.STRING "0xgg175474E89094C44Da98b954EedeAC495271d0F"))

val () = literal_error "invalid hex string" "strings"
  (set_field "hexValue" (JSON.STRING "gg"))

val () = List.app (fn (name, spelling) =>
    literal_error name "addressValue" (set_field "value" (JSON.STRING spelling)))
  [("leading address separator", "0x_0000000000000000000000000000000000000001"),
   ("trailing address separator", "0x0000000000000000000000000000000000000001_"),
   ("consecutive address separators", "0x0000__000000000000000000000000000000000001")]

(* Unlinked constructor bytecode rejects the affected functions at the new
 * expression, including artifacts whose output selection omits linkReferences. *)
val () =
  let
    val artifact = JSONParser.parseFile
      "../testdata/differential/expected/contract_creation.json"
    val source = "testdata/differential/contract_creation.sol"
    val path = ["output", "contracts",
      "testdata/differential/contract_creation_child.sol", "CreatedChild", "evm", "bytecode"]
    fun edit [] f v = f v
      | edit (k :: ks) f v =
          set_field k (edit ks f (JSONUtil.get (v, [JSONUtil.SEL k]))) v
    fun check what change expected =
      let
        val (unit, blockers) = import_artifact_unit_blockers (edit path change artifact) source
        val reasons = function_reasons unit
      in
        if null blockers andalso not (null reasons) andalso
           List.exists (fn r => String.isSubstring "NewExpression " r andalso
                                String.isSubstring expected r) reasons
        then () else raise Fail (what ^ ": expected a creation-node blocker")
      end
    val () = check "creation placeholder"
      (set_field "object" (JSON.STRING "__$0123456789012345678901234567890123$__"))
      "non-hexadecimal byte or unaccounted library placeholder"
    val () = check "creation nonempty link references"
      (fn JSON.OBJECT fields => JSON.OBJECT (("linkReferences",
         JSON.OBJECT [("library.sol", JSON.OBJECT [])]) :: fields)
        | v => v) "legacy bytecode may contain library links"
    val (unit, blockers) = import_artifact_unit_blockers artifact source
    val () = if null blockers andalso null (function_reasons unit) then ()
             else raise Fail "hex creation bytecode with omitted links rejected"
  in () end

(* A unit imported alone has only its own contracts' code, so creating a
 * contract another unit defines is refused. *)
val () =
  let
    val fixture = "../testdata/differential/expected/contract_creation.json"
    val source = "testdata/differential/contract_creation.sol"
    val units = case artifact_part fixture ["sources"] of
                  JSON.OBJECT kvs => map (fn (_, s) => JSONUtil.get (s, [JSONUtil.SEL "ast"])) kvs
                | _ => raise Fail "sources: not an object"
    val (unit, blockers) = import_source_unit_blockers units
      (artifact_part fixture ["sources", source, "ast"])
      (artifact_part fixture ["contracts", source])
  in
    if List.exists (String.isSubstring "no creation bytecode") (blockers @ function_reasons unit)
    then () else raise Fail "single-unit import created another unit's contract"
  end

(* A contract the artifact has no output for has no deployed bytecode. *)
val () =
  (ignore (artifact_deployed_bytecode
     "../testdata/differential/expected/contract_creation.json"
     "testdata/differential/contract_creation.sol" "Missing");
   raise Fail "missing contract: deployed bytecode read")
  handle ImportError msg =>
    if String.isSubstring "no deployed bytecode for Missing" msg then ()
    else raise Fail msg

(* The unit's contracts: the one named, or else those no concrete contract of
 * the source inherits and whose code no other concrete contract embeds. *)
val () =
  let
    fun field name t = Lib.assoc name (snd (TypeBase.dest_record t))
    fun check name contract expected =
      let
        val artifact = JSONParser.parseFile ("../testdata/differential/expected/" ^ name ^ ".json")
        val (unit, _) = import_contract_artifact_unit_blockers artifact
                          ("testdata/differential/" ^ name ^ ".sol") contract
        val names = map (stringSyntax.fromHOLstring o field "contract_name")
                      (fst (listSyntax.dest_list (field "unit_contracts" unit)))
      in
        if names = expected then ()
        else raise Fail (name ^ ": unit contracts " ^ String.concatWith ", " names)
      end
  in
    (* a concrete base before its abstract child *)
    check "abstract_child_unit" NONE ["AbstractChildData"];
    check "contract_selection" NONE ["SelectionStub", "SelectionProxy", "SelectionOther"];
    check "contract_selection" (SOME "SelectionProxy") ["SelectionProxy"];
    (* TypeMembersChild is created by TypeMembers *)
    check "type_members" NONE ["TypeMembers"];
    ((check "contract_selection" (SOME "Missing") [];
      raise Fail "contract_selection: a missing contract selected")
     handle ImportError _ => ())
  end

(* Without a selected contract, a contract whose code a concrete contract
 * embeds (creationCode, also through a base; runtimeCode; new in a free
 * function) is not one of the unit's. type(..).name embeds no code, so its
 * unit keeps both contracts, which elaboration rejects as more than one
 * contract; an abstract contract nothing inherits, or a library, embeds none
 * (testdata/frontend/helper_*.sol). Each imports without blockers. *)
val () =
  let
    fun field name t = Lib.assoc name (snd (TypeBase.dest_record t))
    val artifact = JSONParser.parseFile "../testdata/frontend/expected/helper_contracts.json"
    fun check name expected =
      let
        val (unit, blockers) = import_artifact_unit_blockers artifact
                                 ("testdata/frontend/helper_" ^ name ^ ".sol")
        val names = map (stringSyntax.fromHOLstring o field "contract_name")
                      (fst (listSyntax.dest_list (field "unit_contracts" unit)))
      in
        if names = expected andalso null blockers then ()
        else raise Fail ("helper_" ^ name ^ ": unit contracts " ^ String.concatWith ", " names ^
                         "; blockers " ^ String.concatWith "; " blockers)
      end
  in
    check "creation_code" ["CreationCodeMain"];
    check "runtime_code" ["RuntimeCodeMain"];
    check "free_function" ["FreeFunctionMain"];
    check "name" ["NameHelper", "NameMain"];
    check "unused_abstract" ["UnusedAbstractMain"];
    check "library" ["LibraryMain"]
  end

(* An abstract contract selected by name is rejected: it has no bytecode. *)
val () =
  let
    val artifact = JSONParser.parseFile
      "../testdata/differential/expected/abstract_child_unit.json"
    val (_, blockers) = import_contract_artifact_unit_blockers artifact
      "testdata/differential/abstract_child_unit.sol" (SOME "AbstractChildLogic")
  in
    if List.exists (String.isSubstring "abstract contract has no bytecode") blockers
    then () else raise Fail "abstract contract selected: not rejected"
  end

(* A contract the source does not define cannot be selected. *)
val () =
  (ignore (import_contract_artifact_unit_blockers
     (JSONParser.parseFile "../testdata/differential/expected/abstract_child_unit.json")
     "testdata/differential/abstract_child_unit.sol" (SOME "Missing"));
   raise Fail "missing contract selected: not rejected")
  handle ImportError msg =>
    if String.isSubstring "no contract Missing in the source" msg then ()
    else raise Fail ("missing contract selected: " ^ msg)

(* abi.encodeWithSignature keeps its signature as its first argument, a
 * literal or not (a parameter, a state variable, a struct field), as
 * abi.encodeWithSelector keeps its selector. *)
local
  val fixture = "../testdata/differential/expected/abi_signatures.json"
  val source = "testdata/differential/abi_signatures.sol"
  val unit_tm =
    import_source_unit []
      (artifact_part fixture ["sources", source, "ast"])
      (artifact_part fixture ["contracts", source])
  fun const_name tm = if is_const tm then fst (dest_const tm) else ""
  fun signature_call tm =
    case strip_comb tm of
      (c, [_, _, form, _, _]) =>
        const_name c = "SrcAbiEncode" andalso const_name form = "AbiWithSignature"
    | _ => false
  val firsts =
    List.map (fn tm => case fst (listSyntax.dest_list (el 4 (snd (strip_comb tm)))) of
                         first :: _ => const_name (fst (strip_comb first))
                       | [] => raise Fail "abi_signatures: a signature call without arguments")
      (find_terms signature_call unit_tm)
in
  val () =
    List.app (fn kind =>
      if List.exists (fn k => k = kind) firsts then ()
      else raise Fail ("abi_signatures: no signature given as " ^ kind))
    ["SrcLiteral", "SrcIdentifier", "SrcMemberAccess"]
end
