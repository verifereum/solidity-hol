(* Static environment and well-formedness for the stage-2 pure core, with
 * value-type state variables.
 *
 * Admitted: scalar/convert/tuple/internal-call definitions, reads of state
 * variables, capture of locals and state variables and scalar writes to them,
 * and structured control flow. Bindings hold elementary types, enums,
 * user-defined value types and internal function values, plus located memory
 * and calldata byte sequences; calls through function values are admitted.
 * External function values are deferred; contract types
 * are deferred until contract metadata (payability, bases) is in the
 * environment. Typed storage references support struct fields, mappings and
 * arrays, with scalar leaf reads/captures. Aggregate copies and external calls
 * remain rejected until their validation rules exist.
 *)
Theory solidityCoreWf
Ancestors
  solidityCore alist list option
Libs
  cv_transLib wordsLib intLib

Datatype:
  core_environment = <|
    procedures : (ast_id # core_procedure) list;
    state_variables : (ast_id # core_state_variable) list;
    immutables : (ast_id # sol_type) list;
    struct_layouts : (ast_id # core_struct_layout) list;
    type_declarations : (ast_id # core_type_declaration) list;
    function_ids : (ast_id # num) list;
    creation_function_ids : ast_id list
  |>
End

Definition core_program_environment_def:
  core_program_environment (prog : core_program) = <|
    procedures := MAP (λp. (p.procedure_id, p)) prog.procedures;
    state_variables := MAP (λv. (v.state_id, v)) prog.state_variables;
    immutables := prog.immutables;
    struct_layouts := MAP (λs. (s.struct_id, s)) prog.struct_layouts;
    type_declarations := prog.type_declarations;
    function_ids := prog.function_ids;
    creation_function_ids := prog.creation_function_ids
  |>
End

Definition lookup_procedure_def:
  lookup_procedure env f = ALOOKUP env.procedures f
End

Definition lookup_state_variable_def:
  lookup_state_variable env x = ALOOKUP env.state_variables x
End

Definition lookup_struct_layout_def:
  lookup_struct_layout env id = ALOOKUP env.struct_layouts id
End

Definition lookup_enum_def:
  lookup_enum env id =
    case ALOOKUP env.type_declarations id of
      SOME (EnumDeclaration members) => SOME members
    | _ => NONE
End

Definition lookup_user_value_def:
  lookup_user_value env id =
    case ALOOKUP env.type_declarations id of
      SOME (UserValueDeclaration ty) => SOME ty
    | _ => NONE
End

Definition lookup_struct_def:
  lookup_struct env id =
    case ALOOKUP env.type_declarations id of
      SOME (StructDeclaration fields) => SOME fields
    | _ => NONE
End

(* Types *)

Definition is_elementary_type_def[simp]:
  (is_elementary_type BoolT ⇔ T) ∧
  (is_elementary_type (UintT _) ⇔ T) ∧
  (is_elementary_type (IntT _) ⇔ T) ∧
  (is_elementary_type (AddressT _) ⇔ T) ∧
  (is_elementary_type (FixedBytesT _) ⇔ T) ∧
  (is_elementary_type _ ⇔ F)
End

(* A value read or stored as a whole: an elementary type, enum, function type
 * or fixed-point type. *)
Definition is_stored_scalar_type_def[simp]:
  (is_stored_scalar_type (EnumT _) ⇔ T) ∧
  (is_stored_scalar_type (FunctionT _ _ _ _) ⇔ T) ∧
  (is_stored_scalar_type (FixedPointT _ _ _) ⇔ T) ∧
  (is_stored_scalar_type ty ⇔ is_elementary_type ty)
End

(* Whether a mapping is reachable through array elements and struct fields.
 * The fuel bounds the struct nesting depth: a reachable mapping is reachable
 * without revisiting a struct, so the number of declarations suffices and
 * recursive structs terminate.
 *)
Definition mapping_reachable_def:
  (mapping_reachable env (n : num) (MappingT _ _) ⇔ T) ∧
  (mapping_reachable env n (ArrayT ty _) ⇔ mapping_reachable env n ty) ∧
  (mapping_reachable env n (StructT id) ⇔
    if n = 0 then F else
    case lookup_struct env id of
      SOME fields => mapping_reachable_types env (n - 1) (MAP SND fields)
    | NONE => F) ∧
  (mapping_reachable env n _ ⇔ F) ∧
  (mapping_reachable_types env n [] ⇔ F) ∧
  (mapping_reachable_types env n (ty :: tys) ⇔
    mapping_reachable env n ty ∨ mapping_reachable_types env n tys)
Termination
  WF_REL_TAC ‘inv_image ($< LEX $<) (λx. case x of
    INL (env, n, ty) => (n, sol_type_size ty)
  | INR (env, n, tys) => (n, list_size sol_type_size tys))’ >>
  rw[list_size_def]
End

(* The bytes a value type occupies in a storage slot. An enum takes one byte;
 * user-defined value types are not stored yet.
 *)
Definition storage_bytes_def:
  storage_bytes ty =
    case ty of
      BoolT => SOME 1
    | EnumT _ => SOME 1
    | UintT n => SOME (n DIV 8)
    | IntT n => SOME (n DIV 8)
    | AddressT _ => SOME 20
    | FixedBytesT n => SOME n
    | FixedPointT _ n _ => SOME (n DIV 8)
    | FunctionT InternalFn _ _ _ => SOME 8
    | FunctionT ExternalFn _ _ _ => SOME 24
    | _ => NONE
End

(* ReferenceType represents a captured storage location, even at a scalar
 * leaf. Struct declarations resolve through the environment's layout table.
 *)
Definition elementary_storage_type_ok_def:
  (elementary_storage_type_ok BoolT ⇔ T) ∧
  (elementary_storage_type_ok (UintT n) ⇔ valid_int_width n) ∧
  (elementary_storage_type_ok (IntT n) ⇔ valid_int_width n) ∧
  (elementary_storage_type_ok (AddressT _) ⇔ T) ∧
  (elementary_storage_type_ok (FixedBytesT n) ⇔ valid_fixed_bytes_width n) ∧
  (elementary_storage_type_ok (FixedPointT _ bits decimals) ⇔
    valid_fixed_point bits decimals) ∧
  (elementary_storage_type_ok _ ⇔ F)
End

(* Fixed arrays start on a slot boundary, including each nested row. Scalar
 * elements share slots without straddling a boundary. *)
Definition fixed_storage_slots_def:
  fixed_storage_slots env ty =
    case ty of
      ArrayT element (SOME n) =>
        if n = 0 then NONE else
        (case storage_bytes element of
           SOME b =>
             if b = 0 ∨ 32 < b then NONE else
             let per_slot = 32 DIV b in
             SOME ((n + per_slot - 1) DIV per_slot)
         | NONE => OPTION_MAP (λslots. n * slots)
                     (fixed_storage_slots env element))
    | BytesT => SOME 1
    | StringT => SOME 1
    | ArrayT _ NONE => SOME 1
    | MappingT _ _ => SOME 1
    | StructT id => OPTION_MAP (λs. s.struct_slots) (lookup_struct_layout env id)
    | _ => OPTION_MAP (K 1) (storage_bytes ty)
Termination
  WF_REL_TAC ‘measure (sol_type_size o SND)’
End

Definition is_function_type_def[simp]:
  (is_function_type (FunctionT _ _ _ _) ⇔ T) ∧
  (is_function_type _ ⇔ F)
End

(* The compiler declares, copies and reads fixed-point values but implements
 * no operation on them, nor stores, ABI or memory: those uses fail closed. *)
Definition is_fixed_point_type_def[simp]:
  (is_fixed_point_type (FixedPointT _ _ _) ⇔ T) ∧
  (is_fixed_point_type _ ⇔ F)
End

Definition byte_sequence_type_def:
  byte_sequence_type ty ⇔ ty = BytesT ∨ ty = StringT
End

(* The ABI has an encoding for external functions and ordinary scalars, not
 * for fixed-point types. *)
Definition abi_scalar_type_def:
  (abi_scalar_type (FunctionT kind _ _ _) ⇔ kind = ExternalFn) ∧
  (abi_scalar_type (FixedPointT _ _ _) ⇔ F) ∧
  (abi_scalar_type ty ⇔ is_stored_scalar_type ty)
End

(* A packed array element is a scalar or a positive-length fixed array
 * of packed elements laid out in place. *)
Definition packed_element_type_def:
  (packed_element_type (ArrayT item (SOME k)) ⇔
    0 < k ∧ valid_array_length (SOME k) ∧ packed_element_type item) ∧
  (packed_element_type ty ⇔ abi_scalar_type ty)
End

(* Packed ABI arrays contain one full ABI word per scalar leaf. *)
Definition packed_type_def:
  packed_type ty ⇔
    abi_scalar_type ty ∨
    case ty of
      LocatedT MemoryLoc element =>
        byte_sequence_type element ∨
        (case element of ArrayT item length =>
           valid_array_length length ∧ packed_element_type item
         | _ => F)
    | _ => F
End

(* Byte-sequence keys accept ABI byte operands in their original location,
 * including literals, without allocating a memory object. *)
Definition mapping_key_type_def:
  mapping_key_type key =
    if byte_sequence_type key then LocatedT MemoryLoc key else key
End

(* Whether an encoding of the type has a fixed size, with no offsets. *)
Definition static_object_type_def:
  (static_object_type env (fuel : num) (ArrayT element (SOME n)) ⇔
    static_object_type env fuel element) ∧
  (static_object_type env fuel (ArrayT element NONE) ⇔ F) ∧
  (static_object_type env fuel (StructT id) ⇔
    if fuel = 0 then F else
    case lookup_struct env id of
      SOME fields => static_object_types env (fuel - 1) (MAP SND fields)
    | NONE => F) ∧
  (static_object_type env fuel ty ⇔ ¬byte_sequence_type ty) ∧
  (static_object_types env fuel [] ⇔ T) ∧
  (static_object_types env fuel (ty :: tys) ⇔
    static_object_type env fuel ty ∧ static_object_types env fuel tys)
Termination
  WF_REL_TAC ‘inv_image ($< LEX $<) (λx. case x of
    INL (env, fuel, ty) => (fuel, sol_type_size ty)
  | INR (env, fuel, tys) => (fuel, list_size sol_type_size tys))’ >>
  rw[list_size_def]
End

(* The objects a reference in each data location may denote. Storage holds
 * byte sequences, arrays, mappings and structs; their shape against the
 * environment is storage_type_ok's. Memory and calldata hold byte sequences,
 * structs, and arrays whose elements are stored scalars or, as pointers,
 * other objects in the same location; memory_type_ok checks struct fields.
 * Array elements are unlocated: element_type adds the location on access. *)
Definition located_object_shape_def:
  (located_object_shape StorageLoc ty ⇔
    case ty of
      ArrayT _ _ => T
    | MappingT _ _ => T
    | StructT _ => T
    | _ => byte_sequence_type ty) ∧
  (located_object_shape loc (ArrayT element length) ⇔
    valid_array_length length ∧
    ((is_stored_scalar_type element ∧ valid_type_shape element) ∨
     located_object_shape loc element)) ∧
  (located_object_shape loc (StructT _) ⇔ T) ∧
  (located_object_shape loc ty ⇔ byte_sequence_type ty)
End

(* Located values: references to an object in a data location. *)
Definition located_value_type_def:
  (located_value_type (LocatedT loc ty) ⇔ located_object_shape loc ty) ∧
  (located_value_type _ ⇔ F)
End

(* Check signatures throughout the type syntax. Struct declarations are
 * checked separately, so a function signature can refer back to its struct. *)
Definition function_type_ok_def:
  (function_type_ok (FunctionT kind m ps rs) ⇔
    (kind = InternalFn ⇒ m ≠ PayableMut) ∧
    function_parameters_ok ps ∧ function_parameters_ok rs) ∧
  (function_type_ok (ArrayT ty _) ⇔ function_type_ok ty) ∧
  (function_type_ok (MappingT key value) ⇔
    function_type_ok key ∧ function_type_ok value) ∧
  (function_type_ok (LocatedT _ ty) ⇔ function_type_ok ty) ∧
  (function_type_ok _ ⇔ T) ∧
  (function_parameters_ok [] ⇔ T) ∧
  (function_parameters_ok (ty :: tys) ⇔
    (is_value_type ty ∨ located_value_type ty) ∧
    function_type_ok ty ∧ function_parameters_ok tys)
Termination
  WF_REL_TAC ‘measure (λx. case x of
    INL ty => sol_type_size ty
  | INR tys => list_size sol_type_size tys)’ >>
  rw[solidityASTTheory.sol_type_size_def, list_size_def]
End

(* The structs a memory or calldata object type reaches are declared, and each
 * field is a stored scalar or, as a pointer, an object in the same location
 * (memory and calldata objects share a shape): no mapping.
 * seen holds the structs on the path from the root, each with whether a
 * dynamic array lies between it and here: a struct may reach itself only
 * through a dynamic array, whose empty value ends the recursion. The fuel
 * bounds the distinct structs on a path. *)
Definition memory_type_ok_def:
  (memory_type_ok env (n : num) seen (ArrayT element NONE) ⇔
    memory_type_ok env n (MAP (λp. (FST p, T)) seen) element) ∧
  (memory_type_ok env n seen (ArrayT element (SOME _)) ⇔
    memory_type_ok env n seen element) ∧
  (memory_type_ok env n seen (StructT id) ⇔
    case ALOOKUP seen id of
      SOME crossed => crossed
    | NONE =>
        if n = 0 then F else
        case lookup_struct env id of
          SOME fields =>
            memory_fields_ok env (n - 1) ((id, F) :: seen) (MAP SND fields)
        | NONE => F) ∧
  (memory_type_ok env n seen (EnumT id) ⇔ IS_SOME (lookup_enum env id)) ∧
  (memory_type_ok env n seen (FixedPointT _ _ _) ⇔ F) ∧
  (memory_type_ok env n seen (FunctionT k m ps rs) ⇔
    function_type_ok (FunctionT k m ps rs) ∧
    valid_type_shape (FunctionT k m ps rs)) ∧
  (memory_type_ok env n seen _ ⇔ T) ∧
  (memory_fields_ok env n seen [] ⇔ T) ∧
  (memory_fields_ok env n seen (ty :: tys) ⇔
    ((is_stored_scalar_type ty ∨ located_object_shape MemoryLoc ty) ∧
     memory_type_ok env n seen ty) ∧
    memory_fields_ok env n seen tys)
Termination
  WF_REL_TAC ‘inv_image ($< LEX $<) (λx. case x of
    INL (env, n, seen, ty) => (n, sol_type_size ty)
  | INR (env, n, seen, tys) => (n, list_size sol_type_size tys))’ >>
  rw[list_size_def]
End

Definition storage_type_ok_def:
  (storage_type_ok env (ArrayT element (SOME n)) ⇔
    0 < n ∧ n < 2 ** 256 ∧ storage_type_ok env element ∧
    IS_SOME (fixed_storage_slots env (ArrayT element (SOME n)))) ∧
  (storage_type_ok env (MappingT key value) ⇔
    ((is_stored_scalar_type key ∧ ¬is_function_type key ∧
      storage_type_ok env key) ∨ byte_sequence_type key) ∧
    storage_type_ok env value) ∧
  (storage_type_ok env (ArrayT element NONE) ⇔ storage_type_ok env element) ∧
  (storage_type_ok env (StructT id) ⇔ IS_SOME (lookup_struct_layout env id)) ∧
  (storage_type_ok env (EnumT id) ⇔ IS_SOME (lookup_enum env id)) ∧
  (storage_type_ok env (FunctionT k m ps rs) ⇔
    function_type_ok (FunctionT k m ps rs) ∧
    valid_type_shape (FunctionT k m ps rs)) ∧
  (storage_type_ok env BytesT ⇔ T) ∧
  (storage_type_ok env StringT ⇔ T) ∧
  (storage_type_ok env ty ⇔ elementary_storage_type_ok ty)
End

(* Every leaf of an ABI object must have an ABI representation. *)
Definition abi_object_leaves_ok_def:
  (abi_object_leaves_ok env (n : num) (ArrayT element _) ⇔
    abi_object_leaves_ok env n element) ∧
  (abi_object_leaves_ok env n (StructT id) ⇔
    if n = 0 then F else
    case lookup_struct env id of
      SOME fields => abi_object_fields_ok env (n - 1) (MAP SND fields)
    | NONE => F) ∧
  (abi_object_leaves_ok env n ty ⇔ byte_sequence_type ty ∨ abi_scalar_type ty) ∧
  (abi_object_fields_ok env n [] ⇔ T) ∧
  (abi_object_fields_ok env n (ty :: tys) ⇔
    abi_object_leaves_ok env n ty ∧ abi_object_fields_ok env n tys)
Termination
  WF_REL_TAC ‘inv_image ($< LEX $<) (λx. case x of
    INL (env, n, ty) => (n, sol_type_size ty)
  | INR (env, n, tys) => (n, list_size sol_type_size tys))’ >>
  rw[list_size_def]
End

(* Calldata is read through the ABI codec. Check its leaves at every
 * binding, including local references that never cross an ABI boundary. *)
Definition located_layout_ok_def:
  located_layout_ok env loc ty ⇔
    located_object_shape loc ty ∧ (loc = StorageLoc ⇒ storage_type_ok env ty) ∧
    (loc ≠ StorageLoc ⇒ memory_type_ok env (LENGTH env.type_declarations) [] ty) ∧
    (loc = CalldataLoc ⇒ abi_object_leaves_ok env (LENGTH env.type_declarations) ty)
End

(* Environment-aware type validation: declared ids resolve, and memory and
 * calldata types reach no mapping, including through struct fields.
 * valid_type_shape checks only the type's own structure.
 * A function value is a dispatch id or an address and selector. The
 * memory and calldata layouts of its arguments and results are
 * checked when a call uses them.
 *)
Definition declared_type_ok_def:
  (declared_type_ok env (ArrayT ty _) ⇔ declared_type_ok env ty) ∧
  (declared_type_ok env (MappingT key value) ⇔
    declared_type_ok env key ∧ declared_type_ok env value) ∧
  (declared_type_ok env (StructT id) ⇔ IS_SOME (lookup_struct env id)) ∧
  (declared_type_ok env (EnumT id) ⇔ IS_SOME (lookup_enum env id)) ∧
  (declared_type_ok env (UserValueT id) ⇔ IS_SOME (lookup_user_value env id)) ∧
  (declared_type_ok env (ContractT _) ⇔ F) ∧
  (declared_type_ok env (FunctionT k m parameters returns) ⇔
    function_type_ok (FunctionT k m parameters returns) ∧
    declared_types_ok env parameters ∧
    declared_types_ok env returns ∧
    EVERY (λty. case ty of
                  LocatedT loc element =>
                    loc = StorageLoc ⇒ located_layout_ok env loc element
                | _ => T) (parameters ++ returns)) ∧
  (declared_type_ok env (LocatedT loc ty) ⇔
    declared_type_ok env ty ∧
    (loc ≠ StorageLoc ⇒
     ¬mapping_reachable env (LENGTH env.type_declarations) ty)) ∧
  (declared_type_ok env _ ⇔ T) ∧
  (declared_types_ok env [] ⇔ T) ∧
  (declared_types_ok env (ty :: tys) ⇔
    declared_type_ok env ty ∧ declared_types_ok env tys)
Termination
  WF_REL_TAC ‘measure (λx. case x of
    INL (env, ty) => sol_type_size ty
  | INR (env, tys) => list_size sol_type_size tys)’ >>
  rw[solidityASTTheory.sol_type_size_def, list_size_def]
End

(* Check both the object's layout and the types named in it. *)
Definition located_type_ok_def:
  located_type_ok env loc ty ⇔
    located_layout_ok env loc ty ∧ declared_type_ok env (LocatedT loc ty)
End

(* Stage 2 bindings, parameters and returns are value types: an internal
 * function type only as function_type_ok admits it. *)
Definition core_scalar_type_def:
  core_scalar_type env ty ⇔
    is_value_type ty ∧ function_type_ok ty ∧ valid_type_shape ty ∧
    declared_type_ok env ty
End

(* A scalar held behind a reference. *)
Definition reference_scalar_type_def:
  reference_scalar_type env ty ⇔
    core_scalar_type env ty ∧ IS_SOME (storage_bytes ty)
End

(* The type of an element of a memory or calldata array, or of a field of a
 * memory struct: a value, or a reference in the object's location. *)
Definition element_type_def:
  element_type loc element =
    if is_stored_scalar_type element then element else LocatedT loc element
End

(* Indexed values share their element type independently of their layout. *)
Definition indexed_element_type_def:
  indexed_element_type ty =
    case ty of
      FixedBytesT k => if valid_fixed_bytes_width k then SOME (FixedBytesT 1) else NONE
    | LocatedT loc BytesT =>
        if located_value_type ty then SOME (FixedBytesT 1) else NONE
    | LocatedT loc (ArrayT element length) =>
        if located_value_type ty then SOME (element_type loc element) else NONE
    | _ => NONE
End

(* Scalars and memory or calldata objects with an ABI representation. *)
Definition abi_type_ok_def:
  abi_type_ok env ty ⇔
    (abi_scalar_type ty ∧ valid_type_shape ty ∧ declared_type_ok env ty) ∨
    case ty of
      LocatedT loc element =>
        loc ≠ StorageLoc ∧ located_type_ok env loc element ∧
        (loc = MemoryLoc ⇒ abi_object_leaves_ok env (LENGTH env.type_declarations) element)
    | _ => F
End

(* What ABI decoding produces: a scalar or a memory object. *)
Definition decoded_type_ok_def:
  decoded_type_ok env ty ⇔
    abi_type_ok env ty ∧ case ty of LocatedT CalldataLoc _ => F | _ => T
End

(* What a high-level call returns: a decoded value, or, from a library
 * (delegate) call, a storage reference, which crosses the ABI as its slot. *)
Definition call_return_ok_def:
  call_return_ok env kind ty ⇔
    case ty of
      LocatedT StorageLoc element =>
        kind = ExternalDelegateCall ∧ located_type_ok env StorageLoc element
    | _ => decoded_type_ok env ty
End

Definition core_binding_type_def:
  core_binding_type env ty ⇔
    core_scalar_type env ty ∨
    case ty of LocatedT loc element => located_type_ok env loc element | _ => F
End

(* The storage type a binding can be navigated through: a captured lvalue or a
 * storage pointer. *)
Definition storage_base_def:
  storage_base binding =
    case binding of
      SOME (ReferenceType ty) => SOME ty
    | SOME (SingleType (LocatedT StorageLoc ty)) => SOME ty
    | _ => NONE
End

(* The element a push appends to a dynamic storage array or byte array. *)
Definition pushed_element_def:
  pushed_element ty =
    case ty of
      ArrayT element NONE => SOME element
    | BytesT => SOME (FixedBytesT 1)
    | _ => NONE
End

(* ProductType is reserved for tuples and multiple returns: never singleton. *)
Definition wf_core_value_type_def:
  (wf_core_value_type env (SingleType ty) ⇔
    core_binding_type env ty) ∧
  (* a captured storage lvalue, or a navigated memory or calldata struct
   * field: a reference field is located with its struct *)
  (wf_core_value_type env (ReferenceType ty) ⇔
    case ty of
      LocatedT MemoryLoc _ => core_binding_type env ty
    | LocatedT CalldataLoc _ => core_binding_type env ty
    | _ => storage_type_ok env ty ∨ reference_scalar_type env ty) ∧
  (wf_core_value_type env RevertDataType ⇔ T) ∧
  (wf_core_value_type env (ProductType tys) ⇔
    LENGTH tys ≠ 1 ∧ wf_core_value_types env tys) ∧
  (wf_core_value_types env [] ⇔ T) ∧
  (wf_core_value_types env (ty :: tys) ⇔
    wf_core_value_type env ty ∧ wf_core_value_types env tys)
Termination
  WF_REL_TAC ‘measure (λx. case x of
    INL (env, ty) => core_value_type_size ty
  | INR (env, tys) => list_size core_value_type_size tys)’ >>
  rw[solidityCoreTheory.core_value_type_size_def, list_size_def]
End

Definition wf_type_declaration_def:
  (wf_type_declaration env (EnumDeclaration members) ⇔
    0 < members ∧ members ≤ 256) ∧
  (wf_type_declaration env (UserValueDeclaration ty) ⇔
    is_elementary_type ty ∧ valid_type_shape ty) ∧
  (wf_type_declaration env (StructDeclaration fields) ⇔
    fields ≠ [] ∧ ALL_DISTINCT (MAP FST fields) ∧
    EVERY (λ(_, ty). valid_type_shape ty ∧ outer_location_free ty ∧
                     declared_type_ok env ty) fields)
End

(* Values *)

(* The n-bit two's complement range when signed, otherwise [0, 2 ** n). *)
Definition integer_in_range_def:
  integer_in_range signed n (i : int) ⇔
    if signed then -&(2 ** (n - 1)) ≤ i ∧ i < &(2 ** (n - 1))
    else 0 ≤ i ∧ i < &(2 ** n)
End

Definition elementary_scalar_has_type_def:
  (elementary_scalar_has_type BoolT (BoolValue _) ⇔ T) ∧
  (elementary_scalar_has_type (UintT n) (IntegerValue i) ⇔
    integer_in_range F n i) ∧
  (elementary_scalar_has_type (IntT n) (IntegerValue i) ⇔
    integer_in_range T n i) ∧
  (elementary_scalar_has_type (AddressT _) (AddressValue _) ⇔ T) ∧
  (elementary_scalar_has_type (FixedBytesT n) (BytesValue bs) ⇔
    LENGTH bs = n) ∧
  (* the bits as stored: the compiler masks a signed one too *)
  (elementary_scalar_has_type (FixedPointT _ n _) (IntegerValue i) ⇔
    integer_in_range F n i) ∧
  (elementary_scalar_has_type _ _ ⇔ F)
End

(* An internal function value names a procedure with the type's parameter
 * and return types, or is a dispatch word (below 2 ** 256) no function has. *)
Definition scalar_has_type_def:
  scalar_has_type env ty s ⇔
    case ty of
      FunctionT InternalFn _ ps rs =>
        (case s of
           InternalFunctionValue (INR w) =>
             w < 2 ** 256 ∧ ¬MEM w (MAP SND env.function_ids)
         | InternalFunctionValue (INL f) =>
             (case lookup_procedure env f of
                SOME p =>
                  MAP SND p.parameters = ps ∧ MAP SND p.return_bindings = rs
              | NONE => F)
         | _ => F)
    | FunctionT ExternalFn _ _ _ =>
        (case s of ExternalFunctionValue _ selector => LENGTH selector = 4
                 | _ => F)
    | EnumT id =>
        (case (lookup_enum env id, s) of
           (SOME members, IntegerValue i) => 0 ≤ i ∧ i < &members
         | _ => F)
    | UserValueT id =>
        (case lookup_user_value env id of
           SOME underlying => elementary_scalar_has_type underlying s
         | NONE => F)
    | _ => elementary_scalar_has_type ty s
End

(* Runtime typing seed for the evaluator's progress argument. Reference values
 * are not typed until reference/layout environments exist.
 *)
Definition value_has_type_def:
  (value_has_type env RevertDataType (ScalarValue (BytesValue _)) ⇔ T) ∧
  (value_has_type env (SingleType ty) (ScalarValue s) ⇔
    scalar_has_type env ty s) ∧
  (value_has_type env (ReferenceType ty)
     (ReferenceValue (StorageReference backend _ _ offset rty _)) ⇔
    ty = rty ∧ storage_type_ok env ty ∧
    (backend = TransientStorage ⇒ IS_SOME (storage_bytes ty)) ∧
    (case storage_bytes ty of SOME b => offset + b ≤ 32 | NONE => offset = 0)) ∧
  (value_has_type env (SingleType (LocatedT CalldataLoc ty))
     (ReferenceValue (CalldataReference _ _ rty)) ⇔
    ty = rty ∧ located_type_ok env CalldataLoc ty) ∧
  (value_has_type env (SingleType (LocatedT MemoryLoc ty))
     (ReferenceValue (MemoryReference _ rty)) ⇔
    ty = rty ∧ located_type_ok env MemoryLoc ty) ∧
  (value_has_type env (SingleType (LocatedT StorageLoc ty))
     (ReferenceValue (StorageReference PersistentStorage _ _ 0 rty _)) ⇔
    ty = rty ∧ located_type_ok env StorageLoc ty) ∧
  (value_has_type env (ProductType tys) (TupleValue vs) ⇔
    values_have_types env tys vs) ∧
  (value_has_type env _ _ ⇔ F) ∧
  (values_have_types env [] [] ⇔ T) ∧
  (values_have_types env (ty::tys) (v::vs) ⇔
    value_has_type env ty v ∧ values_have_types env tys vs) ∧
  (values_have_types env _ _ ⇔ F)
End

(* Checking context: bindings and captured targets share one id namespace. *)
Datatype:
  core_check_context = <|
    bindings : (ast_id # core_value_type) list;
    targets : (ast_id # sol_type) list;
    returns : sol_type list;
    in_loop : bool
  |>
End

Definition fresh_core_id_def:
  fresh_core_id ctx x ⇔
    ALOOKUP ctx.bindings x = NONE ∧ ALOOKUP ctx.targets x = NONE
End

Definition bind_core_id_def:
  bind_core_id x ty ctx = ctx with bindings := (x, ty) :: ctx.bindings
End

Definition capture_core_target_def:
  capture_core_target t ty ctx = ctx with targets := (t, ty) :: ctx.targets
End

(* Constants have no synthesized type, so atoms are checked against one. *)
Definition wf_core_atom_def:
  (wf_core_atom env ctx ty (BoundAtom x) ⇔
    ALOOKUP ctx.bindings x = SOME ty) ∧
  (wf_core_atom env ctx (SingleType ty) (ConstantAtom s) ⇔
    scalar_has_type env ty s) ∧
  (wf_core_atom env ctx _ (ConstantAtom _) ⇔ F)
End

(* A call's gas option, if it has one, is a uint256. *)
Definition wf_gas_atom_def:
  (wf_gas_atom env ctx NONE ⇔ T) ∧
  (wf_gas_atom env ctx (SOME g) ⇔ wf_core_atom env ctx (SingleType (UintT 256)) g)
End

(* ABI serialization consumes a value from its original location. Literal
 * bytes are encoded from the literal, with no copy in memory first. An array
 * or struct is encoded from where it is, in any valid location. *)
Definition wf_abi_atom_def:
  wf_abi_atom env ctx ty a ⇔
    case ty of
      LocatedT _ element =>
        if byte_sequence_type element then
          (case a of
             ConstantAtom (BytesValue _) => T
           | BoundAtom x =>
               (case ALOOKUP ctx.bindings x of
                  SOME (SingleType (LocatedT _ actual)) => element = actual
                | _ => F)
           | _ => F)
        else
          (case a of
             BoundAtom x =>
               (case ALOOKUP ctx.bindings x of
                  SOME (SingleType (LocatedT loc actual)) =>
                    actual = element ∧ located_type_ok env loc actual
                | _ => F)
           | _ => F)
    | _ => wf_core_atom env ctx (SingleType ty) a
End

(* A high-level call, caught or not, passes ABI values; a view or pure callee
 * is called statically, with no value. Returndata is decoded into the
 * caller's memory, and a library (delegate) call's storage return is its
 * slot word. *)
Definition wf_external_call_def:
  wf_external_call env ctx kind selector params rets target value gas args ⇔
    wf_core_atom env ctx (SingleType (FixedBytesT 4)) selector ∧
    EVERY (abi_type_ok env) params ∧ EVERY (call_return_ok env kind) rets ∧
    wf_core_atom env ctx (SingleType (AddressT NonpayableAddress)) target ∧
    wf_core_atom env ctx (SingleType (UintT 256)) value ∧
    (kind ≠ ExternalCall ⇒ value = ConstantAtom (IntegerValue 0)) ∧
    wf_gas_atom env ctx gas ∧
    LIST_REL (wf_abi_atom env ctx) params args
End

(* How a builtin takes an operand: converted to the value of a type
 * (ValueOperand), or read where it is, in any location, as the bytes it
 * encodes to (InPlaceOperand), as the compiler packs a precompile's input. *)
Datatype:
  builtin_operand = ValueOperand sol_type | InPlaceOperand sol_type
End

(* A builtin's operand: a value of its type, or one read where it is. *)
Definition wf_builtin_operand_def:
  (wf_builtin_operand env ctx (ValueOperand ty) a ⇔
    wf_core_atom env ctx (SingleType ty) a) ∧
  (wf_builtin_operand env ctx (InPlaceOperand ty) a ⇔ wf_abi_atom env ctx ty a)
End

(* Operations *)

Definition wf_core_atoms_def:
  (wf_core_atoms env ctx [] [] ⇔ T) ∧
  (wf_core_atoms env ctx (ty :: tys) (a :: atoms) ⇔
    wf_core_atom env ctx ty a ∧ wf_core_atoms env ctx tys atoms) ∧
  (wf_core_atoms env ctx _ _ ⇔ F)
End

Theorem wf_core_atoms_list_rel:
  wf_core_atoms env ctx tys atoms ⇔ LIST_REL (wf_core_atom env ctx) tys atoms
Proof
  qid_spec_tac ‘atoms’ >> Induct_on ‘tys’ >> Cases_on ‘atoms’ >>
  simp[wf_core_atoms_def]
QED

Definition is_integer_type_def[simp]:
  (is_integer_type (UintT _) ⇔ T) ∧
  (is_integer_type (IntT _) ⇔ T) ∧
  (is_integer_type _ ⇔ F)
End

Definition is_bitwise_type_def[simp]:
  (is_bitwise_type (UintT _) ⇔ T) ∧
  (is_bitwise_type (IntT _) ⇔ T) ∧
  (is_bitwise_type (FixedBytesT _) ⇔ T) ∧
  (is_bitwise_type _ ⇔ F)
End

Definition is_ordered_type_def[simp]:
  (is_ordered_type (UintT _) ⇔ T) ∧
  (is_ordered_type (IntT _) ⇔ T) ∧
  (is_ordered_type (AddressT _) ⇔ T) ∧
  (is_ordered_type (FixedBytesT _) ⇔ T) ∧
  (is_ordered_type (EnumT _) ⇔ T) ∧
  (is_ordered_type _ ⇔ F)
End

Definition is_equality_type_def[simp]:
  (is_equality_type BoolT ⇔ T) ∧
  (is_equality_type (FunctionT _ _ _ _) ⇔ T) ∧
  (is_equality_type ty ⇔ is_ordered_type ty)
End

(* The operation's sol_type is the left operand's type. The signature gives
 * every operand's type and the result type: comparisons yield BoolT, and the
 * shift amount and exponent are uint256. The arithmetic mode only matters for
 * operators that can overflow.
 *)
Definition scalar_operator_signature_def:
  scalar_operator_signature op ty =
    case op of
      AddOp => if is_integer_type ty then SOME ([ty; ty], ty) else NONE
    | SubtractOp => if is_integer_type ty then SOME ([ty; ty], ty) else NONE
    | MultiplyOp => if is_integer_type ty then SOME ([ty; ty], ty) else NONE
    | DivideOp => if is_integer_type ty then SOME ([ty; ty], ty) else NONE
    | RemainderOp => if is_integer_type ty then SOME ([ty; ty], ty) else NONE
    | ExponentOp =>
        if is_integer_type ty then SOME ([ty; UintT 256], ty) else NONE
    | AddModOp => if ty = UintT 256 then SOME ([ty; ty; ty], ty) else NONE
    | MulModOp => if ty = UintT 256 then SOME ([ty; ty; ty], ty) else NONE
    | ShiftLeftOp =>
        if is_bitwise_type ty then SOME ([ty; UintT 256], ty) else NONE
    | ShiftRightOp =>
        if is_bitwise_type ty then SOME ([ty; UintT 256], ty) else NONE
    | EqualOp => if is_equality_type ty then SOME ([ty; ty], BoolT) else NONE
    | LessThanOp => if is_ordered_type ty then SOME ([ty; ty], BoolT) else NONE
    | BitAndOp => if is_bitwise_type ty then SOME ([ty; ty], ty) else NONE
    | BitOrOp => if is_bitwise_type ty then SOME ([ty; ty], ty) else NONE
    | BitXorOp => if is_bitwise_type ty then SOME ([ty; ty], ty) else NONE
    | NegateOp => (case ty of IntT _ => SOME ([ty], ty) | _ => NONE)
    | BitNotOp => if is_bitwise_type ty then SOME ([ty], ty) else NONE
    | BoolNotOp => if ty = BoolT then SOME ([ty], ty) else NONE
End

(* Each builtin's operands and result type. Elaboration converts each value
 * operand to its type, so a payable address reaches an address operand
 * through a ConvertOperation.
 *)
Definition builtin_signature_def:
  (builtin_signature Keccak256Builtin =
    ([ValueOperand (LocatedT MemoryLoc BytesT)], FixedBytesT 32)) ∧
  (builtin_signature EcrecoverBuiltin =
    ([ValueOperand (FixedBytesT 32); ValueOperand (UintT 8);
      ValueOperand (FixedBytesT 32); ValueOperand (FixedBytesT 32)],
     AddressT NonpayableAddress)) ∧
  (builtin_signature CodeLengthBuiltin =
    ([ValueOperand (AddressT NonpayableAddress)], UintT 256)) ∧
  (builtin_signature BalanceBuiltin =
    ([ValueOperand (AddressT NonpayableAddress)], UintT 256)) ∧
  (builtin_signature CodeHashBuiltin =
    ([ValueOperand (AddressT NonpayableAddress)], FixedBytesT 32)) ∧
  (builtin_signature Sha256Builtin =
    ([InPlaceOperand (LocatedT MemoryLoc BytesT)], FixedBytesT 32)) ∧
  (builtin_signature BlockhashBuiltin =
    ([ValueOperand (UintT 256)], FixedBytesT 32)) ∧
  (builtin_signature BlobhashBuiltin =
    ([ValueOperand (UintT 256)], FixedBytesT 32)) ∧
  (builtin_signature Ripemd160Builtin =
    ([InPlaceOperand (LocatedT MemoryLoc BytesT)], FixedBytesT 20)) ∧
  (builtin_signature Erc7201Builtin =
    ([ValueOperand (LocatedT MemoryLoc StringT)], UintT 256)) ∧
  (builtin_signature CodeBuiltin =
    ([ValueOperand (AddressT NonpayableAddress)], LocatedT MemoryLoc BytesT))
End

(* An internal function converts implicitly to one with the same parameters
 * and returns that promises less: pure to view to non-payable. *)
Definition function_mutability_convertible_def:
  function_mutability_convertible m m' ⇔
    m = m' ∨ m' = NonpayableMut ∨ (m = PureMut ∧ m' = ViewMut)
End

(* Explicit elementary conversions as solc admits them, including the identity
 * used for moves and default initialization. A payable address converts to
 * integers and fixed bytes only through a non-payable address. Contract types
 * are not admitted (declared_type_ok), so their conversions are absent.
 * Truncation/panic behaviour belongs to evaluation.
 *)
Definition elementary_convertible_def:
  elementary_convertible src dst ⇔
    src = dst ∨
    case (src, dst) of
      (UintT _, UintT _) => T
    | (IntT _, IntT _) => T
    | (UintT m, IntT n) => m = n
    | (IntT m, UintT n) => m = n
    | (FixedBytesT _, FixedBytesT _) => T
    | (UintT m, FixedBytesT n) => m = 8 * n
    | (FixedBytesT m, UintT n) => n = 8 * m
    | (AddressT _, AddressT _) => T
    | (AddressT NonpayableAddress, UintT n) => n = 160
    | (UintT m, AddressT NonpayableAddress) => m = 160
    | (AddressT NonpayableAddress, FixedBytesT n) => n = 20
    | (FixedBytesT m, AddressT NonpayableAddress) => m = 20
    | (EnumT _, UintT _) => T
    | (UintT _, EnumT _) => T
    | (IntT _, EnumT _) => T
    | (FunctionT k m ps rs, FunctionT k' m' ps' rs') =>
        k = k' ∧ function_mutability_convertible m m' ∧ ps = ps' ∧ rs = rs'
    | _ => F
End

(* User-defined value types wrap/unwrap through their underlying type. *)
Definition core_convertible_def:
  core_convertible env src dst ⇔
    elementary_convertible src dst ∨
    (case src of
       UserValueT id => lookup_user_value env id = SOME dst
     | _ => F) ∨
    (case dst of
       UserValueT id => lookup_user_value env id = SOME src
     | _ => F)
End

(* Implicit conversions, following isImplicitlyConvertibleTo in
 * libsolidity/ast/Types.cpp at SOLIDITY_PIN: identity, integer widening with
 * the same signedness (uintM to intN is never implicit), fixed bytes widening,
 * and address payable to address. Enums, user-defined value types and bool
 * convert implicitly only to themselves. Elaboration emits implicit
 * conversions as explicit ConvertOperations; each is also explicit.
 *)
Definition implicitly_convertible_def:
  implicitly_convertible src dst ⇔
    src = dst ∨
    case (src, dst) of
      (UintT m, UintT n) => m ≤ n
    | (IntT m, IntT n) => m ≤ n
    | (FixedBytesT m, FixedBytesT n) => m ≤ n
    | (AddressT PayableAddress, AddressT NonpayableAddress) => T
    | (FunctionT k m ps rs, FunctionT k' m' ps' rs') =>
        k = k' ∧ function_mutability_convertible m m' ∧ ps = ps' ∧ rs = rs'
    | _ => F
End

(* The objects whose contents a copy moves from one location into another
 * object: an object of the same type into memory, or a byte sequence or
 * array into storage, of the same shape, a fixed-size dimension also into a
 * dynamic one or a longer fixed-size one, with leaves implicitly convertible
 * scalars, byte sequences or structs of the same declaration. A struct's
 * fields copy member-wise; the copy check bounds them with memory_type_ok. *)
Definition copy_convertible_def:
  copy_convertible (src_loc, src) (dst_loc, dst) ⇔
    if dst_loc = MemoryLoc then
      src_loc ≠ MemoryLoc ∧ src = dst ∧
      located_object_shape src_loc src ∧ located_object_shape MemoryLoc dst
    else case (src, dst_loc, dst) of
      (ArrayT e l, StorageLoc, ArrayT e' l') =>
        located_object_shape src_loc src ∧
        valid_array_length l ∧ valid_array_length l' ∧
        (case (l, l') of
           (_, NONE) => T
         | (SOME n, SOME m) => n ≤ m
         | _ => F) ∧
        ((is_stored_scalar_type e ∧ valid_type_shape e ∧
          is_stored_scalar_type e' ∧ valid_type_shape e' ∧
          implicitly_convertible e e') ∨
         copy_convertible (src_loc, e) (StorageLoc, e'))
    | (StructT s, StorageLoc, StructT s') =>
        s = s' ∧ located_object_shape src_loc src
    | _ => byte_sequence_type src ∧ src = dst ∧ dst_loc ≠ CalldataLoc
Termination
  WF_REL_TAC ‘measure (sol_type_size o SND o FST)’ >>
  rw[solidityASTTheory.sol_type_size_def]
End

Theorem implicitly_convertible_explicit:
  implicitly_convertible src dst ⇒ core_convertible env src dst
Proof
  Cases_on ‘src’ >> Cases_on ‘dst’ >>
  rw[implicitly_convertible_def, core_convertible_def,
     elementary_convertible_def] >>
  gvs[AllCaseEqs()]
QED

Definition call_result_type_def[simp]:
  (call_result_type [] = ProductType []) ∧
  (call_result_type [ty] = SingleType ty) ∧
  (call_result_type tys = ProductType (MAP SingleType tys))
End

Definition environment_type_def:
  environment_type f =
    case f of
      MsgData => LocatedT CalldataLoc BytesT
    | MsgSig => FixedBytesT 4
    | MsgSender => AddressT NonpayableAddress
    | SelfAddress => AddressT NonpayableAddress
    | TxOrigin => AddressT NonpayableAddress
    | BlockCoinbase => AddressT PayableAddress
    | _ => UintT 256
End

(* Between bytes and string in one location, or the identity on a located
 * value: a reference keeps its object. *)
Definition reference_convertible_def:
  reference_convertible src dst ⇔
    (src = dst ∧ located_value_type src) ∨
    case (src, dst) of
      (LocatedT loc a, LocatedT loc' b) =>
        loc = loc' ∧ byte_sequence_type a ∧ byte_sequence_type b
    | _ => F
End

(* A catch binding's source type; raw returndata has a separate core type. *)
Definition catch_parameter_type_def:
  (catch_parameter_type ErrorCatch = LocatedT MemoryLoc StringT) ∧
  (catch_parameter_type PanicCatch = UintT 256) ∧
  (catch_parameter_type GenericCatch = LocatedT MemoryLoc BytesT)
End

Definition function_member_type_def:
  (function_member_type FunctionAddress = AddressT NonpayableAddress) ∧
  (function_member_type FunctionSelector = FixedBytesT 4)
End

Definition external_function_binding_def:
  external_function_binding ctx x ⇔
    case ALOOKUP ctx.bindings x of
      SOME (SingleType (FunctionT ExternalFn _ _ _)) => T
    | _ => F
End

Definition wf_core_operation_def:
  (wf_core_operation env ctx annotation
     (ScalarOperation ty mode op args) ⇔
    core_scalar_type env ty ∧
    case scalar_operator_signature op ty of
      SOME (operand_tys, result) =>
        wf_core_atoms env ctx (MAP SingleType operand_tys) args ∧
        annotation = SingleType result
    | NONE => F) ∧
  (wf_core_operation env ctx annotation (ConvertOperation ty a) ⇔
    annotation = SingleType ty ∧
    case a of
      ConstantAtom s => scalar_has_type env ty s
    | BoundAtom x =>
        (case ALOOKUP ctx.bindings x of
           SOME (SingleType src) =>
             core_convertible env src ty ∨ reference_convertible src ty
         | _ => F)) ∧
  (wf_core_operation env ctx annotation (TupleOperation atoms) ⇔
    case annotation of
      ProductType tys => wf_core_atoms env ctx tys atoms
    | _ => F) ∧
  (wf_core_operation env ctx annotation (TupleComponentOperation n a) ⇔
    case a of
      BoundAtom x =>
        (case ALOOKUP ctx.bindings x of
           SOME (ProductType tys) =>
             if n < LENGTH tys then annotation = EL n tys else F
         | _ => F)
    | ConstantAtom _ => F) ∧
  (wf_core_operation env ctx annotation (StateReferenceOperation x) ⇔
    case lookup_state_variable env x of
      SOME v => annotation = ReferenceType v.state_type
    | NONE => F) ∧
  (wf_core_operation env ctx annotation (ImmutableReferenceOperation x) ⇔
    case ALOOKUP env.immutables x of
      SOME ty => annotation = ReferenceType ty
    | NONE => F) ∧
  (wf_core_operation env ctx annotation (ReadOperation ty a) ⇔
    (case ty of
       LocatedT loc ty' =>
         loc ≠ StorageLoc ∧ annotation = SingleType ty ∧
         located_type_ok env loc ty' ∧ wf_core_atom env ctx (ReferenceType ty) a
     | _ =>
       if located_type_ok env StorageLoc ty then
         annotation = SingleType (LocatedT StorageLoc ty) ∧
         case a of
           BoundAtom x => storage_base (ALOOKUP ctx.bindings x) = SOME ty
         | _ => F
       else
         annotation = SingleType ty ∧ reference_scalar_type env ty ∧
         wf_core_atom env ctx (ReferenceType ty) a)) ∧
  (wf_core_operation env ctx annotation (StorageSlotOperation ty a) ⇔
    annotation = SingleType (UintT 256) ∧ located_type_ok env StorageLoc ty ∧
    wf_core_atom env ctx (SingleType (LocatedT StorageLoc ty)) a) ∧
  (* A field of a storage struct, or of a memory or calldata struct as its
   * element type there. *)
  (wf_core_operation env ctx annotation
     (NavigateOperation ty base (FieldNavigation field)) ⇔
    annotation = ReferenceType ty ∧
    case base of
      BoundAtom x =>
        (case ALOOKUP ctx.bindings x of
           SOME (SingleType (LocatedT loc (StructT id))) =>
             (case lookup_struct env id of
                SOME fields =>
                  (case ALOOKUP fields field of
                     SOME fty =>
                       ty = if loc = StorageLoc then fty else element_type loc fty
                   | NONE => F)
              | NONE => F)
         | b =>
           case storage_base b of
             SOME (StructT id) =>
               (case lookup_struct env id of
                  SOME fields => ALOOKUP fields field = SOME ty
                | NONE => F)
           | _ => F)
    | _ => F) ∧
  (wf_core_operation env ctx annotation
     (NavigateOperation ty base (IndexNavigation index)) ⇔
    annotation = ReferenceType ty ∧
    case base of
      BoundAtom x =>
        (case ALOOKUP ctx.bindings x of
           SOME (SingleType (LocatedT loc BytesT)) =>
             loc ≠ CalldataLoc ∧ ty = FixedBytesT 1 ∧ wf_core_atom env ctx (SingleType (UintT 256)) index
         | b =>
           case storage_base b of
             SOME (MappingT key value) =>
               value = ty ∧ wf_abi_atom env ctx (mapping_key_type key) index
           | SOME (ArrayT element _) =>
               element = ty ∧ wf_core_atom env ctx (SingleType (UintT 256)) index
           | SOME BytesT =>
               ty = FixedBytesT 1 ∧ wf_core_atom env ctx (SingleType (UintT 256)) index
           | _ => F)
    | _ => F) ∧
  (wf_core_operation env ctx annotation (DefaultMemoryOperation ty) ⇔
    located_type_ok env MemoryLoc ty ∧ annotation = SingleType (LocatedT MemoryLoc ty)) ∧
  (wf_core_operation env ctx annotation (DefaultReferenceOperation loc ty) ⇔
    located_type_ok env loc ty ∧ annotation = SingleType (LocatedT loc ty)) ∧
  (wf_core_operation env ctx annotation (BytesLiteralOperation ty _) ⇔
    annotation = SingleType (LocatedT MemoryLoc ty) ∧ byte_sequence_type ty) ∧
  (wf_core_operation env ctx annotation (CodeCopyOperation _) ⇔
    annotation = SingleType (LocatedT MemoryLoc BytesT)) ∧
  (wf_core_operation env ctx annotation (AllocateMemoryOperation ty length) ⇔
    annotation = SingleType (LocatedT MemoryLoc ty) ∧
    located_type_ok env MemoryLoc ty ∧
    (case ty of
       ArrayT _ NONE => T
     | ArrayT _ (SOME k) => length = ConstantAtom (IntegerValue (&k))
     | StructT s =>
         (case lookup_struct env s of
            SOME fields => length = ConstantAtom (IntegerValue (&LENGTH fields))
          | NONE => F)
     | _ => byte_sequence_type ty) ∧
    wf_core_atom env ctx (SingleType (UintT 256)) length) ∧
  (wf_core_operation env ctx annotation (BytesToFixedOperation k a) ⇔
    valid_fixed_bytes_width k ∧ annotation = SingleType (FixedBytesT k) ∧
    (wf_core_atom env ctx (SingleType (LocatedT CalldataLoc BytesT)) a ∨
     wf_core_atom env ctx (SingleType (LocatedT MemoryLoc BytesT)) a ∨
     wf_core_atom env ctx (SingleType (LocatedT StorageLoc BytesT)) a)) ∧
  (wf_core_operation env ctx annotation (ArrayIndexOperation a index) ⇔
    wf_core_atom env ctx (SingleType (UintT 256)) index ∧
    case a of
      BoundAtom x =>
        (case ALOOKUP ctx.bindings x of
           SOME (SingleType ty) =>
             (case indexed_element_type ty of
                SOME element => annotation = SingleType element
              | NONE => F)
         | _ => F)
    | ConstantAtom (BytesValue bs) =>
        valid_fixed_bytes_width (LENGTH bs) ∧ annotation = SingleType (FixedBytesT 1)
    | _ => F) ∧
  (wf_core_operation env ctx annotation (CalldataSliceOperation a start end_bound) ⇔
    case annotation of
      SingleType (LocatedT CalldataLoc ty) =>
        located_type_ok env CalldataLoc ty ∧
        (byte_sequence_type ty ∨ case ty of ArrayT element NONE =>
           static_object_type env (LENGTH env.type_declarations) element | _ => F) ∧
        wf_core_atom env ctx annotation a ∧
        wf_core_atom env ctx (SingleType (UintT 256)) start ∧
        (case end_bound of NONE => T | SOME end_index =>
          wf_core_atom env ctx (SingleType (UintT 256)) end_index)
    | _ => F) ∧
  (wf_core_operation env ctx annotation (CopyToMemoryOperation a) ⇔
    case (a, annotation) of
      (BoundAtom x, SingleType (LocatedT MemoryLoc ty)) =>
        located_type_ok env MemoryLoc ty ∧
        (case ALOOKUP ctx.bindings x of
           SOME (SingleType (LocatedT loc src)) =>
             copy_convertible (loc, src) (MemoryLoc, ty)
         | _ => F)
    | _ => F) ∧
  (wf_core_operation env ctx annotation (BuiltinOperation op args) ⇔
    let (operands, result) = builtin_signature op in
    LIST_REL (wf_builtin_operand env ctx) operands args ∧
    annotation = SingleType result) ∧
  (* The selector is a bytes4, or a signature string in any location, which
     the encoding hashes. *)
  (wf_core_operation env ctx annotation (AbiEncodeOperation selector tys args) ⇔
    annotation = SingleType (LocatedT MemoryLoc BytesT) ∧
    (case selector of
       NONE => T
     | SOME s => wf_core_atom env ctx (SingleType (FixedBytesT 4)) s ∨
                 wf_core_atom env ctx (SingleType (LocatedT MemoryLoc StringT)) s ∨
                 wf_core_atom env ctx (SingleType (LocatedT CalldataLoc StringT)) s ∨
                 wf_core_atom env ctx (SingleType (LocatedT StorageLoc StringT)) s) ∧
    EVERY (abi_type_ok env) tys ∧
    LIST_REL (wf_abi_atom env ctx) tys args) ∧
  (* A byte sequence argument is encoded where it is, in any location. *)
  (wf_core_operation env ctx annotation (AbiEncodePackedOperation tys args) ⇔
    (annotation = SingleType (LocatedT MemoryLoc BytesT) ∨
     annotation = SingleType (LocatedT MemoryLoc StringT)) ∧
    EVERY packed_type tys ∧
    LIST_REL (wf_abi_atom env ctx) tys args) ∧
  (* Only call moves value. Memory data is sent from where it is; a bytes
     literal, calldata or storage bytes is packed at the free memory
     pointer when the call runs. *)
  (wf_core_operation env ctx annotation
     (LowLevelCallOperation kind target value gas data) ⇔
    annotation = call_result_type [BoolT; LocatedT MemoryLoc BytesT] ∧
    wf_core_atom env ctx (SingleType (AddressT NonpayableAddress)) target ∧
    wf_core_atom env ctx (SingleType (UintT 256)) value ∧
    (kind ≠ ExternalCall ⇒ value = ConstantAtom (IntegerValue 0)) ∧
    wf_gas_atom env ctx gas ∧
    (case data of
       ConstantAtom (BytesValue _) => T
     | _ => wf_core_atom env ctx (SingleType (LocatedT MemoryLoc BytesT)) data ∨
            wf_core_atom env ctx (SingleType (LocatedT CalldataLoc BytesT)) data ∨
            wf_core_atom env ctx (SingleType (LocatedT StorageLoc BytesT)) data)) ∧
  (wf_core_operation env ctx annotation (AbiDecodeOperation tys a) ⇔
    EVERY (decoded_type_ok env) tys ∧
    annotation = call_result_type tys ∧
    (wf_core_atom env ctx (SingleType (LocatedT MemoryLoc BytesT)) a ∨
     wf_core_atom env ctx (SingleType (LocatedT CalldataLoc BytesT)) a)) ∧
  (wf_core_operation env ctx annotation (TryDecodeErrorOperation kind _ a) ⇔
    kind ≠ GenericCatch ∧
    annotation = call_result_type [BoolT; catch_parameter_type kind] ∧
    wf_core_atom env ctx RevertDataType a) ∧
  (wf_core_operation env ctx annotation (MaterializeRevertDataOperation a) ⇔
    annotation = SingleType (LocatedT MemoryLoc BytesT) ∧
    wf_core_atom env ctx RevertDataType a) ∧
  (wf_core_operation env ctx annotation (ArrayLengthOperation a) ⇔
    annotation = SingleType (UintT 256) ∧
    case a of
      BoundAtom x =>
        (case ALOOKUP ctx.bindings x of
           SOME (SingleType (LocatedT loc ty)) =>
             byte_sequence_type ty ∨ (case ty of ArrayT _ _ => T | _ => F)
         | SOME (ReferenceType (ArrayT _ NONE)) => T
         | _ => F)
    | _ => F) ∧
  (wf_core_operation env ctx annotation (ArrayPushOperation _ a) ⇔
    case a of
      BoundAtom x =>
        (case storage_base (ALOOKUP ctx.bindings x) of
           SOME ty =>
             (case pushed_element ty of
                SOME element =>
                  storage_type_ok env element ∧
                  annotation = ReferenceType element
              | NONE => F)
         | NONE => F)
    | _ => F) ∧
  (wf_core_operation env ctx annotation (ArrayPopOperation a) ⇔
    annotation = ProductType [] ∧
    case a of
      BoundAtom x =>
        (case storage_base (ALOOKUP ctx.bindings x) of
           SOME ty =>
             (case pushed_element ty of
                SOME element => storage_type_ok env element
              | NONE => F)
         | NONE => F)
    | _ => F) ∧
  (wf_core_operation env ctx annotation (InternalCallOperation f args) ⇔
    case lookup_procedure env f of
      SOME p =>
        wf_core_atoms env ctx (MAP (λ(_, ty). SingleType ty) p.parameters) args ∧
        annotation = call_result_type (MAP SND p.return_bindings)
    | NONE => F) ∧
  (* The callee is a bound function value, so its type gives the signature. *)
  (wf_core_operation env ctx annotation (FunctionValueCallOperation g args) ⇔
    case g of
      BoundAtom x =>
        (case ALOOKUP ctx.bindings x of
           SOME (SingleType (FunctionT InternalFn _ ps rs)) =>
             EVERY (core_binding_type env) (ps ++ rs) ∧
             wf_core_atoms env ctx (MAP SingleType ps) args ∧
             annotation = call_result_type rs
         | _ => F)
    | ConstantAtom _ => F) ∧
  (wf_core_operation env ctx annotation (EnvironmentOperation f) ⇔
    annotation = SingleType (environment_type f)) ∧
  (wf_core_operation env ctx annotation (ExternalFunctionOperation target selector) ⇔
    (case annotation of
       SingleType (FunctionT ExternalFn m ps rs) =>
         core_scalar_type env (FunctionT ExternalFn m ps rs)
     | _ => F) ∧
    wf_core_atom env ctx (SingleType (AddressT NonpayableAddress)) target ∧
    wf_core_atom env ctx (SingleType (FixedBytesT 4)) selector) ∧
  (wf_core_operation env ctx annotation (FunctionMemberOperation member a) ⇔
    annotation = SingleType (function_member_type member) ∧
    case a of
      BoundAtom x => external_function_binding ctx x
    | ConstantAtom _ => F) ∧
  (wf_core_operation env ctx annotation
     (ExternalCallOperation kind selector params rets target value gas args) ⇔
    wf_external_call env ctx kind selector params rets target value gas args ∧
    annotation = call_result_type rets) ∧
  (wf_core_operation env ctx annotation
     (TryExternalCallOperation kind selector params rets target value gas args) ⇔
    wf_external_call env ctx kind selector params rets target value gas args ∧
    annotation = ProductType
      (MAP SingleType (BoolT :: rets) ++ [RevertDataType])) ∧
  (wf_core_operation env ctx annotation
     (TransferOperation revert_on_failure target value) ⇔
    annotation =
      (if revert_on_failure then ProductType [] else SingleType BoolT) ∧
    wf_core_atom env ctx (SingleType (AddressT PayableAddress)) target ∧
    wf_core_atom env ctx (SingleType (UintT 256)) value) ∧
  (wf_core_operation env ctx annotation (SelfDestructOperation target) ⇔
    annotation = ProductType [] ∧
    wf_core_atom env ctx (SingleType (AddressT PayableAddress)) target) ∧
  (wf_core_operation env ctx annotation
     (CreateContractOperation code params value salt args) ⇔
    annotation = SingleType (AddressT NonpayableAddress) ∧
    EVERY (abi_type_ok env) params ∧
    wf_core_atom env ctx (SingleType (UintT 256)) value ∧
    (case salt of NONE => T | SOME a =>
       wf_core_atom env ctx (SingleType (FixedBytesT 32)) a) ∧
    LIST_REL (wf_abi_atom env ctx) params args) ∧
  (wf_core_operation env ctx annotation
     (TryCreateContractOperation code params value salt args) ⇔
    annotation = ProductType [SingleType BoolT;
                              SingleType (AddressT NonpayableAddress);
                              RevertDataType] ∧
    EVERY (abi_type_ok env) params ∧
    wf_core_atom env ctx (SingleType (UintT 256)) value ∧
    (case salt of NONE => T | SOME a =>
       wf_core_atom env ctx (SingleType (FixedBytesT 32)) a) ∧
    LIST_REL (wf_abi_atom env ctx) params args) ∧
  (wf_core_operation env ctx annotation _ ⇔ F)
End

(* Revert payloads are provisional pre-encoded constants until ABI encoding:
 * the BytesValue is raw revert data of any length, not a bytesN scalar.
 *)
Definition provisional_revert_payload_def:
  (provisional_revert_payload (ConstantAtom (BytesValue _)) ⇔ T) ∧
  (provisional_revert_payload _ ⇔ F)
End

(* Event arguments are ABI values; the count of indexed ones, which with
 * topic0 must fit the four topics of a log.
 *)
Definition emit_indexed_count_def:
  (emit_indexed_count env ctx [] = SOME (0 : num)) ∧
  (emit_indexed_count env ctx ((ty, indexed, a) :: args) =
    if abi_type_ok env ty ∧ wf_abi_atom env ctx ty a then
      case emit_indexed_count env ctx args of
        SOME n => SOME (if indexed then n + 1 else n)
      | NONE => NONE
    else NONE)
End

(* Statements: lexical scopes. A block's definitions and captures extend the
 * context for later statements in that block only; prelude definitions are
 * visible in the loop condition and body. Targets are therefore scoped like
 * bindings, and a runtime target map must be saved and restored per scope, or
 * capture must overwrite. Any single-typed binding may be captured, parameters
 * and temporaries included. Break/continue are only legal in a loop body (a
 * prelude is not one), and in_loop does not cross procedure boundaries.
 *)
(* The elementary value types an inline assembly block reads and writes
 * back as one word. *)
Definition assembly_elementary_type_def[simp]:
  (assembly_elementary_type BoolT ⇔ T) ∧
  (assembly_elementary_type (UintT _) ⇔ T) ∧
  (assembly_elementary_type (IntT _) ⇔ T) ∧
  (assembly_elementary_type (AddressT _) ⇔ T) ∧
  (assembly_elementary_type (FixedBytesT _) ⇔ T) ∧
  (assembly_elementary_type (FixedPointT _ _ _) ⇔ T) ∧
  (assembly_elementary_type _ ⇔ F)
End

(* The value types a block reads and writes back as one word: the elementary
 * ones, a declared enum, and a user-defined value type of an elementary one.
 * solc does not clean a word written to an enum, so the evaluator fails an
 * out-of-range one closed (assembly_value). Internal functions use their
 * dispatch ids as IR words. *)
Definition assembly_value_type_def:
  assembly_value_type env ty ⇔
    case ty of
      FunctionT InternalFn _ _ _ => T
    | EnumT id => IS_SOME (lookup_enum env id)
    | UserValueT id =>
        (case lookup_user_value env id of
           SOME u => assembly_elementary_type u
         | NONE => F)
    | _ => assembly_elementary_type ty
End

(* The builtins an inline assembly block may not use: the object's data
 * builtins, and setimmutable and linkersymbol, which only the compiler's code
 * uses. codesize and codecopy read the running account's code,
 * which a creation frame doesn't have yet, so eval_assembly refuses them
 * there. Gas, calls and return data are limited by assembly_gas_ok instead. *)
Definition assembly_unsupported_def:
  assembly_unsupported =
    [YDataCopy; YDataSize; YDataOffset; YSetImmutable; YLinkerSymbol]
End

(* The builtins that change the world, which a static frame forbids. A call
 * may move value, and a delegatecall runs code that may write this account,
 * as a call the block's machine never makes static; staticcall is a static
 * frame's call. *)
Definition assembly_state_writes_def:
  assembly_state_writes =
    [YSStore; YTStore; YLog0; YLog1; YLog2; YLog3; YLog4; YCall; YDelegateCall; YCallCode;
     YCreate; YCreate2; YSelfDestruct]
End

Definition builtin_arity_def:
  (builtin_arity YStop = (0, 0) : num # num) ∧
  (builtin_arity YAdd = (2, 1)) ∧
  (builtin_arity YSub = (2, 1)) ∧
  (builtin_arity YMul = (2, 1)) ∧
  (builtin_arity YDiv = (2, 1)) ∧
  (builtin_arity YSDiv = (2, 1)) ∧
  (builtin_arity YMod = (2, 1)) ∧
  (builtin_arity YSMod = (2, 1)) ∧
  (builtin_arity YExp = (2, 1)) ∧
  (builtin_arity YNot = (1, 1)) ∧
  (builtin_arity YLt = (2, 1)) ∧
  (builtin_arity YGt = (2, 1)) ∧
  (builtin_arity YSLt = (2, 1)) ∧
  (builtin_arity YSGt = (2, 1)) ∧
  (builtin_arity YEq = (2, 1)) ∧
  (builtin_arity YIsZero = (1, 1)) ∧
  (builtin_arity YAnd = (2, 1)) ∧
  (builtin_arity YOr = (2, 1)) ∧
  (builtin_arity YXor = (2, 1)) ∧
  (builtin_arity YByte = (2, 1)) ∧
  (builtin_arity YShl = (2, 1)) ∧
  (builtin_arity YShr = (2, 1)) ∧
  (builtin_arity YSar = (2, 1)) ∧
  (builtin_arity YClz = (1, 1)) ∧
  (builtin_arity YAddMod = (3, 1)) ∧
  (builtin_arity YMulMod = (3, 1)) ∧
  (builtin_arity YSignExtend = (2, 1)) ∧
  (builtin_arity YKeccak256 = (2, 1)) ∧
  (builtin_arity YAddress = (0, 1)) ∧
  (builtin_arity YBalance = (1, 1)) ∧
  (builtin_arity YOrigin = (0, 1)) ∧
  (builtin_arity YCaller = (0, 1)) ∧
  (builtin_arity YCallValue = (0, 1)) ∧
  (builtin_arity YCallDataLoad = (1, 1)) ∧
  (builtin_arity YCallDataSize = (0, 1)) ∧
  (builtin_arity YCallDataCopy = (3, 0)) ∧
  (builtin_arity YCodeSize = (0, 1)) ∧
  (builtin_arity YCodeCopy = (3, 0)) ∧
  (builtin_arity YGasPrice = (0, 1)) ∧
  (builtin_arity YExtCodeSize = (1, 1)) ∧
  (builtin_arity YExtCodeCopy = (4, 0)) ∧
  (builtin_arity YReturnDataSize = (0, 1)) ∧
  (builtin_arity YReturnDataCopy = (3, 0)) ∧
  (builtin_arity YExtCodeHash = (1, 1)) ∧
  (builtin_arity YCreate = (3, 1)) ∧
  (builtin_arity YCreate2 = (4, 1)) ∧
  (builtin_arity YCall = (7, 1)) ∧
  (builtin_arity YDelegateCall = (6, 1)) ∧
  (builtin_arity YCallCode = (7, 1)) ∧
  (builtin_arity YStaticCall = (6, 1)) ∧
  (builtin_arity YReturn = (2, 0)) ∧
  (builtin_arity YRevert = (2, 0)) ∧
  (builtin_arity YSelfDestruct = (1, 0)) ∧
  (builtin_arity YInvalid = (0, 0)) ∧
  (builtin_arity YLog0 = (2, 0)) ∧
  (builtin_arity YLog1 = (3, 0)) ∧
  (builtin_arity YLog2 = (4, 0)) ∧
  (builtin_arity YLog3 = (5, 0)) ∧
  (builtin_arity YLog4 = (6, 0)) ∧
  (builtin_arity YChainId = (0, 1)) ∧
  (builtin_arity YSelfBalance = (0, 1)) ∧
  (builtin_arity YBaseFee = (0, 1)) ∧
  (builtin_arity YBlobHash = (1, 1)) ∧
  (builtin_arity YBlobBaseFee = (0, 1)) ∧
  (builtin_arity YPop = (1, 0)) ∧
  (builtin_arity YMLoad = (1, 1)) ∧
  (builtin_arity YMStore = (2, 0)) ∧
  (builtin_arity YMStore8 = (2, 0)) ∧
  (builtin_arity YMSize = (0, 1)) ∧
  (builtin_arity YSLoad = (1, 1)) ∧
  (builtin_arity YSStore = (2, 0)) ∧
  (builtin_arity YGas = (0, 1)) ∧
  (builtin_arity YMCopy = (3, 0)) ∧
  (builtin_arity YTLoad = (1, 1)) ∧
  (builtin_arity YTStore = (2, 0)) ∧
  (builtin_arity YPrevRandao = (0, 1)) ∧
  (builtin_arity YBlockHash = (1, 1)) ∧
  (builtin_arity YCoinbase = (0, 1)) ∧
  (builtin_arity YTimestamp = (0, 1)) ∧
  (builtin_arity YNumber = (0, 1)) ∧
  (builtin_arity YGasLimit = (0, 1)) ∧
  (builtin_arity YMemoryGuard = (1, 1)) ∧
  (builtin_arity YDataSize = (1, 1)) ∧
  (builtin_arity YDataOffset = (1, 1)) ∧
  (builtin_arity YDataCopy = (3, 0)) ∧
  (builtin_arity YSetImmutable = (3, 0)) ∧
  (builtin_arity YLinkerSymbol = (1, 1)) ∧
  (builtin_arity YLoadImmutable = (1, 1))
End

(* Whether a block's code calls none of the builtins in bad, and every
 * builtin call has its expected operand and result counts. *)
Definition assembly_expr_ok_def:
  (assembly_expr_ok bad (YulLit _) ⇔ T) ∧
  (assembly_expr_ok bad (YulName _) ⇔ T) ∧
  (assembly_expr_ok bad (YulBuiltin b es) ⇔
    ¬MEM b bad ∧
    builtin_arity b = (LENGTH es, 1) ∧
    assembly_exprs_ok bad es) ∧
  (assembly_expr_ok bad (YulApply _ es) ⇔ assembly_exprs_ok bad es) ∧
  (assembly_exprs_ok bad [] ⇔ T) ∧
  (assembly_exprs_ok bad (e :: es) ⇔
    assembly_expr_ok bad e ∧ assembly_exprs_ok bad es)
End

Definition assembly_stmt_ok_def:
  (assembly_stmt_ok bad (YulBlock ss) ⇔ assembly_stmts_ok bad ss) ∧
  (assembly_stmt_ok bad (YulFunction _ _ _ body) ⇔ assembly_stmts_ok bad body) ∧
  (assembly_stmt_ok bad (YulLet _ NONE) ⇔ T) ∧
  (assembly_stmt_ok bad (YulLet _ (SOME e)) ⇔ assembly_expr_ok bad e) ∧
  (assembly_stmt_ok bad (YulAssign _ e) ⇔ assembly_expr_ok bad e) ∧
  (assembly_stmt_ok bad (YulIf e body) ⇔
    assembly_expr_ok bad e ∧ assembly_stmts_ok bad body) ∧
  (assembly_stmt_ok bad (YulSwitch e cases default) ⇔
    assembly_expr_ok bad e ∧ assembly_cases_ok bad cases ∧
    assembly_stmts_ok bad default) ∧
  (assembly_stmt_ok bad (YulFor pre c post body) ⇔
    assembly_stmts_ok bad pre ∧ assembly_expr_ok bad c ∧
    assembly_stmts_ok bad post ∧ assembly_stmts_ok bad body) ∧
  (assembly_stmt_ok bad YulBreak ⇔ T) ∧
  (assembly_stmt_ok bad YulContinue ⇔ T) ∧
  (assembly_stmt_ok bad YulLeave ⇔ T) ∧
  (assembly_stmt_ok bad (YulExprStmt (YulLit _)) ⇔ F) ∧
  (assembly_stmt_ok bad (YulExprStmt (YulName _)) ⇔ F) ∧
  (assembly_stmt_ok bad (YulExprStmt (YulBuiltin b es)) ⇔
    ¬MEM b bad ∧
    builtin_arity b = (LENGTH es, 0) ∧
    assembly_exprs_ok bad es) ∧
  (assembly_stmt_ok bad (YulExprStmt (YulApply _ es)) ⇔
    assembly_exprs_ok bad es) ∧
  (assembly_stmts_ok bad [] ⇔ T) ∧
  (assembly_stmts_ok bad (s :: ss) ⇔
    assembly_stmt_ok bad s ∧ assembly_stmts_ok bad ss) ∧
  (assembly_cases_ok bad [] ⇔ T) ∧
  (assembly_cases_ok bad ((_, body) :: cases) ⇔
    assembly_stmts_ok bad body ∧ assembly_cases_ok bad cases)
End

(* Gas and return data. The source keeps no gas: a bare gas() as a call's gas
 * argument stands for the budget every call from the source gets, and a gas()
 * anywhere else reads a gas observation. call_stmts_ok F F has returndatasize
 * and returndatacopy come only after a statement of the block that calls (a
 * let, assignment or expression statement whose expression has a call,
 * staticcall or delegatecall in it), earlier in their statement list or an
 * enclosing one, or inside an if, switch or for whose condition calls, or in
 * an argument left of one that calls, since arguments run right to left. A
 * Yul function's body starts as the block does, since it may be called before
 * the block's calls. The evaluator asks for that order only where the source
 * does not know the return data (assembly_calls_ok); the static rule is
 * assembly_gas_ok, which admits return data reads before the block's own
 * calls. *)
Definition is_call_builtin_def:
  is_call_builtin b ⇔ b = YCall ∨ b = YStaticCall ∨ b = YDelegateCall ∨ b = YCallCode ∨
                       b = YCreate ∨ b = YCreate2
End

Definition expr_calls_def:
  (expr_calls (YulBuiltin b es) ⇔
    is_call_builtin b ∨ exprs_calls es) ∧
  (expr_calls (YulApply _ es) ⇔ exprs_calls es) ∧
  (expr_calls _ ⇔ F) ∧
  (exprs_calls [] ⇔ F) ∧
  (exprs_calls (e :: es) ⇔ expr_calls e ∨ exprs_calls es)
End

Definition stmt_calls_def:
  (stmt_calls (YulLet _ (SOME e)) ⇔ expr_calls e) ∧
  (stmt_calls (YulAssign _ e) ⇔ expr_calls e) ∧
  (stmt_calls (YulExprStmt e) ⇔ expr_calls e) ∧
  (stmt_calls _ ⇔ F)
End

(* called: a call has been made; gas: the first argument is a call's gas,
 * where a bare gas() is admitted as it is anywhere else. *)
Definition call_expr_ok_def:
  (call_expr_ok called (YulBuiltin b es) ⇔
    (called ∨ exprs_calls es ∨ b ≠ YReturnDataSize ∧ b ≠ YReturnDataCopy) ∧
    call_args_ok called
      (b = YCall ∨ b = YStaticCall ∨ b = YDelegateCall ∨ b = YCallCode) es) ∧
  (call_expr_ok called (YulApply _ es) ⇔ call_args_ok called F es) ∧
  (call_expr_ok called _ ⇔ T) ∧
  (call_args_ok called gas [] ⇔ T) ∧
  (call_args_ok called gas (e :: es) ⇔
    call_args_ok called F es ∧
    (gas ∧ e = YulBuiltin YGas [] ∨ call_expr_ok (called ∨ exprs_calls es) e))
End

(* k: whether return data may be read at the block's start, where a Yul
 * function's body starts too: the function is visible in its whole
 * statement list, so it may be called before any of the block's calls. *)
Definition call_stmt_ok_def:
  (call_stmt_ok k c (YulBlock ss) ⇔ call_stmts_ok k c ss) ∧
  (call_stmt_ok k c (YulFunction _ _ _ body) ⇔ call_stmts_ok k k body) ∧
  (call_stmt_ok k c (YulLet _ NONE) ⇔ T) ∧
  (call_stmt_ok k c (YulLet _ (SOME e)) ⇔ call_expr_ok c e) ∧
  (call_stmt_ok k c (YulAssign _ e) ⇔ call_expr_ok c e) ∧
  (call_stmt_ok k c (YulIf e body) ⇔
    call_expr_ok c e ∧ call_stmts_ok k (c ∨ expr_calls e) body) ∧
  (call_stmt_ok k c (YulSwitch e cases default) ⇔
    call_expr_ok c e ∧ call_cases_ok k (c ∨ expr_calls e) cases ∧
    call_stmts_ok k (c ∨ expr_calls e) default) ∧
  (call_stmt_ok k c (YulFor pre e post body) ⇔
    call_stmts_ok k c pre ∧ call_expr_ok c e ∧
    call_stmts_ok k (c ∨ expr_calls e) post ∧
    call_stmts_ok k (c ∨ expr_calls e) body) ∧
  (call_stmt_ok k c YulBreak ⇔ T) ∧
  (call_stmt_ok k c YulContinue ⇔ T) ∧
  (call_stmt_ok k c YulLeave ⇔ T) ∧
  (call_stmt_ok k c (YulExprStmt e) ⇔ call_expr_ok c e) ∧
  (call_stmts_ok k c [] ⇔ T) ∧
  (call_stmts_ok k c (s :: ss) ⇔
    call_stmt_ok k c s ∧ call_stmts_ok k (c ∨ stmt_calls s) ss) ∧
  (call_cases_ok k c [] ⇔ T) ∧
  (call_cases_ok k c ((_, body) :: cases) ⇔
    call_stmts_ok k c body ∧ call_cases_ok k c cases)
End

Definition assembly_calls_ok_def:
  assembly_calls_ok code ⇔ call_stmts_ok F F code
End

Definition assembly_gas_ok_def:
  assembly_gas_ok code ⇔ call_stmts_ok T T code
End

(* A calldata reference type whose offset and length a block may read and
 * assign: a byte sequence or a dynamic array. *)
Definition calldata_slice_type_def:
  calldata_slice_type ty ⇔
    case ty of
      ArrayT _ NONE => T
    | _ => byte_sequence_type ty
End

(* The calldata type of a local holding a calldata reference. *)
Definition calldata_binding_def:
  calldata_binding ctx x =
    case ALOOKUP ctx.bindings x of
      SOME (SingleType (LocatedT CalldataLoc ty)) =>
        if located_object_shape CalldataLoc ty then SOME ty else NONE
    | _ => NONE
End

Definition storage_pointer_binding_def:
  storage_pointer_binding ctx x ⇔
    case ALOOKUP ctx.bindings x of
      SOME (SingleType (LocatedT StorageLoc _)) => T
    | _ => F
End

Definition assembly_reference_ok_def:
  assembly_reference_ok env ctx r ⇔
    case r of
      AssemblyLocal x ty =>
        ALOOKUP ctx.bindings x = SOME (SingleType ty) ∧ assembly_value_type env ty
    | AssemblyFunctionAddress x => external_function_binding ctx x
    | AssemblyFunctionSelector x => external_function_binding ctx x
    | AssemblySlot x => IS_SOME (lookup_state_variable env x)
    | AssemblyOffset x => IS_SOME (lookup_state_variable env x)
    | AssemblyPointerSlot x => storage_pointer_binding ctx x
    | AssemblyPointerOffset x => storage_pointer_binding ctx x
    | AssemblyCalldataOffset x => IS_SOME (calldata_binding ctx x)
    | AssemblyCalldataLength x =>
        (case calldata_binding ctx x of
           SOME ty => calldata_slice_type ty
         | NONE => F)
    | AssemblyConstant a ty =>
        wf_core_atom env ctx (SingleType ty) a ∧ assembly_value_type env ty
    | AssemblyMemory x ty =>
        ALOOKUP ctx.bindings x = SOME (SingleType (LocatedT MemoryLoc ty)) ∧
        located_object_shape MemoryLoc ty
End

Definition check_core_stmts_def:
  (check_core_stmts env ctx [] = SOME ctx) ∧
  (check_core_stmts env ctx (DefineStmt x ty op :: ss) =
    if fresh_core_id ctx x ∧ wf_core_value_type env ty ∧
       wf_core_operation env ctx ty op
    then check_core_stmts env (bind_core_id x ty ctx) ss
    else NONE) ∧
  (check_core_stmts env ctx (CaptureBindingStmt t x :: ss) =
    case ALOOKUP ctx.bindings x of
      SOME (SingleType ty) =>
        if fresh_core_id ctx t
        then check_core_stmts env (capture_core_target t ty ctx) ss
        else NONE
    | _ => NONE) ∧
  (check_core_stmts env ctx (CaptureValueStmt t a :: ss) =
    case a of
      BoundAtom x =>
        (case ALOOKUP ctx.bindings x of
           SOME (ReferenceType ty) =>
             if fresh_core_id ctx t ∧
                (reference_scalar_type env ty ∨ located_type_ok env StorageLoc ty)
             then check_core_stmts env (capture_core_target t ty ctx) ss
             else NONE
         | _ => NONE)
    | _ => NONE) ∧
  (check_core_stmts env ctx (CaptureReferenceFieldStmt t a (FieldNavigation f) :: ss) =
    case a of
      BoundAtom x =>
        (case ALOOKUP ctx.bindings x of
           SOME (SingleType (LocatedT MemoryLoc (StructT s))) =>
             (case lookup_struct env s of
                SOME fields =>
                  (case ALOOKUP fields f of
                     SOME ty =>
                       if fresh_core_id ctx t
                       then check_core_stmts env
                              (capture_core_target t (element_type MemoryLoc ty) ctx) ss
                       else NONE
                   | NONE => NONE)
              | NONE => NONE)
         | _ => NONE)
    | _ => NONE) ∧
  (check_core_stmts env ctx (CaptureReferenceFieldStmt t a (IndexNavigation i) :: ss) =
    case a of
      BoundAtom x =>
        (case ALOOKUP ctx.bindings x of
           SOME (SingleType (LocatedT MemoryLoc BytesT)) =>
             if fresh_core_id ctx t ∧
                wf_core_atom env ctx (SingleType (UintT 256)) i
             then check_core_stmts env (capture_core_target t (FixedBytesT 1) ctx) ss
             else NONE
         | SOME (SingleType (LocatedT MemoryLoc (ArrayT element length))) =>
             if fresh_core_id ctx t ∧
                located_type_ok env MemoryLoc (ArrayT element length) ∧
                wf_core_atom env ctx (SingleType (UintT 256)) i
             then check_core_stmts env
                    (capture_core_target t (element_type MemoryLoc element) ctx) ss
             else NONE
         | _ => NONE)
    | _ => NONE) ∧
  (check_core_stmts env ctx (BindReferenceStmt t ty a :: ss) =
    if ALOOKUP ctx.targets t = SOME ty ∧ located_value_type ty ∧
       wf_core_atom env ctx (SingleType ty) a
    then check_core_stmts env ctx ss else NONE) ∧
  (* A byte sequence may also be copied from literal bytes, with no copy in
     memory first. *)
  (check_core_stmts env ctx (CopyContentsStmt _ src dst a b :: ss) =
    if (case (src, dst) of
          (LocatedT src_loc ty, LocatedT StorageLoc ty') =>
            copy_convertible (src_loc, ty) (StorageLoc, ty') ∧
            memory_type_ok env (LENGTH env.type_declarations) [] ty ∧
            (case a of
               ConstantAtom (BytesValue _) => byte_sequence_type ty
             | _ => wf_core_atom env ctx (SingleType src) a)
        | _ => F) ∧
       wf_core_atom env ctx (SingleType dst) b
    then check_core_stmts env ctx ss else NONE) ∧
  (check_core_stmts env ctx (ResetTargetStmt t ty :: ss) =
    if ALOOKUP ctx.targets t = SOME ty ∧
       (core_scalar_type env ty ∨
        case ty of
          LocatedT MemoryLoc element => located_type_ok env MemoryLoc element
        | LocatedT _ _ => F
        | MappingT _ _ => F
        | _ => located_type_ok env StorageLoc ty)
    then check_core_stmts env ctx ss else NONE) ∧
  (check_core_stmts env ctx (WriteScalarStmt t ty a :: ss) =
    if core_scalar_type env ty ∧ ALOOKUP ctx.targets t = SOME ty ∧
       wf_core_atom env ctx (SingleType ty) a
    then check_core_stmts env ctx ss
    else NONE) ∧
  (check_core_stmts env ctx (IfStmt c ts es :: ss) =
    if wf_core_atom env ctx (SingleType BoolT) c ∧
       IS_SOME (check_core_stmts env ctx ts) ∧
       IS_SOME (check_core_stmts env ctx es)
    then check_core_stmts env ctx ss
    else NONE) ∧
  (check_core_stmts env ctx (WhileStmt prelude c body :: ss) =
    case check_core_stmts env (ctx with in_loop := F) prelude of
      NONE => NONE
    | SOME prelude_ctx =>
        if wf_core_atom env prelude_ctx (SingleType BoolT) c ∧
           IS_SOME (check_core_stmts env (prelude_ctx with in_loop := T) body)
        then check_core_stmts env ctx ss
        else NONE) ∧
  (check_core_stmts env ctx (ReturnStmt atoms :: ss) =
    if wf_core_atoms env ctx (MAP SingleType ctx.returns) atoms
    then check_core_stmts env ctx ss
    else NONE) ∧
  (check_core_stmts env ctx (BreakStmt :: ss) =
    if ctx.in_loop then check_core_stmts env ctx ss else NONE) ∧
  (check_core_stmts env ctx (ContinueStmt :: ss) =
    if ctx.in_loop then check_core_stmts env ctx ss else NONE) ∧
  (check_core_stmts env ctx (PanicStmt code :: ss) =
    check_core_stmts env ctx ss) ∧
  (check_core_stmts env ctx (RevertStmt a :: ss) =
    if provisional_revert_payload a ∨ wf_core_atom env ctx RevertDataType a
    then check_core_stmts env ctx ss
    else NONE) ∧
  (* Revert data uses the same in-place ABI serialization as calls. *)
  (check_core_stmts env ctx (RevertErrorStmt selector params args :: ss) =
    if LENGTH selector = 4 ∧
       EVERY (abi_type_ok env) params ∧
       LIST_REL (wf_abi_atom env ctx) params args
    then check_core_stmts env ctx ss else NONE) ∧
  (check_core_stmts env ctx (EmitStmt topic args :: ss) =
    case emit_indexed_count env ctx args of
      SOME n =>
        if n + (if IS_SOME topic then 1 else 0) ≤ 4
        then check_core_stmts env ctx ss else NONE
    | NONE => NONE) ∧
  (check_core_stmts env ctx (AssemblyStmt code refs :: ss) =
    if assembly_stmts_ok assembly_unsupported code ∧
       assembly_gas_ok code ∧
       ALL_DISTINCT (MAP FST refs) ∧
       EVERY (assembly_reference_ok env ctx) (MAP SND refs)
    then check_core_stmts env ctx ss else NONE) ∧
  (check_core_stmts env ctx (_ :: _) = NONE)
Termination
  WF_REL_TAC ‘measure (λ(env, ctx, ss). list_size core_stmt_size ss)’ >>
  rw[core_stmt_size_def, list_size_def]
End

Definition wf_core_stmts_def:
  wf_core_stmts env ctx ss ⇔ IS_SOME (check_core_stmts env ctx ss)
End

Definition wf_core_stmt_def:
  wf_core_stmt env ctx s ⇔ wf_core_stmts env ctx [s]
End

(* Procedures, environments and programs *)

Definition procedure_check_context_def:
  procedure_check_context (p : core_procedure) = <|
    bindings := MAP (λ(x, ty). (x, SingleType ty))
                  (p.parameters ++ p.return_bindings);
    targets := [];
    returns := MAP SND p.return_bindings;
    in_loop := F
  |>
End

(* Return bindings are in scope from entry, so the evaluator default-initialises
 * them and a body may not define them again; fall-through returns their
 * current values.
 *)
Definition wf_core_procedure_def:
  wf_core_procedure env (p : core_procedure) ⇔
    ALL_DISTINCT (MAP FST (p.parameters ++ p.return_bindings)) ∧
    EVERY (λ(_, ty). core_binding_type env ty)
      (p.parameters ++ p.return_bindings) ∧
    wf_core_stmts env (procedure_check_context p) p.body
End

(* A state variable has a stored value type that fits its slot. Distinct
 * variables are not checked to occupy disjoint bytes: layout calculation is
 * the compiler's.
 *)
Definition wf_core_state_variable_def:
  wf_core_state_variable env (v : core_state_variable) ⇔
    storage_type_ok env v.state_type ∧ declared_type_ok env v.state_type ∧
    (v.state_backend = TransientStorage ⇒ IS_SOME (storage_bytes v.state_type)) ∧
    case storage_bytes v.state_type of
      SOME b => v.state_offset + b ≤ 32
    | NONE => v.state_offset = 0
End

(* Inline containment must be finite. Mappings and dynamic arrays terminate
 * layout traversal; recursive structs behind those containers are allowed. *)
Definition inline_storage_shape_def:
  (inline_storage_shape env (n : num) (ArrayT element (SOME _)) ⇔
    inline_storage_shape env n element) ∧
  (inline_storage_shape env n (StructT id) ⇔
    if n = 0 then F else
    case lookup_struct_layout env id of
      SOME s => inline_storage_types env (n - 1) (MAP (λv. v.state_type) s.struct_fields)
    | NONE => F) ∧
  (inline_storage_shape env n _ ⇔ T) ∧
  (inline_storage_types env n [] ⇔ T) ∧
  (inline_storage_types env n (ty :: tys) ⇔
    inline_storage_shape env n ty ∧ inline_storage_types env n tys)
Termination
  WF_REL_TAC ‘inv_image ($< LEX $<) (λx. case x of
    INL (env, n, ty) => (n, sol_type_size ty)
  | INR (env, n, tys) => (n, list_size sol_type_size tys))’ >>
  rw[list_size_def]
End

Definition wf_core_struct_layout_def:
  wf_core_struct_layout env (s : core_struct_layout) ⇔
    0 < s.struct_slots ∧ s.struct_slots < 2 ** 256 ∧
    s.struct_fields ≠ [] ∧ ALL_DISTINCT (MAP (λv. v.state_id) s.struct_fields) ∧
    lookup_struct env s.struct_id =
      SOME (MAP (λv. (v.state_id, v.state_type)) s.struct_fields) ∧
    inline_storage_shape env (LENGTH env.struct_layouts) (StructT s.struct_id) ∧
    EVERY (λv. v.state_backend = PersistentStorage ∧ wf_core_state_variable env v ∧
      case fixed_storage_slots env v.state_type of
        SOME slots => w2n v.state_slot + slots ≤ s.struct_slots
      | NONE => F) s.struct_fields
End

Definition wf_core_environment_def:
  wf_core_environment env ⇔
    ALL_DISTINCT (MAP FST env.procedures) ∧
    EVERY (λ(f, p). p.procedure_id = f ∧ wf_core_procedure env p)
      env.procedures ∧
    ALL_DISTINCT (MAP FST env.state_variables) ∧
    EVERY (λ(x, v). v.state_id = x ∧ wf_core_state_variable env v)
      env.state_variables ∧
    ALL_DISTINCT (MAP FST env.immutables) ∧
    EVERY (λ(_, ty). reference_scalar_type env ty) env.immutables ∧
    ALL_DISTINCT (MAP FST env.struct_layouts) ∧
    EVERY (λ(id, s). s.struct_id = id ∧ wf_core_struct_layout env s)
      env.struct_layouts ∧
    ALL_DISTINCT (MAP FST env.type_declarations) ∧
    EVERY (λ(_, decl). wf_type_declaration env decl) env.type_declarations
End

(* Calldata reaches procedures whose parameters and returns are ABI values,
 * the types the entry ABI-decodes and encodes; receive and the fallback take
 * and return nothing, and the creation procedure returns nothing. Each may
 * instead be an unsupported procedure, which has none, so that the entry
 * refuses rather than falling through to another one.
 *)
Definition abi_procedure_def:
  abi_procedure env f ⇔
    case lookup_procedure env f of
      SOME p =>
        EVERY (λ(_, ty). case ty of
                 LocatedT StorageLoc element => located_type_ok env StorageLoc element
               | _ => abi_type_ok env ty)
          (p.parameters ++ p.return_bindings)
    | NONE => F
End

Definition plain_procedure_def:
  plain_procedure env f ⇔
    case lookup_procedure env f of
      SOME p => p.parameters = [] ∧ p.return_bindings = []
    | NONE => F
End

(* The fallback's parameters and returns: none, or the whole calldata as
 * bytes, returning the return data as bytes. *)
Definition fallback_signature_ok_def:
  fallback_signature_ok ps rs ⇔
    (ps = [] ∧ rs = []) ∨
    (ps = [LocatedT CalldataLoc BytesT] ∧ rs = [LocatedT MemoryLoc BytesT])
End

Definition wf_core_dispatch_def:
  wf_core_dispatch env (prog : core_program) ⇔
    ALL_DISTINCT (MAP (λe. e.selector) prog.external_functions) ∧
    EVERY (λe. LENGTH e.selector = 4 ∧
               (abi_procedure env e.external_procedure ∨
                MEM e.external_procedure prog.unsupported_procedures))
      prog.external_functions ∧
    (case prog.receive_procedure of
       SOME f => plain_procedure env f ∨ MEM f prog.unsupported_procedures
     | NONE => T) ∧
    (case prog.fallback_procedure of
       SOME (f, _) =>
         MEM f prog.unsupported_procedures ∨
         (case lookup_procedure env f of
            SOME p =>
              fallback_signature_ok (MAP SND p.parameters) (MAP SND p.return_bindings)
          | NONE => F)
     | NONE => T) ∧
    (case prog.creation_procedure of
       SOME (f, _) =>
         MEM f prog.unsupported_procedures ∨
         (case lookup_procedure env f of
            SOME p => p.return_bindings = [] ∧
              EVERY (decoded_type_ok env o SND) p.parameters
          | NONE => F)
     | NONE => T)
End

Definition wf_core_program_def:
  wf_core_program env (prog : core_program) ⇔
    env.procedures = MAP (λp. (p.procedure_id, p)) prog.procedures ∧
    env.state_variables = MAP (λv. (v.state_id, v)) prog.state_variables ∧
    env.immutables = prog.immutables ∧
    env.struct_layouts = MAP (λs. (s.struct_id, s)) prog.struct_layouts ∧
    wf_core_environment env ∧
    IS_SOME (lookup_procedure env prog.entry_procedure) ∧
    EVERY (λf. lookup_procedure env f = NONE) prog.unsupported_procedures ∧
    wf_core_dispatch env prog
End

(* Facts the evaluator can use under wf_core_program. *)

Theorem wf_core_environment_lookup:
  wf_core_environment env ∧ lookup_procedure env f = SOME p ⇒
    p.procedure_id = f ∧ wf_core_procedure env p
Proof
  rw[wf_core_environment_def, lookup_procedure_def] >>
  imp_res_tac ALOOKUP_MEM >>
  gvs[EVERY_MEM] >>
  first_x_assum drule >> simp[]
QED

Theorem wf_core_environment_user_value:
  wf_core_environment env ∧ lookup_user_value env id = SOME u ⇒
    is_elementary_type u
Proof
  rw[wf_core_environment_def, lookup_user_value_def, AllCaseEqs()] >>
  imp_res_tac ALOOKUP_MEM >> gvs[EVERY_MEM] >>
  first_x_assum drule >> simp[wf_type_declaration_def]
QED

Theorem wf_core_program_lookup:
  wf_core_program env prog ∧ lookup_procedure env f = SOME p ⇒
    p.procedure_id = f ∧ wf_core_procedure env p
Proof
  rw[wf_core_program_def] >> metis_tac[wf_core_environment_lookup]
QED

Theorem wf_core_program_entry:
  wf_core_program env prog ⇒
    ∃p. lookup_procedure env prog.entry_procedure = SOME p ∧
        p.procedure_id = prog.entry_procedure ∧ wf_core_procedure env p
Proof
  rw[wf_core_program_def, IS_SOME_EXISTS] >>
  metis_tac[wf_core_environment_lookup]
QED

Theorem core_program_environment_procedures:
  (core_program_environment prog).procedures =
    MAP (λp. (p.procedure_id, p)) prog.procedures
Proof
  simp[core_program_environment_def]
QED

(* The checked preparation boundary executes the complete checker through cv. *)
val () = cv_auto_trans core_program_environment_def;
val () = cv_auto_trans_rec mapping_reachable_def (
  WF_REL_TAC ‘inv_image ($< LEX $<) (λx. case x of
    INL (env, n, ty) => (cv$c2n n, cv_size ty)
  | INR (env, n, tys) => (cv$c2n n, cv_size tys))’ >>
  cv_termination_tac
);
val () = cv_auto_trans_rec function_type_ok_def (
  WF_REL_TAC ‘measure (λx. case x of
    INL ty => cv_size ty
  | INR tys => cv_size tys)’ >>
  cv_termination_tac
);
val () = cv_auto_trans_rec memory_type_ok_def (
  WF_REL_TAC ‘inv_image ($< LEX $<) (λx. case x of
    INL (env, n, seen, ty) => (cv$c2n n, cv_size ty)
  | INR (env, n, seen, tys) => (cv$c2n n, cv_size tys))’ >>
  cv_termination_tac
);
val () = cv_auto_trans_rec abi_object_leaves_ok_def (
  WF_REL_TAC ‘inv_image ($< LEX $<) (λx. case x of
    INL (env, n, ty) => (cv$c2n n, cv_size ty)
  | INR (env, n, tys) => (cv$c2n n, cv_size tys))’ >>
  cv_termination_tac
);
val () = cv_auto_trans_rec static_object_type_def (
  WF_REL_TAC ‘inv_image ($< LEX $<) (λx. case x of
    INL (env, fuel, ty) => (cv$c2n fuel, cv_size ty)
  | INR (env, fuel, tys) => (cv$c2n fuel, cv_size tys))’ >>
  cv_termination_tac
);
val () = cv_auto_trans_rec declared_type_ok_def (
  WF_REL_TAC ‘measure (λx. case x of
    INL (env, ty) => cv_size ty
  | INR (env, tys) => cv_size tys)’ >> cv_termination_tac
);
val () = cv_auto_trans_rec wf_core_value_type_def (
  WF_REL_TAC ‘measure (λx. case x of
    INL (env, ty) => cv_size ty
  | INR (env, tys) => cv_size tys)’ >> cv_termination_tac
);
val () = cv_auto_trans_rec inline_storage_shape_def (
  WF_REL_TAC ‘inv_image ($< LEX $<) (λx. case x of
    INL (env, n, ty) => (cv$c2n n, cv_size ty)
  | INR (env, n, tys) => (cv$c2n n, cv_size tys))’ >> cv_termination_tac
);
val copy_convertible_pre_def =
  cv_auto_trans_pre "copy_convertible_pre" copy_convertible_def;

Theorem copy_convertible_pre[cv_pre]:
  ∀src dst. copy_convertible_pre src dst
Proof
  simp[pairTheory.FORALL_PROD] >>
  measureInduct_on ‘sol_type_size p_2’ >> rpt gen_tac >>
  simp[Once copy_convertible_pre_def] >> rw[] >> gvs[] >>
  first_x_assum irule >> simp[solidityASTTheory.sol_type_size_def]
QED

val () = cv_auto_trans packed_type_def;
val () = cv_auto_trans function_member_type_def;
val () = cv_auto_trans external_function_binding_def;
val () = cv_auto_trans environment_type_def;
val () = cv_auto_trans wf_abi_atom_def;
val () = cv_auto_trans wf_builtin_operand_def;
val () = cv_auto_trans catch_parameter_type_def;
val () = cv_auto_trans wf_gas_atom_def;
val () = cv_auto_trans wf_external_call_def;
val () = cv_auto_trans (SPEC_ALL wf_core_operation_def);
val () = cv_auto_trans emit_indexed_count_def;
val () = cv_auto_trans assembly_unsupported_def;
val () = cv_auto_trans assembly_state_writes_def;
val () = cv_auto_trans builtin_arity_def;
val () = cv_auto_trans assembly_expr_ok_def;
val () = cv_auto_trans assembly_stmt_ok_def;
val () = cv_auto_trans is_call_builtin_def;
val () = cv_auto_trans expr_calls_def;
val () = cv_auto_trans stmt_calls_def;
val () = cv_auto_trans call_expr_ok_def;
val () = cv_auto_trans call_stmt_ok_def;
val () = cv_auto_trans assembly_calls_ok_def;
val () = cv_auto_trans assembly_gas_ok_def;
val () = cv_auto_trans assembly_elementary_type_def;
val () = cv_auto_trans assembly_value_type_def;
val () = cv_auto_trans calldata_slice_type_def;
val () = cv_auto_trans calldata_binding_def;
val () = cv_auto_trans assembly_reference_ok_def;
val () = cv_auto_trans fresh_core_id_def;
val () = cv_auto_trans bind_core_id_def;
val () = cv_auto_trans capture_core_target_def;
val check_core_stmts_pre_def = cv_auto_trans_pre_rec "check_core_stmts_pre"
  (SPEC_ALL check_core_stmts_def) (
  WF_REL_TAC ‘measure (λ(env, ctx, ss). cv_size ss)’ >> cv_termination_tac
);
Theorem core_check_context_in_loop_update[local]:
  (case ctx of core_check_context bs ts rs old => core_check_context bs ts rs flag) =
  (ctx with in_loop := flag)
Proof
  Cases_on ‘ctx’ >> simp[fetch "-" "core_check_context_fn_updates"]
QED

Theorem check_core_stmts_pre[cv_pre,local]:
  ∀env ctx ss. check_core_stmts_pre env ctx ss
Proof
  ho_match_mp_tac check_core_stmts_ind >> rpt strip_tac >>
  simp[Once check_core_stmts_pre_def, core_check_context_in_loop_update] >>
  rw[] >> fs[]
QED

val () = cv_auto_trans abi_procedure_def;
val () = cv_auto_trans plain_procedure_def;
val () = cv_auto_trans fallback_signature_ok_def;
val () = cv_auto_trans wf_core_dispatch_def;
val () = cv_auto_trans wf_core_program_def;
