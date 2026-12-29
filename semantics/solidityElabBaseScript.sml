Theory solidityElabBase
Ancestors solidityImport solidityEvaluator
Libs cv_transLib wordsLib solidityElabLib

(* solidityImport and contractABI each translate num_to_dec_string; keep
   contractABI's, so every descendant sees one translation. *)
val () = cv_rep_delete "solidityImport.cv_num_to_dec_string_thm";

Datatype:
  constant_binding = LiveConstant sol_type num
                   | RefusedConstant ((num # string) list)
End

(* The lexical, contract and procedure context for an elaboration step.
 * bad_ids holds the ids of declarations that failed: their blockers are
 * reported at the declaration, so uses of them report nothing more. *)
Datatype:
  elab_ctx = <|
    functions : (num # src_function) list;
    static_functions : (num # src_function) list;
    structs : src_struct list;
    enums : (num # num) list;
    events : (num # src_event) list;
    variables : (num # sol_type) list;
    state : (num # sol_type) list;
    locations : (num # sol_type) list;
    immutables : (num # sol_type) list;
    constants : (num # constant_binding) list;
    returns : (num # sol_type) list;
    placeholder : (num # (num # sol_type) list) option;
    mode : arithmetic_mode;
    scope : num;
    returns_id : num;
    in_loop : bool;
    bad_ids : num list
  |>
End

(* Values and conversions *)

(* The type of an elaborated value: an elementary type, an integer literal
 * (whose atom is its value), a fractional literal, which only an operation
 * over literals the compiler folds to an integer takes, a bytes or string
 * literal, or several values.
 *)
Datatype:
  elab_type = ElabType sol_type | ElabLiteral | ElabRational | ElabBytesLiteral
            | ElabProduct (sol_type list)
            | ElabTuple ((core_atom # elab_type) list)
End

(* Rejections: elaboration fails with its blockers, each the id of the node it
 * is about and a short fixed phrase saying what is unsupported there (or,
 * for a placeholder of the import, the importer's line). A node elaborates
 * all of its independent children and reports the blockers of every one
 * that fails, together with a blocker of its own if it has one.
 *)
Definition blockers_def:
  (blockers (INL _) = ([] : (num # string) list)) ∧
  (blockers (INR bs) = bs)
End

Definition elab_after_def:
  (elab_after n (INL (_, next)) = next) ∧
  (elab_after n (INR _) = n)
End

Type elab_result = “:((core_stmt list # α) # num) + (num # string) list”;
Definition with1_def:
  with1 (r : α + (num # string) list) f =
    case r of INL x => f x | INR bs => INR bs
End

Definition with2_def:
  with2 (r1 : α + (num # string) list) (r2 : β + (num # string) list) f =
    case (r1, r2) of
      (INL x, INL y) => f x y
    | _ => INR (blockers r1 ++ blockers r2)
End

Definition with3_def:
  with3 (r1 : α + (num # string) list) (r2 : β + (num # string) list) (r3 : γ + (num # string) list) f =
    case (r1, r2, r3) of
      (INL x, INL y, INL z) => f x y z
    | _ => INR (blockers r1 ++ blockers r2 ++ blockers r3)
End

Definition require_def:
  require checks body =
    if EVERY FST checks then body
    else INR (MAP SND (FILTER (λcheck. ¬FST check) checks))
End

(* The result r of a node's children, with the node's blocker b added when
 * its own check ok fails. *)
Definition ensure_def:
  ensure ok (b : num # string) r =
    case r of
      INL x => if ok then INL x else INR [b]
    | INR bs => INR (if ok then bs else b :: bs)
End

(* A node that fails with blocker b, after elaborating its children r. *)
Definition reject_def:
  reject (b : num # string) r =
    with2 (INR [b] : unit + (num # string) list) r (λ_ _. INR [b])
End

(* A reference to x that names nothing in scope: no blocker if x's
 * declaration failed, where that failure is reported. *)
Definition unknown_reference_def:
  unknown_reference ctx (id : num) tag (x : num) =
    INR (if MEM x ctx.bad_ids then [] else [(id, tag)])
End

Definition expr_id_def:
  (expr_id (SrcIdentifier info _ _ _) = info.node_id) ∧
  (expr_id (SrcArrayLength info _ _) = info.node_id) ∧
  (expr_id (SrcMemberAccess info _ _ _) = info.node_id) ∧
  (expr_id (SrcArrayMember info _ _ _) = info.node_id) ∧
  (expr_id (SrcLiteral info _ _ _) = info.node_id) ∧
  (expr_id (SrcLibraryAddress info _) = info.node_id) ∧
  (expr_id (SrcUnaryOperation info _ _ _ _) = info.node_id) ∧
  (expr_id (SrcBinaryOperation info _ _ _ _ _) = info.node_id) ∧
  (expr_id (SrcConditional info _ _ _ _) = info.node_id) ∧
  (expr_id (SrcAssignment info _ _ _ _) = info.node_id) ∧
  (expr_id (SrcIndexAccess info _ _ _) = info.node_id) ∧
  (expr_id (SrcIndexRangeAccess info _ _ _ _) = info.node_id) ∧
  (expr_id (SrcTupleExpression info _ _) = info.node_id) ∧
  (expr_id (SrcInlineArray info _ _) = info.node_id) ∧
  (expr_id (SrcFunctionCall info _ _ _ _ _) = info.node_id) ∧
  (expr_id (SrcBaseCall info _ _ _ _ _) = info.node_id) ∧
  (expr_id (SrcStaticFunction info _ _) = info.node_id) ∧
  (expr_id (SrcAttachedFunction info _ _) = info.node_id) ∧
  (expr_id (SrcBuiltinCall info _ _ _ _ _) = info.node_id) ∧
  (expr_id (SrcRequireError info _ _ _ _ _ _) = info.node_id) ∧
  (expr_id (SrcTypeConversion info _ _ _) = info.node_id) ∧
  (expr_id (SrcEnvironment info _ _) = info.node_id) ∧
  (expr_id (SrcExternalCall info _ _ _ _ _) = info.node_id) ∧
  (expr_id (SrcTypeMember info _ _ _) = info.node_id) ∧
  (expr_id (SrcNew info _ _ _) = info.node_id) ∧
  (expr_id (SrcCreate info _ _ _ _ _) = info.node_id) ∧
  (expr_id (SrcStructConstructor info _ _ _ _) = info.node_id) ∧
  (expr_id (SrcEnumValue info _ _ _) = info.node_id) ∧
  (expr_id (SrcBuiltinOperation info _ _ _ _) = info.node_id) ∧
  (expr_id (SrcModular info _ _ _ _) = info.node_id) ∧
  (expr_id (SrcSelector info _ _ _) = info.node_id) ∧
  (expr_id (SrcContractCode info _ _) = info.node_id) ∧
  (expr_id (SrcLinkedContractCode info _ _) = info.node_id) ∧
  (expr_id (SrcExternalFunction info _ _ _) = info.node_id) ∧
  (expr_id (SrcFunctionMember info _ _ _) = info.node_id) ∧
  (expr_id (SrcExternalFunctionCall info _ _ _ _) = info.node_id) ∧
  (expr_id (SrcCallOptions info _ _ _) = info.node_id) ∧
  (expr_id (SrcAbiEncode info _ _ _ _) = info.node_id) ∧
  (expr_id (SrcAbiDecode info _ _ _ _) = info.node_id) ∧
  (expr_id (SrcTransfer info _ _ _ _ _) = info.node_id) ∧
  (expr_id (SrcLowLevelCall info _ _ _ _ _) = info.node_id) ∧
  (expr_id (SrcUnsupportedExpr info _ _) = info.node_id)
End

(* The placeholders of the import in a type name. *)
Definition unsupported_type_names_def:
  (unsupported_type_names (SrcUnsupportedTypeName info msg) = [(info.node_id, msg)]) ∧
  (unsupported_type_names (SrcArrayTypeName _ element _) =
    unsupported_type_names element) ∧
  (unsupported_type_names (SrcDynamicArrayTypeName _ element) =
    unsupported_type_names element) ∧
  (unsupported_type_names (SrcMappingTypeName _ key value) =
    unsupported_type_names key ++ unsupported_type_names value) ∧
  (unsupported_type_names _ = [])
End

(* A type name that does not normalize: its placeholders, else b. *)
Definition type_name_blockers_def:
  type_name_blockers b tn =
    case normalize_type_name tn of
      SOME _ => []
    | NONE => (case unsupported_type_names tn of [] => [b] | bs => bs)
End

(* A variable whose type is not supported: the placeholders in its type
 * name, else the variable tagged. *)
Definition variable_blockers_def:
  variable_blockers tag (v : src_variable) =
    case unsupported_type_names v.var_type_name of
      [] => [(v.var_info.node_id, tag)]
    | bs => bs
End

(* The declared variables (NONE for a hole) without a type. *)
Definition variables_blockers_def:
  (variables_blockers [] = []) ∧
  (variables_blockers (NONE :: vs) = variables_blockers vs) ∧
  (variables_blockers (SOME v :: vs) =
    (case variable_type v of
       SOME _ => []
     | NONE => variable_blockers "unsupported variable type" v) ++
    variables_blockers vs)
End

Definition bind_value_def:
  bind_value (n : num) ty op =
    ([DefineStmt (AstId n) (SingleType ty) op], BoundAtom (AstId n))
End

(* The value a local of type ty starts with when declared without one. A
 * storage or calldata reference local gets a placeholder: solc rejects
 * reading one before it is assigned. *)
Definition default_operation_def:
  default_operation ty =
    case ty of
      LocatedT MemoryLoc element => SOME (DefaultMemoryOperation element)
    | LocatedT loc element =>
        if located_value_type ty then SOME (DefaultReferenceOperation loc element)
        else NONE
    | _ => case default_elementary ty of
             SOME d => SOME (ConvertOperation ty (ConstantAtom d))
           | NONE => NONE
End

(* Compiler join temporaries are assigned on each arm before being read. *)
Definition join_operation_def:
  join_operation ty =
    case ty of
      LocatedT loc element =>
        if located_value_type ty then SOME (DefaultReferenceOperation loc element)
        else NONE
    | _ => default_operation ty
End

(* A value of type ty: integer literals stand for themselves, or for their
 * bytes as a fixed-size bytes; other types are converted. Fails with what
 * cannot be converted, for the caller to tag with the operand.
 *)
Definition coerce_def:
  coerce n ty a vt =
    case vt of
      ElabType src =>
        if src = ty then INL (([], a), n)
        else (case (src, ty) of
          (LocatedT loc element, LocatedT MemoryLoc element') =>
            if ¬copy_convertible (loc, element) (MemoryLoc, element')
            then INR "type conversion between these types"
            else INL (bind_value n ty (CopyToMemoryOperation a), n + 1)
        | (LocatedT _ _, LocatedT _ _) => INR "type conversion between these types"
        | _ =>
            if implicitly_convertible src ty
            then INL (bind_value n ty (ConvertOperation ty a), n + 1)
            else INR "type conversion between these types")
    | ElabBytesLiteral =>
        (case (ty, a) of
           (FixedBytesT k, ConstantAtom (BytesValue bs)) =>
             if valid_fixed_bytes_width k ∧ LENGTH bs ≤ k then
               INL (bind_value n ty
                       (ConvertOperation ty (ConstantAtom (BytesValue (take_pad_0 k bs)))), n + 1)
             else INR "string literal conversion"
         | (LocatedT MemoryLoc element, ConstantAtom (BytesValue bs)) =>
             if byte_sequence_type element then
               INL (bind_value n ty (BytesLiteralOperation element bs), n + 1)
             else INR "string literal conversion"
         | _ => INR "string literal conversion")
    | ElabLiteral =>
        if is_integer_type ty then INL (([], a), n) else
        (* a number literal the compiler takes as a bytesN: zero, or hex
           digits that fill it *)
        (case (ty, a) of
           (FixedBytesT k, ConstantAtom (IntegerValue i)) =>
             if valid_fixed_bytes_width k ∧ 0 ≤ i ∧ Num i < 256 ** k then
               INL (bind_value n ty
                       (ConvertOperation ty (ConstantAtom (BytesValue (num_to_bytes k (Num i))))), n + 1)
             else INR "number literal conversion"
         | _ => INR "number literal conversion")
    | ElabRational => INR "rational number value"
    | ElabProduct _ => INR "tuple used as a value"
    | ElabTuple _ => INR "tuple used as a value"
End

(* A copy of a local, so later operands cannot change the evaluated value. *)
Definition snapshot_def:
  snapshot n a vt =
    case (a, vt) of
      (BoundAtom _, ElabType ty) =>
        (bind_value n ty (ConvertOperation ty a), n + 1)
    | _ => (([], a), n)
End

Definition snapshot_values_def:
  (snapshot_values n [] = ([], [], n)) ∧
  (snapshot_values n ((a, ElabTuple cs) :: vs) =
    let (ss, cs', n1) = snapshot_values n cs in
    let (ss', vs', n2) = snapshot_values n1 vs in
    (ss ++ ss', (a, ElabTuple cs') :: vs', n2)) ∧
  (snapshot_values n ((a, vt) :: vs) =
    let (copied, n1) = snapshot n a vt in
    let (ss, a') = copied in
    let (ss', vs', n2) = snapshot_values n1 vs in
    (ss ++ ss', (a', vt) :: vs', n2))
Termination
  WF_REL_TAC ‘measure (λ(n,vs). list_size (pair_size core_atom_size elab_type_size) vs)’ >>
  simp[snd (TypeBase.size_of “:elab_type”), listTheory.list_size_def,
       basicSizeTheory.pair_size_def]
End

(* A write to a captured target: a located value rebinds the reference. *)
Definition store_target_def:
  store_target (t : num) ty a =
    if located_value_type ty then BindReferenceStmt (AstId t) ty a
    else WriteScalarStmt (AstId t) ty a
End

Definition assign_local_def:
  assign_local (t : num) x ty a =
    [CaptureBindingStmt (AstId t) (AstId x); store_target t ty a]
End

(* A destination is a local binding, an already evaluated concrete reference,
 * a memory element (the container, its index and its container type) or a
 * field of a memory struct (the struct, the field and its type),
 * captured when written. Its prelude evaluates the location; reads and
 * writes share this representation.
 *)
Datatype:
  destination = LocalDestination num sol_type | ReferenceDestination core_atom sol_type
              | ImmutableDestination core_atom sol_type
              | ElementDestination core_atom core_atom sol_type
              | FieldDestination core_atom ast_id sol_type
End

Definition destination_type_def:
  (destination_type (LocalDestination _ ty) = ty) ∧
  (destination_type (ReferenceDestination _ ty) = ty) ∧
  (destination_type (ImmutableDestination _ ty) = ty) ∧
  (destination_type (ElementDestination _ _ ty) =
    if ty = BytesT then FixedBytesT 1 else
    case ty of ArrayT element _ => element_type MemoryLoc element | _ => ty) ∧
  (destination_type (FieldDestination _ _ ty) = ty)
End

(* Reading a storage byte sequence, array, mapping or struct yields a reference
 * to it. *)
Definition read_value_type_def:
  read_value_type ty = if located_object_shape StorageLoc ty then LocatedT StorageLoc ty else ty
End

Definition read_destination_def:
  (read_destination n (LocalDestination x ty) = (([], BoundAtom (AstId x)), n)) ∧
  (read_destination n (ReferenceDestination ref ty) =
    (bind_value n (read_value_type ty) (ReadOperation ty ref), n + 1)) ∧
  (read_destination n (ImmutableDestination ref ty) =
    (bind_value n ty (ReadOperation ty ref), n + 1)) ∧
  (read_destination n (ElementDestination array index ty) =
    (bind_value n (destination_type (ElementDestination array index ty))
       (ArrayIndexOperation array index), n + 1)) ∧
  (read_destination n (FieldDestination s f ty) =
    let (rs, a) = bind_value (n + 1) ty (ReadOperation ty (BoundAtom (AstId n))) in
    ((DefineStmt (AstId n) (ReferenceType ty) (NavigateOperation ty s (FieldNavigation f)) ::
      rs, a), n + 2))
End

Definition capture_destination_def:
  (capture_destination t (LocalDestination x _) = [CaptureBindingStmt (AstId t) (AstId x)]) ∧
  (capture_destination t (ElementDestination array index _) =
    [CaptureReferenceFieldStmt (AstId t) array (IndexNavigation index)]) ∧
  (capture_destination t (FieldDestination s f _) =
    [CaptureReferenceFieldStmt (AstId t) s (FieldNavigation f)]) ∧
  (capture_destination t (ReferenceDestination ref _) = [CaptureValueStmt (AstId t) ref]) ∧
  (capture_destination t (ImmutableDestination ref _) = [CaptureValueStmt (AstId t) ref])
End

(* Rule emission threads the next temporary and the statements in evaluation
 * order. A rule's error type is determined by its caller. *)
Definition rule_return_def:
  rule_return x (n : num, ss : core_stmt list) = INL (x, n, ss)
End

Definition rule_bind_def:
  rule_bind f g (n, ss : core_stmt list) =
    case f (n, ss) of
      INL (x, next, statements) => g x (next, statements)
    | INR why => INR why
End

Definition rule_ignore_def:
  rule_ignore f g = rule_bind f (λignored. g)
End

Definition rule_fail_def:
  rule_fail why (n : num, ss : core_stmt list) = INR why
End

val () = monadsyntax.declare_monad
  ("elab_rule", {bind = “rule_bind”, unit = “rule_return”,
    ignorebind = SOME “rule_ignore”, choice = NONE, fail = NONE, guard = NONE});
val () = monadsyntax.enable_monad "elab_rule";
val () = monadsyntax.enable_monadsyntax ();
Definition run_rule_def:
  run_rule n action =
    case action (n, []) of
      INL (x, next, ss) => INL ((ss, x), next)
    | INR why => INR why
End

Definition rule_splice_def:
  rule_splice statements (n : num, ss : core_stmt list) =
    INL ((), n, ss ++ statements)
End

Definition rule_reserve_def:
  rule_reserve (n : num, ss : core_stmt list) = INL (n, n + 1, ss)
End

Definition rule_bind_at_def:
  rule_bind_at id ty op =
    rule_splice [DefineStmt (AstId id) ty op]
End

Definition rule_fresh_binding_def:
  rule_fresh_binding ty op = do
    id <- rule_reserve;
    rule_bind_at id ty op;
    return (BoundAtom (AstId id))
  od
End

Definition rule_fresh_def:
  rule_fresh ty op = rule_fresh_binding (SingleType ty) op
End

Definition rule_keep_def:
  rule_keep a vt (n, ss) =
    let ((saved, value), next) = snapshot n a vt in
    INL (value, next, ss ++ saved)
End

Definition rule_coerce_def:
  rule_coerce ty a vt (n, ss) =
    case coerce n ty a vt of
      INL ((cs, value), next) => INL (value, next, ss ++ cs)
    | INR why => INR why
End

Definition rule_at_def:
  rule_at id action state =
    case action state of
      INL x => INL x
    | INR why => INR [(id, why)]
End

Definition rule_read_def:
  rule_read target (n, ss) =
    let ((rs, a), next) = read_destination n target in
    INL (a, next, ss ++ rs)
End

Definition rule_capture_def:
  rule_capture target = do
    id <- rule_reserve;
    rule_splice (capture_destination id target);
    return id
  od
End

Definition rule_write_def:
  rule_write target value = do
    id <- rule_capture target;
    rule_splice [store_target id (destination_type target) value]
  od
End

Definition prepend_effects_def:
  prepend_effects head tail =
    with2 head tail (λ((ss, ()), _) ((ws, ()), n).
      run_rule n (do
        rule_splice ss;
        rule_splice ws
      od))
End

Definition rule_assign_converted_def:
  rule_assign_converted target a vt = do
    ty <<- destination_type target;
    value <- rule_coerce ty a vt;
    rule_write target value;
    return (value, ty)
  od
End

Definition write_operand_def:
  write_operand id target r =
    with1 r (λ((ss, a, vt), n).
      run_rule n (do
        rule_splice ss;
        rule_at id (rule_assign_converted target a vt);
        return ()
      od))
End

Definition storage_copy_destination_def:
  storage_copy_destination target ⇔
    case target of
      ReferenceDestination _ ty => copy_convertible (StorageLoc, ty) (StorageLoc, ty)
    | _ => F
End

Definition assignment_result_type_def:
  assignment_result_type target =
    let ty = destination_type target in
    if storage_copy_destination target then LocatedT StorageLoc ty else ty
End

Definition assignment_value_def:
  assignment_value guarded target a vt =
    case target of
      ReferenceDestination ref ty =>
        if storage_copy_destination target then
          let allowed =
            case vt of
              ElabBytesLiteral => byte_sequence_type ty
            | ElabType (LocatedT loc element) =>
                copy_convertible (loc, element) (StorageLoc, ty)
            | _ => F in
          if ¬allowed then rule_fail
            (if vt = ElabBytesLiteral then "string literal conversion"
             else "storage copy between these types")
          else do
            source_ty <<- (case vt of
              ElabType src_ty => src_ty
            | _ => LocatedT MemoryLoc ty);
            dst_ty <<- LocatedT StorageLoc ty;
            dst <- rule_fresh dst_ty (ReadOperation ty ref);
            rule_splice [CopyContentsStmt guarded source_ty dst_ty a dst];
            return (dst, dst_ty)
          od
        else if is_fixed_point_type ty then rule_fail "store of a fixed-point value"
        else rule_assign_converted target a vt
    | _ => rule_assign_converted target a vt
End

(* Operators *)
Definition arithmetic_operator_def:
  arithmetic_operator op =
    if op = SrcAdd then SOME AddOp
    else if op = SrcSub then SOME SubtractOp
    else if op = SrcMul then SOME MultiplyOp
    else if op = SrcDiv then SOME DivideOp
    else if op = SrcMod then SOME RemainderOp
    else if op = SrcExp then SOME ExponentOp
    else if op = SrcShl then SOME ShiftLeftOp
    else if op = SrcShr then SOME ShiftRightOp
    else if op = SrcBitAnd then SOME BitAndOp
    else if op = SrcBitOr then SOME BitOrOp
    else if op = SrcBitXor then SOME BitXorOp
    else NONE
End

(* The type of the right operand of an arithmetic operator on type ty. *)
Definition right_operand_type_def:
  right_operand_type op ty =
    if op = ExponentOp ∨ op = ShiftLeftOp ∨ op = ShiftRightOp then UintT 256
    else ty
End

(* The operator of a compound assignment such as "+=". *)
(* Solidity has no **=. *)
Definition compound_operator_def:
  compound_operator op =
    case op of
      SOME bop => if bop = SrcExp then NONE else arithmetic_operator bop
    | NONE => NONE
End

(* The value of op applied to args at type ty, when op has a signature at
 * ty. The compiler's type checker leaves only fixed-point operations
 * without one, which its code generator refuses. *)
Definition rule_operation_def:
  rule_operation id ty mode op args =
    if IS_SOME (scalar_operator_signature op ty) then
      rule_fresh ty (ScalarOperation ty mode op args)
    else rule_fail [(id, "unsupported operator type")]
End

(* Whether an expression writes a local. *)
Definition expr_assigns_def:
  (expr_assigns (SrcAssignment _ _ _ _ _) ⇔ T) ∧
  (expr_assigns (SrcUnaryOperation _ op _ e _) ⇔
    op = SrcIncrement ∨ op = SrcDecrement ∨ op = SrcDelete ∨ expr_assigns e) ∧
  (expr_assigns (SrcBinaryOperation _ _ l r _ _) ⇔
    expr_assigns l ∨ expr_assigns r) ∧
  (expr_assigns (SrcTupleExpression _ cs _) ⇔ components_assign cs) ∧
  (expr_assigns (SrcInlineArray _ es _) ⇔ exprs_assign es) ∧
  (expr_assigns (SrcFunctionCall _ _ callee args _ _) ⇔
    expr_assigns callee ∨ exprs_assign args) ∧
  (expr_assigns (SrcArrayMember _ _ root_expr _) ⇔ expr_assigns root_expr) ∧
  (expr_assigns (SrcBuiltinCall _ _ _ condition message _) ⇔
    (case condition of NONE => F | SOME c => expr_assigns c) ∨
    (case message of NONE => F | SOME m => expr_assigns m)) ∧
  (expr_assigns (SrcRequireError _ _ condition _ args _ _) ⇔
    expr_assigns condition ∨ exprs_assign args) ∧
  (expr_assigns (SrcConditional _ c t f _) ⇔
    expr_assigns c ∨ expr_assigns t ∨ expr_assigns f) ∧
  (expr_assigns (SrcIndexAccess _ b i _) ⇔ expr_assigns b ∨ expr_assigns i) ∧
  (expr_assigns (SrcIndexRangeAccess _ b start end_bound _) ⇔
    expr_assigns b ∨
    (case start of NONE => F | SOME e => expr_assigns e) ∨
    (case end_bound of NONE => F | SOME e => expr_assigns e)) ∧
  (expr_assigns (SrcMemberAccess _ root_expr _ _) ⇔ expr_assigns root_expr) ∧
  (expr_assigns (SrcArrayLength _ root_expr _) ⇔ expr_assigns root_expr) ∧
  (expr_assigns (SrcTypeConversion _ _ e _) ⇔ expr_assigns e) ∧
  (expr_assigns (SrcExternalCall _ _ _ operands _ _) ⇔ exprs_assign operands) ∧
  (expr_assigns (SrcNew _ _ e _) ⇔ expr_assigns e) ∧
  (expr_assigns (SrcCreate _ _ _ operands _ _) ⇔ exprs_assign operands) ∧
  (expr_assigns (SrcStructConstructor _ _ args _ _) ⇔ exprs_assign args) ∧
  (expr_assigns (SrcBuiltinOperation _ _ _ args _) ⇔ exprs_assign args) ∧
  (expr_assigns (SrcModular _ _ _ args _) ⇔ exprs_assign args) ∧
  (expr_assigns (SrcExternalFunction _ target _ _) ⇔ expr_assigns target) ∧
  (expr_assigns (SrcFunctionMember _ _ e _) ⇔ expr_assigns e) ∧
  (expr_assigns (SrcExternalFunctionCall _ f _ operands _) ⇔
    expr_assigns f ∨ exprs_assign operands) ∧
  (expr_assigns (SrcCallOptions _ f _ values) ⇔ expr_assigns f ∨ exprs_assign values) ∧
  (expr_assigns (SrcAttachedFunction _ receiver _) ⇔ expr_assigns receiver) ∧
  (expr_assigns (SrcSelector _ _ receiver _) ⇔
    case receiver of NONE => F | SOME e => expr_assigns e) ∧
  (expr_assigns (SrcAbiEncode _ _ _ args _) ⇔ exprs_assign args) ∧
  (expr_assigns (SrcAbiDecode _ _ e _ _) ⇔ expr_assigns e) ∧
  (expr_assigns (SrcTransfer _ _ _ target value _) ⇔ expr_assigns target ∨ expr_assigns value) ∧
  (expr_assigns (SrcLowLevelCall _ _ _ _ operands _) ⇔ exprs_assign operands) ∧
  (expr_assigns (SrcBaseCall _ _ _ args _ _) ⇔ exprs_assign args) ∧
  (expr_assigns _ ⇔ F) ∧
  (components_assign [] ⇔ F) ∧
  (components_assign (NONE :: cs) ⇔ components_assign cs) ∧
  (components_assign (SOME e :: cs) ⇔
    expr_assigns e ∨ components_assign cs) ∧
  (exprs_assign [] ⇔ F) ∧
  (exprs_assign (e :: es) ⇔ expr_assigns e ∨ exprs_assign es)
End

(* The parameter and return types of a callee. *)
Definition callee_types_def:
  callee_types (f : src_function) =
    case (all_some (MAP variable_type f.fn_parameters),
          all_some (MAP variable_type f.fn_returns)) of
      (SOME params, SOME rets) => SOME (params, rets)
    | _ => NONE
End

(* The value of a call, as call_result_type types it. *)
Definition call_value_def:
  (call_value [ty] = ElabType ty) ∧
  (call_value tys = ElabProduct tys)
End

(* A regular high-level call, whether its selector is known or evaluated. *)
Definition rule_call_def:
  rule_call rets op = do
    id <- rule_reserve;
    rule_bind_at id (call_result_type rets) op;
    return (BoundAtom (AstId id), call_value rets)
  od
End

(* The components of a multiple-value binding, as fresh bindings. *)
Definition tuple_components_def:
  (tuple_components n r i [] = ([], [], n)) ∧
  (tuple_components n r i (ty :: tys) =
    let (ss, a) = bind_value n ty (TupleComponentOperation i r) in
    let (ss', vs, n') = tuple_components (n + 1) r (i + 1) tys in
    (ss ++ ss', (a, ElabType ty) :: vs, n'))
End

(* An explicit tuple already has its leaf values. A call has a core product
 * whose components can be read from its binding. *)
Definition tuple_values_def:
  (tuple_values n a (ElabTuple vs) = SOME ([], vs, n)) ∧
  (tuple_values n a (ElabProduct tys) = SOME (tuple_components n a 0 tys)) ∧
  (tuple_values n a vt = NONE)
End

(* How an operand is converted: to a type (ValueOf); for ABI encoding as a
 * type (EncodedAs), keeping byte-sequence and array references live until
 * serialization, since an encoded argument needs no location copy and the
 * encoder reads it where it is, in memory, calldata or storage; or for ABI
 * encoding as its own type (Encoded, packed or not); as the selector of
 * abi.encodeWithSelector and abi.encodeCall (AbiSelector); or as the
 * signature of abi.encodeWithSignature (AbiSignature). *)
Datatype:
  operand_target
  = ValueOf sol_type | EncodedAs sol_type | Encoded bool | AbiSelector
  | AbiSignature
End

Definition values_of_def:
  (values_of [] = []) ∧
  (values_of (ty :: tys) = ValueOf ty :: values_of tys)
End

Definition encoded_as_def:
  (encoded_as [] = []) ∧
  (encoded_as (ty :: tys) = EncodedAs ty :: encoded_as tys)
End

Definition expr_ids_def:
  (expr_ids [] = []) ∧
  (expr_ids (e :: es) = expr_id e :: expr_ids es)
End

(* An argument of abi.encode*, with the ABI type it is encoded as: a scalar
 * as its type; an object, byte sequence or string literal where it is, as
 * the compiler encodes it in place (packed, only what packed_type admits);
 * an integer literal (unpacked only) as its mobile type, whose encoding is
 * that of int256 or uint256. *)
Definition abi_argument_def:
  abi_argument packed a vt =
    case vt of
      ElabType ty =>
        if abi_scalar_type ty then INL (ty, a)
        else if is_function_type ty then INR "abi encoding of a function type" else
        (case ty of
           LocatedT _ element =>
             if (if packed then packed_type (LocatedT MemoryLoc element)
                 else located_object_shape MemoryLoc element)
             then INL (LocatedT MemoryLoc element, a)
             else INR "abi encoding of this type"
         | _ => INR "abi encoding of this type")
    | ElabBytesLiteral => INL (LocatedT MemoryLoc StringT, a)
    | ElabLiteral =>
        (case a of
           ConstantAtom (IntegerValue i) =>
             if packed then INR "packed encoding of a number literal"
             else INL ((if i < 0 then IntT 256 else UintT 256), a)
         | _ => INR "abi encoding of this type")
    | _ => INR "abi encoding of this type"
End

(* An operand converted to its target: the statements, the type it has and
 * its atom. *)
Definition convert_operand_def:
  convert_operand n target a vt =
    case target of
      ValueOf ty =>
        (case coerce n ty a vt of
           INL ((ss, a'), n1) => INL ((ss, ty, a'), n1)
         | INR why => INR why)
    | EncodedAs ty =>
        (case (ty, vt) of
           (LocatedT StorageLoc element, ElabType (LocatedT StorageLoc actual)) =>
             if element = actual then
               let (ss, slot) = bind_value n (UintT 256) (StorageSlotOperation element a) in
               INL ((ss, UintT 256, slot), n + 1)
             else INR "type conversion between these types"
         | (LocatedT StorageLoc _, _) => INR "type conversion between these types"
         | (LocatedT _ element, ElabType (LocatedT _ actual)) =>
             if element = actual then INL (([], ty, a), n)
             else INR "type conversion between these types"
         | (LocatedT _ element, ElabBytesLiteral) =>
             if byte_sequence_type element then INL (([], ty, a), n)
             else INR "string literal conversion"
         | (LocatedT _ _, _) => INR "type conversion between these types"
         | _ =>
             (case coerce n ty a vt of
                INL ((ss, a'), n1) => INL ((ss, ty, a'), n1)
              | INR why => INR why))
    | AbiSelector =>
        (case coerce n (FixedBytesT 4) a vt of
           INL ((ss, a'), n1) => INL ((ss, FixedBytesT 4, a'), n1)
         | INR _ => INR "selector not a bytes4")
    (* A literal signature's selector is a constant, as the compiler computes
       it; any other signature string stays a reference, hashed where it is
       when the encoding runs. *)
    | AbiSignature =>
        (case (a, vt) of
           (ConstantAtom (BytesValue bs), ElabBytesLiteral) =>
             INL (([], FixedBytesT 4,
                   ConstantAtom (BytesValue (TAKE 4 (Keccak_256_w64 bs)))), n)
         | (_, ElabType (LocatedT loc StringT)) => INL (([], LocatedT loc StringT, a), n)
         | _ => INR "signature not a string")
    | Encoded packed =>
        (case abi_argument packed a vt of
           INL (ty, a') => INL (([], ty, a'), n)
         | INR why => INR why)
End

Definition prepend_outcome_def:
  prepend_outcome head tail = with2 head tail (λv vs. INL (v :: vs))
End

Definition outcome_values_def:
  (outcome_values [] = INL []) ∧
  (outcome_values (head :: os) = prepend_outcome head (outcome_values os))
End

Definition convert_operand_at_def:
  convert_operand_at n id target operand =
    with1 operand (λ(a, vt).
      case convert_operand n target a vt of
        INL value => INL value
      | INR why => INR [(id, why)])
End

Definition prepend_converted_def:
  prepend_converted head tail =
    with2 head tail (λ((ss, ty, a), _) (cs, tys, atoms, n).
      case rule_splice cs (n, ss) of
        INL ((), next, statements) => INL (statements, ty :: tys, a :: atoms, next)
      | INR why => INR why)
End

(* All operands are converted in order and each refusal retains its source id. *)
Definition convert_operands_def:
  (convert_operands n (id : num) [] [] [] = INL ([], [], [], n)) ∧
  (convert_operands n id (i :: ids) (t :: ts) (operand :: os) =
    let head = convert_operand_at n i t operand in
    prepend_converted head
      (convert_operands (elab_after n head) id ids ts os)) ∧
  (convert_operands n id _ _ os =
    reject (id, "call with this argument count") (outcome_values os))
End

(* The operands elaborated by elab_arg_values, for a node that needs them all
 * before it converts any: their statements and values, or the blockers. *)
Definition operand_values_def:
  operand_values ((ss, os), n : num) =
    case outcome_values os of
      INL vs => INL ((ss, vs), n)
    | INR bs => INR bs
End

(* The ids of the values of a returned tuple: those of its components, or
 * that of the whole expression when it isn't a tuple expression. *)
Definition return_ids_def:
  return_ids e (len : num) =
    case e of
      SrcTupleExpression info cs _ =>
        (let ids = MAP (λc. case c of NONE => info.node_id | SOME x => expr_id x) cs in
         if LENGTH ids = len then ids else REPLICATE len (expr_id e))
    | _ => REPLICATE len (expr_id e)
End

(* An array or byte index, or an allocation length: an unsigned integer or a
 * non-negative integer literal. *)
Definition index_value_ok_def:
  index_value_ok a vt ⇔
    case vt of
      ElabType (UintT _) => T
    | ElabLiteral => (case a of ConstantAtom (IntegerValue i) => 0 ≤ i | _ => F)
    | _ => F
End

(* The value of a reference to the function callee, annotated with tid: an
 * internal function value of the annotated type, which has the function's
 * parameter and return types. *)
Definition function_value_type_def:
  function_value_type (callee : src_function) tid =
    case (callee_types callee, function_type_identifier tid) of
      (SOME (params, rets), SOME (FunctionT InternalFn m ps rs)) =>
        if callee.fn_visibility ≠ ExternalVisibility ∧ ps = params ∧ rs = rets
        then SOME (FunctionT InternalFn m ps rs) else NONE
    | _ => NONE
End

(* The function callee as an internal function value, annotated with tid,
 * naming the procedure a call of it would run; bound where it is written, so
 * a discarded one still counts as named (creation_dispatch). *)
Definition internal_function_operation_def:
  internal_function_operation (callee : src_function) ty =
    ConvertOperation ty
      (ConstantAtom (InternalFunctionValue (INL (AstId callee.fn_info.node_id))))
End

Definition function_blockers_def:
  function_blockers (f : src_function) =
    case f.fn_unsupported of
      NONE => []
    | SOME reason => [(f.fn_info.node_id, reason)]
End

Definition function_value_def:
  function_value n id (callee : src_function) tid =
    case function_blockers callee of
      [] =>
        (case function_value_type callee tid of
           SOME ty =>
             run_rule n (do
               f <- rule_fresh ty (internal_function_operation callee ty);
               return (f, ElabType ty)
             od)
         | NONE => INR [(id, "unsupported function value")])
    | bs => INR bs
End

Definition is_array_member_def:
  (is_array_member (SrcArrayMember _ _ _ _) ⇔ T) ∧
  (is_array_member _ ⇔ F)
End

Definition elab_type_declarations_def:
  elab_type_declarations enums structs =
    OPTION_MAP (λds. MAP (λ(id, members). (AstId id, EnumDeclaration members)) enums ++ ds)
    (all_some (MAP (λs.
      OPTION_MAP (λfields. (AstId s.struct_info.node_id, StructDeclaration fields))
        (all_some (MAP (λv. OPTION_MAP (λty. (AstId v.var_info.node_id, ty))
                           (field_variable_type v)) s.struct_members))) structs))
End

(* The state variables at their layout entries, which a valid unit lists in
 * the same order.
 *)
Definition core_state_variables_def:
  (core_state_variables [] [] = SOME []) ∧
  (core_state_variables ((x, ty) :: vs) (e :: es) =
    case core_state_variables vs es of
      SOME cvs =>
        SOME (<| state_id := AstId x; state_type := ty;
                 state_backend := e.storage_backend;
                 state_slot := n2w e.storage_slot;
                 state_offset := e.storage_offset |> :: cvs)
    | NONE => NONE) ∧
  (core_state_variables _ _ = NONE)
End

(* Pack scalar members from the low-order byte; aggregates occupy whole
 * slots. fixed_storage_slots also handles packing inside fixed arrays. *)
Definition computed_struct_fields_def:
  (computed_struct_fields env slot offset [] =
    SOME (slot + (if offset = 0 then 0 else 1), [])) ∧
  (computed_struct_fields env slot offset (v :: vs) =
    case field_variable_type v of
      NONE => NONE
    | SOME ty =>
        case storage_bytes ty of
          SOME bytes =>
            if bytes = 0 ∨ 32 < bytes then NONE else
            let (pos, off) = if offset + bytes ≤ 32 then (slot, offset)
                             else (slot + 1, 0) in
            OPTION_MAP (λ(slots, fields).
              (slots, <| state_id := AstId v.var_info.node_id; state_type := ty;
                         state_backend := PersistentStorage;
                         state_slot := n2w pos; state_offset := off |> :: fields))
              (computed_struct_fields env pos (off + bytes) vs)
        | NONE =>
            case fixed_storage_slots env ty of
              NONE => NONE
            | SOME slots_used =>
                let pos = slot + (if offset = 0 then 0 else 1) in
                OPTION_MAP (λ(slots, fields).
                  (slots, <| state_id := AstId v.var_info.node_id; state_type := ty;
                         state_backend := PersistentStorage;
                             state_slot := n2w pos; state_offset := 0 |> :: fields))
                  (computed_struct_fields env (pos + slots_used) 0 vs))
End

(* Each round resolves one more level of inline struct containment. A mapping
 * or dynamic array needs only its root slot, so recursive structs through
 * those containers do not consume another round. *)
Definition computed_struct_layouts_def:
  (computed_struct_layouts 0 structs = []) ∧
  (computed_struct_layouts (SUC n) structs =
    let layouts = computed_struct_layouts n structs in
    let env = <| procedures := []; state_variables := []; immutables := [];
                 function_ids := []; creation_function_ids := []; type_declarations := [];
                 struct_layouts := MAP (λs. (s.struct_id, s)) layouts |> in
    FLAT (MAP (λs.
      case computed_struct_fields env 0 0 s.struct_members of
        NONE => []
      | SOME (slots, fields) =>
          [<| struct_id := AstId s.struct_info.node_id;
              struct_fields := fields; struct_slots := slots |>]) structs))
End

Definition elab_struct_layouts_with_def:
  (elab_struct_layouts_with computed [] = SOME []) ∧
  (elab_struct_layouts_with computed (s :: ss) =
    case elab_struct_layouts_with computed ss of
      NONE => NONE
    | SOME layouts =>
        case s.struct_layout of
          NONE => SOME (case ALOOKUP computed (AstId s.struct_info.node_id) of
                          NONE => layouts
                        | SOME layout => layout :: layouts)
        | SOME (bytes, fields) =>
            case all_some (MAP (λv. OPTION_MAP (λty. (v.var_info.node_id, ty))
                               (field_variable_type v)) s.struct_members) of
              NONE => NONE
            | SOME types =>
                case core_state_variables types fields of
                  NONE => NONE
                | SOME cvs =>
                    let id = AstId s.struct_info.node_id in
                    let slots =
                      case ALOOKUP computed id of
                        SOME packed =>
                          if 32 * packed.struct_slots MOD 2 ** 256 = bytes ∧
                             packed.struct_fields = cvs
                          then packed.struct_slots
                          else bytes DIV 32
                      | NONE => bytes DIV 32 in
                    SOME (<| struct_id := id; struct_fields := cvs;
                             struct_slots := slots |> :: layouts))
End

Definition elab_struct_layouts_def:
  elab_struct_layouts structs =
    elab_struct_layouts_with
      (MAP (λs. (s.struct_id, s))
        (computed_struct_layouts (LENGTH structs) structs)) structs
End

(* Check located objects and function signatures against the same declarations
 * and layouts used to check the generated core. *)
Definition memory_binding_ok_def:
  memory_binding_ok enums structs ty ⇔
    if located_value_type ty ∨ is_function_type ty then
      case (elab_type_declarations enums structs, elab_struct_layouts structs) of
        (SOME decls, SOME layouts) =>
          core_binding_type
            <| procedures := []; state_variables := []; immutables := [];
               struct_layouts := MAP (λs. (s.struct_id, s)) layouts;
               function_ids := []; creation_function_ids := [];
               type_declarations := decls |> ty
      | _ => F
    else case ty of LocatedT _ _ => F | _ => T
End

(* Whether values of type ty cross an ABI boundary (abi_type_ok), against the
 * declarations in scope. *)
Definition abi_binding_ok_def:
  abi_binding_ok enums structs ty ⇔
    case elab_type_declarations enums structs of
      SOME decls =>
        abi_type_ok <| procedures := []; state_variables := []; immutables := [];
                       struct_layouts := []; function_ids := []; creation_function_ids := []; type_declarations := decls |> ty
    | NONE => F
End

(* Slices retain their elements' offsets, so each element's ABI head must
 * contain its whole value, including any struct fields. *)
Definition static_binding_ok_def:
  static_binding_ok enums structs ty ⇔
    case elab_type_declarations enums structs of
      SOME decls =>
        static_object_type <| procedures := []; state_variables := []; immutables := [];
                              struct_layouts := []; function_ids := []; creation_function_ids := []; type_declarations := decls |>
          (LENGTH decls) ty
    | NONE => F
End

(* A storage copy into a reference target holds a type the memory checks
 * admit: its structs are declared, not recursive and reach no mapping, so
 * the member-wise copy terminates. Other targets copy nothing. *)
Definition copy_target_ok_def:
  copy_target_ok enums structs target ⇔
    case target of
      ReferenceDestination _ ty =>
        ¬located_object_shape MemoryLoc ty ∨ memory_binding_ok enums structs (LocatedT MemoryLoc ty)
    | _ => T
End

(* A call's argument values, evaluated in the call's order, in its
 * parameters' order: order gives, for each parameter, the position of its
 * argument (argument_order_ok). The values are those of the call's
 * arguments, after those of an external call's target and value. *)
Definition arrange_def:
  arrange (order : num list) vs =
    if order = [] then SOME vs else
    let k = LENGTH vs - LENGTH order in
    OPTION_MAP (λws. TAKE k vs ++ ws) (all_some (MAP (λi. oEL (k + i) vs) order))
End

Definition source_argument_order_def:
  source_argument_order (order : num list) =
    all_some (MAP (ALOOKUP (MAPi (λi j. (j, i)) order))
                  (COUNT_LIST (LENGTH order)))
End

(* Finish an argument list after its recursive operand walk has returned. *)
Definition convert_arguments_def:
  convert_arguments id order tys source_ids ((ss, os), n) =
    case (arrange order os, arrange order source_ids) of
      (SOME os', SOME ids) =>
        (case convert_operands n id ids tys os' of
           INL (cs, _, atoms, next) =>
             if EVERY ISL os then
               run_rule next (do
                 rule_splice ss;
                 rule_splice cs;
                 return atoms
               od)
             else with1 (outcome_values os) (λ_. INR [(id, "argument order")])
         | INR bs =>
             if argument_order_ok order (LENGTH order) then
               if order ≠ [] ∧ LENGTH order ≤ LENGTH os ∧
                  LENGTH tys = LENGTH os ∧ LENGTH source_ids = LENGTH os then
                 (* The failed schedule has no emitted effects. Report the
                  * conversions of its already elaborated operands in source order. *)
                 case OPTION_BIND (source_argument_order order) (λord. arrange ord tys) of
                   SOME source_tys =>
                     with1 (convert_operands n id source_ids source_tys os)
                       (λ_. INR bs)
                 | NONE => INR bs
               else INR bs
             else with2 (INR bs : unit + (num # string) list) (outcome_values os)
                    (λ_ _. INR bs))
    | _ => reject (id, "argument order") (operand_values ((ss, os), n))
End

(* Common-type components of a conditional, preserving their nesting and
 * the compiler's spelling of each located leaf. *)
Definition tuple_type_identifiers_def:
  tuple_type_identifiers tid =
    OPTION_BIND (tuple_identifier_fields tid) type_identifier_components
End

(* An expression the compiler annotated with tid may elaborate to a value of
 * type vt: a scalar of the annotated type, a storage pointer annotated as
 * a pointer or as the storage it refers to, a tuple whose children carry
 * their own annotations, or anything else whose annotation decodes. *)
Definition annotation_matches_def:
  annotation_matches tid vt ⇔
    case vt of
      ElabType (LocatedT StorageLoc ty) =>
        if byte_sequence_type ty then IS_SOME (decode_type_identifier tid)
        else source_type_matches (LocatedT StorageLoc ty) tid ∨
             source_type_matches ty tid
    | ElabType ty =>
        if is_stored_scalar_type ty then source_type_matches ty tid
        else IS_SOME (decode_type_identifier tid)
    | ElabTuple _ => isPREFIX "t_tuple$" tid
    | _ => IS_SOME (decode_type_identifier tid)
End

(* The storage a value points to, as a location: a copy of the reference,
 * so that an index or argument that rebinds a local the value read (as in
 * (m = r)[(r = s)[0]]) leaves the location as it was. *)
Definition call_location_def:
  call_location id r =
    case r of
      INL ((ss, a, ElabType (LocatedT StorageLoc ty)), n1) =>
        let (copied, n2) = snapshot n1 a (ElabType (LocatedT StorageLoc ty)) in
        let (cs, a') = copied in
        INL ((ss ++ cs, a', ty), n2)
    | INL _ => INR [(id, "value used as a storage location")]
    | INR bs => INR bs
End

Definition type_name_result_def:
  type_name_result id tn =
    case normalize_type_name tn of
      SOME ty => INL ty
    | NONE => INR (type_name_blockers (id, "unsupported type name") tn)
End

Definition with_type_name_def:
  with_type_name id tn r check rule =
    case type_name_result id tn of
      INL ty => with2 r (check ty) rule
    | INR bs => with2 (INR bs : unit + (num # string) list) r (λ_ _. INR bs)
End

Definition typed_operation_def:
  typed_operation n id reason tid ty op =
    require [(source_type_matches ty tid, (id, reason))]
      (run_rule n (do
        a <- rule_fresh ty op;
        return (a, ElabType ty)
      od))
End

Definition prepend_elab_arg_def:
  prepend_elab_arg head ((ss, os), n) =
    case head of
      INL ((hs, a, vt), _) => ((hs ++ ss, INL (a, vt) :: os), n)
    | INR bs => ((ss, INR bs :: os), n)
End

Datatype:
  access = BindingAccess num sol_type
         | ReferenceAccess core_atom sol_type
         | ImmutableAccess core_atom sol_type
         | ElementAccess core_atom core_atom data_location sol_type sol_type num
         | FieldAccess core_atom data_location num num sol_type num
         | ValueAccess core_atom elab_type
End

Definition access_destination_def:
  (access_destination (BindingAccess x ty) = SOME (LocalDestination x ty)) ∧
  (access_destination (ReferenceAccess ref ty) = SOME (ReferenceDestination ref ty)) ∧
  (access_destination (ImmutableAccess ref ty) = SOME (ImmutableDestination ref ty)) ∧
  (access_destination (ElementAccess ref i loc ty element id) = NONE) ∧
  (access_destination (FieldAccess ref loc sid member ty id) =
    SOME (FieldDestination ref (AstId member) ty)) ∧
  (access_destination (ValueAccess a vt) = NONE)
End

Definition access_type_def:
  (access_type (ValueAccess a vt) = vt) ∧
  (access_type (ElementAccess ref i loc ty element id) = ElabType element) ∧
  (access_type access =
    case access_destination access of
      SOME target => ElabType (read_value_type (destination_type target))
    | NONE => ElabLiteral)
End

Definition value_access_def:
  value_access r =
    case r of
      INL ((ss, a, vt), next) => INL ((ss, ValueAccess a vt), next)
    | INR bs => INR bs
End

Definition read_access_def:
  read_access id r =
    with1 r (λ((ss, access), next).
      case access of
        ValueAccess a vt => INL ((ss, a, vt), next)
      | ElementAccess ref i loc container element node =>
          run_rule next (do
            rule_splice ss;
            a <- rule_fresh element (ArrayIndexOperation ref i);
            return (a, ElabType element)
          od)
      | _ =>
          case access_destination access of
            SOME target =>
              let ty = read_value_type (destination_type target) in
              require [(is_stored_scalar_type ty ∨ located_value_type ty,
                        (id, "read of a value of this type"))]
                (run_rule next (do
                  rule_splice ss;
                  a <- rule_read target;
                  return (a, ElabType ty)
                od))
          | NONE => INR [(id, "read of a value of this type")])
End

(* A reference is already a storage place. A storage pointer value is copied
 * when it is used as a place, before any later operand may rebind it. *)
Definition location_access_def:
  location_access id r =
    with1 r (λ((ss, access), next).
      case access of
        ReferenceAccess ref ty => INL ((ss, ref, ty), next)
      | BindingAccess x (LocatedT StorageLoc ty) =>
          call_location id (INL ((ss, BoundAtom (AstId x),
                                  ElabType (LocatedT StorageLoc ty)), next))
      | ValueAccess a (ElabType (LocatedT StorageLoc ty)) =>
          call_location id (INL ((ss, a, ElabType (LocatedT StorageLoc ty)), next))
      | _ => INR [(id, "value used as a storage location")])
End

Definition target_access_def:
  target_access id r =
    with1 r (λ((ss, access), next).
      case access of
        FieldAccess ref loc sid member ty node =>
          require [(loc = MemoryLoc, (node, "write to calldata"))]
            (run_rule next (do
              rule_splice ss;
              root <- rule_keep ref (ElabType (LocatedT MemoryLoc (StructT (AstId sid))));
              return (FieldDestination root (AstId member) ty)
            od))
      | ElementAccess ref i loc ty element node =>
          require [(loc = MemoryLoc, (node, "write to calldata"))]
            (INL ((ss, ElementDestination ref i ty), next))
      | _ =>
          case access_destination access of
            SOME target => INL ((ss, target), next)
          | NONE => INR [(id, "assignment to this target")])
End

Datatype:
  variable_binding_kind = LocalBinding | StateBinding | ImmutableBinding
End

Datatype:
  index_plan = ValueIndex sol_type
             | ElementIndex data_location sol_type sol_type
             | StorageIndex sol_type (sol_type option)
End

Definition rule_flag_def:
  rule_flag = do
    id <- rule_reserve;
    rule_bind_at id (SingleType BoolT) (ConvertOperation BoolT (ConstantAtom (BoolValue T)));
    return id
  od
End

Definition rule_components_def:
  rule_components r types (n, ss) =
    let (cs, values, next) = tuple_components n r 0 types in
    INL (values, next, ss ++ cs)
End

Definition argument_statement_def:
  argument_statement ctx id ids order checked args types make_stmt =
    case checked of
      INR bs => with2 checked (operand_values args) (λ_ _. INR bs)
    | INL info =>
        with1 (convert_arguments id order (encoded_as (types info)) ids args)
          (λ((ss, atoms), n). run_rule n (do
             rule_splice ss;
             rule_splice [make_stmt info atoms];
             return ctx
           od))
End

(* Allocate a list of bindings in the emission layer without defining values. *)
Definition getter_parameters_def:
  (getter_parameters (n : num) [] = []) ∧
  (getter_parameters n (k :: ks) = (n, k) :: getter_parameters (n + 1) ks)
End

Definition rule_parameters_def:
  rule_parameters types (n, ss : core_stmt list) =
    INL (getter_parameters n types, n + LENGTH types, ss)
End

val () = cv_auto_trans blockers_def;
val () = cv_auto_trans elab_after_def;
val () = cv_auto_trans ensure_def;
val () = cv_auto_trans (SIMP_RULE std_ss [with2_def, blockers_def] reject_def);
val () = cv_auto_trans unknown_reference_def;
val () = cv_auto_trans expr_id_def;
val () = cv_auto_trans unsupported_type_names_def;
val () = cv_auto_trans type_name_blockers_def;
val () = cv_auto_trans variable_blockers_def;
val () = cv_auto_trans variables_blockers_def;
val () = cv_auto_trans bind_value_def;
val () = cv_auto_trans default_operation_def;
val () = cv_auto_trans join_operation_def;
val () = cv_auto_trans coerce_def;
val () = cv_auto_trans tuple_type_identifiers_def;
val () = cv_auto_trans annotation_matches_def;
val () = cv_auto_trans snapshot_def;

val snapshot_values_pre_def = cv_auto_trans_pre_rec
  "snapshot_values_pre" snapshot_values_def (
  WF_REL_TAC ‘measure (λ(n,vs). cv_size vs)’ >> cv_termination_tac
);

Theorem snapshot_values_pre[cv_pre]:
  ∀n vs. snapshot_values_pre n vs
Proof
  ho_match_mp_tac snapshot_values_ind >> rpt strip_tac >>
  simp[Once snapshot_values_pre_def] >> rw[AllCaseEqs()] >> gvs[AllCaseEqs()]
QED

val () = cv_auto_trans store_target_def;
val () = cv_auto_trans assign_local_def;
val () = cv_auto_trans destination_type_def;
val () = cv_auto_trans read_value_type_def;
val () = cv_auto_trans read_destination_def;
val () = cv_auto_trans capture_destination_def;
val () = cv_auto_trans storage_copy_destination_def;
val () = cv_auto_trans assignment_result_type_def;
val () = cv_auto_trans arithmetic_operator_def;
val () = cv_auto_trans right_operand_type_def;
val () = cv_auto_trans compound_operator_def;
val () = cv_auto_trans callee_types_def;
val () = cv_auto_trans call_value_def;
val () = cv_auto_trans tuple_components_def;
val () = cv_auto_trans tuple_values_def;

val expr_assigns_pre_def = cv_auto_trans_pre_rec
  "expr_assigns_pre components_assign_pre exprs_assign_pre" expr_assigns_def (
  WF_REL_TAC ‘measure (λx. case x of
                 INL e => cv_size e
               | INR (INL cs) => cv_size cs
               | INR (INR es) => cv_size es)’ >>
  cv_termination_tac
);

val unfold_expr_assigns_pre_tac = PURE_ONCE_REWRITE_TAC [expr_assigns_pre_def];

Theorem expr_assigns_pre[cv_pre]:
  (∀e. expr_assigns_pre e) ∧
  (∀cs. components_assign_pre cs) ∧
  (∀es. exprs_assign_pre es)
Proof
  ho_match_mp_tac expr_assigns_ind >> rpt conj_tac >>
  FIRST [rpt strip_tac >> unfold_expr_assigns_pre_tac >>
         simp[] >> rw[AllCaseEqs()] >> fs[]]
QED

val () = cv_auto_trans values_of_def;
val () = cv_auto_trans encoded_as_def;
val () = cv_auto_trans expr_ids_def;
val () = cv_auto_trans abi_argument_def;
val () = cv_auto_trans convert_operand_def;
val () = cv_rule prepend_outcome_def;
val () = cv_auto_trans outcome_values_def;
val () = cv_rule convert_operand_at_def;
val () = cv_rule prepend_converted_def;

val convert_operands_pre_def =
  cv_auto_trans_pre "convert_operands_pre" convert_operands_def;

Theorem convert_operands_pre[cv_pre]:
  ∀n id ids ts vs. convert_operands_pre n id ids ts vs
Proof
  ho_match_mp_tac convert_operands_ind >> rpt strip_tac >>
  simp[Once convert_operands_pre_def] >> rw[] >> fs[]
QED

val () = cv_auto_trans operand_values_def;
val () = cv_auto_trans return_ids_def;
val () = cv_auto_trans arrange_def;
val () = cv_auto_trans source_argument_order_def;
val () = cv_rule convert_arguments_def;
val () = cv_auto_trans elab_type_declarations_def;
val () = cv_auto_trans core_state_variables_def;
val () = cv_auto_trans computed_struct_fields_def;
val () = cv_auto_trans computed_struct_layouts_def;
val () = cv_auto_trans elab_struct_layouts_with_def;
val () = cv_auto_trans elab_struct_layouts_def;
val () = cv_auto_trans memory_binding_ok_def;
val () = cv_auto_trans abi_binding_ok_def;
val () = cv_auto_trans static_binding_ok_def;
val () = cv_auto_trans copy_target_ok_def;
val () = cv_rule prepend_effects_def;
val () = cv_rule write_operand_def;
val () = cv_auto_trans function_blockers_def;

val sublist_pre_def = cv_auto_trans_pre_rec "sublist_pre"
  (INST_TYPE [alpha |-> “:char”] rich_listTheory.IS_SUBLIST)
  (WF_REL_TAC ‘measure (λ(xs,ys). cv_size xs)’ >> cv_termination_tac);

Theorem sublist_pre[cv_pre]:
  ∀xs ys. sublist_pre xs ys
Proof
  Induct_on ‘xs’ >> Cases_on ‘ys’ >> simp[Once sublist_pre_def]
QED

val () = cv_auto_trans internal_function_operation_def;
val () = cv_auto_trans call_location_def;
val () = List.app (cv_auto_trans o DB.fetch "-")
  ["recordtype_elab_ctx_seldef_mode_def", "recordtype_elab_ctx_seldef_constants_def",
   "recordtype_elab_ctx_seldef_enums_def", "recordtype_elab_ctx_seldef_functions_def",
   "recordtype_elab_ctx_seldef_structs_def", "recordtype_elab_ctx_seldef_variables_def"];
val () = cv_auto_trans index_value_ok_def;
val () = cv_auto_trans solidityCoreWfTheory.is_fixed_point_type_def;
val () = cv_auto_trans type_name_result_def;
val () = cv_rule typed_operation_def;
val () = cv_auto_trans prepend_elab_arg_def;

val () = cv_auto_trans function_value_type_def;
val () = cv_rule function_value_def;
val () = cv_auto_trans is_array_member_def;
val () = cv_auto_trans access_destination_def;
val () = cv_auto_trans access_type_def;
val () = cv_auto_trans value_access_def;
val () = cv_rule read_access_def;
val () = cv_rule location_access_def;
val () = cv_rule target_access_def;
val () = cv_auto_trans getter_parameters_def;
