(* Elaboration of the normalised source AST (solidityImport) to the ordered
 * core, for the pinned profile solc-0.8.37-via-ir-osaka.
 * docs/frontend-boundary.md lists the admitted subset.
 *
 * Elaboration also checks each function body against the compiler's
 * annotations, at the node whose type it computes: every type annotation
 * agrees with the elaborated type (source_type_matches), operators and
 * literal kinds are in the admitted sets, calls and emits have matching
 * arity, declarations, returns, break, continue and placeholders occur
 * where the source allows them, and a pure function reads no state
 * variable. A function that fails returns its blockers, which preparation
 * (solidityPrepareLib) turns into marking that function unsupported.
 *
 * One contract is elaborated, flattened along its bases. An internal call
 * runs the most derived override (call_table) or the statically resolved
 * declaration. The functions no other overrides and those they reach
 * statically are elaborated. The public and external entry points, receive
 * and fallback form the dispatch table.
 * Each constant is two procedures that return its value converted to its
 * type, one with checked and one with wrapping arithmetic, and a reference
 * to it calls the one of its own arithmetic, as the compiler's IR calls a
 * function per constant. State-variable initializers, constructors and
 * base-constructor arguments form one creation procedure.
 *
 * Schedules, read from the compiler's IR for this profile (the ir output in
 * testdata/frontend/expected/pure_core.json) and checked against the compiled
 * bytecode by the differential tests:
 *  - binary operands, call, emit and error arguments and tuple components are
 *    evaluated left to right, each read of a local or a state variable being a copy taken
 *    when it is evaluated;
 *  - && and || evaluate their right operand only when needed;
 *  - x op= e evaluates e, then reads x, then writes x;
 *  - ++ and -- read, step (checked unless unchecked) and write back, yielding
 *    the new (prefix) or old (postfix) value;
 *  - a tuple assignment evaluates its right-hand side into fresh values,
 *    captures its targets left to right, then writes them right to left;
 *  - return values and declared variables are converted as the source types
 *    require;
 *  - creation evaluates the base-constructor arguments of each contract, most
 *    derived first, then, base first, runs each contract's state-variable
 *    initializers in declaration order and then its constructor body.
 *
 * Loops: a while condition is elaborated into the loop prelude, which reruns
 * on every iteration. for (init; c; next) body runs init once, then a loop
 * whose prelude runs next on every iteration but the first, then c; so
 * continue reaches next before the condition. do body while (c) is a loop
 * whose prelude evaluates c on every iteration but the first; so continue
 * reaches the condition. A first-iteration flag implements both.
 *
 * Elaboration uses fresh ids above every node id of the unit for temporaries
 * and capture targets. Its output is checked by wf_core_program; it is not
 * proved to be well formed in general.
 *)
Theory solidityElaborate
Ancestors
  solidityImport solidityEvaluator
Libs
  cv_transLib wordsLib

(* solidityImport and contractABI each translate num_to_dec_string; keep
   contractABI's, so every descendant sees one translation. *)
val () = cv_rep_delete "solidityImport.cv_num_to_dec_string_thm";

Datatype:
  constant_binding = LiveConstant sol_type num
                   | RefusedConstant ((num # string) list)
End

(* What an expression or statement sees: virtual and static function targets
 * by declaration id; the struct, enum (member count) and event declarations;
 * the variables in lexical scope; the
 * state variables it may read and write (none in a pure or library
 * function), and those inline assembly may name by slot and offset; the
 * immutables and constants (with the wrapping procedure id or blockers); the enclosing function's return variables and, in a modifier,
 * the procedure its placeholder calls and the variables it passes; the
 * arithmetic mode; the innermost scope node, which
 * declares the locals of a declaration statement; the id of the return
 * parameter list a return names; whether in a loop body; the declarations
 * that failed to elaborate, whose references fail with no blocker of their
 * own, since the failure is reported where they are declared.
 *)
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

Definition rule_fresh_def:
  rule_fresh ty op = do
    id <- rule_reserve;
    rule_bind_at id (SingleType ty) op;
    return (BoundAtom (AstId id))
  od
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

Definition conditional_prefix_def:
  conditional_prefix st sf r =
    with1 r (λ((ds, ct, cf, payload), n).
      INL ((ds, st ++ ct, sf ++ cf, payload), n))
End

Definition prepend_conditional_def:
  prepend_conditional head tail =
    with2 head tail (λ((ds, ct, cf, v), _) ((ds', ct', cf', vs), n).
      INL ((ds ++ ds', ct ++ ct', cf ++ cf', v :: vs), n))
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

Definition rule_comparison_def:
  rule_comparison id ty op al ar =
    let equality = (op = SrcEq ∨ op = SrcNe) in
    let ordered = (op = SrcLt ∨ op = SrcGt ∨ op = SrcLe ∨ op = SrcGe) in
    let cop = if equality then EqualOp else LessThanOp in
    if ¬(equality ∨ ordered) ∨ IS_NONE (scalar_operator_signature cop ty)
    then rule_fail [(id, "unsupported binary operator")] else
    do
      v <- rule_fresh BoolT
        (ScalarOperation ty UncheckedArithmetic cop
          (if op = SrcGt ∨ op = SrcLe then [ar; al] else [al; ar]));
      if op = SrcNe ∨ op = SrcLe ∨ op = SrcGe then
        rule_fresh BoolT (ScalarOperation BoolT UncheckedArithmetic BoolNotOp [v])
      else return v
    od
End

Definition unary_operator_def:
  unary_operator op =
    if op = SrcNegate then SOME NegateOp
    else if op = SrcBitNot then SOME BitNotOp
    else if op = SrcNot then SOME BoolNotOp
    else NONE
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

(* The atom a call gives its option k, from the call's options in source
 * order and their atoms. *)
Definition option_atom_def:
  (option_atom (k : call_option) (k' :: ks) (a :: as) =
    if k = k' then SOME a else option_atom k ks as) ∧
  (option_atom k _ _ = NONE)
End

(* The value a call sends: its value option, or none. *)
Definition option_value_def:
  option_value opts atoms =
    case option_atom ValueOption opts atoms of
      SOME a => a
    | NONE => ConstantAtom (IntegerValue 0)
End

(* A regular high-level call, whether its selector is known or evaluated. *)
Definition rule_call_def:
  rule_call rets op = do
    id <- rule_reserve;
    rule_bind_at id (call_result_type rets) op;
    return (BoundAtom (AstId id), call_value rets)
  od
End

Definition external_call_operation_def:
  external_call_operation kind selector params rets target opts atoms =
    let options = TAKE (LENGTH opts) atoms in
    ExternalCallOperation kind selector params rets target (option_value opts options)
      (option_atom GasOption opts options) (DROP (LENGTH opts) atoms)
End

Definition low_level_external_kind_def:
  (low_level_external_kind LowLevelCall = ExternalCall) ∧
  (low_level_external_kind LowLevelStaticCall = ExternalStaticCall) ∧
  (low_level_external_kind LowLevelDelegateCall = ExternalDelegateCall)
End

(* The data of a low-level call: a memory, calldata or storage bytes or a
 * bytes literal. Memory data is sent from where it is; the evaluator packs
 * any other at the free memory pointer, as the compiled call does. *)
Definition low_level_data_def:
  low_level_data a vt =
    case (a, vt) of
      (ConstantAtom (BytesValue _), ElabBytesLiteral) => SOME a
    | (_, ElabType (LocatedT MemoryLoc BytesT)) => SOME a
    | (_, ElabType (LocatedT CalldataLoc BytesT)) => SOME a
    | (_, ElabType (LocatedT StorageLoc BytesT)) => SOME a
    | _ => NONE
End

(* The components of a multiple-value binding, as fresh bindings. *)
Definition tuple_components_def:
  (tuple_components n r i [] = ([], [], n)) ∧
  (tuple_components n r i (ty :: tys) =
    let (ss, a) = bind_value n ty (TupleComponentOperation i r) in
    let (ss', vs, n') = tuple_components (n + 1) r (i + 1) tys in
    (ss ++ ss', (a, ElabType ty) :: vs, n'))
End

(* Memory bounds checks happen at the reverse write, after all target
 * operands have run. Other scalar targets were captured left to right. *)
Definition tuple_write_def:
  tuple_write n (id : num) t target a vt =
    run_rule n
      (case t of
         NONE => do
           rule_at id (assignment_value T target a vt);
           return ()
         od
       | SOME captured =>
           let ty = destination_type target in
           if is_fixed_point_type ty ∧
              (case target of ReferenceDestination _ _ => T | _ => F)
           then rule_fail [(id, "store of a fixed-point value")]
           else do
             value <- rule_at id (rule_coerce ty a vt);
             rule_splice [store_target captured ty value]
           od)
End

Datatype:
  tuple_target = TupleHole | TupleTarget (num option) destination
               | TupleTargets (tuple_target list)
End

(* An explicit tuple already has its leaf values. A call has a core product
 * whose components can be read from its binding. *)
Definition tuple_values_def:
  (tuple_values n a (ElabTuple vs) = SOME ([], vs, n)) ∧
  (tuple_values n a (ElabProduct tys) = SOME (tuple_components n a 0 tys)) ∧
  (tuple_values n a vt = NONE)
End

Definition finish_tuple_write_def:
  finish_tuple_write here rest =
    with2 here rest (λ((ss, ()), n) ((ws, ()), n1).
      run_rule n (do
        rule_splice ws;
        rule_splice ss;
        return ()
      od))
End

Definition tuple_writes_def:
  (tuple_writes n (id : num) [] [] = INL (([], ()), n)) ∧
  (tuple_writes n id (NONE :: cs) (_ :: vs) = tuple_writes n id cs vs) ∧
  (tuple_writes n id (SOME (t, target) :: cs) ((a, vt) :: vs) =
    let rest = tuple_writes n id cs vs in
    finish_tuple_write (tuple_write (elab_after n rest) id t target a vt) rest) ∧
  (tuple_writes n id _ _ = INR [(id, "unsupported tuple assignment")])
End

(* Match source and destination trees before writing. A hole consumes one
 * component regardless of its shape. *)
Definition match_tuple_targets_def:
  (match_tuple_targets n [] [] = SOME ([], [], [], n)) ∧
  (match_tuple_targets n (d :: ds) ((a, vt) :: vs) =
    case (case d of
            TupleHole => SOME ([], [NONE], [(a, vt)], n)
          | TupleTarget t target => SOME ([], [SOME (t, target)], [(a, vt)], n)
          | TupleTargets cs =>
              (case tuple_values n a vt of
                 NONE => NONE
               | SOME (ss, xs, n1) =>
                   (case match_tuple_targets n1 cs xs of
                      NONE => NONE
                    | SOME (ss', ds', vs', n2) => SOME (ss ++ ss', ds', vs', n2)))) of
      NONE => NONE
    | SOME (ss, ds', vs', n1) =>
        (case match_tuple_targets n1 ds vs of
           NONE => NONE
         | SOME (ss', ds'', vs'', n2) => SOME (ss ++ ss', ds' ++ ds'', vs' ++ vs'', n2))) ∧
  (match_tuple_targets n _ _ = NONE)
Termination
  WF_REL_TAC ‘measure (λ(n,ds,vs). list_size tuple_target_size ds)’ >>
  simp[snd (TypeBase.size_of “:tuple_target”), listTheory.list_size_def]
End

(* A tuple of destinations, possibly in parentheses, as against a
 * parenthesised destination `(e)`, which is the destination e itself. *)
Definition tuple_destination_def:
  tuple_destination e =
    case e of
      SrcTupleExpression _ [SOME e'] _ => tuple_destination e'
    | SrcTupleExpression _ _ _ => T
    | _ => F
End

(* A failure without a message has no argument evaluation or encoding. *)
Definition builtin_failure_def:
  builtin_failure builtin =
    if builtin = AssertBuiltin then PanicStmt 1 else
    RevertStmt (ConstantAtom (BytesValue []))
End

(* Expressions: statements computing a value, the value as an atom, and its
 * decoded type. Multiple values (tuples and calls with several returns) are
 * elaborated by elab_values.
 *)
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

(* A builtin's operands as conversion targets: a value operand to its type,
 * one read in place as encoded for its type. *)
Definition builtin_targets_def:
  (builtin_targets [] = []) ∧
  (builtin_targets (ValueOperand ty :: ops) = ValueOf ty :: builtin_targets ops) ∧
  (builtin_targets (InPlaceOperand ty :: ops) = EncodedAs ty :: builtin_targets ops)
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

(* Builtins the compiler folds on byte-string literals, without using memory. *)
Definition builtin_literal_value_def:
  builtin_literal_value op bs =
    case op of
      Keccak256Builtin => SOME (BytesValue (Keccak_256_w64 bs))
    | Erc7201Builtin => SOME (IntegerValue (&(erc7201_slot (erc7201_preimage bs))))
    | _ => NONE
End



(* The operation of abi.encode* on the values of its arguments, after any
 * statements converting the arguments: a selector given as an argument
 * converts to a bytes4 (a hex literal binds its bytes), a signature as
 * AbiSignature converts it, and the other arguments convert as abi_argument
 * does. *)
Definition selector_encoding_def:
  selector_encoding target (i : num) so r =
    let n = case r of INL (_, _, _, next) => next | INR _ => 0 in
    with2 (convert_operand_at n i target so) r (λ((ss, _, sel), next) (cs, tys, args, _).
      run_rule next (do
        rule_splice cs;
        rule_splice ss;
        return (AbiEncodeOperation (SOME sel) tys args)
      od))
End

Definition abi_encoding_def:
  abi_encoding n (id : num) ids form os =
    case (form, ids, os) of
      (AbiWithSelector, i :: rest_ids, s :: rest) =>
        selector_encoding AbiSelector i s
          (convert_operands n id rest_ids (REPLICATE (LENGTH rest) (Encoded F)) rest)
    | (AbiWithSignature, i :: rest_ids, s :: rest) =>
        selector_encoding AbiSignature i s
          (convert_operands n id rest_ids (REPLICATE (LENGTH rest) (Encoded F)) rest)
    | (AbiCall tids, i :: rest_ids, s :: rest) =>
        (case all_some (MAP abi_call_parameter tids) of
           SOME tys =>
             selector_encoding AbiSelector i s
               (convert_operands n id rest_ids (encoded_as tys) rest)
         | NONE =>
             selector_encoding AbiSelector i s
               (reject (id, "abi encoding of this type") (outcome_values rest)))
    | (AbiWithSelector, _, _) => reject (id, "missing selector") (outcome_values os)
    | (AbiCall _, _, _) => reject (id, "missing selector") (outcome_values os)
    | (AbiWithSignature, _, _) => reject (id, "missing signature") (outcome_values os)
    | (AbiPacked, _, _) =>
        (case convert_operands n id ids (REPLICATE (LENGTH os) (Encoded T)) os of
           INL (_, tys, args, _) => INL (([], AbiEncodePackedOperation tys args), n)
         | INR bs => INR bs)
    | (AbiStringConcat, _, _) =>
        (case convert_operands n id ids (REPLICATE (LENGTH os) (Encoded T)) os of
           INL (_, tys, args, _) => INL (([], AbiEncodePackedOperation tys args), n)
         | INR bs => INR bs)
    | (AbiPlain, _, _) =>
        (case convert_operands n id ids (REPLICATE (LENGTH os) (Encoded F)) os of
           INL (_, tys, args, _) => INL (([], AbiEncodeOperation NONE tys args), n)
         | INR bs => INR bs)
End

(* A decoded address keeps the compiler's annotation: plain address type
 * names yield payable addresses, but erased UDVTs can stay nonpayable. *)
Definition decoded_types_match_def:
  (decoded_types_match [] [] ⇔ T) ∧
  (decoded_types_match (ty :: tys) (out :: outs) ⇔
     (out = ty ∨ out = decoded_type ty) ∧ decoded_types_match tys outs) ∧
  (decoded_types_match _ _ ⇔ F)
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

(* A value of internal function type: the type, its parameters and returns. *)
Definition function_signature_def:
  function_signature vt =
    case vt of
      ElabType (FunctionT InternalFn m ps rs) =>
        SOME (FunctionT InternalFn m ps rs, ps, rs)
    | _ => NONE
End

Definition is_array_member_def:
  (is_array_member (SrcArrayMember _ _ _ _) ⇔ T) ∧
  (is_array_member _ ⇔ F)
End

(* The function a call names directly, by its declaration. *)
Definition direct_callee_def:
  direct_callee ctx callee =
    case callee of
      SrcIdentifier _ _ f _ => ALOOKUP ctx.functions f
    | _ => NONE
End

(* Match the annotated result against the callee's return types. A lone
 * storage return is matched directly against its declared storage type. *)
Definition call_type_ok_def:
  call_type_ok rets tid ⇔
    case rets of
      [LocatedT StorageLoc ty] => source_type_matches (LocatedT StorageLoc ty) tid
    | _ => decode_type_identifier tid = SOME (call_value_type rets)
End

Definition internal_call_ok_def:
  internal_call_ok (callee : src_function) rets args order tid ⇔
    LENGTH args = LENGTH callee.fn_parameters ∧
    argument_order_ok order (LENGTH args) ∧
    callee.fn_visibility ≠ ExternalVisibility ∧
    call_type_ok rets tid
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

(* AbiEncode operands can name aggregates through their source location.
 * Validate the encoded types after resolving their declarations. *)
Definition checked_abi_encoding_def:
  checked_abi_encoding enums structs n id ids form os =
    case abi_encoding n id ids form os of
      INL ((ss, AbiEncodeOperation sel tys args), n1) =>
        if EVERY (abi_binding_ok enums structs) tys then
          INL ((ss, AbiEncodeOperation sel tys args), n1)
        else INR [(id, "abi encoding of this type")]
    | result => result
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

(* A struct's members with their types, in declaration order. *)
Definition struct_field_types_def:
  (struct_field_types [] = SOME []) ∧
  (struct_field_types ((v : src_variable) :: vs) =
    case (field_variable_type v, struct_field_types vs) of
      (SOME ty, SOME fields) => SOME ((v.var_info.node_id, ty) :: fields)
    | _ => NONE)
End

(* The values a struct constructor's arguments are converted to: each field's
 * value in memory. *)
Definition field_write_def:
  field_write n i s f ty (a, vt) =
    write_operand i (FieldDestination s (AstId f) (element_type MemoryLoc ty))
      (INL (([], a, vt), n))
End

Definition field_writes_def:
  (field_writes n (id : num) s ((f, ty) :: fields) (i :: ids) (v :: vs) =
    let head = field_write n i s f ty v in
    prepend_effects head
      (field_writes (elab_after n head) id s fields ids vs)) ∧
  (field_writes n id s [] [] [] = INL (([], ()), n)) ∧
  (field_writes n id s _ _ _ = INR [(id, "value count mismatch")])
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


(* A custom error's resolved signature and argument permutation. *)
Definition revert_shape_def:
  revert_shape enums structs selector params order count ⇔
    LENGTH selector = 4 ∧ count = LENGTH params ∧
    argument_order_ok order count ∧ EVERY (abi_binding_ok enums structs) params
End

(* Revert payloads keep byte references live until the failure branch
 * serializes them; evaluating the arguments does not copy their contents. *)
Definition revert_arguments_def:
  revert_arguments enums structs n (id : num) selector params order ids vs =
    if ¬revert_shape enums structs selector params order (LENGTH vs) then
      INR [(id, "revert does not match the error")]
    else
      with1 (convert_arguments id order (encoded_as params) ids (([], MAP INL vs), n))
        (λ((ss, atoms), next). INL (ss, RevertErrorStmt selector params atoms, next))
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

(* A declaration is a statement of a block, never the body of an if, a loop
 * or a try clause. *)
Definition is_declaration_def:
  (is_declaration (SrcVariableDeclarationStatement _ _ _ _) ⇔ T) ∧
  (is_declaration _ ⇔ F)
End

(* Keep value checks outside the mutually recursive elaborator so pattern
 * completion does not duplicate the recursive definition across type cases. *)
Definition finish_delete_def:
  finish_delete ctx (id : num) ss target n =
    let ty = destination_type target in
    let allowed =
      case ty of
        LocatedT MemoryLoc element => memory_binding_ok ctx.enums ctx.structs ty
      | LocatedT _ _ => F
      | MappingT _ _ => F
      | _ => is_stored_scalar_type ty ∨
             (located_object_shape StorageLoc ty ∧
              memory_binding_ok ctx.enums ctx.structs (LocatedT StorageLoc ty)) in
    if ¬allowed then INR [(id, "delete of this type or location")] else
    if is_fixed_point_type ty ∧ (case target of ReferenceDestination _ _ => T | _ => F)
    then INR [(id, "store of a fixed-point value")] else
    run_rule n (do
      rule_splice ss;
      (case ty of
         LocatedT MemoryLoc element => do
           value <- rule_fresh ty (DefaultMemoryOperation element);
           rule_write target value
         od
       | _ => do
           id <- rule_capture target;
           rule_splice [ResetTargetStmt (AstId id) ty]
         od);
      return (ConstantAtom (BoolValue F), ElabProduct [])
    od)
End

Definition delete_access_def:
  delete_access ctx id tid lhs =
    with1 lhs (λ((ss, target), n).
      require [(tid = "t_tuple$__$", (id, "type annotation mismatch"))]
        (finish_delete ctx id ss target n))
End

Definition argument_snapshot_def:
  argument_snapshot keep r =
    with1 r (λ((ss, a, vt), n).
      run_rule n (do
        rule_splice ss;
        value <- if keep then rule_keep a vt else return a;
        return (value, vt)
      od))
End

Definition transfer_def:
  transfer revert_on_failure id value_id tid target amount =
    with2 target amount (λ((ts, t, tt), _) ((vs, v, vt), n).
      require [(tid = (if revert_on_failure then "t_tuple$__$" else "t_bool"),
                (id, "type annotation mismatch"));
               (tt = ElabType (AddressT PayableAddress), (id, "transfer operands"))]
        (run_rule n (do
          rule_splice ts;
          rule_splice vs;
          value <- rule_at value_id (rule_coerce (UintT 256) v vt);
          rule_call (if revert_on_failure then [] else [BoolT])
            (TransferOperation revert_on_failure t value)
        od)))
End

Definition array_length_def:
  array_length id tid r =
    with1 r (λ((ss, ref, vt), n).
      case vt of
        ElabType (FixedBytesT k) =>
          require [(tid = "t_uint8", (id, "type annotation mismatch"))]
            (run_rule n (do
              rule_splice ss;
              a <- rule_fresh (UintT 8)
                (ConvertOperation (UintT 8) (ConstantAtom (IntegerValue (&k))));
              return (a, ElabType (UintT 8))
            od))
      | _ =>
          require [(tid = "t_uint256", (id, "type annotation mismatch"))]
            (run_rule n (do
              rule_splice ss;
              a <- (case vt of
                      ElabType (LocatedT _ BytesT) =>
                        rule_fresh (UintT 256) (ArrayLengthOperation ref)
                    | ElabType (LocatedT _ (ArrayT _ NONE)) =>
                        rule_fresh (UintT 256) (ArrayLengthOperation ref)
                    | ElabType (LocatedT _ (ArrayT _ (SOME k))) =>
                        return (ConstantAtom (IntegerValue (&k)))
                    | _ => rule_fail [(id, ".length of this expression")]);
              return (a, ElabType (UintT 256))
            od)))
End

Definition selector_expression_def:
  selector_expression id bs tid r =
    let ty = FixedBytesT (LENGTH bs) in
    ensure ((LENGTH bs = 4 ∨ LENGTH bs = 32) ∧ source_type_matches ty tid)
      (id, "unsupported selector")
      (with1 r (λ((ss, ()), n).
        run_rule n (do
          rule_splice ss;
          a <- rule_fresh ty (ConvertOperation ty (ConstantAtom (BytesValue bs)));
          return (a, ElabType ty)
        od)))
End

Definition discard_value_def:
  discard_value r =
    with1 r (λ((ss, _, _), n). INL ((ss, ()), n))
End

(* A callee whose types are supported and that the call matches. *)
Definition checked_callee_def:
  checked_callee ctx (n : num) id callee args order tid =
    case function_blockers callee of
      [] =>
        (case callee_types callee of
           SOME (params, rets) =>
             if ¬EVERY (memory_binding_ok ctx.enums ctx.structs) (params ++ rets)
             then INR [(id, "unsupported parameter type")]
             else if internal_call_ok callee rets args order tid
             then INL (([] : core_stmt list, callee, params, rets), n)
             else INR [(id, "unsupported internal call signature")]
         | NONE => INR [(id, "unsupported parameter type")])
    | bs => INR bs
End

Definition call_target_def:
  call_target ctx n e =
    case e of
      SrcFunctionCall info _ (SrcIdentifier finfo _ f _) args order tid =>
        (case ALOOKUP ctx.functions f of
           SOME callee => checked_callee ctx n info.node_id callee args order tid
         | NONE => INR [(finfo.node_id, "unsupported callee")])
    | SrcBaseCall info _ r args order tid =>
        (case ALOOKUP ctx.static_functions r of
           SOME callee => checked_callee ctx n info.node_id callee args order tid
         | NONE => INR [(info.node_id, "unsupported callee")])
    | _ => INR [(expr_id e, "unsupported callee")]
End

(* Forming an attached function evaluates and converts its receiver before
 * the call's other arguments. The delimiter distinguishes solc's marker
 * from a name containing `$attached_to$`, whose dollars are escaped. *)
Definition early_call_arguments_def:
  early_call_arguments e =
    case e of
      SrcFunctionCall _ _ (SrcIdentifier _ _ _ tid) _ _ _ =>
        if IS_SUBLIST tid "_$attached_to$_" then 1n else 0
    | _ => 0
End

(* A parenthesized declaration is named as a value, so its constant
 * binding also registers it in the dispatch of the code that names it. *)
Definition internal_function_type_def:
  internal_function_type (callee : src_function) params rets =
    let m = if callee.fn_mutability = PayableMut then NonpayableMut
            else callee.fn_mutability in
    FunctionT InternalFn m params rets
End

Definition named_call_def:
  named_call through_value callee r =
    with2 callee r (λ((_, (f, params, rets)), _) ((ss, atoms), n).
      run_rule n (do
        op <- if through_value then
            (do
               ty <<- internal_function_type f params rets;
               g <- rule_fresh ty (internal_function_operation f ty);
               return (FunctionValueCallOperation g atoms)
             od)
          else return (InternalCallOperation (AstId f.fn_info.node_id) atoms);
        rule_splice ss;
        rule_call rets op
      od))
End

Definition static_function_def:
  static_function ctx n id r tid =
    case ALOOKUP ctx.static_functions r of
      SOME callee => function_value n id callee tid
    | NONE => INR [(id, "unsupported function value")]
End

Definition internal_function_callee_def:
  internal_function_callee ctx id count (order : num list) tid r =
    with1 r (λ((ss, g, vt), n).
      case function_signature vt of
        NONE => INR [(id, "unsupported callee")]
      | SOME (ty, ps, rs) =>
          require [(order = [] ∧ count = LENGTH ps ∧
                    EVERY (memory_binding_ok ctx.enums ctx.structs) (ps ++ rs) ∧
                    call_type_ok rs tid,
                    (id, "unsupported call of a function value"))]
            (run_rule n (do
              rule_splice ss;
              f <- rule_fresh ty (ConvertOperation ty g);
              return (f, ps, rs)
            od)))
End

Definition internal_function_call_def:
  internal_function_call f r =
    with2 f r (λ((fs, g, ps, rs), _) ((ss, atoms), n).
      run_rule n (do
        rule_splice fs;
        rule_splice ss;
        rule_call rs (FunctionValueCallOperation g atoms)
      od))
End

(* The compiler forms the receiver even when the member is discarded. An
 * internal member also registers its procedure for function-value dispatch. *)
Definition attached_function_target_def:
  attached_function_target ctx id target =
    case target of
      INL param =>
        (case call_variable_type param of
           SOME ty => INL (ty, NONE)
         | NONE => INR [(id, "unsupported receiver type")])
    | INR f =>
        (case ALOOKUP ctx.functions f of
           NONE => unknown_reference ctx id "unsupported identifier" f
         | SOME callee =>
             (case function_blockers callee of
                [] =>
                  (case callee_types callee of
                     SOME (ty :: ts, rs) =>
                       let fn_ty = internal_function_type callee (ty :: ts) rs in
                       if callee.fn_visibility = ExternalVisibility ∨
                          ¬memory_binding_ok ctx.enums ctx.structs fn_ty then
                         INR [(id, "unsupported function value")]
                       else INL (ty, SOME (callee, fn_ty))
                   | _ => INR [(id, "unsupported function value")])
              | bs => INR bs))
End

Definition attached_function_def:
  attached_function ctx id target receiver =
    with1 receiver (λ((ss, a, vt), n).
      case attached_function_target ctx id target of
        INR bs => INR bs
      | INL (ty, dispatch) =>
          require [(memory_binding_ok ctx.enums ctx.structs ty,
                    (id, "unsupported receiver type"))]
            (run_rule n (do
              rule_splice ss;
              rule_at id (rule_coerce ty a vt);
              (case dispatch of
                 NONE => return ()
               | SOME (callee, fn_ty) => do
                   rule_fresh fn_ty (internal_function_operation callee fn_ty);
                   return ()
                 od);
              return (ConstantAtom (BoolValue F), ElabProduct [])
            od)))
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

Definition external_operand_targets_def:
  external_operand_targets structs callee opts =
    case external_types structs callee.ext_signature of
      SOME (ps, _) => encoded_as (AddressT NonpayableAddress ::
                     REPLICATE (LENGTH opts) (UintT 256) ++ ps)
    | NONE => []
End

Definition external_operand_order_def:
  external_operand_order opts order =
    if order = [] then [] else
    let prefix = 1 + LENGTH opts in
    GENLIST I prefix ++ MAP (λi. prefix + i) order
End

(* An external call from its elaborated operands r: the target, the call
 * options in source order and the arguments. Value only for
 * a payable callee, as the compiler requires. Only a library (delegate) call
 * takes or returns storage references. *)
Definition external_call_def:
  external_call ctx (info : node_info) callee opts operands order tid r =
    let shape =
      (case external_types ctx.structs callee.ext_signature of
         SOME (params, rets) =>
           if ¬MEM SaltOption opts ∧
              (MEM ValueOption opts ⇒ callee.ext_mutability = PayableMut) ∧
              (callee.ext_kind = ExternalDelegateCall ⇒ opts = []) ∧
              (callee.ext_bound ⇒ callee.ext_kind = ExternalDelegateCall ∧ params ≠ []) ∧
              LENGTH operands = LENGTH params + 1 + LENGTH opts ∧
              argument_order_ok order (LENGTH params) ∧
              EVERY (λty. external_abi_type ty = ty ∨
                          callee.ext_kind = ExternalDelegateCall ∧
                          memory_binding_ok ctx.enums ctx.structs ty) (params ++ rets) ∧
              EVERY (abi_binding_ok ctx.enums ctx.structs)
                (MAP external_abi_type (params ++ rets))
           then
             if call_type_ok rets tid then INL (MAP external_abi_type params, rets)
             else INR (info.node_id, "unsupported call result type")
           else INR (info.node_id, "unsupported external call")
       | _ => INR (info.node_id, "unsupported external call")) in
    case (shape, r) of
      (INR b, r) => reject b r
    | (INL _, INR bs) => INR bs
    | (INL (params, rets), INL ((ss, t :: atoms), next)) =>
        run_rule next (do
          rule_splice ss;
          rule_call rets (external_call_operation callee.ext_kind
            (ConstantAtom (BytesValue callee.ext_selector)) params rets t opts atoms)
        od)
    | _ => INR [(info.node_id, "unsupported external call")]
End

(* Capture both components of the callee before evaluating the operands. *)
Definition external_function_callee_def:
  external_function_callee ctx id opts count tid r =
    with1 r (λ((ss, a, vt), n).
      case vt of
        ElabType (FunctionT ExternalFn m params rets) =>
          require [(¬MEM SaltOption opts ∧ (MEM ValueOption opts ⇒ m = PayableMut) ∧
                    count = LENGTH opts + LENGTH params ∧ call_type_ok rets tid ∧
                    EVERY (abi_binding_ok ctx.enums ctx.structs) (params ++ rets),
                    (id, "unsupported external function value call"))]
            (run_rule n (do
              rule_splice ss;
              target <- rule_fresh (function_member_type FunctionAddress)
                          (FunctionMemberOperation FunctionAddress a);
              selector <- rule_fresh (function_member_type FunctionSelector)
                            (FunctionMemberOperation FunctionSelector a);
              kind <<- if m = PureMut ∨ m = ViewMut then ExternalStaticCall
                       else ExternalCall;
              return (kind, target, selector, params, rets)
            od))
      | _ => INR [(id, "unsupported external function callee")])
End

Definition external_function_call_def:
  external_function_call opts f r =
    with2 f r (λ((fs, kind, target, selector, params, rets), _) ((ss, atoms), n).
      run_rule n (do
        rule_splice fs;
        rule_splice ss;
        rule_call rets (external_call_operation kind selector params rets target opts atoms)
      od))
End

Definition call_options_def:
  call_options id opts f r =
    with2 f r (λ((fs, a, vt), _) ((ss, values), n).
      case vt of
        ElabType (FunctionT ExternalFn m _ _) =>
          require [(¬MEM SaltOption opts ∧ (MEM ValueOption opts ⇒ m = PayableMut) ∧
                    LENGTH opts = LENGTH values, (id, "unsupported call options"))]
            (run_rule n (do
              rule_splice fs;
              rule_splice ss;
              return (a, vt)
            od))
      | _ => INR [(id, "call options on a non-external function")])
End

Definition creation_params_def:
  creation_params ctx id callee opts count order tid =
    case all_some (MAP call_variable_type callee.create_parameters) of
      SOME params =>
        if ¬MEM GasOption opts ∧ ALL_DISTINCT opts ∧
           (MEM ValueOption opts ⇒ callee.create_mutability = PayableMut) ∧
           count = LENGTH opts + LENGTH params ∧
           argument_order_ok order (LENGTH params) ∧
           source_type_matches (AddressT NonpayableAddress) tid ∧
           EVERY (abi_binding_ok ctx.enums ctx.structs) params
        then INL params else INR [(id, "unsupported contract creation")]
    | NONE => INR [(id, "unsupported contract creation")]
End

Definition creation_targets_def:
  creation_targets opts params =
    encoded_as (MAP (λk. if k = SaltOption then FixedBytesT 32 else UintT 256) opts ++ params)
End

Definition create_contract_def:
  create_contract callee opts params r =
    case params of
      INR bs => with2 (INR bs : unit + (num # string) list) r (λ_ _. INR bs)
    | INL ps =>
        with1 r (λ((ss, atoms), n).
          run_rule n (do
            rule_splice ss;
            options <<- TAKE (LENGTH opts) atoms;
            rule_call [AddressT NonpayableAddress]
              (CreateContractOperation callee.create_bytecode ps
                (option_value opts options) (option_atom SaltOption opts options)
                (DROP (LENGTH opts) atoms))
          od))
End

Definition low_level_call_def:
  low_level_call id kind opts ids tid r =
    with1 r (λ((ss, vs), n).
      let tys = [BoolT; LocatedT MemoryLoc BytesT] in
      require [(decode_type_identifier tid = SOME (call_value_type tys) ∧
                LENGTH ids = LENGTH opts + 2 ∧ ¬MEM SaltOption opts ∧
                (kind ≠ LowLevelCall ⇒ ¬MEM ValueOption opts),
                (id, "unsupported low-level call"))]
        (case (REVERSE vs, REVERSE ids) of
           ((d, vt) :: rvs, did :: rids) =>
             (case (convert_operands n id (REVERSE rids)
                      (ValueOf (AddressT NonpayableAddress) ::
                       REPLICATE (LENGTH opts) (ValueOf (UintT 256)))
                      (MAP INL (REVERSE rvs)),
                    low_level_data d vt) of
                (INL (cs, _, t :: atoms, next), SOME data) =>
                  run_rule next (do
                    rule_splice ss;
                    rule_splice cs;
                    rule_call tys (LowLevelCallOperation (low_level_external_kind kind)
                      t (option_value opts atoms) (option_atom GasOption opts atoms) data)
                  od)
              | (INR bs, _) => INR bs
              | (_, NONE) => INR [(did, "low-level call data not bytes")]
              | _ => INR [(id, "unsupported low-level call")])
         | _ => INR [(id, "unsupported low-level call")]))
End

Definition external_function_def:
  external_function ctx id selector tid r =
    with1 r (λ((ss, a, vt), n).
      case function_type_identifier tid of
        SOME (FunctionT ExternalFn m ps rs) =>
          let ty = FunctionT ExternalFn m ps rs in
          require [(vt = ElabType (AddressT NonpayableAddress),
                    (id, "unsupported external function value"));
                   (LENGTH selector = 4, (id, "invalid external function selector"));
                   (memory_binding_ok ctx.enums ctx.structs ty,
                    (id, "unsupported external function signature"))]
            (run_rule n (do
              rule_splice ss;
              f <- rule_fresh ty (ExternalFunctionOperation a
                     (ConstantAtom (BytesValue selector)));
              return (f, ElabType ty)
            od))
      | _ => INR [(id, "unsupported external function value")])
End

Definition function_member_def:
  function_member id member tid r =
    with1 r (λ((ss, a, vt), n).
      case vt of
        ElabType (FunctionT ExternalFn _ _ _) =>
          let ty = function_member_type member in
          require [(source_type_matches ty tid, (id, "type annotation mismatch"))]
            (run_rule n (do
              rule_splice ss;
              value <- rule_fresh ty (FunctionMemberOperation member a);
              return (value, ElabType ty)
            od))
      | _ => INR [(id, "member of a non-external function")])
End

Definition inline_array_type_def:
  inline_array_type tid =
    case decode_elementary_identifier tid of
      SOME (LocatedT MemoryLoc (ArrayT element (SOME k))) => SOME (element, k)
    | _ => NONE
End

Definition error_argument_types_def:
  error_argument_types (err : src_error) =
    case all_some (MAP event_variable_type err.error_parameters) of
      SOME params => INL params
    | NONE => INR (variables_blockers (MAP SOME err.error_parameters))
End

Definition normalize_type_names_def:
  normalize_type_names fallback tns =
    case all_some (MAP normalize_type_name tns) of
      SOME tys => INL tys
    | NONE => INR (FLAT (MAP (type_name_blockers fallback) tns))
End

(* Remove the first argument and shift the remaining indices. *)
Definition call_argument_suffix_order_def:
  call_argument_suffix_order order =
    case order of
      [] => SOME []
    | i :: is => if i = 0 ∧ ¬MEM 0 is then SOME (MAP PRE is) else NONE
End

(* Keep higher-order list and option operations outside the expression mutual
 * translation. *)
(* The compiler's fold gives an integer literal or a compile-time placeholder
 * for a fraction. Discarding the result needs no runtime conversion. *)
Definition rational_constant_def:
  rational_constant tid =
    case decode_type_identifier tid of
      SOME (SrcRational i d) =>
        SOME (if d = 1 then (ConstantAtom (IntegerValue i), ElabLiteral)
              else (ConstantAtom (BoolValue F), ElabRational))
    | _ => NONE
End

(* A conditional's type: its annotation's, or, for a storage reference type
 * the annotation cannot name (one holding a mapping), the true arm's. *)
Definition conditional_value_type_def:
  conditional_value_type tid vt =
    case identifier_type tid of
      SOME ty => SOME (read_value_type ty)
    | NONE =>
        case vt of
          ElabType (LocatedT StorageLoc ty) =>
            if source_type_matches (LocatedT StorageLoc ty) tid ∨
               source_type_matches ty tid
            then SOME (LocatedT StorageLoc ty)
            else NONE
        | _ => NONE
End

Definition conditional_join_type_def:
  conditional_join_type ctx tid vt =
    case conditional_value_type tid vt of
      SOME ty =>
        if (located_value_type ty ∨ is_stored_scalar_type ty) ∧
           memory_binding_ok ctx.enums ctx.structs ty
        then OPTION_MAP (λop. (ty, op)) (join_operation ty)
        else NONE
    | NONE => NONE
End

Definition conditional_branch_def:
  conditional_branch id target ty (a, vt) n =
    run_rule n (do
      value <- rule_at id (rule_coerce ty a vt);
      rule_write (LocalDestination target ty) value
    od)
End

Definition conditional_leaf_def:
  conditional_leaf ctx n (id, ti, fi) tid tv fv =
    case conditional_join_type ctx tid (SND tv) of
      NONE => INR [(id, "unsupported conditional type")]
    | SOME (ty, op) =>
        with1 (run_rule n (do
          target <- rule_reserve;
          rule_bind_at target (SingleType ty) op;
          return target
        od)) (λ((ds, target), next).
          let t = conditional_branch ti target ty tv next in
          let f = case fv of
                    NONE => INR []
                  | SOME v => conditional_branch fi target ty v (elab_after next t) in
          with2 t f (λ((ct, ()), _) ((cf, ()), stop).
            INL ((ds, ct, cf, (BoundAtom (AstId target), ElabType ty)), stop)))
End

Definition conditional_nested_def:
  conditional_nested st sf r =
    with1 (conditional_prefix st sf r) (λ((ds, ct, cf, vs), n).
      INL ((ds, ct, cf, (ConstantAtom (BoolValue F), ElabTuple vs)), n))
End

Definition conditional_values_def:
  (conditional_values fuel ctx n (id : num) (ti : num) (fi : num) [] [] [] =
    INL (([], [], [], []), n)) ∧
  (conditional_values fuel ctx n id ti fi (tid :: tids)
                      ((at, vt) :: ts) (false_value :: fs) =
    let head =
      case tuple_type_identifiers tid of
        NONE => conditional_leaf ctx n (id, ti, fi) tid (at, vt) false_value
      | SOME ids =>
          if fuel = 0 then INR [(id, "unsupported conditional type")] else
          case tuple_values n at vt of
            NONE => INR [(id, "unsupported conditional type")]
          | SOME (st, tvs, nt) =>
              case (case false_value of
                      SOME (af, vf) =>
                        OPTION_MAP (λ(sf, fvs, next). (sf, MAP SOME fvs, next))
                          (tuple_values nt af vf)
                    | NONE => SOME ([], MAP (K NONE) tvs, nt)) of
                NONE => INR [(id, "unsupported conditional type")]
              | SOME (sf, fvs, next) =>
                  conditional_nested st sf
                    (conditional_values (fuel - 1) ctx next id ti fi ids tvs fvs) in
    prepend_conditional head
      (conditional_values fuel ctx (elab_after n head) id ti fi tids ts fs)) ∧
  (conditional_values fuel ctx n id ti fi _ _ _ = INR [(id, "value count mismatch")])
Termination
  WF_REL_TAC ‘inv_image ($< LEX $<)
    (λ(fuel,ctx,n,id,ti,fi,tids,ts,fs). (fuel,LENGTH tids))’ >>
  simp[]
End

Definition conditional_condition_def:
  conditional_condition id r =
    with1 r (λ((ss, a, vt), n).
      require [(vt = ElabType BoolT, (id, "condition not a bool"))]
        (INL ((ss, a), n)))
End

Definition conditional_expression_def:
  conditional_expression ctx id ti fi tid condition true_arm false_arm =
    case true_arm of
      INR bs =>
        let joins = with1 false_arm (λ((sf, af, vf), n).
          conditional_values (LENGTH tid) ctx n id fi ti [tid] [(af, vf)] [NONE]) in
        with3 condition true_arm joins (λ_ _ _. INR bs)
    | INL _ =>
    let joins = with1 true_arm (λ((st, at, vt), n).
      let fv = case false_arm of
                 INL ((_, af, vf), _) => SOME (af, vf)
               | INR _ => NONE in
      case conditional_values (LENGTH tid) ctx (elab_after n false_arm)
             id ti fi [tid] [(at, vt)] [fv] of
        INL x => conditional_prefix st
          (case false_arm of INL ((sf, _, _), _) => sf | INR _ => []) (INL x)
      | INR bs =>
          (* The join visits paired leaves; diagnostics follow arm order. *)
          INR (FILTER (λb. FST b ≠ fi) bs ++ FILTER (λb. FST b = fi) bs)) in
    with3 condition joins false_arm (λ((sc, cond), _) ((ds, ct, cf, vs), next) ignored.
      case vs of
        [v] => run_rule next (do
          rule_splice sc;
          rule_splice ds;
          rule_splice [IfStmt cond ct cf];
          return v
        od)
      | _ => INR [(id, "value count mismatch")])
End

Definition tuple_copy_targets_ok_def:
  tuple_copy_targets_ok enums structs targets =
    EVERY (λc. case c of
                   SOME (_, target) => copy_target_ok enums structs target
                 | NONE => T) targets
End

Definition finish_tuple_assignment_def:
  finish_tuple_assignment ctx id lhs_id (op : src_binary_operator option) rhs lhs =
    with2 lhs rhs (λ((ls, targets), n) ((sr, vs), next).
      require [(op = NONE, (id, "unsupported tuple assignment"))]
        (let ds = case targets of [TupleTargets ds] => ds | _ => targets in
         case match_tuple_targets n ds vs of
           NONE => INR [(id, "unsupported tuple assignment")]
         | SOME (cs, ds, values, n1) =>
             require [(tuple_copy_targets_ok ctx.enums ctx.structs ds,
                       (id, "storage copy of this type"))]
               (with1 (tuple_writes n1 lhs_id ds values) (λ((ws, ()), n2).
                 run_rule n2 (do
                   rule_splice sr;
                   rule_splice ls;
                   rule_splice cs;
                   rule_splice ws;
                   return (ConstantAtom (BoolValue F), ElabProduct [])
                 od)))))
End

Definition slice_bounds_ok_def:
  slice_bounds_ok vs = EVERY (λ(a, vt). index_value_ok a vt) vs
End

Definition struct_constructor_fields_def:
  struct_constructor_fields structs id =
    OPTION_BIND (source_struct_members structs id) struct_field_types
End

Definition unchecked_call_operands_def:
  unchecked_call_operands r =
    with1 (operand_values r) (λ((ss, _), n). INL ((ss, [] : core_atom list), n))
End

Definition early_argument_conversion_def:
  early_argument_conversion n ty a vt =
    case ty of
      EncodedAs expected =>
        (case coerce n expected a vt of
           INL ((cs, a'), next) =>
             (case convert_operand next ty a' (ElabType expected) of
                INL ((ds, actual, value), stop) => INL ((cs ++ ds, actual, value), stop)
              | INR why => INR why)
         | INR why => INR why)
    | _ => convert_operand n ty a vt
End

Definition early_argument_def:
  early_argument id ty keep r =
    with1 r (λ((ss, a, vt), n).
      case early_argument_conversion n ty a vt of
        INR why => INR [(id, why)]
      | INL ((cs, actual, value), next) =>
          run_rule next (do
            rule_splice ss;
            rule_splice cs;
            if keep then rule_keep value (ElabType actual) else return value
          od))
End

Definition prepend_argument_def:
  prepend_argument head tail =
    with2 head tail (λ((hs, value), _) ((ss, atoms), n).
      run_rule n (do
        rule_splice hs;
        rule_splice ss;
        return (value :: atoms)
      od))
End

Definition builtin_operation_def:
  builtin_operation id args op tid ((ss, os), n) =
    let (operands, result) = builtin_signature op in
    let literal = case os of
          [INL (ConstantAtom (BytesValue bs), ElabBytesLiteral)] =>
            builtin_literal_value op bs
        | _ => NONE in
    ensure (source_type_matches result tid) (id, "type annotation mismatch")
      (case literal of
         SOME value => INL ((ss, ConstantAtom value, ElabType result), n)
       | NONE =>
           case convert_operands n id (expr_ids args) (builtin_targets operands) os of
             INR bs => INR bs
           | INL (cs, _, atoms, next) =>
               run_rule next (do
                 rule_splice ss;
                 rule_splice cs;
                 value <- rule_fresh result (BuiltinOperation op atoms);
                 return (value, ElabType result)
               od))
End

Definition modular_operation_def:
  modular_operation id op args tid ((ss, os), n) =
    ensure (source_type_matches (UintT 256) tid) (id, "type annotation mismatch")
      (case convert_operands n id (expr_ids args)
              (values_of [UintT 256; UintT 256; UintT 256]) os of
         INR bs => INR bs
       | INL (cs, _, atoms, next) =>
           run_rule next (do
             rule_splice ss;
             rule_splice cs;
             a <- rule_fresh (UintT 256)
               (ScalarOperation (UintT 256) CheckedArithmetic op atoms);
             return (a, ElabType (UintT 256))
           od))
End

Definition abi_encode_def:
  abi_encode ctx id tid form args ((ss, os), n) =
    let ty = LocatedT MemoryLoc
                 (if form = AbiStringConcat then StringT else BytesT) in
    ensure (source_type_matches ty tid) (id, "type annotation mismatch")
      (with1 (checked_abi_encoding ctx.enums ctx.structs n id
               (expr_ids args) form os) (λ((cs, op), next).
        run_rule next (do
          rule_splice ss;
          rule_splice cs;
          a <- rule_fresh ty op;
          return (a, ElabType ty)
        od)))
End

Definition inline_array_start_def:
  inline_array_start ctx n id tid count =
    case inline_array_type tid of
      NONE => INR [(id, "unsupported inline array type")]
    | SOME (element, k) =>
        let obj = ArrayT element (SOME k) in
        let ty = LocatedT MemoryLoc obj in
        require [(k = count ∧ memory_binding_ok ctx.enums ctx.structs ty,
                    (id, "unsupported inline array"))]
          (run_rule n (do
            a <- rule_fresh ty
              (AllocateMemoryOperation obj (ConstantAtom (IntegerValue (&k))));
            return (a, element, obj)
          od))
End

Definition inline_element_def:
  inline_element id a element i r =
    write_operand id (ElementDestination a (ConstantAtom (IntegerValue (&i)))
                        (ArrayT element NONE)) r
End

Definition inline_array_def:
  inline_array allocation elements =
    with2 allocation elements (λ((ss, a, _, obj), _) ((ws, ()), n).
      run_rule n (do
        rule_splice ss;
        rule_splice ws;
        return (a, ElabType (LocatedT MemoryLoc obj))
      od))
End

Definition unchecked_elements_def:
  unchecked_elements r =
    with1 (operand_values r) (λ((ss, _), n). INL ((ss, ()), n))
End

Definition binary_left_def:
  binary_left id op tid keep r =
    with1 r (λ((ss, a, vt), n).
      if IS_SOME (rational_constant tid) then INL ((ss, a, vt, NONE), n)
      else run_rule n (do
        rule_splice ss;
        if op = SrcAnd ∨ op = SrcOr then do
          b <- rule_at id (rule_coerce BoolT a vt);
          target <- rule_reserve;
          rule_bind_at target (SingleType BoolT) (ConvertOperation BoolT b);
          return (BoundAtom (AstId target), ElabType BoolT, SOME target)
        od else do
          saved <- if keep then rule_keep a vt else return a;
          return (saved, vt, NONE)
        od
      od))
End

Definition binary_right_def:
  binary_right id op tid r =
    with1 r (λ((ss, a, vt), n).
      if IS_SOME (rational_constant tid) ∨ ¬(op = SrcAnd ∨ op = SrcOr) then r
      else run_rule n (do
        rule_splice ss;
        b <- rule_at id (rule_coerce BoolT a vt);
        return (b, ElabType BoolT)
      od))
End

Definition binary_operation_def:
  binary_operation ctx id li ri op common tid left right =
    case rational_constant tid of
      SOME v =>
        with2 left right (λ((sl, _, _, _), _) ((sr, _, _), n).
          require [(sl = [] ∧ sr = [], (id, "folded operand not a literal"))]
            (INL (([], v), n)))
    | NONE =>
        case (identifier_type common, identifier_type tid) of
          (SOME ty, SOME _) =>
            let aop = arithmetic_operator op in
            let out = if IS_SOME aop then ty else BoolT in
            let rt = case aop of
                       SOME a => right_operand_type a ty | NONE => ty in
            ensure (annotation_matches tid (ElabType out)) (id, "type annotation mismatch")
              (with2 left right (λ((sl, al, vl, target), _) ((sr, ar, vr), n).
                case target of
                  SOME result =>
                    with1 (run_rule n (do
                      rule_splice sr;
                      rule_write (LocalDestination result BoolT) ar
                    od)) (λ((rhs, ()), next).
                      run_rule next (do
                        rule_splice sl;
                        rule_splice [if op = SrcAnd then IfStmt al rhs []
                                     else IfStmt al [] rhs];
                        return (al, ElabType BoolT)
                      od))
                | NONE =>
                    case convert_operands n id [li; ri] [ValueOf ty; ValueOf rt]
                           [INL (al, vl); INL (ar, vr)] of
                      INL (cs, _, [a; b], next) =>
                        run_rule next (do
                          rule_splice sl;
                          rule_splice sr;
                          rule_splice cs;
                          value <- (case aop of
                                      SOME arithmetic => rule_operation id ty ctx.mode arithmetic [a; b]
                                    | NONE => rule_comparison id ty op a b);
                          return (value, ElabType out)
                        od)
                    | INL _ => INR [(id, "value count mismatch")]
                    | INR bs => INR bs))
        | _ => reject (id, "unsupported operator type")
                 (with2 left right (λ_ _. INL ()))
End

Definition builtin_failure_result_def:
  builtin_failure_result condition failure = do
    rule_splice (case condition of NONE => [failure] | SOME c => [IfStmt c [] [failure]]);
    rule_call [] (TupleOperation [])
  od
End

Definition builtin_call_def:
  builtin_call ctx id builtin condition message tid r =
    let shape =
      if builtin = SelfDestructBuiltin then
        IS_SOME condition ∧ IS_NONE message ∧ tid = "t_tuple$__$"
      else builtin_shape builtin condition message ∧ tid = "t_tuple$__$" in
    let check = require [(shape, (id, if builtin = SelfDestructBuiltin
                                      then "unsupported selfdestruct call"
                                      else "unsupported builtin call"))]
                  (INL ()) in
    with2 check r (λignored ((ss, vs), n).
      if builtin = SelfDestructBuiltin then
        (case (condition, vs) of
           (SOME e, [(a, vt)]) =>
             run_rule n (do
               rule_splice ss;
               beneficiary <- rule_at (expr_id e) (rule_coerce (AddressT PayableAddress) a vt);
               rule_call [] (SelfDestructOperation beneficiary)
             od)
         | _ => INR [(id, "unsupported selfdestruct call")])
      else
        let test =
          case (condition, vs) of
            (NONE, _) => INL (NONE, vs)
          | (SOME _, (c, ElabType BoolT) :: rest) => INL (SOME c, rest)
          | (SOME e, _) => INR [(expr_id e, "condition not a bool")] in
        case test of
          INR bs => INR bs
        | INL (c, rest) =>
            case message of
              NONE => run_rule n (do
                rule_splice ss;
                builtin_failure_result c (builtin_failure builtin)
              od)
            | SOME m =>
                case revert_arguments ctx.enums ctx.structs n id
                       [0x08w; 0xc3w; 0x79w; 0xa0w] [LocatedT MemoryLoc StringT] []
                       [expr_id m] rest of
                  INR bs => INR bs
                | INL (cs, failure, next) => run_rule next (do
                    rule_splice ss;
                    rule_splice cs;
                    builtin_failure_result c failure
                  od))
End

Definition require_error_def:
  require_error ctx id condition_id err args order tid r =
    let params =
      case error_argument_types err of
        INR bs => INR bs
      | INL ps =>
          require [(tid = "t_tuple$__$" ∧
                    revert_shape ctx.enums ctx.structs err.error_selector ps order (LENGTH args),
                    (id, "require does not match the error"))]
            (INL ps) in
    with2 params r (λps ((ss, vs), n).
      case vs of
        (v, ElabType BoolT) :: rest =>
          (case revert_arguments ctx.enums ctx.structs n id err.error_selector
                  ps order (expr_ids args) rest of
             INR bs => INR bs
           | INL (cs, failure, next) => run_rule next (do
               rule_splice ss;
               rule_splice cs;
               builtin_failure_result (SOME v) failure
             od))
      | _ => INR [(condition_id, "condition not a bool")])
End

Definition struct_constructor_def:
  struct_constructor ctx id struct_id args order tid r =
    let obj = StructT (AstId struct_id) in
    let ty = LocatedT MemoryLoc obj in
    let checked =
      case struct_constructor_fields ctx.structs struct_id of
        NONE => INR [(id, "unsupported struct constructor")]
      | SOME fields =>
          require [(source_type_matches ty tid ∧ LENGTH args = LENGTH fields ∧
                    argument_order_ok order (LENGTH args) ∧
                    memory_binding_ok ctx.enums ctx.structs ty,
                    (id, "unsupported struct constructor"))] (INL fields) in
    with2 checked r (λfields ((ss, vs), n).
      case (arrange order vs, arrange order (expr_ids args)) of
        (SOME vs', SOME ids) =>
          with1 (run_rule n (rule_fresh ty
            (AllocateMemoryOperation obj (ConstantAtom (IntegerValue (&LENGTH fields))))))
            (λ((ds, a), next).
              let writes = field_writes next id a fields ids vs' in
              let result =
                if ISL writes ∨ order = [] then writes else
                case OPTION_BIND (source_argument_order order) (λord. arrange ord fields) of
                  SOME source_fields =>
                    with1 (field_writes next id a source_fields (expr_ids args) vs)
                      (λ_. writes)
                | NONE => writes in
              with1 result (λ((ws, ()), finish).
                run_rule finish (do
                  rule_splice ss;
                  rule_splice ds;
                  rule_splice ws;
                  return (a, ElabType ty)
                od)))
      | _ => INR [(id, "argument order")])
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

Definition new_array_def:
  new_array ctx id size_id tn tid r =
    with_type_name id tn r (λobj.
      let ty = LocatedT MemoryLoc obj in
      require [((byte_sequence_type obj ∨
                 (located_object_shape MemoryLoc obj ∧ case obj of ArrayT _ NONE => T | _ => F)) ∧
                memory_binding_ok ctx.enums ctx.structs ty ∧ source_type_matches ty tid,
                (id, "unsupported new expression"))]
        (INL obj)) (λ((ss, a, vt), n) obj.
      let ty = LocatedT MemoryLoc obj in
      require [(index_value_ok a vt, (id, "unsupported new expression"))]
        (run_rule n (do
          rule_splice ss;
          len <- rule_at size_id (rule_coerce (UintT 256) a vt);
          v <- rule_fresh ty (AllocateMemoryOperation obj len);
          return (v, ElabType ty)
        od)))
End

Definition literal_expression_def:
  literal_expression n id kind value tid =
    let result =
      if kind = BoolLiteral then
        if (value = "true" ∨ value = "false") ∧ tid = "t_bool" then
          SOME (ConstantAtom (BoolValue (value = "true")), ElabType BoolT)
        else NONE
      else if kind ≠ NumberLiteral ∧ isPREFIX "t_stringliteral_" tid then
        SOME (ConstantAtom (BytesValue (MAP (n2w o ORD) value)), ElabBytesLiteral)
      else if kind ≠ NumberLiteral then NONE
      else if tid = "t_address" then
        (case fromDecString value of
           SOME i =>
             if i < 2 ** 160 then
               SOME (ConstantAtom (AddressValue (n2w i)), ElabType (AddressT NonpayableAddress))
             else NONE
         | NONE => NONE)
      else rational_constant tid in
    case result of
      SOME v => INL (([], v), n)
    | NONE => INR [(id, "unsupported literal")]
End

Definition typed_operation_def:
  typed_operation n id reason tid ty op =
    require [(source_type_matches ty tid, (id, reason))]
      (run_rule n (do
        a <- rule_fresh ty op;
        return (a, ElabType ty)
      od))
End

Definition environment_expression_def:
  environment_expression n id f tid =
    typed_operation n id "type annotation mismatch" tid
      (environment_type f) (EnvironmentOperation f)
End

Definition contract_code_def:
  contract_code n id code tid =
    typed_operation n id "unsupported contract code" tid
      (LocatedT MemoryLoc BytesT) (CodeCopyOperation code)
End

Definition enum_value_def:
  enum_value ctx n id tn index tid =
    case normalize_type_name tn of
      SOME (EnumT (AstId enum_id)) =>
        (case ALOOKUP ctx.enums enum_id of
           SOME members =>
             let ty = EnumT (AstId enum_id) in
             require [(index < members, (id, "unsupported enum value"))]
               (typed_operation n id "unsupported enum value" tid ty
                 (ConvertOperation ty (ConstantAtom (IntegerValue (&index)))))
         | NONE => INR [(id, "unsupported enum value")])
    | SOME _ => INR [(id, "unsupported enum value")]
    | NONE => INR (type_name_blockers (id, "unsupported enum value") tn)
End

Definition type_member_def:
  type_member n id member tn tid =
    with1 (type_name_result id tn) (λty.
      require [(source_type_matches ty tid, (id, "type annotation mismatch"))]
        (case type_bound member ty of
           SOME i => run_rule n (do
             a <- rule_fresh ty (ConvertOperation ty (ConstantAtom (IntegerValue i)));
             return (a, ElabType ty)
           od)
         | NONE => INR [(id, "unsupported type member")]))
End

Definition unary_operation_def:
  unary_operation ctx id operand_id op tid r =
    case rational_constant tid of
      SOME value =>
        with1 r (λ((ss, _, _), n).
          require [(ss = [], (id, "folded operand not a literal"))]
            (INL (([], value), n)))
    | NONE =>
        case (unary_operator op, identifier_type tid) of
          (SOME uop, SOME ty) =>
            with1 r (λ((ss, a, vt), n).
              run_rule n (do
                rule_splice ss;
                value <- rule_at operand_id (rule_coerce ty a vt);
                v <- rule_operation id ty ctx.mode uop [value];
                return (v, ElabType ty)
              od))
        | (NONE, _) => reject (id, "unsupported unary operator") r
        | _ => reject (id, "unsupported operator type") r
End

Definition conversion_value_def:
  conversion_value id operand_id ty a vt =
    case (vt, ty, a) of
      (ElabProduct _, _, _) => rule_fail [(operand_id, "tuple used as a value")]
    | (ElabTuple _, _, _) => rule_fail [(operand_id, "tuple used as a value")]
    | (ElabRational, _, _) => rule_fail [(operand_id, "rational number value")]
    | (ElabType (LocatedT _ BytesT), FixedBytesT k, _) =>
        rule_fresh ty (BytesToFixedOperation k a)
    | (ElabType (LocatedT _ _), FixedBytesT _, _) =>
        rule_fail [(id, "unsupported type conversion")]
    | (ElabBytesLiteral, _, _) => rule_at operand_id (rule_coerce ty a vt)
    | (ElabLiteral, AddressT _, ConstantAtom (IntegerValue i)) =>
        if 0 ≤ i ∧ i < 2 ** 160 then
          return (ConstantAtom (AddressValue (n2w (Num i))))
        else rule_fail [(id, "unsupported type conversion")]
    | (ElabLiteral, FixedBytesT k, ConstantAtom (IntegerValue i)) =>
        if 0 ≤ i ∧ i < 2 ** (8 * k) then
          rule_fresh ty (ConvertOperation ty
            (ConstantAtom (BytesValue (num_to_bytes k (Num i)))))
        else rule_fail [(id, "unsupported type conversion")]
    | (ElabType src, _, ConstantAtom scalar) => do
        b <- if src = ty then return a else rule_fresh src (ConvertOperation src (ConstantAtom scalar));
        rule_fresh ty (ConvertOperation ty b)
      od
    | _ => rule_fresh ty (ConvertOperation ty a)
End

Definition type_conversion_def:
  type_conversion id operand_id tn tid r =
    with_type_name id tn r (λtarget.
      case identifier_type tid of
        NONE => INR [(id, "unsupported conversion result type")]
      | SOME ty =>
          require [(ty = target ∨ (case ty of LocatedT _ element => target = element | _ => F),
                    (id, "unsupported type conversion"))]
            (INL (target, ty))) (λ((ss, a, vt), n) (target, ty).
      require [((ty = target ∨ byte_sequence_type target ∨ vt = ElabType ty) ∧
                 ¬((is_fixed_point_type ty ∨
                     (case vt of ElabType src => is_fixed_point_type src | _ => F)) ∧
                   vt ≠ ElabType ty), (id, "unsupported type conversion"))]
        (run_rule n (do
          rule_splice ss;
          value <- conversion_value id operand_id ty a vt;
          return (value, ElabType ty)
        od)))
End

Definition abi_decode_def:
  abi_decode ctx id operand_id tns tid r =
    let out_tys =
      case decode_type_identifier tid of
        SOME (SrcType ty) => [ty]
      | SOME (SrcTupleType ts) => ts
      | _ => [] in
    let checked = with1 (normalize_type_names (id, "unsupported type name") tns)
      (λtys.
        require [(EVERY (abi_binding_ok ctx.enums ctx.structs) out_tys ∧
                  decoded_types_match tys out_tys ∧
                  decode_type_identifier tid = SOME (call_value_type out_tys),
                  (id, "abi decoding of these types"))]
          (INL out_tys)) in
    let payload = with1 r (λ((ss, a, vt), n).
      run_rule n (do
        rule_splice ss;
        rule_at operand_id
          (rule_coerce (if vt = ElabType (LocatedT CalldataLoc BytesT)
                        then LocatedT CalldataLoc BytesT
                        else LocatedT MemoryLoc BytesT) a vt)
      od)) in
    with2 payload checked (λ((ss, data), n) tys.
      run_rule n (do
        rule_splice ss;
        rule_call tys (AbiDecodeOperation tys data)
      od))
End

Definition slice_base_def:
  slice_base ctx id tid r =
    with1 r (λ((ss, ref, vt), n).
      case vt of
        ElabType (LocatedT CalldataLoc ty) =>
          require [(source_type_matches (LocatedT CalldataLoc ty) tid ∧
                    (byte_sequence_type ty ∨
                     case ty of ArrayT element NONE =>
                       static_binding_ok ctx.enums ctx.structs element | _ => F),
                    (id, "unsupported calldata slice type"))]
            (run_rule n (do
              rule_splice ss;
              saved <- rule_keep ref vt;
              return (saved, ty)
            od))
      | _ => INR [(id, "slice of a non-calldata array")])
End

Definition index_range_access_def:
  index_range_access id start last es base bounds =
    with2 base bounds (λ((ss, ref, obj), _) ((bs, vs), n).
      require [(slice_bounds_ok vs, (id, "slice bound of this type"))]
        (case convert_operands n id (expr_ids es)
                 (REPLICATE (LENGTH es) (ValueOf (UintT 256))) (MAP INL vs) of
           INR bs => INR bs
         | INL (cs, _, atoms, next) =>
             case (case (start, last, atoms) of
                     (NONE, NONE, []) => SOME (ConstantAtom (IntegerValue 0), NONE)
                   | (SOME _, NONE, [a]) => SOME (a, NONE)
                   | (NONE, SOME _, [b]) => SOME (ConstantAtom (IntegerValue 0), SOME b)
                   | (SOME _, SOME _, [a; b]) => SOME (a, SOME b)
                   | _ => NONE) of
               NONE => INR [(id, "invalid slice bounds")]
             | SOME (first, end_bound) => run_rule next (do
                 rule_splice ss;
                 rule_splice bs;
                 rule_splice cs;
                 ty <<- LocatedT CalldataLoc obj;
                 value <- rule_fresh ty (CalldataSliceOperation ref first end_bound);
                 return (value, ElabType ty)
               od)))
End

Definition tuple_expression_def:
  tuple_expression id (cs : src_expr option list) r =
    ensure (¬MEM NONE cs) (id, "tuple with an empty component")
      (with1 r (λ((ss, vs), n). INL ((ss, ConstantAtom (BoolValue F), ElabTuple vs), n)))
End

Definition expand_values_def:
  expand_values r =
    with1 r (λ((ss, a, vt), n).
      case tuple_values n a vt of
        NONE => INL ((ss, [(a, vt)]), n)
      | SOME (cs, vs, next) => run_rule next (do
          rule_splice ss;
          rule_splice cs;
          return vs
        od))
End

Definition component_value_def:
  component_value keep r =
    with1 r (λ((ss, a, vt), n).
      if keep then
        let (cs, vs, next) = snapshot_values n [(a, vt)] in
        run_rule next (do
          rule_splice ss;
          rule_splice cs;
          return vs
        od)
      else INL ((ss, [(a, vt)]), n))
End

Definition prepend_component_def:
  prepend_component head tail =
    with2 head tail (λ((ss, vs), _) ((ts, rest), n).
      run_rule n (do
        rule_splice ss;
        rule_splice ts;
        return (vs ++ rest)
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

Definition reference_rule_def:
  reference_rule ty op = do
    id <- rule_reserve;
    rule_bind_at id (ReferenceType ty) op;
    return (ReferenceAccess (BoundAtom (AstId id)) ty)
  od
End

Definition identifier_value_def:
  identifier_value ctx n id x tid =
    case ALOOKUP ctx.constants x of
      SOME (RefusedConstant bs) => INR bs
    | SOME (LiveConstant ty w) =>
        if ¬source_type_matches ty tid
        then INR [(id, "type annotation mismatch")] else
        let proc = if ctx.mode = CheckedArithmetic then x else w in
        run_rule n (do
          a <- rule_fresh ty (InternalCallOperation (AstId proc) []);
          return (ValueAccess a (ElabType ty))
        od)
    | NONE =>
        case ALOOKUP ctx.functions x of
          SOME callee => value_access (function_value n id callee tid)
        | NONE => unknown_reference ctx id "unsupported identifier" x
End

Datatype:
  variable_binding_kind = LocalBinding | StateBinding | ImmutableBinding
End

Definition access_binding_def:
  access_binding ctx x =
    case ALOOKUP ctx.variables x of
      SOME ty => SOME (LocalBinding, ty)
    | NONE =>
        case ALOOKUP ctx.state x of
          SOME ty => SOME (StateBinding, ty)
        | NONE => OPTION_MAP (λty. (ImmutableBinding, ty)) (ALOOKUP ctx.immutables x)
End

Definition identifier_access_def:
  identifier_access ctx n id x tid =
    case access_binding ctx x of
      NONE => identifier_value ctx n id x tid
    | SOME (kind, ty) =>
        if ¬source_type_matches ty tid then INR [(id, "type annotation mismatch")]
        else run_rule n
          (case kind of
             LocalBinding => rule_return (BindingAccess x ty)
           | StateBinding => reference_rule ty (StateReferenceOperation (AstId x))
           | ImmutableBinding => do
               ref <- rule_reserve;
               rule_bind_at ref (ReferenceType ty) (ImmutableReferenceOperation (AstId x));
               return (ImmutableAccess (BoundAtom (AstId ref)) ty)
             od)
End

Definition member_access_def:
  member_access ctx id root_id member tid base =
    with1 base (λ((ss, access), next).
      case access_type access of
        ElabType (LocatedT loc (StructT (AstId struct_id))) =>
          (case source_struct_field ctx.structs struct_id member of
             NONE => INR [(id, "unsupported struct member")]
           | SOME fty =>
               let ty = if loc = StorageLoc then fty else element_type loc fty in
               require [(source_type_matches ty tid, (id, "type annotation mismatch"))]
                 (if loc = StorageLoc then
                    with1 (location_access root_id base) (λ((ss, ref, _), next).
                      run_rule next (do
                        rule_splice ss;
                        reference_rule ty (NavigateOperation ty ref (FieldNavigation (AstId member)))
                      od))
                  else
                    with1 (read_access root_id base) (λ((ss, ref, _), next).
                      INL ((ss, FieldAccess ref loc struct_id member ty id), next))))
      | _ => INR [(id, "member access on a non-struct")])
End

Datatype:
  index_plan = ValueIndex sol_type
             | ElementIndex data_location sol_type sol_type
             | StorageIndex sol_type (sol_type option)
End

(* Storage navigation consumes a place. Value indexing copies its receiver
 * here, before the index operand can change a binding. *)
Definition index_base_def:
  index_base id root_id base =
    with1 base (λ((ss, access), next).
      case access_type access of
        ElabType (LocatedT StorageLoc _) =>
          with1 (location_access root_id base) (λ((ss, ref, ty), next).
            case ty of
              MappingT key value => INL ((ss, ref, StorageIndex value (SOME key)), next)
            | ArrayT element len => INL ((ss, ref, StorageIndex element NONE), next)
            | BytesT => INL ((ss, ref, StorageIndex (FixedBytesT 1) NONE), next)
            | _ => INR [(id, "index access on this type")])
      | ElabType ty =>
          (case indexed_element_type ty of
             NONE => INR [(id, "index access on this type")]
           | SOME element =>
               with1 (read_access root_id base) (λ((ss, atom, vt), next).
                 let plan = case ty of
                   LocatedT loc container => ElementIndex loc container element
                 | _ => ValueIndex element in
                 run_rule next (do
                   rule_splice ss;
                   ref <- rule_keep atom vt;
                   return (ref, plan)
                 od)))
      | _ => INR [(id, "index access on this type")])
End

Definition index_type_def:
  (index_type (ValueIndex ty) = ty) ∧
  (index_type (ElementIndex _ _ element) = element) ∧
  (index_type (StorageIndex ty _) = ty)
End

Definition index_key_def:
  (index_key (StorageIndex ty key) = key) ∧
  (index_key _ = NONE)
End

Definition emit_index_def:
  emit_index id ref plan i state =
    case plan of
      ValueIndex ty => (do
        a <- rule_fresh ty (ArrayIndexOperation ref i);
        return (ValueAccess a (ElabType ty))
      od) state
    | ElementIndex loc ty element =>
        rule_return (ElementAccess ref i loc ty element id) state
    | StorageIndex ty key =>
        reference_rule ty (NavigateOperation ty ref (IndexNavigation i)) state
End

Definition rule_index_key_def:
  rule_index_key id key a vt state =
    case key of
      NONE => rule_at id (rule_coerce (UintT 256) a vt) state
    | SOME ty =>
        let (next, ss) = state in
        case convert_operand next (EncodedAs (mapping_key_type ty)) a vt of
          INL ((cs, _, i), n) => INL (i, n, ss ++ cs)
        | INR why => INR [(id, why)]
End

Definition index_access_def:
  index_access id index_id tid phase index =
    with2 phase index (λ((ss, ref, plan), next) ((si, a, vt), n).
      let key = index_key plan in
      let valid_key = case key of SOME ty => ¬is_fixed_point_type ty | NONE => T in
      require [(source_type_matches (index_type plan) tid, (id, "type annotation mismatch"));
               (valid_key, (id, "index by a fixed-point key"));
               (key ≠ NONE ∨ index_value_ok a vt, (index_id, "index of this type"))]
        (run_rule n (do
          rule_splice ss;
          rule_splice si;
          i <- rule_index_key index_id key a vt;
          emit_index id ref plan i
        od)))
End

Definition group_access_def:
  group_access id tid base =
    with1 base (λ((ss, access), next).
      require [(annotation_matches tid (access_type access), (id, "type annotation mismatch"))]
        base)
End

Definition push_access_def:
  push_access id root_id member tid base =
    with1 (location_access root_id base) (λ((ss, ref, ty), next).
      case pushed_element ty of
        NONE => INR [(id, "unsupported array member call")]
      | SOME element =>
          require [(member = "push", (id, "unsupported array member call"));
                   (source_type_matches element tid, (id, "type annotation mismatch"))]
            (run_rule next (do
              rule_splice ss;
              reference_rule element (ArrayPushOperation T ref)
            od)))
End

Datatype:
  array_call_schedule = ArrayPushAccess | ArrayPopCall | ArrayPushCall
                      | ArrayRefusedCall
End

Definition array_call_schedule_def:
  array_call_schedule member (args : src_expr list) (order : num list) =
    if member = "push" ∧ args = [] ∧ order = [] then ArrayPushAccess
    else if member = "pop" ∧ args = [] then ArrayPopCall
    else if member = "push" ∧ LENGTH args = 1 then ArrayPushCall
    else ArrayRefusedCall
End

Definition access_form_def:
  access_form e =
    case e of
      SrcIdentifier _ _ _ _ => T
    | SrcMemberAccess _ _ _ _ => T
    | SrcIndexAccess _ _ _ _ => T
    | SrcFunctionCall _ _ (SrcArrayMember _ member _ _) args order _ =>
        array_call_schedule member args order = ArrayPushAccess
    | SrcTupleExpression _ [SOME _] _ => T
    | _ => F
End

Definition assignment_snapshot_def:
  assignment_snapshot lhs r =
    with1 r (λ((ss, a, vt), n).
      run_rule n (do
        rule_splice ss;
        value <- if (case lhs of SrcIdentifier _ _ _ _ => T | _ => F)
                 then return a else rule_keep a vt;
        return (value, vt)
      od))
End

Definition assignment_def:
  assignment ctx id rhs_id op tid rhs lhs =
    with2 lhs rhs (λ((ls, target), n) ((sr, a, vt), next).
      let ty = destination_type target in
      if op = NONE then
        require [(copy_target_ok ctx.enums ctx.structs target, (id, "storage copy of this type"));
                 (annotation_matches tid (ElabType (assignment_result_type target)),
                  (id, "type annotation mismatch"))]
          (run_rule n (do
             rule_splice sr;
             rule_splice ls;
             (value, value_ty) <- rule_at rhs_id (assignment_value T target a vt);
             (* The reference-valued result re-reads the place. Only a memory
              * element has an address checked against mutable memory again. *)
             result <- if (case target of
                            ElementDestination _ _ _ => located_value_type ty
                          | _ => F)
                       then rule_read target else return value;
             return (result, ElabType value_ty)
           od))
      else
        case compound_operator op of
          NONE => INR [(id, "unsupported compound assignment")]
        | SOME aop =>
            require [(annotation_matches tid (ElabType ty), (id, "type annotation mismatch"))]
              (run_rule n (do
                rule_splice sr;
                rule_splice ls;
                value <- rule_at rhs_id (rule_coerce (right_operand_type aop ty) a vt);
                cur <- rule_read target;
                v <- rule_operation id ty ctx.mode aop [cur; value];
                rule_write target v;
                return (v, ElabType ty)
              od)))
End

Definition update_access_def:
  update_access ctx id tid op prefix lhs =
    with1 lhs (λ((ss, target), n).
      let ty = destination_type target in
      require [(annotation_matches tid (ElabType ty), (id, "type annotation mismatch"))]
        (run_rule n (do
          rule_splice ss;
          cur <- rule_read target;
          old <- if prefix then return cur else rule_keep cur (ElabType ty);
          v <- rule_operation id ty ctx.mode
                 (if op = SrcIncrement then AddOp else SubtractOp)
                 [cur; ConstantAtom (IntegerValue 1)];
          rule_write target v;
          return (if prefix then v else old, ElabType ty)
        od)))
End

Definition tuple_assignment_base_def:
  tuple_assignment_base r =
    with1 r (λ((ss, vs), n).
      let (saved, vs', next) = snapshot_values n vs in
      run_rule next (do
        rule_splice ss;
        rule_splice saved;
        return vs'
      od))
End

Definition capture_tuple_target_def:
  capture_tuple_target r =
    with1 r (λ((ss, target), n).
      run_rule n (do
        rule_splice ss;
        case target of
          ElementDestination ref index ty => do
            i <- rule_keep index (ElabType (UintT 256));
            return (TupleTarget NONE (ElementDestination ref i ty))
          od
        | _ =>
            if storage_copy_destination target then return (TupleTarget NONE target)
            else do
              id <- rule_capture target;
              return (TupleTarget (SOME id) target)
            od
      od))
End

Definition prepend_tuple_target_def:
  prepend_tuple_target target rest =
    with2 target rest (λ((ss, x), n1) ((rs, xs), n).
      run_rule n (do
        rule_splice ss;
        rule_splice rs;
        return (x :: xs)
      od))
End

Definition array_call_receiver_def:
  array_call_receiver id (order : num list) push r =
    with1 r (λ((ss, ref, ty), n).
      case pushed_element ty of
        NONE => INR [(id, "unsupported array member call")]
      | SOME element =>
          require [(order = [], (id, "unsupported array member call"))]
            (run_rule n (do
              rule_splice ss;
              array <- if push then rule_fresh (LocatedT StorageLoc ty) (ReadOperation ty ref)
                       else return ref;
              return (array, element)
            od)))
End

Definition array_pop_def:
  array_pop id tid r =
    with1 r (λ((ss, array, element), n).
      require [(tid = "t_tuple$__$", (id, "unsupported array member call"));
               (¬is_fixed_point_type element, (id, "store of a fixed-point value"))]
        (run_rule n (do
          rule_splice ss;
          id <- rule_reserve;
          rule_bind_at id (ProductType []) (ArrayPopOperation array);
          return (ConstantAtom (BoolValue F), ElabProduct [])
        od)))
End

Definition array_push_def:
  array_push ctx id arg_id tid r arg =
    with2 r arg (λ((ss, array, element), _) ((sa, a, vt), n).
      let target = ReferenceDestination (BoundAtom (AstId n)) element in
      require [(tid = "t_tuple$__$", (id, "type annotation mismatch"));
               (copy_target_ok ctx.enums ctx.structs target, (id, "storage copy of this type"))]
        (run_rule n (do
          rule_splice ss;
          rule_splice sa;
          x <- rule_reserve;
          rule_bind_at x (ReferenceType element) (ArrayPushOperation F array);
          rule_at arg_id (assignment_value F target a vt);
          return (ConstantAtom (BoolValue F), ElabProduct [])
        od)))
End

Definition refused_array_call_def:
  refused_array_call id receiver args =
    let refusal = with1 receiver
          (λ_. INR [(id, "unsupported array member call")] : unit elab_result) in
    with2 refusal args (λ_ _. INR [(id, "unsupported array member call")])
End

Definition nested_tuple_target_def:
  nested_tuple_target r =
    with1 r (λ((ss, xs), n). INL ((ss, TupleTargets xs), n))
End

(* Index the size equations once for the recursive calls and preconditions. *)
val elab_size_ss = boss_ss () &&
  [prim_recTheory.measure_thm, solidityImportTheory.src_expr_size_def,
   solidityImportTheory.src_stmt_size_def, listTheory.list_size_def,
   basicSizeTheory.option_size_def];

Definition elab_expr_def:
  (elab_expr ctx n expression =
    case expression of
      SrcIdentifier info _ x tid =>
        read_access info.node_id (elab_access ctx n expression)
    | SrcStaticFunction info r tid =>
        static_function ctx n info.node_id r tid
    | SrcAttachedFunction info receiver target =>
        attached_function ctx info.node_id target (elab_expr ctx n receiver)
    | SrcArrayLength info root_expr tid =>
        array_length info.node_id tid (elab_expr ctx n root_expr)
    | SrcLiteral info kind value tid =>
        literal_expression n info.node_id kind value tid
    | SrcMemberAccess info root_expr member_id tid =>
        read_access info.node_id (elab_access ctx n expression)
    | SrcIndexAccess info root_expr index tid =>
        read_access info.node_id (elab_access ctx n expression)
    | SrcIndexRangeAccess info base_expr start end_bound tid =>
        let base = slice_base ctx info.node_id tid (elab_expr ctx n base_expr) in
        let es = case (start, end_bound) of
                   (NONE, NONE) => []
                 | (SOME a, NONE) => [a]
                 | (NONE, SOME b) => [b]
                 | (SOME a, SOME b) => [a; b] in
        index_range_access info.node_id start end_bound es base
          (operand_values (elab_arg_values ctx (elab_after n base) es))
    | SrcUnaryOperation info op prefix e tid =>
        if op = SrcDelete then
          delete_access ctx info.node_id tid (target_access (expr_id e) (elab_base ctx n e))
        else if op = SrcIncrement ∨ op = SrcDecrement then
          update_access ctx info.node_id tid op prefix
            (target_access (expr_id e) (elab_base ctx n e))
        else unary_operation ctx info.node_id (expr_id e) op tid (elab_expr ctx n e)
    | SrcBinaryOperation info op l r common tid =>
        let left = binary_left (expr_id l) op tid (expr_assigns r)
                     (elab_expr ctx n l) in
        let right = binary_right (expr_id r) op tid
                     (elab_expr ctx (elab_after n left) r) in
        binary_operation ctx info.node_id (expr_id l) (expr_id r) op common tid
          left right
    | SrcAssignment info op lhs rhs tid =>
        if tuple_destination lhs then
          (case lhs of
             SrcTupleExpression linfo cs ltid =>
               let r = tuple_assignment_base (elab_values ctx n rhs) in
               let l = elab_destinations ctx (elab_after n r) cs in
               finish_tuple_assignment ctx info.node_id linfo.node_id op r l
           | _ => reject (info.node_id, "unsupported tuple assignment") (INL ()))
        else
          let r = assignment_snapshot lhs (elab_expr ctx n rhs) in
          let l = target_access (expr_id lhs) (elab_base ctx (elab_after n r) lhs) in
          assignment ctx info.node_id (expr_id rhs) op tid r l
    | SrcTupleExpression info [SOME e] tid =>
        read_access info.node_id (elab_access ctx n expression)
    | SrcTupleExpression info cs tid =>
        tuple_expression info.node_id cs (elab_components ctx n cs)
    | SrcArrayMember info _ receiver _ =>
        reject (info.node_id, "array member as a value") (elab_expr ctx n receiver)
    | SrcFunctionCall info through_value callee args order tid =>
        (* the other callees are not matched as patterns, which would copy
           their code into a clause per callee constructor *)
        if is_array_member callee then
          (case callee of
             SrcArrayMember _ member root_expr _ =>
               let schedule = array_call_schedule member args order in
               if schedule = ArrayPushAccess then
                 read_access info.node_id (elab_access ctx n expression)
               else
                 let base = location_access (expr_id root_expr) (elab_base ctx n root_expr) in
                 if schedule = ArrayPopCall then
                   array_pop info.node_id tid (array_call_receiver info.node_id order F base)
                 else
                   (case args of
                      [arg] =>
                        if schedule = ArrayPushCall then
                          let receiver = array_call_receiver info.node_id order T base in
                          array_push ctx info.node_id (expr_id arg) tid receiver
                            (elab_expr ctx (elab_after n receiver) arg)
                        else refused_array_call info.node_id base
                               (operand_values (elab_arg_values ctx n args))
                    | _ => refused_array_call info.node_id base
                             (operand_values (elab_arg_values ctx n args)))
           | _ => reject (info.node_id, "unsupported callee") (INL ()))
        else if IS_SOME (direct_callee ctx callee) then
          (let target = call_target ctx n expression in
           let operands =
             case target of
               INL ((_, _, params, _), _) => elab_args ctx n info.node_id
                 (early_call_arguments expression) order (values_of params) args
             | INR _ => unchecked_call_operands (elab_arg_values ctx n args) in
           named_call through_value target operands)
        else
          (let f = internal_function_callee ctx info.node_id (LENGTH args) order tid
                     (elab_expr ctx n callee) in
           let operands =
             case f of
               INL ((_, _, params, _), next) =>
                 elab_args ctx next info.node_id 0 [] (values_of params) args
             | INR _ => unchecked_call_operands (elab_arg_values ctx n args) in
           internal_function_call f operands)
    | SrcBaseCall info through_value _ args order _ =>
        let target = call_target ctx n expression in
        let operands =
          case target of
            INL ((_, _, params, _), _) =>
              elab_args ctx n info.node_id 0 order (values_of params) args
          | INR _ => unchecked_call_operands (elab_arg_values ctx n args) in
        named_call through_value target operands
    | SrcBuiltinCall info _ builtin condition message tid =>
        let operands = case (condition, message) of
                         (NONE, NONE) => []
                       | (SOME c, NONE) => [c]
                       | (NONE, SOME m) => [m]
                       | (SOME c, SOME m) => [c; m] in
        builtin_call ctx info.node_id builtin condition message tid
          (operand_values (elab_arg_values ctx n operands))
    | SrcRequireError info _ condition err args order tid =>
        require_error ctx info.node_id (expr_id condition) err args order tid
          (operand_values (elab_arg_values ctx n (condition :: args)))
    | SrcExternalCall info callee opts operands order tid =>
        external_call ctx info callee opts operands order tid
          (elab_args ctx n info.node_id (if callee.ext_bound then 2 else 0)
             (external_operand_order opts order)
             (external_operand_targets ctx.structs callee opts) operands)
    | SrcExternalFunctionCall info f opts operands tid =>
        let target = external_function_callee ctx info.node_id opts
                       (LENGTH operands) tid (elab_expr ctx n f) in
        let args =
          case target of
            INL ((_, _, _, _, params, _), next) =>
              elab_args ctx next info.node_id 0 []
                (encoded_as (REPLICATE (LENGTH opts) (UintT 256) ++ params)) operands
          | INR _ => unchecked_call_operands (elab_arg_values ctx n operands) in
        external_function_call opts target args
    | SrcCallOptions info f opts values =>
        let target = argument_snapshot (exprs_assign values) (elab_expr ctx n f) in
        call_options info.node_id opts target
          (operand_values (elab_arg_values ctx (elab_after n target) values))
    | SrcCreate info callee opts operands order tid =>
        let params = creation_params ctx info.node_id callee opts
                       (LENGTH operands) order tid in
        let args =
          case params of
            INL ps => elab_args ctx n info.node_id 0 order (creation_targets opts ps) operands
          | INR _ => unchecked_call_operands (elab_arg_values ctx n operands) in
        create_contract callee opts params args
    | SrcStructConstructor info id args order tid =>
        struct_constructor ctx info.node_id id args order tid
          (operand_values (elab_arg_values ctx n args))
    | SrcInlineArray info es tid =>
        let allocation = inline_array_start ctx n info.node_id tid (LENGTH es) in
        let elements =
          case allocation of
            INL ((_, a, element, _), next) =>
              elab_inline_elements ctx next a element 0 es
          | INR _ => unchecked_elements (elab_arg_values ctx n es) in
        inline_array allocation elements
    | SrcNew info tn e tid =>
        new_array ctx info.node_id (expr_id e) tn tid (elab_expr ctx n e)
    | SrcEnvironment info f tid => environment_expression n info.node_id f tid
    | SrcEnumValue info tn index tid =>
        enum_value ctx n info.node_id tn index tid
    | SrcConditional info c t f tid =>
        let condition = conditional_condition (expr_id c) (elab_expr ctx n c) in
        let t' = elab_expr ctx (elab_after n condition) t in
        let f' = elab_expr ctx (elab_after (elab_after n condition) t') f in
        conditional_expression ctx info.node_id (expr_id t) (expr_id f) tid
          condition t' f'
    | SrcBuiltinOperation info _ op args tid =>
        builtin_operation info.node_id args op tid (elab_arg_values ctx n args)
    | SrcModular info _ op args tid =>
        modular_operation info.node_id op args tid (elab_arg_values ctx n args)
    | SrcAbiEncode info _ form args tid =>
        abi_encode ctx info.node_id tid form args (elab_arg_values ctx n args)
    | SrcLowLevelCall info _ kind opts operands tid =>
        low_level_call info.node_id kind opts (expr_ids operands) tid
          (operand_values (elab_arg_values ctx n operands))
    | SrcAbiDecode info _ e tns tid =>
        abi_decode ctx info.node_id (expr_id e) tns tid (elab_expr ctx n e)
    | SrcTransfer info _ revert_on_failure target value tid =>
        let receiver = argument_snapshot (expr_assigns value) (elab_expr ctx n target) in
        transfer revert_on_failure info.node_id (expr_id value) tid receiver
          (elab_expr ctx (elab_after n receiver) value)
    | SrcSelector info bs receiver tid =>
        let r = case receiver of
                  NONE => INL (([], ()), n)
                | SOME e => discard_value (elab_expr ctx n e) in
        selector_expression info.node_id bs tid r
    | SrcContractCode info code tid => contract_code n info.node_id code tid
    | SrcExternalFunction info target selector tid =>
        external_function ctx info.node_id selector tid (elab_expr ctx n target)
    | SrcFunctionMember info member e tid =>
        function_member info.node_id member tid (elab_expr ctx n e)
    | SrcTypeMember info member tn tid =>
        type_member n info.node_id member tn tid
    | SrcTypeConversion info tn e tid =>
        type_conversion info.node_id (expr_id e) tn tid (elab_expr ctx n e)
    | SrcUnsupportedExpr info msg es =>
        reject (info.node_id, msg) (operand_values (elab_arg_values ctx n es))) ∧

  (* The early prefix is evaluated and converted one argument at a time: the
   * arguments forming the callee, or all of a base constructor's. Remaining
   * arguments are all evaluated before conversion, in source order, then
   * arranged in parameter order. Both schedules use assignment's coerce. *)
  (elab_args ctx n (id : num) early order tys es =
    if early = 0 then
      convert_arguments id order tys (expr_ids es) (elab_arg_values ctx n es)
    else
      case es of
        [] => INR [(id, "call with too few arguments")]
      | e :: rest =>
        case tys of
          [] =>
            reject (id, "call with too many arguments") (operand_values (elab_arg_values ctx n es))
        | ty :: ts =>
          case call_argument_suffix_order order of
            NONE =>
              reject (id, "argument order") (operand_values (elab_arg_values ctx n es))
          | SOME remaining =>
              let head = early_argument (expr_id e) ty (exprs_assign rest)
                           (elab_expr ctx n e) in
              prepend_argument head
                (elab_args ctx (elab_after n head) id (early - 1) remaining ts rest)) ∧
  (* A consumer takes the immediate children of a tuple, or a single value. *)
  (elab_values ctx n e = expand_values (elab_expr ctx n e)) ∧
  (elab_components ctx n [] = INL (([], []), n)) ∧
  (elab_components ctx n (SOME e :: cs) =
    let head = component_value (components_assign cs) (elab_expr ctx n e) in
    prepend_component head (elab_components ctx (elab_after n head) cs)) ∧

  (elab_components ctx n (NONE :: cs) = elab_components ctx n cs) ∧
  (elab_access ctx n e =
    case e of
      SrcIdentifier info _ x tid =>
        identifier_access ctx n info.node_id x tid
    | SrcMemberAccess info root member tid =>
        member_access ctx info.node_id (expr_id root) member tid
          (elab_base ctx n root)
    | SrcIndexAccess info root index tid =>
        let phase = index_base info.node_id (expr_id root) (elab_base ctx n root) in
        let i = elab_expr ctx (elab_after n phase) index in
        index_access info.node_id (expr_id index) tid phase i
    | SrcFunctionCall info _ (SrcArrayMember _ member root _) [] [] tid =>
        push_access info.node_id (expr_id root) member tid (elab_base ctx n root)
    | SrcTupleExpression info [SOME e'] tid =>
        group_access info.node_id tid (elab_base ctx n e')
    | _ => INR [(expr_id e, "unsupported expression as a storage location")]) ∧
  (* Each operand's outcome, in source order: its value, or the blockers of
   * its elaboration. The statements are those of the operands that
   * elaborate, for a node to use when all of them do. *)
  (elab_arg_values ctx n [] = (([], []), n)) ∧
  (elab_arg_values ctx n (e :: es) =
    let head = argument_snapshot (exprs_assign es) (elab_expr ctx n e) in
    prepend_elab_arg head (elab_arg_values ctx (elab_after n head) es)) ∧
  (elab_destinations ctx n [] = INL (([], []), n)) ∧
  (elab_destinations ctx n (NONE :: cs) =
    prepend_tuple_target (INL (([], TupleHole), n)) (elab_destinations ctx n cs)) ∧
  (elab_destinations ctx n (SOME e :: cs) =
    if tuple_destination e then
      (case e of
         SrcTupleExpression _ [SOME e'] _ => elab_destinations ctx n (SOME e' :: cs)
       | SrcTupleExpression _ ds _ =>
           let r = nested_tuple_target (elab_destinations ctx n ds) in
           prepend_tuple_target r (elab_destinations ctx (elab_after n r) cs)
       | _ => INR [(expr_id e, "unsupported tuple assignment")])
    else
      let r = capture_tuple_target (target_access (expr_id e)
                (elab_base ctx n e)) in
      prepend_tuple_target r (elab_destinations ctx (elab_after n r) cs)) ∧
  (* Each element of an inline array evaluated, converted to the element
   * type and written to element i of the memory array a before the next. *)
  (elab_inline_elements ctx n a element (i : num) [] = INL (([], ()), n)) ∧
  (elab_inline_elements ctx n a element i (e :: es) =
    let head = inline_element (expr_id e) a element i (elab_expr ctx n e) in
    prepend_effects head
      (elab_inline_elements ctx (elab_after n head) a element (i + 1) es)) ∧

  (elab_base ctx n e =
    if access_form e then elab_access ctx n e
    else value_access (elab_expr ctx n e))
Termination
  qexists_tac ‘measure (λx. case x of
     INL (ctx, n, e) => 4 * src_expr_size e + 2
   | INR (INL (ctx, n, id, early, order, tys, es)) => 4 * list_size src_expr_size es + 1
   | INR (INR (INL (ctx, n, e))) => 4 * src_expr_size e + 3
   | INR (INR (INR (INL (ctx, n, cs)))) => 4 * list_size (option_size src_expr_size) cs
   | INR (INR (INR (INR (INL (ctx, n, e))))) => 4 * src_expr_size e + 1
   | INR (INR (INR (INR (INR (INL (ctx, n, es)))))) => 4 * list_size src_expr_size es
   | INR (INR (INR (INR (INR (INR (INL (ctx, n, cs))))))) => 4 * list_size (option_size src_expr_size) cs + 3
   | INR (INR (INR (INR (INR (INR (INR (INL (ctx, n, a, element, i, es)))))))) => 4 * list_size src_expr_size es + 2
   | INR (INR (INR (INR (INR (INR (INR (INR ((ctx, n, e))))))))) => 4 * src_expr_size e + 3)’ >>
  conj_tac >- simp[prim_recTheory.WF_measure] >>
  (* FIRST keeps substitution and simplification local to each call.
   * Only the equations naming the source nodes matter for the size proof. *)
  rpt conj_tac >>
  FIRST [rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
         rpt (pop_assum kall_tac) >>
         SIMP_TAC elab_size_ss [] >>
         rpt (BasicProvers.PURE_TOP_CASE_TAC >> ASM_SIMP_TAC elab_size_ss [])]
End

(* A boolean condition. *)
Definition elab_condition_def:
  (elab_condition ctx n NONE = INL (([], ConstantAtom (BoolValue T)), n)) ∧
  (elab_condition ctx n (SOME c) = conditional_condition (expr_id c) (elab_expr ctx n c))
End

Definition statement_context_def:
  statement_context fallback r =
    case r of INL ((_, ctx), _) => ctx | INR _ => fallback
End

Definition prepend_statement_def:
  prepend_statement head tail =
    with2 head tail (λ((ss, _), _) ((ts, ctx), n).
      run_rule n (do
        rule_splice ss;
        rule_splice ts;
        return ctx
      od))
End

Definition statement_scope_def:
  statement_scope ctx r =
    with1 r (λ((ss, _), n). INL ((ss, ctx), n))
End

Definition expression_statement_def:
  expression_statement ctx r =
    with1 r (λ((ss, _, _), n). INL ((ss, ctx), n))
End

(* A declaration statement lists its declarations' ids as assignments, and
 * declares its locals in the current scope; the locals are visible after the
 * statement only. *)
Definition declaration_ok_def:
  declaration_ok ctx assigned decls ⇔
    decls ≠ [] ∧
    assigned = MAP (OPTION_MAP (λ(v : src_variable). v.var_info.node_id)) decls ∧
    EVERY (λd. case d of NONE => T | SOME v => v.var_scope = ctx.scope) decls ∧
    EVERY (λd. case OPTION_BIND d variable_type of
                 SOME ty => memory_binding_ok ctx.enums ctx.structs ty
               | NONE => T) decls
End

(* The variables of a declaration statement, defined from its values, which
 * are converted to the declared types; holes discard their values.
 *)
Definition declare_value_def:
  declare_value ctx n v a vt =
    case variable_type v of
      NONE => INR (variable_blockers "unsupported variable type" v)
    | SOME ty => run_rule n (do
        value <- rule_at v.var_info.node_id (rule_coerce ty a vt);
        rule_bind_at v.var_info.node_id (SingleType ty) (ConvertOperation ty value);
        return (ctx with variables := (v.var_info.node_id, ty) :: ctx.variables)
      od)
End

Definition declare_values_def:
  (declare_values ctx n (id : num) [] [] = INL (([], ctx), n)) ∧
  (declare_values ctx n id (NONE :: ds) (_ :: vs) = declare_values ctx n id ds vs) ∧
  (declare_values ctx n id (SOME v :: ds) ((a, vt) :: vs) =
    let head = declare_value ctx n v a vt in
    let tail = declare_values (statement_context ctx head) (elab_after n head) id ds vs in
    prepend_statement head tail) ∧
  (declare_values ctx n id _ _ = INR [(id, "declaration count differs from values")])
End

Definition return_atoms_def:
  (return_atoms [] = []) ∧
  (return_atoms ((x, _) :: rs) = BoundAtom (AstId x) :: return_atoms rs)
End

Definition rule_flag_def:
  rule_flag = do
    id <- rule_reserve;
    rule_bind_at id (SingleType BoolT) (ConvertOperation BoolT (ConstantAtom (BoolValue T)));
    return id
  od
End

(* Events: topic 0, the parameter types, and the arguments of EmitStmt. *)
Definition event_topic_def:
  event_topic (e : src_event) =
    if e.event_anonymous then NONE
    else SOME (word_of_bytes T (0w : bytes32) e.event_selector)
End

Definition event_parameter_def:
  event_parameter ((v : src_variable), (indexed : bool)) =
    OPTION_MAP (λty. (ty, indexed)) (event_variable_type v)
End

Definition emit_arguments_def:
  (emit_arguments ((ty, indexed) :: ps) (a :: as) =
    (ty, indexed, a) :: emit_arguments ps as) ∧
  (emit_arguments _ _ = [])
End

Definition return_write_def:
  return_write n x ty a = run_rule n (rule_write (LocalDestination x ty) a)
End

Definition return_writes_def:
  (return_writes n ((x, ty) :: rs) (a :: vs) =
    let head = return_write n x ty a in
    prepend_effects head (return_writes (elab_after n head) rs vs)) ∧
  (return_writes n _ _ = INL (([], ()), n))
End

Definition rule_components_def:
  rule_components r types (n, ss) =
    let (cs, values, next) = tuple_components n r 0 types in
    INL (values, next, ss ++ cs)
End

Definition rule_product_def:
  rule_product ty op = do
    id <- rule_reserve;
    rule_bind_at id ty op;
    return (BoundAtom (AstId id))
  od
End

Definition placeholder_call_def:
  placeholder_call ctx n next ps =
    let rets = ctx.returns in
    with1 (run_rule n (do
      r <- rule_product (call_result_type (MAP SND rets))
             (InternalCallOperation (AstId next) (return_atoms ps));
      case rets of [(_, ty)] => return [(r, ElabType ty)]
                 | _ => rule_components r (MAP SND rets)
    od)) (λ((ss, values), stop).
      prepend_statement (INL ((ss, ctx), stop))
        (statement_scope ctx (return_writes stop rets (MAP FST values))))
End

Definition calldata_slice_def:
  calldata_slice ctx x ⇔
    case ALOOKUP ctx.variables x of
      SOME (LocatedT CalldataLoc ty) => calldata_slice_type ty
    | _ => F
End

Definition storage_pointer_def:
  storage_pointer ctx x ⇔
    case ALOOKUP ctx.variables x of
      SOME (LocatedT StorageLoc _) => T
    | _ => F
End

(* Statements; lists return the context after their declarations. Nested
 * blocks are spliced into the enclosing list: ids are unique, so the core
 * scopes need not mirror the source blocks.
 *)
(* A local keeps its declared type, one of the value types the block can read
 * and write as a word, or a memory byte sequence or array of value types,
 * which the block reads as its address. A constant of value type is read
 * before the block, as an expression reads it. x.slot and x.offset name a
 * state variable's location, or that of the reference a storage pointer
 * local holds; x.offset and x.length of a calldata byte sequence or dynamic
 * array, and the plain name of a calldata static array, name the calldata
 * the reference covers.
 *)
(* The declarations assembly_value_type reads: the enums. The importer gives
 * a user-defined value type's values their underlying type. *)
Definition elab_enum_environment_def:
  elab_enum_environment ctx =
    <| procedures := []; state_variables := []; immutables := [];
       struct_layouts := [];
       function_ids := []; creation_function_ids := []; type_declarations :=
         MAP (λ(id, members). (AstId id, EnumDeclaration members)) ctx.enums |>
End

Definition elab_assembly_function_member_def:
  elab_assembly_function_member ctx n id x member =
    case ALOOKUP ctx.variables x of
      SOME (FunctionT ExternalFn _ _ _) =>
        INL (([], case member of FunctionAddress => AssemblyFunctionAddress (AstId x)
                    | FunctionSelector => AssemblyFunctionSelector (AstId x)), n)
    | _ => unknown_reference ctx id "assembly component requires a local external function" x
End

Definition elab_assembly_reference_def:
  (elab_assembly_reference ctx n (id : num) (SrcAssemblyValue x) =
    case ALOOKUP ctx.variables x of
      SOME ty =>
        if assembly_value_type (elab_enum_environment ctx) ty then
          INL (([], AssemblyLocal (AstId x) ty), n)
        else
          (case ty of
             LocatedT MemoryLoc t =>
               if located_object_shape MemoryLoc t
               then INL (([], AssemblyMemory (AstId x) t), n)
               else INR [(id, "assembly reference of this type")]
           | LocatedT CalldataLoc t =>
               if located_object_shape CalldataLoc t ∧ ¬calldata_slice_type t then
                 INL (([], AssemblyCalldataOffset (AstId x)), n)
               else INR [(id, "assembly reference of this type")]
           | _ => INR [(id, "assembly reference of this type")])
    | NONE =>
      case ALOOKUP ctx.constants x of
        SOME (RefusedConstant bs) => INR bs
      | SOME (LiveConstant ty w) =>
          if assembly_value_type (elab_enum_environment ctx) ty then
            let p = if ctx.mode = CheckedArithmetic then x else w in
            run_rule n (do
              a <- rule_fresh ty (InternalCallOperation (AstId p) []);
              return (AssemblyConstant a ty)
            od)
          else INR [(id, "assembly reference of this type")]
      | NONE => unknown_reference ctx id "unsupported assembly reference" x) ∧
  (elab_assembly_reference ctx n id (SrcAssemblySlot x) =
    if IS_SOME (ALOOKUP ctx.locations x) then INL (([], AssemblySlot (AstId x)), n)
    else if storage_pointer ctx x then INL (([], AssemblyPointerSlot (AstId x)), n)
    else unknown_reference ctx id "unsupported assembly reference" x) ∧
  (elab_assembly_reference ctx n id (SrcAssemblyOffset x) =
    if IS_SOME (ALOOKUP ctx.locations x) then INL (([], AssemblyOffset (AstId x)), n)
    else if storage_pointer ctx x then INL (([], AssemblyPointerOffset (AstId x)), n)
    else if calldata_slice ctx x then INL (([], AssemblyCalldataOffset (AstId x)), n)
    else unknown_reference ctx id "unsupported assembly reference" x) ∧
  (elab_assembly_reference ctx n id (SrcAssemblyLength x) =
    if calldata_slice ctx x then INL (([], AssemblyCalldataLength (AstId x)), n)
    else unknown_reference ctx id "unsupported assembly reference" x) ∧
  (elab_assembly_reference ctx n id (SrcAssemblyFunctionAddress x) =
    elab_assembly_function_member ctx n id x FunctionAddress) ∧
  (elab_assembly_reference ctx n id (SrcAssemblyFunctionSelector x) =
    elab_assembly_function_member ctx n id x FunctionSelector)
End

Definition prepend_assembly_reference_def:
  prepend_assembly_reference name head tail =
    with2 head tail (λ((ss, r), _) ((ts, rs), n).
      run_rule n (do
        rule_splice ss;
        rule_splice ts;
        return ((name, r) :: rs)
      od))
End

Definition elab_assembly_references_def:
  (elab_assembly_references ctx n (id : num) [] = INL (([], []), n)) ∧
  (elab_assembly_references ctx n id ((name, r) :: refs) =
    let head = elab_assembly_reference ctx n id r in
    let tail = elab_assembly_references ctx (elab_after n head) id refs in
    prepend_assembly_reference name head tail)
End

(* A call operation caught: it binds the success flag, the results and the
 * raw revert data instead of forwarding a failure. *)
Definition caught_operation_def:
  caught_operation op =
    case op of
      ExternalCallOperation kind selector params rets target value gas args =>
        SOME (ProductType (MAP SingleType (BoolT :: rets) ++ [RevertDataType]),
              TryExternalCallOperation kind selector params rets target value gas
                args)
    | CreateContractOperation code params value salt args =>
        SOME (ProductType [SingleType BoolT; SingleType (AddressT NonpayableAddress);
                           RevertDataType],
              TryCreateContractOperation code params value salt args)
    | _ => NONE
End

(* The call r elaborates, caught: its value is defined by its last statement,
 * whose call operation is caught. *)
Definition caught_call_def:
  caught_call id r =
    with1 r (λ((ss, a, vt), n).
      case REVERSE ss of
        DefineStmt x _ op :: rest =>
          (case caught_operation op of
             SOME (ty, caught) =>
               require [(a = BoundAtom x, (id, "unsupported try statement"))]
                 (run_rule n (do
                   rule_splice (REVERSE rest);
                   rule_splice [DefineStmt x ty caught];
                   return (a, vt)
                 od))
           | NONE => INR [(id, "unsupported try statement")])
      | _ => INR [(id, "unsupported try statement")])
End

(* The caught operation of a try statement: an external call, through a
 * declaration or a function value, or a creation, elaborated as it is
 * outside a try and caught. Kept out of elab_stmt, whose termination proof
 * the case split on the call's form would multiply. *)
Definition try_operation_def:
  try_operation ctx n id call =
    case call of
      SrcExternalCall _ _ _ _ _ _ => caught_call id (elab_expr ctx n call)
    | SrcExternalFunctionCall _ _ _ _ _ => caught_call id (elab_expr ctx n call)
    | SrcCreate _ _ _ _ _ _ => caught_call id (elab_expr ctx n call)
    | _ => INR [(id, "unsupported try statement")]
End

(* The results of a call, from the type of its value. *)
Definition call_types_def:
  (call_types (ElabType ty) = SOME [ty]) ∧
  (call_types (ElabProduct tys) = SOME tys) ∧
  (call_types _ = NONE)
End

(* A caught call's success flag, results and raw revert data, projected from
 * its result r, of value type vt, after its statements ss. All callee returns
 * are decoded even when the success clause binds none of them. *)
Definition handler_blockers_def:
  handler_blockers fallback ps =
    case variables_blockers (MAP SOME ps) of [] => [fallback] | bs => bs
End

Definition try_call_def:
  try_call id ok ps body call =
    with1 call (λ((ss, r, vt), n).
      case (call_types vt, all_some (MAP (scoped_variable ok) ps)) of
        (SOME rets, SOME locals) =>
          require [((ps = [] ∨ rets = MAP SND locals) ∧ ¬is_declaration body,
                    (id, "unsupported try statement"))]
            (let types = BoolT :: rets in
             let (xs, values, next) = tuple_components n r 0 types in
             case values of
               (condition, _) :: rest =>
                 run_rule next (do
                   rule_splice ss;
                   rule_splice xs;
                   failure <- rule_reserve;
                   rule_bind_at failure RevertDataType
                     (TupleComponentOperation (LENGTH types) r);
                   return (condition, (if ps = [] then [] else rest), BoundAtom (AstId failure))
                 od)
             | [] => INR [(id, "unsupported try statement")])
      | _ => INR (handler_blockers (id, "unsupported try statement") ps))
End

(* The bindings supplied to one handler. A bare catch neither decodes nor
 * materializes the raw failure data. *)
Definition catch_binding_def:
  catch_binding write_selector n (info : node_info) kind ps failure =
    case all_some (MAP (scoped_variable info.node_id) ps) of
      NONE => INR (handler_blockers (info.node_id, "unsupported catch parameters") ps)
    | SOME locals =>
        if kind = GenericCatch ∧ ps = [] then INL (([], NONE, []), n)
        else require [(MAP SND locals = [catch_parameter_type kind],
                       (info.node_id, "unsupported catch parameters"))]
          (run_rule n (if kind = GenericCatch then do
            ty <<- LocatedT MemoryLoc BytesT;
            a <- rule_fresh ty (MaterializeRevertDataOperation failure);
            return (NONE, [(a, ElabType ty)])
          od else do
            types <<- [BoolT; catch_parameter_type kind];
            r <- rule_product (ProductType (MAP SingleType types))
                   (TryDecodeErrorOperation kind write_selector failure);
            values <- rule_components r types;
            case values of
              [(condition, _); value] => return (SOME condition, [value])
            | _ => rule_fail [(info.node_id, "unsupported catch parameters")]
          od))
End

(* The context after a declaration statement that failed: its variables of a
 * supported type are bound, and the others are bad, so that the statements
 * after it report only their own blockers. *)
Definition bind_failed_def:
  (bind_failed ctx [] = ctx) ∧
  (bind_failed ctx (NONE :: ds) = bind_failed ctx ds) ∧
  (bind_failed ctx (SOME (v : src_variable) :: ds) =
    bind_failed
      (case variable_type v of
         SOME ty => ctx with variables := (v.var_info.node_id, ty) :: ctx.variables
       | NONE => ctx with bad_ids := v.var_info.node_id :: ctx.bad_ids) ds)
End

Definition after_failure_def:
  after_failure ctx st =
    case st of
      SrcVariableDeclarationStatement _ _ decls _ => bind_failed ctx decls
    | _ => ctx
End

Definition handler_context_def:
  handler_context ctx ps phase =
    case phase of
      INL ((_, scope, _), _) => scope
    | INR _ => bind_failed ctx (MAP SOME ps)
End

Definition try_success_def:
  try_success ctx id ps r =
    with1 r (λ((ss, condition, values, failure), n).
      case declare_values ctx n id
             (MAP (λv. if v.var_name = "" then NONE else SOME v) ps) values of
        INR bs => INR bs
      | INL ((ds, scope), next) =>
          INL ((ss, scope, (condition, failure, ds)), next))
End

Definition try_failure_data_def:
  try_failure_data r =
    case r of
      INL ((_, _, (_, data, _)), _) => data
    | INR _ => ConstantAtom (BytesValue [])
End

Definition try_statement_def:
  try_statement ctx prep body handlers =
    with3 prep body handlers
      (λ((cs, scope, (condition, failure, ds)), _) ((bs, _), _) ((hs, _), n).
        run_rule n (do
          rule_splice cs;
          rule_splice [IfStmt condition (ds ++ bs) hs];
          return ctx
        od))
End

Definition catch_parameters_def:
  catch_parameters ctx n failure write_selector info kind ps =
    with1 (catch_binding write_selector n info kind ps failure) (λ((pre, condition, values), next).
      with1 (declare_values ctx next info.node_id (MAP SOME ps) values)
        (λ((ds, scope), stop). INL ((pre, scope, (condition, ds)), stop)))
End

Definition catch_clause_def:
  catch_clause ctx prep body rest =
    with3 prep body rest
      (λ((pre, scope, (condition, ds)), _) ((bs, _), _) ((tail, _), n).
        run_rule n (do
          rule_splice pre;
          rule_splice (case condition of
                         NONE => ds ++ bs
                       | SOME c => [IfStmt c (ds ++ bs) tail]);
          return ctx
        od))
End

Definition default_declaration_def:
  default_declaration ctx n id assigned decls =
    case decls of
      [SOME v] =>
        (case variable_type v of
           NONE => INR (variable_blockers "unsupported variable type" v)
         | SOME ty =>
             require [(declaration_ok ctx assigned decls, (id, "unsupported declaration"))]
               (case default_operation ty of
                  NONE => INR [(v.var_info.node_id, "local of this type without a value")]
                | SOME op => run_rule n (do
                    rule_bind_at v.var_info.node_id (SingleType ty) op;
                    return (ctx with variables := (v.var_info.node_id, ty) :: ctx.variables)
                  od)))
    | _ => INR [(id, "declaration without a value")]
End

Definition declaration_statement_def:
  declaration_statement ctx id assigned decls r =
    let types = case variables_blockers decls of [] => INL () | bs => INR bs in
    with2 r types (λ((ss, vs), n) ignored.
      require [(declaration_ok ctx assigned decls, (id, "unsupported declaration"))]
        (prepend_statement (INL ((ss, ctx), n)) (declare_values ctx n id decls vs)))
End

Definition optional_after_failure_def:
  optional_after_failure ctx st =
    case st of NONE => ctx | SOME st => after_failure ctx st
End

Definition if_statement_def:
  if_statement ctx id t e condition th el =
    with3 condition th el (λ((cs, a), _) ((ts, _), _) ((es, _), n).
      require [(¬(is_declaration t ∨ (case e of NONE => F | SOME e => is_declaration e)),
                (id, "declaration as a body"))]
        (run_rule n (do
          rule_splice cs;
          rule_splice [IfStmt a ts es];
          return ctx
        od)))
End

Definition while_statement_def:
  while_statement ctx id first bd condition body =
    let parts = if first then with2 body condition (λb c. INL (c, b, SND c))
                         else with2 condition body (λc b. INL (c, b, SND b)) in
    with1 parts (λ(((cs, a), _), ((bs, _), _), n).
      require [(¬is_declaration bd, (id, "declaration as a body"))]
        (run_rule n (do
          if first then do
            flag <- rule_flag;
            result <- rule_flag;
            update <- rule_reserve;
            clear <- rule_reserve;
            rule_splice [WhileStmt
              ([IfStmt (BoundAtom (AstId flag)) [] (cs ++ assign_local update result BoolT a)] ++
               assign_local clear flag BoolT (ConstantAtom (BoolValue F)))
              (BoundAtom (AstId result)) bs]
          od else rule_splice [WhileStmt cs a bs];
          return ctx
        od)))
End

Definition valid_for_part_def:
  valid_for_part allow_declaration st =
    case st of
      NONE => T
    | SOME (SrcVariableDeclarationStatement _ _ _ _) => allow_declaration
    | SOME (SrcExpressionStatement _ _) => T
    | _ => F
End

Definition for_statement_def:
  for_statement ctx id ini nx bd init condition next body =
    let parts = with3 init condition next (λi c x. INL (i, c, x)) in
    with2 parts body (λ(((is, _), _), ((cs, a), _), ((ns, _), _)) ((bs, _), n).
      require [(valid_for_part T ini ∧ valid_for_part F nx ∧ ¬is_declaration bd,
                (id, "unsupported for statement"))]
        (run_rule n (do
          rule_splice is;
          flag <- rule_flag;
          clear <- rule_reserve;
          rule_splice [WhileStmt
            ([IfStmt (BoundAtom (AstId flag)) [] ns] ++
             assign_local clear flag BoolT (ConstantAtom (BoolValue F)) ++ cs) a bs];
          return ctx
        od)))
End

Definition placeholder_statement_def:
  placeholder_statement ctx n id =
    case ctx.placeholder of
      NONE => INR [(id, "placeholder outside a modifier")]
    | SOME (next, ps) =>
        placeholder_call ctx n next ps
End

Definition loop_control_def:
  loop_control ctx n id st =
    require [(ctx.in_loop, (id, if st = BreakStmt then "break outside a loop"
                                else "continue outside a loop"))]
      (INL (([st], ctx), n))
End

Definition return_statement_def:
  return_statement ctx n id returns_id =
    require [(returns_id = ctx.returns_id, (id, "return of another function"))]
      (INL (([ReturnStmt (return_atoms ctx.returns)], ctx), n))
End

Definition return_values_def:
  return_values ctx id returns_id e r =
    with1 r (λ((ss, vs), n).
      require [(returns_id = ctx.returns_id, (id, "return of another function"))]
        (case convert_operands n (expr_id e) (return_ids e (LENGTH vs))
                (values_of (MAP SND ctx.returns)) (MAP INL vs) of
           INL (cs, _, atoms, next) => run_rule next (do
             rule_splice ss;
             rule_splice cs;
             rule_splice [ReturnStmt atoms];
             return ctx
           od)
         | INR bs => INR (if MEM ctx.returns_id ctx.bad_ids then [] else bs)))
End

Definition event_arguments_def:
  event_arguments ctx id ev order count =
    case ALOOKUP ctx.events ev of
      NONE => INR [(id, "unknown event")]
    | SOME e =>
        require [(count = LENGTH e.event_parameters ∧ argument_order_ok order count,
                  (id, "emit does not match the event"))]
          (case all_some (MAP event_parameter e.event_parameters) of
             NONE => INR [(id, "unsupported event parameter type")]
           | SOME ps =>
               require [(EVERY (abi_binding_ok ctx.enums ctx.structs o FST) ps,
                         (id, "unsupported event parameter type"))] (INL (e, ps)))
End

Definition emit_statement_def:
  emit_statement ctx id ev ids order args =
    with2 (event_arguments ctx id ev order (LENGTH ids)) (operand_values args)
      (λ(e, ps) ((ss, vs0), n).
        case (arrange order vs0, arrange order ids) of
          (SOME vs, SOME ids) =>
            (case convert_operands n id ids (encoded_as (MAP FST ps)) (MAP INL vs) of
               INR bs => INR bs
             | INL (cs, _, atoms, next) => run_rule next (do
                 rule_splice ss;
                 rule_splice cs;
                 rule_splice [EmitStmt (event_topic e) (emit_arguments ps atoms)];
                 return ctx
               od))
        | _ => INR [(id, "argument order")])
End

Definition revert_statement_def:
  revert_statement ctx id err ids order args =
    let types = with1 (error_argument_types err) (λparams.
          require [(revert_shape ctx.enums ctx.structs err.error_selector params order (LENGTH ids),
                    (id, "revert does not match the error"))] (INL params)) in
    with2 types (operand_values args) (λparams ((ss, vs), n).
      case revert_arguments ctx.enums ctx.structs n id err.error_selector params order ids vs of
        INR bs => INR bs
      | INL (cs, failure, next) => run_rule next (do
          rule_splice ss;
          rule_splice cs;
          rule_splice [failure];
          return ctx
        od))
End

Definition assembly_statement_def:
  assembly_statement ctx id code refs r =
    let shape = require
          [(assembly_stmts_ok assembly_unsupported code, (id, "unsupported assembly instruction"));
           (assembly_gas_ok code, (id, "unsupported assembly gas or return data use"));
           (ALL_DISTINCT (MAP FST refs), (id, "repeated assembly reference"))] (INL ()) in
    with2 shape r (λignored ((ss, rs), n).
      run_rule n (do
        rule_splice ss;
        rule_splice [AssemblyStmt code rs];
        return ctx
      od))
End

Definition unsupported_statement_def:
  unsupported_statement id msg expressions statements =
    with3 (INR [(id, msg)] : unit + (num # string) list) expressions statements
      (λ_ _ _. INR [(id, msg)])
End

Definition elab_stmts_def:
  (elab_stmts ctx n [] = INL (([], ctx), n)) ∧
  (elab_stmts ctx n (st :: ss) =
    let head = elab_stmt ctx n st in
    let tail = elab_stmts (statement_context (after_failure ctx st) head)
                (elab_after n head) ss in
    prepend_statement head tail) ∧
  (elab_stmt ctx n (SrcBlock info ss) =
    statement_scope ctx (elab_stmts (ctx with scope := info.node_id) n ss)) ∧
  (elab_stmt ctx n (SrcUncheckedBlock info ss) =
    statement_scope ctx (elab_stmts (ctx with <| mode := UncheckedArithmetic;
                                                scope := info.node_id |>) n ss)) ∧
  (elab_stmt ctx n (SrcExpressionStatement _ e) =
    expression_statement ctx (elab_expr ctx n e)) ∧
  (elab_stmt ctx n (SrcTryStatement info call ok ps body handlers) =
    let call = try_operation ctx n info.node_id call in
    let prep = try_success ctx info.node_id ps (try_call info.node_id ok.node_id ps body call) in
    let success = elab_stmt (handler_context ctx ps prep) (elab_after n prep) body in
    let catches = elab_catches ctx (elab_after (elab_after n prep) success)
                    (try_failure_data prep) T handlers in
    try_statement ctx prep success catches) ∧
  (elab_stmt ctx n (SrcVariableDeclarationStatement info assigned decls NONE) =
    default_declaration ctx n info.node_id assigned decls) ∧
  (elab_stmt ctx n (SrcVariableDeclarationStatement info assigned decls (SOME e)) =
    declaration_statement ctx info.node_id assigned decls (elab_values ctx n e)) ∧
  (elab_stmt ctx n (SrcIfStatement info c t e) =
    let cond = elab_condition ctx n (SOME c) in
    let th = elab_stmt ctx (elab_after n cond) t in
    let el = elab_for_init ctx (elab_after (elab_after n cond) th) e in
    if_statement ctx info.node_id t e cond th el) ∧
  (elab_stmt ctx n (SrcWhileStatement info c bd) =
    let cond = elab_condition ctx n (SOME c) in
    let body = elab_stmt (ctx with in_loop := T) (elab_after n cond) bd in
    while_statement ctx info.node_id F bd cond body) ∧
  (elab_stmt ctx n (SrcDoWhileStatement info bd c) =
    let body = elab_stmt (ctx with in_loop := T) n bd in
    let cond = elab_condition ctx (elab_after n body) (SOME c) in
    while_statement ctx info.node_id T bd cond body) ∧
  (elab_stmt ctx n (SrcForStatement info ini c nx bd) =
    let scope = ctx with scope := info.node_id in
    let init = elab_for_init scope n ini in
    let scope = statement_context (optional_after_failure scope ini) init in
    let ni = elab_after n init in
    let cond = elab_condition scope ni c in
    let nc = elab_after ni cond in
    let next = elab_for_init scope nc nx in
    let body = elab_stmt (scope with in_loop := T) (elab_after nc next) bd in
    for_statement ctx info.node_id ini nx bd init cond next body) ∧
  (elab_stmt ctx n (SrcPlaceholder info) = placeholder_statement ctx n info.node_id) ∧
  (elab_stmt ctx n (SrcBreak info) = loop_control ctx n info.node_id BreakStmt) ∧
  (elab_stmt ctx n (SrcContinue info) = loop_control ctx n info.node_id ContinueStmt) ∧
  (elab_stmt ctx n (SrcReturn info returns_id NONE) =
    return_statement ctx n info.node_id returns_id) ∧
  (elab_stmt ctx n (SrcReturn info returns_id (SOME e)) =
    return_values ctx info.node_id returns_id e (elab_values ctx n e)) ∧
  (elab_stmt ctx n (SrcEmit info ev args order) =
    emit_statement ctx info.node_id ev (expr_ids args) order (elab_arg_values ctx n args)) ∧
  (elab_stmt ctx n (SrcRevertError info err args order) =
    revert_statement ctx info.node_id err (expr_ids args) order (elab_arg_values ctx n args)) ∧
  (elab_stmt ctx n (SrcInlineAssembly info code refs) =
    assembly_statement ctx info.node_id code refs (elab_assembly_references ctx n info.node_id refs)) ∧
  (elab_stmt ctx n (SrcUnsupportedStmt info msg es ss) =
    let expressions = operand_values (elab_arg_values ctx n es) in
    let statements = elab_stmts ctx (elab_after n expressions) ss in
    unsupported_statement info.node_id msg expressions statements) ∧
  (elab_for_init ctx n NONE = INL (([], ctx), n)) ∧
  (elab_for_init ctx n (SOME st) = elab_stmt ctx n st) ∧
  (elab_catches ctx n failure write_selector [] = INL (([RevertStmt failure], ctx), n)) ∧
  (elab_catches ctx n failure write_selector (SrcCatchClause info kind ps body :: rest) =
    let prep = catch_parameters ctx n failure write_selector info kind ps in
    let handler = elab_stmt (handler_context ctx ps prep) (elab_after n prep) body in
    let tail = elab_catches ctx (elab_after (elab_after n prep) handler) failure F rest in
    catch_clause ctx prep handler tail)
Termination
  qexists_tac ‘measure (λx. case x of
     INL (ctx, n, ss) => list_size src_stmt_size ss
   | INR (INL (ctx, n, st)) => src_stmt_size st
   | INR (INR (INL (ctx, n, st))) => option_size src_stmt_size st
   | INR (INR (INR (ctx, n, failure, write_selector, cs))) =>
       list_size src_catch_size cs)’ >>
  conj_tac >- simp[prim_recTheory.WF_measure] >>
  rpt conj_tac >>
  FIRST [rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
         ASM_SIMP_TAC elab_size_ss []]
End

(* Functions and units *)

Definition variable_binding_def:
  variable_binding (v : src_variable) =
    case variable_type v of
      SOME ty => SOME (v.var_info.node_id, ty)
    | NONE => NONE
End

Definition core_bindings_def:
  (core_bindings [] = []) ∧
  (core_bindings ((x, ty) :: bs) = (AstId x, ty) :: core_bindings bs)
End

Definition define_parameters_def:
  (define_parameters ((x, ty) :: ps) (a :: as) =
    DefineStmt (AstId x) (SingleType ty) (ConvertOperation ty a) ::
    define_parameters ps as) ∧
  (define_parameters _ _ = [])
End

Definition bind_parameters_def:
  bind_parameters ps args =
    with1 args (λ((ss, atoms), n). run_rule n (do
      rule_splice ss;
      rule_splice (define_parameters ps atoms)
    od))
End

(* Each modifier argument is converted and bound before the next runs. *)
Definition elab_modifier_args_def:
  (elab_modifier_args ctx n (id : num) [] [] = INL (([], ()), n)) ∧
  (elab_modifier_args ctx n id ((x, ty) :: ps) (e :: es) =
    let head = bind_parameters [(x, ty)]
                 (elab_args ctx n (expr_id e) 0 [] (values_of [ty]) [e]) in
    let tail = elab_modifier_args ctx (elab_after n head) id ps es in
    prepend_effects head tail) ∧
  (elab_modifier_args ctx n id _ _ = INR [(id, "modifier argument count")])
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

Definition modifier_args_def:
  modifier_args ctx n m mps ps rs rps args =
    with1 (elab_modifier_args (ctx with variables := ps ++ rs) n m mps args)
      (λ((ss, ()), next).
        if exprs_assign args then
          with1 (run_rule next (do
            ts <- rule_parameters (MAP SND rs);
            rule_splice ss;
            rule_splice (define_parameters ts (return_atoms rps));
            return ts
          od)) (λ((prefix, ts), stop).
            let a = return_writes stop rps (return_atoms rs) in
            let b = return_writes (elab_after stop a) rs (return_atoms ts) in
            prepend_effects (INL ((prefix, ()), stop)) (prepend_effects a b))
        else INL ((ss, ()), next))
End

(* A static memory array or memory struct return variable starts as a zeroed
 * one, allocated on entry. *)
Definition allocated_return_def:
  (allocated_return (LocatedT MemoryLoc (ArrayT element (SOME k))) =
    SOME (ArrayT element (SOME k))) ∧
  (allocated_return (LocatedT MemoryLoc (StructT s)) = SOME (StructT s)) ∧
  (allocated_return _ = NONE)
End

Definition return_default_def:
  return_default n x ty =
    run_rule n (case allocated_return ty of
      NONE => return ()
    | SOME element => do
        a <- rule_fresh ty (DefaultMemoryOperation element);
        rule_write (LocalDestination x ty) a
      od)
End

Definition return_defaults_def:
  (return_defaults n [] = INL (([], ()), n)) ∧
  (return_defaults n ((x, ty) :: rs) =
    let head = return_default n x ty in
    prepend_effects head (return_defaults (elab_after n head) rs))
End

(* The procedures of a function with modifiers: one per modifier invocation,
 * the first with the function's id, then one for the body. The first takes
 * the function's parameters ps, the others also the incoming return values
 * rps, which they assign to their return variables rs on entry; the first
 * runs entry instead. The invocation's arguments define the modifier's
 * parameters, and the modifier's placeholder calls the next procedure with
 * ps and rps (the compiler's IR does the same, so a static memory return
 * array or memory return struct, allocated once, is shared by every run of
 * the body, and a scalar return starts from its incoming value on each run).
 * Fresh ids name the procedures after the first.
 *
 * Modifier arguments see the parameters and the return variables (their
 * current values, which entry has assigned), as modifier_args says. A
 * modifier body has no return values (return list id 0).
 *)
Definition level_procedure_def:
  level_procedure ps qs rs x entry code =
    with1 code (λ((ss, _), n).
      with1 (run_rule n (do rule_splice entry; rule_splice ss od)) (λ((body, ()), stop).
        INL (<| procedure_id := AstId x; parameters := core_bindings (ps ++ qs);
                 return_bindings := core_bindings rs; body := body |>, stop)))
End

Definition modifier_body_def:
  modifier_body ctx modifiers ps rs rps m args next n =
    case ALOOKUP modifiers m of
      NONE => INR [(m, "unknown modifier")]
    | SOME (md : src_modifier) =>
        case (all_some (MAP variable_binding md.modifier_parameters), md.modifier_body) of
          (SOME mps, SrcBlock minfo mss) =>
            let mctx = ctx with <| variables := mps;
                                   placeholder := SOME (next, ps ++ rps);
                                   scope := minfo.node_id; returns_id := 0 |> in
            let head = modifier_args ctx n m mps ps rs rps args in
            let body = elab_stmts mctx (elab_after n head) mss in
            let types = require [(EVERY (λ(_, ty). memory_binding_ok ctx.enums ctx.structs ty) mps,
                                  (m, "unsupported modifier parameter type"))] (INL ()) in
            with2 types (prepend_statement head body) (λ_ r. INL r)
        | (NONE, _) => INR (variables_blockers (MAP SOME md.modifier_parameters))
        | _ => INR [(m, "unsupported modifier")]
End

Definition level_entry_def:
  level_entry n rs rps =
    with1 (run_rule n rule_reserve) (λ((_, next), stop).
      with1 (return_writes stop rs (return_atoms rps)) (λ((ss, ()), n').
        INL ((ss, next), n')))
End

Definition prepend_level_def:
  prepend_level head tail =
    with2 head tail (λ(p, _) (ps, n). INL (p :: ps, n))
End

Definition elab_levels_def:
  (elab_levels ctx modifiers ps rps qs entry rs x n [] ss =
    case level_procedure ps qs rs x entry (elab_stmts ctx n ss) of
      INL (p, next) => INL ([p], next)
    | INR bs => INR bs) ∧
  (elab_levels ctx modifiers ps rps qs entry rs x n ((m, args) :: ms) ss =
    case level_entry n rs rps of
      INR bs => INR bs
    | INL ((inner, next), start) =>
        let body = modifier_body ctx modifiers ps rs rps m args next start in
        let head = level_procedure ps qs rs x entry body in
        let tail = elab_levels ctx modifiers ps rps rps inner rs next
                     (elab_after start head) ms ss in
        prepend_level head tail)
End

(* Entry defaults and incoming return copies for the first level. *)
Definition function_entry_def:
  function_entry n rs modified =
    with1 (return_defaults n rs) (λ((ds, ()), next).
      run_rule next (do
        rule_splice ds;
        if modified then do
          rps <- rule_parameters (MAP SND rs);
          rule_splice (define_parameters rps (return_atoms rs));
          return rps
        od else return []
      od))
End

Definition function_levels_def:
  function_levels ctx modifiers ps rs x n ms ss =
    with1 (function_entry n rs (¬NULL ms)) (λ((entry, rps), next).
      elab_levels ctx modifiers ps rps [] entry rs x next ms ss)
End

(* A function's context, with the parameters and return variables vs. *)
Definition function_ctx_def:
  function_ctx ctx library (f : src_function) vs rs scope =
    ctx with <| variables := vs;
                state := if library ∨ f.fn_mutability = PureMut then []
                         else ctx.state;
                locations := if library then [] else ctx.locations;
                immutables := if library then [] else ctx.immutables;
                returns := rs;
                scope := scope; returns_id := f.fn_returns_id |>
End

Definition bound_variables_def:
  (bound_variables [] = []) ∧
  (bound_variables (v :: vs) =
    case variable_binding v of
      SOME b => b :: bound_variables vs
    | NONE => bound_variables vs)
End

(* The context of a contract's code: the callable functions calls, its
 * structs, enums and events, and its state variables, immutables and
 * constants. Inline assembly may name any state variable's slot. *)
Definition contract_ctx_def:
  contract_ctx (c : src_contract) calls state immutables constants =
    <| functions := calls;
       static_functions := MAP (λf. (f.fn_info.node_id, f)) c.contract_functions;
       structs := c.contract_structs;
       enums := c.contract_enums;
       events := MAP (λe. (e.event_info.node_id, e)) c.contract_events;
       variables := []; state := state; locations := state;
       immutables := immutables; constants := constants; returns := [];
       placeholder := NONE; mode := CheckedArithmetic;
       scope := 0; returns_id := 0; in_loop := F; bad_ids := [] |>
End

(* A function's procedures, checked arithmetic by default; parameters and
 * returns keep their declaration ids. A pure function reads no state
 * variable, and a library function has no state variables or immutables.
 * A fallback takes no parameters and returns nothing, or takes the calldata
 * as bytes and returns bytes (fallback_signature_ok).
 * A function with a selector or the selected contract's constructor
 * crosses the ABI. Base constructors use internal calling conventions.
 * If some variables fail to bind, elaborate the modifiers and body with the
 * remaining bindings to collect their blockers. A failed return variable
 * marks the return list failed so its return statements add no blocker.
 *)
Definition elab_function_def:
  elab_function ctx (c : src_contract) library n (f : src_function) =
    let modifiers = MAP (λm. (m.modifier_info.node_id, m)) c.contract_modifiers in
    case (all_some (MAP variable_binding f.fn_parameters),
          all_some (MAP variable_binding f.fn_returns), f.fn_body) of
      (SOME ps, SOME rs, SrcBlock info ss) =>
        let checks = require
          [(f.fn_kind ≠ FallbackKind ∨ fallback_signature_ok (MAP SND ps) (MAP SND rs),
            (f.fn_info.node_id, "fallback with parameters or returns"));
           ((f.fn_selector = NONE ∧
             (f.fn_kind ≠ ConstructorKind ∨ f.fn_scope ≠ c.contract_info.node_id)) ∨
            EVERY (λ(_, ty). case ty of
                              LocatedT StorageLoc _ => library ∨ c.contract_is_library
                            | _ => abi_binding_ok c.contract_enums c.contract_structs ty) (ps ++ rs),
            (f.fn_info.node_id, "unsupported ABI parameter or return type"));
           (EVERY (λ(_, ty). memory_binding_ok c.contract_enums c.contract_structs ty) (ps ++ rs),
            (f.fn_info.node_id, "unsupported parameter or return type"))] (INL ()) in
        let body = function_levels (function_ctx ctx library f (ps ++ rs) rs info.node_id)
                     modifiers ps rs f.fn_info.node_id n f.fn_modifiers ss in
        with2 checks body (λ_ r. INL r)
    | (SOME _, SOME _, _) => INR [(f.fn_info.node_id, "function body not a block")]
    | (_, _, SrcBlock info ss) =>
        let vs = MAP SOME (f.fn_parameters ++ f.fn_returns) in
        let ps = bound_variables f.fn_parameters in
        let rs = bound_variables f.fn_returns in
        let fctx = function_ctx ctx library f [] rs info.node_id in
        let fctx = if LENGTH rs = LENGTH f.fn_returns then fctx
                   else fctx with bad_ids := f.fn_returns_id :: fctx.bad_ids in
        with2 (INR (variables_blockers vs) : unit + (num # string) list)
          (function_levels (bind_failed fctx vs) modifiers ps rs f.fn_info.node_id n f.fn_modifiers ss)
          (λ_ r. INL r)
    | _ => INR (variables_blockers (MAP SOME (f.fn_parameters ++ f.fn_returns)))
End

Definition prepend_procedures_def:
  prepend_procedures head tail =
    with2 head tail (λ(ps, _) (qs, n). INL (ps ++ qs, n))
End

Definition elab_functions_def:
  (elab_functions ctx c library n [] = INL ([], n)) ∧
  (elab_functions ctx c library n (f :: fs) =
    let head = elab_function ctx c library n f in
    let tail = elab_functions ctx c library (elab_after n head) fs in
    prepend_procedures head tail)
End

(* Getters. The location a getter reads, from the state variable's
 * reference ref of type ty, one parameter per mapping key or array index:
 * an index past an array's length reverts with no data, as the compiler's
 * getters do.
 *)
Definition getter_step_def:
  getter_step n ref ty p =
    run_rule n (case ty of
      MappingT key value => do
        r <- rule_product (ReferenceType value)
               (NavigateOperation value ref (IndexNavigation (BoundAtom (AstId p))));
        return (r, value)
      od
    | ArrayT element len => do
        length <- (case len of SOME k => return (ConstantAtom (IntegerValue (&k)))
                            | NONE => rule_fresh (UintT 256) (ArrayLengthOperation ref));
        ok <- rule_fresh BoolT (ScalarOperation (UintT 256) UncheckedArithmetic LessThanOp
                               [BoundAtom (AstId p); length]);
        rule_splice [IfStmt ok [] [RevertStmt (ConstantAtom (BytesValue []))]];
        r <- rule_product (ReferenceType element)
               (NavigateOperation element ref (IndexNavigation (BoundAtom (AstId p))));
        return (r, element)
      od
    | _ => rule_fail [(p, "invalid getter index")])
End

Definition getter_location_def:
  (getter_location n ref ty [] = INL (([], ref, ty), n)) ∧
  (getter_location n ref ty (p :: ps) =
    case getter_step n ref ty p of
      INR bs => INR bs
    | INL ((ss, r, t), next) =>
        prepend_statement (INL ((ss, ()), next)) (getter_location next r t ps))
End

Definition getter_read_def:
  getter_read n ref (field, ty) =
    run_rule n (do
      r <- (case field of NONE => return ref
                        | SOME f => rule_product (ReferenceType ty)
                                      (NavigateOperation ty ref (FieldNavigation (AstId f))));
      a <- rule_fresh (read_value_type ty) (ReadOperation ty r);
      rule_at 0 (rule_coerce (getter_result ty) a (ElabType (read_value_type ty)))
    od)
End

Definition prepend_atoms_def:
  prepend_atoms head tail =
    with2 head tail (λ((ss, a), _) ((ts, atoms), n).
      run_rule n (do
        rule_splice ss;
        rule_splice ts;
        return (a :: atoms)
      od))
End

Definition getter_reads_def:
  (getter_reads n ref [] = INL (([], []), n)) ∧
  (getter_reads n ref (r :: rs) =
    let head = getter_read n ref r in
    prepend_atoms head (getter_reads (elab_after n head) ref rs))
End

Definition getter_body_def:
  getter_body state n x ty keys results =
    with1 (run_rule n (do
      params <- rule_parameters keys;
      ref <- rule_product (ReferenceType ty)
               (if IS_SOME (ALOOKUP state x) then StateReferenceOperation (AstId x)
                                            else ImmutableReferenceOperation (AstId x));
      return (params, ref)
    od)) (λ((root, params, ref), start).
      with1 (getter_location start ref ty (MAP FST params)) (λ((nav, r, _), next).
        with1 (getter_reads next r results) (λ((rs, atoms), stop).
          with1 (run_rule stop (do
            rule_splice root;
            rule_splice nav;
            rule_splice rs;
            rule_splice [ReturnStmt atoms];
            rule_parameters (MAP (getter_result o SND) results)
          od)) (λ((body, returns), last).
            INL (<| procedure_id := AstId x; parameters := core_bindings params;
                     return_bindings := core_bindings returns; body := body |>, last)))))
End

Definition elab_getter_def:
  elab_getter enums structs state immutables n (x : num) =
    case ALOOKUP (state ++ immutables) x of
      NONE => NONE
    | SOME ty =>
        case getter_shape structs ty of
          NONE => NONE
        | SOME (keys, results) =>
            if ¬EVERY (abi_binding_ok enums structs o getter_result o SND) results then NONE else
            case getter_body state n x ty keys results of
              INL r => SOME r
            | INR _ => NONE
End

Definition elab_getters_def:
  (elab_getters enums structs state immutables n [] = SOME ([], n)) ∧
  (elab_getters enums structs state immutables n (x :: gs) =
    case elab_getter enums structs state immutables n x of
      SOME (p, n1) =>
        (case elab_getters enums structs state immutables n1 gs of
           SOME (ps, n2) => SOME (p :: ps, n2)
         | NONE => NONE)
    | NONE => NONE)
End

(* The procedures of a constant, as the compiler's IR has them: one
 * evaluates its value with checked arithmetic, and is its getter if it is
 * public; the other, which references in unchecked code call, wraps. Each
 * returns the value converted to the constant's type. *)
Definition constant_procedure_def:
  constant_procedure ctx n p ty e =
    with1 (elab_expr ctx n e) (λ((ss, a, vt), next).
      with1 (run_rule next (do
        rule_splice ss;
        value <- rule_at (expr_id e) (rule_coerce ty a vt);
        rule_splice [ReturnStmt [value]];
        rule_reserve
      od)) (λ((body, result), stop).
        INL (<| procedure_id := AstId p; parameters := [];
                 return_bindings := [(AstId result, ty)]; body := body |>, stop)))
End

Definition elab_constant_procedures_def:
  elab_constant_procedures ctx n x ty w e =
    let checked = constant_procedure (ctx with mode := CheckedArithmetic) n x ty e in
    (* Both arithmetic interpretations share the same conversion refusals.
       Preserve one copy of the original diagnostic per declaration. *)
    with1 checked (λ(p, next).
      with1 (constant_procedure (ctx with mode := UncheckedArithmetic) next w ty e)
        (λ(q, stop). INL ([p; q], stop)))
End

Definition elab_constant_def:
  elab_constant ctx n ((v : src_variable), e) =
    let x = v.var_info.node_id in
    case ALOOKUP ctx.constants x of
      SOME (LiveConstant ty w) => elab_constant_procedures ctx n x ty w e
    | SOME (RefusedConstant bs) => INR bs
    | NONE => INR [(x, "unsupported constant")]
End

Definition elab_constants_def:
  (elab_constants ctx n [] = INL ([], n)) ∧
  (elab_constants ctx n (c :: cs) =
    let head = elab_constant ctx n c in
    prepend_procedures head (elab_constants ctx (elab_after n head) cs))
End

(* The constants with fresh ids from n for their wrapping procedures. *)
Definition number_constants_def:
  (number_constants n [] = []) ∧
  (number_constants n ((x, ty) :: cs) =
    (x, LiveConstant ty n) :: number_constants (n + 1) cs)
End

Definition constant_bindings_def:
  constant_bindings live refused =
    live ++ MAP (λ(x, bs). (x, RefusedConstant bs)) refused
End

(* The dispatch table: the functions with a selector, which the compiler
 * gives exactly the external and public ones. *)
Definition external_functions_def:
  (external_functions library [] = []) ∧
  (external_functions library ((f : src_function) :: fs) =
    case f.fn_selector of
      SOME selector =>
        <| selector := selector; external_procedure := AstId f.fn_info.node_id;
           payable := (library ∨ f.fn_mutability = PayableMut);
           delegate_only := (library ∧ f.fn_mutability ≠ PureMut ∧
                             f.fn_mutability ≠ ViewMut) |> :: external_functions library fs
    | NONE => external_functions library fs)
End

(* The receive or fallback function, and whether it is payable. *)
Definition special_function_def:
  (special_function kind [] = NONE) ∧
  (special_function kind ((f : src_function) :: fs) =
    if f.fn_kind = kind then
      SOME (AstId f.fn_info.node_id, f.fn_mutability = PayableMut)
    else special_function kind fs)
End

(* Creation: the order of the compiler's IR for this profile (its constructor
 * functions in testdata/differential/expected/constructors.json). First the
 * base constructor arguments, in evaluation order, each list with the
 * parameters of the giving base's constructor in scope, define the
 * parameters of the constructor they are given to. Each argument is
 * converted to its parameter's type before the next is evaluated, as the
 * compiler does; the parameters are defined after the whole list. Then,
 * base first, each
 * base's state variable initializers in declaration order, then its
 * constructor.
 *)
Definition base_arguments_def:
  base_arguments ctx fs n x b args =
    case (constructor_parameters x fs, constructor_parameters b fs) of
      (SOME xps, SOME bps) =>
        bind_parameters bps (elab_args (ctx with variables := xps) n b (LENGTH args) []
                               (values_of (MAP SND bps)) args)
    | _ => INR [(b, "unsupported constructor parameters")]
End

Definition elab_base_arguments_def:
  (elab_base_arguments ctx fs n [] = INL (([], ()), n)) ∧
  (elab_base_arguments ctx fs n ((x, b, args) :: rest) =
    let head = base_arguments ctx fs n x b args in
    prepend_effects head (elab_base_arguments ctx fs (elab_after n head) rest))
End

Definition variable_with_id_def:
  (variable_with_id y [] = NONE) ∧
  (variable_with_id y ((v : src_variable) :: vs) =
    if v.var_info.node_id = y then SOME v else variable_with_id y vs)
End

(* The initializers of the state variables and immutables vs that base x
 * declares, in declaration order. *)
Definition initializer_statement_def:
  initializer_statement ctx n x vs y e =
    case variable_with_id y vs of
      NONE => INR [(y, "initializer of an unknown variable")]
    | SOME v =>
        if v.var_scope ≠ x then INL (([], ()), n) else
        with1 (elab_expr ctx n
               (SrcAssignment v.var_info NONE
                  (SrcIdentifier v.var_info v.var_name v.var_info.node_id v.var_type_id)
                  e v.var_type_id)) (λ((ss, _, _), next). INL ((ss, ()), next))
End

Definition elab_initializers_def:
  (elab_initializers ctx n x vs [] = INL (([], ()), n)) ∧
  (elab_initializers ctx n x vs ((y, e) :: inits) =
    let head = initializer_statement ctx n x vs y e in
    prepend_effects head (elab_initializers ctx (elab_after n head) x vs inits))
End

Definition constructor_body_def:
  constructor_body ctx (c : src_contract) n x =
    with1 (elab_initializers ctx n x (c.contract_state_variables ++ c.contract_immutables)
             c.contract_initializers) (λ((ss, ()), next).
      run_rule next (do
        rule_splice ss;
        case contract_constructor x c.contract_functions of
          NONE => return ()
        | SOME f => do
            rule_product (call_result_type []) (InternalCallOperation (AstId f.fn_info.node_id)
                 (MAP (λv. BoundAtom (AstId v.var_info.node_id)) f.fn_parameters));
            return ()
          od
      od))
End

Definition elab_constructors_def:
  (elab_constructors ctx (c : src_contract) n [] = INL (([], ()), n)) ∧
  (elab_constructors ctx c n (x :: xs) =
    let head = constructor_body ctx c n x in
    prepend_effects head (elab_constructors ctx c (elab_after n head) xs))
End

Definition elab_creation_def:
  elab_creation ctx (c : src_contract) n =
    let params = case constructor_parameters c.contract_info.node_id c.contract_functions of
      NONE => INR [(c.contract_info.node_id, "unsupported constructor parameters")]
    | SOME ps => INL ps in
    let args = elab_base_arguments ctx c.contract_functions n c.contract_base_arguments in
    let constructors = elab_constructors ctx c (elab_after n args) (REVERSE c.contract_bases) in
    with3 params args constructors (λps ((sa, ()), _) ((sc, ()), next).
      with1 (run_rule next (do rule_splice sa; rule_splice sc; rule_reserve od))
        (λ((body, id), stop).
          INL (<| procedure_id := AstId id; parameters := core_bindings ps;
                   return_bindings := []; body := body |>, stop)))
End

(* Whether the creation transaction may carry value. *)
Definition creation_payable_def:
  creation_payable (c : src_contract) ⇔
    case contract_constructor c.contract_info.node_id c.contract_functions of
      SOME f => f.fn_mutability = PayableMut
    | NONE => F
End

(* The functions elaborated: the supported functions calls reach, and the
 * supported library functions. The unsupported ones get no procedure. *)
Definition elaborated_functions_def:
  elaborated_functions (c : src_contract) =
    FILTER (λf. f.fn_unsupported = NONE)
      (checked_contract_functions c)
End

Definition elaborated_library_functions_def:
  elaborated_library_functions (c : src_contract) =
    FILTER (λf. f.fn_unsupported = NONE) c.contract_library_functions
End

Definition unsupported_functions_def:
  unsupported_functions (c : src_contract) =
    MAP (λf. AstId f.fn_info.node_id)
      (FILTER (λf. f.fn_unsupported ≠ NONE)
         (checked_contract_functions c ++
          c.contract_library_functions))
End

(* Creation runs every constructor of the bases, so it is unsupported when
 * one of them is. *)
Definition unsupported_creation_def:
  unsupported_creation (c : src_contract) ⇔
    EXISTS (λf. f.fn_kind = ConstructorKind ∧ f.fn_unsupported ≠ NONE)
      c.contract_functions
End

Definition constant_entries_def:
  (constant_entries ((v, e) :: cs) ((x, LiveConstant ty w) :: bindings) =
    (x, ty, w, e) :: constant_entries cs bindings) ∧
  (constant_entries _ _ = [])
End

(* A refused constant can still learn blockers from dependencies that fail
 * in later rounds. Solc forbids cycles, so the number of constants bounds
 * the number of rounds required. *)
Definition resolve_constant_bindings_def:
  (resolve_constant_bindings 0 c entries seeded bindings = bindings) ∧
  (resolve_constant_bindings (SUC k) c entries seeded bindings =
    let ctx = contract_ctx c [] [] [] (bindings ++ seeded) in
    let next = MAP (λ(x, ty, w, e).
      (x, case elab_constant_procedures ctx 0 x ty w e of
            INL _ => LiveConstant ty w
          | INR bs => RefusedConstant (REVERSE (nub (REVERSE bs))))) entries in
    if next = bindings then bindings
    else resolve_constant_bindings k c entries seeded next)
End

Definition live_constants_def:
  live_constants (c : src_contract) table seeded =
    let bindings = number_constants 0 table in
    let entries = constant_entries c.contract_constants bindings in
    let resolved = resolve_constant_bindings (LENGTH entries) c entries
                     (constant_bindings [] seeded) bindings in
    let refused = seeded ++ FLAT (MAP (λ(x, binding).
      case binding of LiveConstant _ _ => [] | RefusedConstant bs => [(x, bs)])
      resolved) in
    let cs = FILTER (λ(v, _). IS_NONE (ALOOKUP refused v.var_info.node_id))
               c.contract_constants in
    let live = FILTER (λ(x, _). IS_NONE (ALOOKUP refused x)) table in
    (c with contract_constants := cs, live, refused)
End

(* The checked procedures of the constants live_constants dropped, which a
 * getter may still name. *)
Definition dropped_constants_def:
  dropped_constants (c0 : src_contract) (c : src_contract) =
    MAP (λx. AstId (FST x).var_info.node_id)
      (FILTER (λx. ¬MEM (FST x).var_info.node_id
                       (MAP (λy. (FST y).var_info.node_id) c.contract_constants))
         c0.contract_constants)
End

(* The procedures a statement list calls (INL) and the functions it names as
 * internal function values (INR). A function value is only ever written as
 * the conversion elab_expr binds it with. *)
Definition operation_references_def:
  operation_references op =
    case op of
      InternalCallOperation f _ => [INL f]
    | ConvertOperation _ (ConstantAtom (InternalFunctionValue (INL f))) =>
        [INR f]
    | _ => []
End

Definition stmt_references_def:
  (stmt_references (DefineStmt _ _ op) = operation_references op) ∧
  (stmt_references (IfStmt _ ts es) =
     stmts_references ts ++ stmts_references es) ∧
  (stmt_references (WhileStmt pre _ body) =
     stmts_references pre ++ stmts_references body) ∧
  (stmt_references _ = []) ∧
  (stmts_references [] = []) ∧
  (stmts_references (s :: ss) = stmt_references s ++ stmts_references ss)
End

Definition reference_name_def:
  (reference_name (INL (f : ast_id)) = f) ∧
  (reference_name (INR f) = f)
End

Definition reference_values_def:
  (reference_values [] = []) ∧
  (reference_values (INL _ :: rs) = reference_values rs) ∧
  (reference_values (INR (f : ast_id) :: rs) = f :: reference_values rs)
End

Definition procedure_references_def:
  (procedure_references [] x = []) ∧
  (procedure_references ((p : core_procedure) :: ps) x =
    if p.procedure_id = x then stmts_references p.body
    else procedure_references ps x)
End

(* The procedures xs reach by calls and function values, as the compiler
 * queues a function for code generation when code it generates calls it or
 * names it as a value. Each round adds a procedure or ends, so
 * LENGTH ps + 2 rounds are enough. *)
Definition reached_procedures_def:
  (reached_procedures 0 ps xs = xs) ∧
  (reached_procedures (SUC k) ps xs =
    let ys = nub (xs ++ MAP reference_name
                          (FLAT (MAP (procedure_references ps) xs))) in
    if LENGTH ys = LENGTH xs then xs else reached_procedures k ps ys)
End

(* The creation code's internal dispatch: the functions named as values by
 * the creation procedure x and the procedures it reaches, as the compiler's
 * addToInternalDispatch collects them while generating the creation code. *)
Definition creation_dispatch_def:
  creation_dispatch ps x =
    nub (FLAT (MAP (λy. reference_values (procedure_references ps y))
                 (reached_procedures (LENGTH ps + 2) ps [x])))
End

(* Check declarations together in their nominal environment. A function
 * signature may refer to its enclosing struct through a located parameter,
 * so each declaration is checked once, with other declarations in scope. *)
Definition contract_type_blockers_def:
  contract_type_blockers decls layouts cvs immutables =
    let env = <| procedures := []; state_variables := []; immutables := [];
                 struct_layouts := MAP (λs. (s.struct_id, s)) layouts;
                 function_ids := []; creation_function_ids := [];
                 type_declarations := decls |> in
    MAP (λ(x, _). case x of AstId id => (id, "unsupported type declaration"))
      (FILTER (λ(_, decl). ¬wf_type_declaration env decl) decls) ++
    MAP (λv. case v.state_id of AstId id => (id, "unsupported state variable type"))
      (FILTER (λv. ¬wf_core_state_variable env v) cvs) ++
    MAP (λ(x, _). (x, "unsupported immutable type"))
      (FILTER (λ(_, ty). ¬reference_scalar_type env ty) immutables)
End

Definition elaborate_contract_def:
  elaborate_contract ctx (c0 : src_contract) (c : src_contract) state immutables n =
    let fs = live_functions c.contract_functions in
    case (elab_type_declarations c.contract_enums c.contract_structs,
          elab_struct_layouts c.contract_structs,
          core_state_variables state c.contract_storage,
          elab_functions ctx c F n (elaborated_functions c)) of
      (SOME decls, SOME layouts, SOME cvs, INL (cfps, n00)) =>
        if ¬NULL (contract_type_blockers decls layouts cvs immutables) then NONE else
        (case elab_functions ctx c T n00 (elaborated_library_functions c) of
          INR _ => NONE
        | INL (lfps, n0) =>
        let fps = cfps ++ lfps in
        (case elab_getters c.contract_enums c.contract_structs state immutables n0
                (FILTER (λx. IS_SOME (ALOOKUP (state ++ immutables) x))
                   (MAP FST c.contract_getters)) of
           NONE => NONE
         | SOME (gps, n1) =>
        case elab_constants (contract_ctx c [] [] [] ctx.constants)
               n1 c.contract_constants of
          INR _ => NONE
        | INL (cps, n) =>
        let ps = fps ++ gps ++ cps in
        let creation =
          if unsupported_creation c then INR (AstId n)
          else case elab_creation ctx c n of
                 INL (p, _) => INL p
               | INR _ => INR (AstId n) in
        let creation_id = (case creation of
                             INL p => p.procedure_id
                           | INR x => x) in
        case (ps, creation) of
          ([], INR _) => NONE
        | _ =>
        let procs = ps ++ (case creation of INL p => [p] | INR _ => []) in
        SOME <| procedures := procs;
                unsupported_procedures :=
                  unsupported_functions c ++ dropped_constants c0 c ++
                  (case creation of INL _ => [] | INR x => [x]);
                state_variables := cvs;
                immutables := MAP (λ(x, ty). (AstId x, ty)) immutables;
                struct_layouts := layouts; type_declarations := decls;
                function_ids :=
                  MAP (λ(x, n). (AstId x, n)) c.contract_function_ids;
                creation_function_ids := creation_dispatch procs creation_id;
                entry_procedure :=
                  (case ps of
                     p :: _ => p.procedure_id
                   | [] => creation_id);
                external_functions :=
                  external_functions c.contract_is_library fs ++
                  MAP (λ(x, selector).
                         <| selector := selector;
                            external_procedure := AstId x;
                            payable := c.contract_is_library;
                            delegate_only := F |>) c.contract_getters;
                receive_procedure := OPTION_MAP FST
                  (special_function ReceiveKind fs);
                fallback_procedure :=
                  special_function FallbackKind fs;
                creation_procedure :=
                  SOME (creation_id, creation_payable c) |>))
    | _ => NONE
End

(* The blockers of the state variables, constants and immutables without a
 * table entry. *)
Definition table_blockers_def:
  table_blockers (c : src_contract) =
    FLAT (MAP (λv. if IS_SOME (state_variable c.contract_bases v) then []
                   else variable_blockers "unsupported state variable" v)
           c.contract_state_variables) ++
    FLAT (MAP (λx. if IS_SOME (constant_variable
                                 (c.contract_bases ++ c.contract_libraries) (FST x))
                   then [] else variable_blockers "unsupported constant" (FST x))
           c.contract_constants) ++
    FLAT (MAP (λv. if IS_SOME (immutable_variable c.contract_bases v) then []
                   else variable_blockers "unsupported immutable" v)
           c.contract_immutables)
End

(* The blockers of a contract whose tables elaborate, from the parts that
 * elaborate_contract elaborates, each from fresh id n. *)
Definition contract_blockers_def:
  contract_blockers ctx (c : src_contract) state immutables n =
    let members =
      FLAT (MAP (λs. FLAT (MAP (λv. if IS_SOME (field_variable_type v) then []
                                    else variable_blockers "unsupported member type" v)
                             s.struct_members)) c.contract_structs) in
    members ++
    (if members = [] ∧ IS_NONE (elab_struct_layouts c.contract_structs)
     then [(c.contract_info.node_id, "struct layout mismatch")] else []) ++
    (if IS_SOME (core_state_variables state c.contract_storage) then []
     else [(c.contract_info.node_id, "storage layout mismatch")]) ++
    (case (elab_type_declarations c.contract_enums c.contract_structs,
           elab_struct_layouts c.contract_structs,
           core_state_variables state c.contract_storage) of
       (SOME decls, SOME layouts, SOME cvs) =>
         contract_type_blockers decls layouts cvs immutables
     | _ => []) ++
    blockers (elab_functions ctx c F n (elaborated_functions c)) ++
    blockers (elab_functions ctx c T n (elaborated_library_functions c)) ++
    MAP (λx. (x, "unsupported getter"))
      (FILTER (λx. IS_SOME (ALOOKUP (state ++ immutables) x) ∧
                   IS_NONE (elab_getter c.contract_enums c.contract_structs state immutables n x))
         (MAP FST c.contract_getters)) ++
    blockers (elab_constants (contract_ctx c [] [] [] ctx.constants) n
                c.contract_constants) ++
    (if unsupported_creation c then []
     else blockers (elab_creation ctx c n))
End

(* Raw lowering of a unit of one contract, with fresh ids above its node ids;
 * the first live function or getter is the entry procedure, or the creation
 * procedure when there is none, and a unit with neither has no lowering. The
 * procedures of unsupported functions, of constants that do not elaborate,
 * and of an unsupported creation are left out and listed as unsupported,
 * with their dispatch entries kept. It fails with its blockers.
 *)
Definition elaborate_unit_reason_def:
  elaborate_unit_reason (u : src_unit) =
    case u.unit_contracts of
      [c0] =>
        (case (all_some (MAP (state_variable c0.contract_bases) c0.contract_state_variables),
               constant_table c0, immutable_table c0) of
           (SOME state, SOME table, SOME immutables) =>
             let (c, live, refused) = live_constants c0 table [] in
             let calls = call_table (c.contract_functions ++ c.contract_library_functions) in
             let n0 = MAX_LIST (unit_ids u) + 1 in
             let constants = constant_bindings (number_constants n0 live) refused in
             let ctx = contract_ctx c calls state immutables constants in
             let n = n0 + LENGTH live in
             (case elaborate_contract ctx c0 c state immutables n of
                SOME p => INL p
              | NONE =>
                  INR (case contract_blockers ctx c state immutables n of
                         [] =>
                           (case FLAT (MAP function_blockers
                             (checked_contract_functions c ++ c.contract_library_functions)) of
                              [] => [(c0.contract_info.node_id, "no supported function or creation")]
                            | bs => bs)
                       | bs => bs))
         | _ => INR (table_blockers c0))
    | [] => INR [(u.unit_info.node_id, "no contract")]
    | cs => INR (MAP (λc. (c.contract_info.node_id, "more than one contract")) cs)
End

(* The lowering of a valid unit. A SOME result is not yet a checked program:
 * consumers must establish wf_core_program through solidityPrepareLib before
 * execution. *)
Definition elaborate_unit_def:
  elaborate_unit (u : src_unit) =
    if ¬valid_src_unit u then NONE else
    case elaborate_unit_reason u of
      INL p => SOME p
    | INR _ => NONE
End

Definition diagnostic_function_def:
  diagnostic_function strict (f : src_function) =
    if strict then f else f with fn_unsupported := NONE
End

(* Refusals are keyed by declaration, with creation and the remaining
 * contract-level checks under the contract id. *)
Definition contract_elaboration_failures_def:
  contract_elaboration_failures strict n0 several (c0 : src_contract) =
    let typed = FILTER (λx. IS_SOME (constant_variable
                                       (c0.contract_bases ++ c0.contract_libraries) (FST x)))
                  c0.contract_constants in
    let seeded = MAP (λ(v, _). (v.var_info.node_id, variable_blockers "unsupported constant" v))
                   (FILTER (λx. IS_NONE (constant_variable
                                           (c0.contract_bases ++ c0.contract_libraries) (FST x)))
                      c0.contract_constants) in
    let typed_contract = c0 with contract_constants := typed in
    let table = (case constant_table typed_contract of SOME t => t | NONE => []) in
    let (c, live, refused) = live_constants typed_contract table seeded in
    let state = FLAT (MAP (λv. case state_variable c.contract_bases v of
                                 SOME b => [b] | NONE => [])
                        c.contract_state_variables) in
    let immutables = FLAT (MAP (λv. case immutable_variable c.contract_bases v of
                                      SOME b => [b] | NONE => [])
                             c.contract_immutables) in
    let bad = MAP (λv. v.var_info.node_id)
                (FILTER (λv. IS_NONE (state_variable c.contract_bases v))
                   c.contract_state_variables ++
                 FILTER (λv. IS_NONE (immutable_variable c.contract_bases v))
                   c.contract_immutables) in
    let fs = MAP (diagnostic_function strict)
                 (c.contract_functions ++ c.contract_library_functions) in
    let constants = constant_bindings (number_constants n0 live) refused in
    let ctx = (contract_ctx c (call_table fs) state immutables constants) with
      <| bad_ids := bad;
         static_functions := MAP (λf. (f.fn_info.node_id, diagnostic_function strict f))
                                 c.contract_functions |> in
    let n = n0 + LENGTH live in
    let own = (if several then [(c0.contract_info.node_id, "more than one contract")]
               else []) ++
              table_blockers c ++ blockers (elab_creation ctx c n) in
    (if own = [] then [] else [(c0.contract_info.node_id, own)]) ++ refused ++
    FLAT (MAP (λf. case elab_function ctx c F n f of
                     INL _ => []
                   | INR bs => [(f.fn_info.node_id, bs)])
            (checked_contract_functions c)) ++
    FLAT (MAP (λf. case elab_function ctx c T n f of
                     INL _ => []
                   | INR bs => [(f.fn_info.node_id, bs)])
            c.contract_library_functions)
End

(* Every part of a unit that fails to elaborate, with its blockers: each
 * contract, constant and function, keyed by id. Functions are elaborated
 * as elaborate_unit elaborates
 * it when strict. When not strict, calls may reach unsupported
 * functions: a function failing only strictly fails because it calls one.
 * Preparation marks the supported functions listed unsupported. *)
Definition unit_elaboration_failures_def:
  unit_elaboration_failures strict (u : src_unit) =
    FLAT (MAP (λc. contract_elaboration_failures strict (MAX_LIST (unit_ids u) + 1)
                     (LENGTH u.unit_contracts > 1) c) u.unit_contracts)
End

(* cv translation, so that units are elaborated by cv_eval. The mutually
 * recursive elaborators terminate on scaled cv sizes of their syntax.
 *)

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
val () = cv_auto_trans is_declaration_def;
val () = cv_auto_trans snapshot_def;
val snapshot_values_pre_def = cv_auto_trans_pre_rec
  "snapshot_values_pre" snapshot_values_def (
  WF_REL_TAC ‘measure (λ(n,vs). cv_size vs)’ >> cv_termination_tac
);

Theorem snapshot_values_pre[cv_pre,local]:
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
val rule_case_rators = map
  (DatatypeSimps.mk_case_rator_thm_tyinfo o valOf o TypeBase.fetch)
  [“:destination”, “:core_atom”, “:scalar”, “:sol_type”, “:data_location”, “:elab_type”, “:access”, “:variable_binding_kind”,
   “:index_plan”, “:α + β”, “:α option”, “:α # β”, “:α list”];
val rule_ss = rule_case_rators @
  [COND_RATOR, LET_RATOR, pairTheory.UNCURRY,
   with1_def, with2_def, with3_def, require_def, with_type_name_def,
   run_rule_def, rule_return_def, rule_bind_def, rule_ignore_def, rule_fail_def,
   rule_splice_def, rule_reserve_def, rule_bind_at_def, rule_fresh_def,
   rule_flag_def, rule_product_def, rule_components_def, rule_parameters_def,
   rule_keep_def, rule_coerce_def, rule_at_def, rule_read_def, rule_capture_def,
   rule_write_def, rule_assign_converted_def, assignment_value_def, rule_call_def, LET_THM];
fun cv_rule th = cv_auto_trans (SIMP_RULE std_ss rule_ss th);
val () = cv_auto_trans storage_copy_destination_def;
val () = cv_auto_trans assignment_result_type_def;
val () = cv_auto_trans arithmetic_operator_def;
val () = cv_auto_trans right_operand_type_def;
val () = cv_auto_trans compound_operator_def;
val () = cv_auto_trans unary_operator_def;
val () = cv_auto_trans callee_types_def;
val () = cv_auto_trans call_value_def;
val () = cv_auto_trans tuple_components_def;
val () = cv_rule tuple_write_def;
val () = cv_rule finish_tuple_write_def;
val () = cv_auto_trans tuple_values_def;
val () = cv_auto_trans tuple_writes_def;
val () = cv_auto_trans_rec tuple_destination_def (
  WF_REL_TAC ‘measure cv_size’ >> cv_termination_tac
);
val match_tuple_targets_pre_def = cv_auto_trans_pre_rec
  "match_tuple_targets_pre" match_tuple_targets_def (
  WF_REL_TAC ‘measure (λ(n,ds,vs). cv_size ds)’ >> cv_termination_tac
);

Theorem match_tuple_targets_pre[cv_pre,local]:
  ∀n ds vs. match_tuple_targets_pre n ds vs
Proof
  ho_match_mp_tac match_tuple_targets_ind >> rpt strip_tac >>
  simp[Once match_tuple_targets_pre_def] >> rw[AllCaseEqs()] >> gvs[AllCaseEqs()]
QED

val expr_assigns_pre_def = cv_auto_trans_pre_rec
  "expr_assigns_pre components_assign_pre exprs_assign_pre" expr_assigns_def (
  WF_REL_TAC ‘measure (λx. case x of
                 INL e => cv_size e
               | INR (INL cs) => cv_size cs
               | INR (INR es) => cv_size es)’ >>
  cv_termination_tac
);

val unfold_expr_assigns_pre_tac = PURE_ONCE_REWRITE_TAC [expr_assigns_pre_def];

Theorem expr_assigns_pre[cv_pre,local]:
  (∀e. expr_assigns_pre e) ∧
  (∀cs. components_assign_pre cs) ∧
  (∀es. exprs_assign_pre es)
Proof
  ho_match_mp_tac expr_assigns_ind >> rpt conj_tac >>
  FIRST [rpt strip_tac >> unfold_expr_assigns_pre_tac >>
         simp[] >> rw[AllCaseEqs()] >> fs[]]
QED

val () = cv_auto_trans builtin_failure_def;

val () = cv_auto_trans values_of_def;
val () = cv_auto_trans encoded_as_def;
val () = cv_auto_trans builtin_targets_def;
val () = cv_auto_trans expr_ids_def;
val () = cv_auto_trans abi_argument_def;
val () = cv_auto_trans convert_operand_def;

val () = cv_rule prepend_outcome_def;
val () = cv_auto_trans outcome_values_def;
val () = cv_rule convert_operand_at_def;
val () = cv_rule prepend_converted_def;
val convert_operands_pre_def =
  cv_auto_trans_pre "convert_operands_pre" convert_operands_def;

Theorem convert_operands_pre[cv_pre,local]:
  ∀n id ids ts vs. convert_operands_pre n id ids ts vs
Proof
  ho_match_mp_tac convert_operands_ind >> rpt strip_tac >>
  simp[Once convert_operands_pre_def] >> rw[] >> fs[]
QED

val () = cv_auto_trans operand_values_def;
val () = cv_auto_trans return_ids_def;
val () = cv_rule selector_encoding_def;
val () = cv_auto_trans abi_encoding_def;
val () = cv_auto_trans decoded_types_match_def;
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
val () = cv_auto_trans checked_abi_encoding_def;
val () = cv_auto_trans static_binding_ok_def;
val () = cv_auto_trans copy_target_ok_def;
val () = cv_auto_trans struct_field_types_def;
val () = cv_rule prepend_effects_def;
val () = cv_rule write_operand_def;
val () = cv_auto_trans field_write_def;
val () = cv_auto_trans field_writes_def;
val () = cv_auto_trans revert_shape_def;
val () = cv_auto_trans revert_arguments_def;
val () = cv_rule finish_delete_def;
val () = cv_rule delete_access_def;
val () = cv_auto_trans function_blockers_def;
val () = cv_auto_trans checked_callee_def;
val () = cv_auto_trans call_target_def;
val () = cv_auto_trans external_operand_targets_def;
val () = cv_auto_trans external_operand_order_def;

val sublist_pre_def = cv_auto_trans_pre_rec "sublist_pre"
  (INST_TYPE [alpha |-> “:char”] rich_listTheory.IS_SUBLIST)
  (WF_REL_TAC ‘measure (λ(xs,ys). cv_size xs)’ >> cv_termination_tac);

Theorem sublist_pre[cv_pre,local]:
  ∀xs ys. sublist_pre xs ys
Proof
  Induct_on ‘xs’ >> Cases_on ‘ys’ >> simp[Once sublist_pre_def]
QED

val () = cv_auto_trans early_call_arguments_def;
val () = cv_auto_trans internal_function_operation_def;
val () = cv_auto_trans internal_function_type_def;
val () = cv_rule named_call_def;
val () = cv_auto_trans attached_function_target_def;
val () = cv_rule attached_function_def;
val () = cv_auto_trans call_location_def;
val () = cv_auto_trans creation_params_def;
val () = cv_auto_trans creation_targets_def;
val () = cv_rule create_contract_def;

val () = cv_rule argument_snapshot_def;
val () = cv_rule transfer_def;
val () = cv_rule array_length_def;
val () = cv_rule selector_expression_def;
val () = cv_rule discard_value_def;
val () = cv_auto_trans inline_array_type_def;
val () = cv_auto_trans rational_constant_def;
val () = cv_auto_trans conditional_value_type_def;
val () = cv_auto_trans conditional_join_type_def;
val () = cv_rule conditional_prefix_def;
val () = cv_rule prepend_conditional_def;
val () = cv_rule conditional_branch_def;
val () = cv_rule conditional_leaf_def;
val () = cv_rule conditional_nested_def;
val conditional_values_pre_def = cv_auto_trans_pre_rec
  "conditional_values_pre" conditional_values_def (
  WF_REL_TAC ‘inv_image ($< LEX $<)
    (λ(fuel,ctx,n,id,ti,fi,tids,ts,fs). (cv$c2n fuel,cv_size tids))’ >>
  cv_termination_tac
);

Theorem conditional_values_pre[cv_pre,local]:
  ∀fuel ctx n id ti fi tids ts fs. conditional_values_pre fuel ctx n id ti fi tids ts fs
Proof
  ho_match_mp_tac conditional_values_ind >> rpt strip_tac >>
  simp[Once conditional_values_pre_def] >> rw[AllCaseEqs()] >> gvs[AllCaseEqs()] >>
  Cases_on ‘tuple_type_identifiers tid’ >> Cases_on ‘fuel = 0’ >> gvs[] >>
  rpt (BasicProvers.PURE_TOP_CASE_TAC >> gvs[AllCaseEqs()])
QED
val () = cv_rule conditional_condition_def;
val () = cv_rule conditional_expression_def;
val () = cv_auto_trans tuple_copy_targets_ok_def;
val () = cv_rule finish_tuple_assignment_def;
val () = cv_auto_trans slice_bounds_ok_def;
val () = cv_auto_trans struct_constructor_fields_def;
val () = cv_rule unchecked_call_operands_def;
val () = cv_rule early_argument_def;
val () = cv_rule prepend_argument_def;
val () = cv_rule builtin_operation_def;
val () = cv_rule modular_operation_def;
val () = cv_rule abi_encode_def;
val () = cv_rule inline_array_start_def;
val () = cv_auto_trans inline_element_def;
val () = cv_rule inline_array_def;
val () = cv_rule unchecked_elements_def;
val () = cv_auto_trans (DB.fetch "-" "recordtype_elab_ctx_seldef_mode_def");
val () = cv_rule binary_left_def;
val () = cv_rule binary_right_def;
val () = cv_auto_trans
  (SIMP_RULE std_ss (rule_operation_def :: rule_comparison_def :: rule_ss)
    binary_operation_def);
val () = cv_auto_trans type_name_result_def;
val () = cv_rule literal_expression_def;
val () = cv_rule typed_operation_def;
val () = cv_auto_trans environment_expression_def;
val () = cv_auto_trans contract_code_def;
val () = cv_rule enum_value_def;
val () = cv_rule type_member_def;
val () = cv_rule new_array_def;
val () = cv_auto_trans
  (SIMP_RULE std_ss (rule_operation_def :: rule_ss) unary_operation_def);
val () = cv_auto_trans
  (SIMP_RULE std_ss (conversion_value_def :: rule_ss) type_conversion_def);
val () = cv_auto_trans normalize_type_names_def;
val () = cv_rule abi_decode_def;
val () = cv_auto_trans (DB.fetch "solidityImport" "recordtype_src_error_seldef_error_parameters_def");
val () = cv_auto_trans (DB.fetch "solidityImport" "recordtype_src_error_seldef_error_selector_def");
val () = cv_auto_trans error_argument_types_def;
val () = cv_auto_trans
  (SIMP_RULE std_ss (builtin_failure_result_def :: rule_ss) builtin_call_def);
val () = cv_auto_trans
  (SIMP_RULE std_ss (builtin_failure_result_def :: rule_ss) require_error_def);
val () = cv_rule struct_constructor_def;
val () = cv_rule slice_base_def;
val () = cv_rule index_range_access_def;
val () = cv_rule tuple_expression_def;
val () = cv_rule expand_values_def;
val () = cv_rule component_value_def;
val () = cv_rule prepend_component_def;
val () = cv_auto_trans prepend_elab_arg_def;

(* A missing dependency restarts the expression mutual translation. *)
val () = cv_auto_trans function_value_type_def;
val () = cv_rule function_value_def;
val () = cv_auto_trans is_array_member_def;
val () = cv_auto_trans direct_callee_def;
val () = cv_auto_trans function_signature_def;
val () = cv_auto_trans static_function_def;
val () = cv_rule internal_function_callee_def;
val () = cv_rule internal_function_call_def;
val () = cv_auto_trans external_call_operation_def;
val () = cv_rule external_call_def;
val () = cv_rule external_function_callee_def;
val () = cv_rule external_function_call_def;
val () = cv_rule call_options_def;
val () = cv_auto_trans low_level_data_def;
val () = cv_auto_trans low_level_external_kind_def;
val () = cv_rule low_level_call_def;
val () = cv_rule external_function_def;
val () = cv_rule function_member_def;
val () = cv_auto_trans (DB.fetch "-" "recordtype_elab_ctx_seldef_constants_def");
val () = cv_auto_trans call_argument_suffix_order_def;

val () = cv_auto_trans access_destination_def;
val () = cv_auto_trans access_type_def;
val () = cv_auto_trans value_access_def;
val () = cv_rule read_access_def;
val () = cv_rule location_access_def;
val () = cv_rule target_access_def;
val () = cv_rule identifier_value_def;
val () = cv_auto_trans access_binding_def;
val access_rule_ss = reference_rule_def :: rule_index_key_def ::
  rule_operation_def :: rule_ss;
fun cv_access_rule th = cv_auto_trans (SIMP_RULE std_ss access_rule_ss th);
val () = cv_access_rule identifier_access_def;
val () = cv_access_rule member_access_def;
val () = cv_rule index_base_def;
val () = cv_auto_trans index_type_def;
val () = cv_auto_trans index_key_def;
val () = cv_access_rule emit_index_def;
val () = cv_access_rule index_access_def;
val () = cv_rule group_access_def;
val () = cv_access_rule push_access_def;
val () = cv_auto_trans array_call_schedule_def;
val () = cv_auto_trans access_form_def;
val () = cv_rule assignment_snapshot_def;
val () = cv_access_rule assignment_def;
val () = cv_access_rule update_access_def;
val () = cv_rule tuple_assignment_base_def;
val () = cv_rule capture_tuple_target_def;
val () = cv_rule prepend_tuple_target_def;
val () = cv_rule nested_tuple_target_def;
val () = cv_rule array_call_receiver_def;
val () = cv_rule array_pop_def;
val () = cv_rule array_push_def;
val () = cv_rule refused_array_call_def;

(* A remaining size comparison sums projections from disjoint fields.
 * Expose the tuple spine from the projections in the goal. *)
fun cv_projection_cases_tac (goal as (_, conclusion)) context =
  let
    val projection = find_term
      (fn tm => (cvSyntax.is_cv_fst tm orelse cvSyntax.is_cv_snd tm) andalso
                is_var (rand tm))
      conclusion
  in
    Cases_on ‘^(rand projection)’ goal context
  end;

val elab_expr_pre_def = cv_auto_trans_pre_rec
  "elab_expr_pre elab_args_pre elab_values_pre elab_components_pre elab_access_pre elab_arg_values_pre elab_destinations_pre elab_inline_elements_pre elab_base_pre"
  elab_expr_def (
  WF_REL_TAC ‘measure (λx. case x of
     INL (ctx, n, e) => 4 * cv_size e + 2
   | INR (INL (ctx, n, id, early, order, tys, es)) => 4 * cv_size es + 1
   | INR (INR (INL (ctx, n, e))) => 4 * cv_size e + 3
   | INR (INR (INR (INL (ctx, n, cs)))) => 4 * cv_size cs
   | INR (INR (INR (INR (INL (ctx, n, e))))) => 4 * cv_size e + 1
   | INR (INR (INR (INR (INR (INL (ctx, n, es)))))) => 4 * cv_size es
   | INR (INR (INR (INR (INR (INR (INL (ctx, n, cs))))))) => 4 * cv_size cs + 3
   | INR (INR (INR (INR (INR (INR (INR (INL (ctx, n, a, element, i, es)))))))) => 4 * cv_size es + 2
   | INR (INR (INR (INR (INR (INR (INR (INR ((ctx, n, e))))))))) => 4 * cv_size e + 3)’ >>
  rpt conj_tac >>
  (cv_termination_tac >>
   rpt IF_CASES_TAC >> gvs[] >>
   simp[cvTheory.cv_size_def] >>
   rpt (cv_projection_cases_tac >> cv_termination_tac))
);

val unfold_elab_expr_pre_tac = PURE_ONCE_REWRITE_TAC [elab_expr_pre_def];

Theorem elab_pre_bounded[local]:
  !b.
  (!ctx n e. 4 * src_expr_size e + 2 < b ==> elab_expr_pre ctx n e) /\
  (!ctx n id early order tys es. 4 * list_size src_expr_size es + 1 < b ==>
     elab_args_pre ctx n id early order tys es) /\
  (!ctx n e. 4 * src_expr_size e + 3 < b ==> elab_values_pre ctx n e) /\
  (!ctx n cs. 4 * list_size (option_size src_expr_size) cs < b ==>
     elab_components_pre ctx n cs) /\
  (!ctx n e. 4 * src_expr_size e + 1 < b ==> elab_access_pre ctx n e) /\
  (!ctx n es. 4 * list_size src_expr_size es < b ==> elab_arg_values_pre ctx n es) /\
  (!ctx n cs. 4 * list_size (option_size src_expr_size) cs + 3 < b ==>
     elab_destinations_pre ctx n cs) /\
  (!ctx n a element i es. 4 * list_size src_expr_size es + 2 < b ==>
     elab_inline_elements_pre ctx n a element i es) /\
  (!ctx n e. 4 * src_expr_size e + 3 < b ==> elab_base_pre ctx n e)
Proof
  completeInduct_on ‘b’ >> rpt conj_tac >> rpt gen_tac >> disch_tac >>
  qpat_x_assum ‘!m. m < b ==> _’ (drule_then strip_assume_tac) >>
  (* Unfold once per elaborator, then use the size bound per clause. *)
  FIRST [unfold_elab_expr_pre_tac >> rpt conj_tac >>
         FIRST [rpt gen_tac >> rpt (disch_then strip_assume_tac) >>
                rpt BasicProvers.VAR_EQ_TAC >>
                ASM_SIMP_TAC elab_size_ss [] >>
                rpt (BasicProvers.PURE_TOP_CASE_TAC >>
                     ASM_SIMP_TAC elab_size_ss [])]]
QED

Theorem elab_expr_pre[cv_pre,local]:
  (∀ctx n v. elab_expr_pre ctx n v) ∧
  (∀ctx n id early order tys es. elab_args_pre ctx n id early order tys es) ∧
  (∀ctx n e. elab_values_pre ctx n e) ∧
  (∀ctx n cs. elab_components_pre ctx n cs) ∧
  (∀ctx n e. elab_access_pre ctx n e)
Proof
  conj_tac >-
    (rpt gen_tac >> irule (cj 1 elab_pre_bounded) >>
     qexists_tac ‘4 * src_expr_size v + 3’ >> simp[]) >>
  conj_tac >-
    (rpt gen_tac >> irule (cj 2 elab_pre_bounded) >>
     qexists_tac ‘4 * list_size src_expr_size es + 2’ >> simp[]) >>
  conj_tac >-
    (rpt gen_tac >> irule (cj 3 elab_pre_bounded) >>
     qexists_tac ‘4 * src_expr_size e + 4’ >> simp[]) >>
  conj_tac >-
    (rpt gen_tac >> irule (cj 4 elab_pre_bounded) >>
     qexists_tac ‘4 * list_size (option_size src_expr_size) cs + 1’ >> simp[]) >>
  rpt gen_tac >> irule (cj 5 elab_pre_bounded) >>
  qexists_tac ‘4 * src_expr_size e + 2’ >> simp[]
QED

Theorem elab_arg_values_pre[cv_pre,local]:
  ∀ctx n es. elab_arg_values_pre ctx n es
Proof
  rpt gen_tac >> irule (cj 6 elab_pre_bounded) >>
  qexists_tac ‘4 * list_size src_expr_size es + 1’ >> simp[]
QED

val () = cv_auto_trans elab_condition_def;
val () = cv_auto_trans statement_context_def;
val () = cv_rule prepend_statement_def;
val () = cv_rule statement_scope_def;
val () = cv_rule expression_statement_def;
val () = cv_auto_trans
  (REWRITE_RULE [GSYM byteTheory.word_of_bytes_be_def] event_topic_def);
val () = cv_auto_trans event_parameter_def;
val () = cv_auto_trans emit_arguments_def;

val () = cv_rule declare_value_def;
val declare_values_pre_def =
  cv_auto_trans_pre "declare_values_pre" declare_values_def;

Theorem declare_values_pre[cv_pre,local]:
  ∀ctx n id ds vs. declare_values_pre ctx n id ds vs
Proof
  ho_match_mp_tac declare_values_ind >> rpt strip_tac >>
  simp[Once declare_values_pre_def]
QED

val () = cv_auto_trans return_atoms_def;
val () = cv_auto_trans elab_enum_environment_def;
val () = cv_auto_trans elab_assembly_function_member_def;
val () = cv_rule elab_assembly_reference_def;
val () = cv_rule prepend_assembly_reference_def;
val elab_assembly_references_pre_def =
  cv_auto_trans_pre "elab_assembly_references_pre" elab_assembly_references_def;

Theorem elab_assembly_references_pre[cv_pre,local]:
  ∀ctx n id refs. elab_assembly_references_pre ctx n id refs
Proof
  ho_match_mp_tac elab_assembly_references_ind >> rpt strip_tac >>
  simp[Once elab_assembly_references_pre_def] >> rw[] >> gvs[]
QED
val () = cv_rule return_write_def;
val () = cv_auto_trans return_writes_def;
val () = cv_rule placeholder_call_def;
val () = cv_rule return_default_def;
val return_defaults_pre_def =
  cv_auto_trans_pre "return_defaults_pre" return_defaults_def;

Theorem return_defaults_pre[cv_pre,local]:
  ∀rs n. return_defaults_pre n rs
Proof
  Induct >> simp[Once return_defaults_pre_def]
QED



val () = cv_auto_trans caught_operation_def;
val () = cv_rule caught_call_def;
val () = cv_auto_trans try_operation_def;
val () = cv_auto_trans call_types_def;
val () = cv_auto_trans handler_blockers_def;
val () = cv_rule try_call_def;
val () = cv_rule catch_binding_def;
val bind_failed_pre_def = cv_auto_trans_pre "bind_failed_pre" bind_failed_def;

Theorem bind_failed_pre[cv_pre,local]:
  ∀ds ctx. bind_failed_pre ctx ds
Proof
  Induct >> simp[Once bind_failed_pre_def]
QED

val () = cv_auto_trans after_failure_def;
val () = cv_auto_trans handler_context_def;
val () = cv_rule try_success_def;
val () = cv_auto_trans try_failure_data_def;
val () = cv_rule try_statement_def;
val () = cv_rule catch_parameters_def;
val () = cv_rule catch_clause_def;

val () = cv_rule default_declaration_def;
val () = cv_rule declaration_statement_def;
val () = cv_auto_trans optional_after_failure_def;
val () = cv_rule if_statement_def;
val () = cv_rule while_statement_def;
val () = cv_auto_trans valid_for_part_def;
val () = cv_rule for_statement_def;
val () = cv_rule placeholder_statement_def;
val () = cv_rule loop_control_def;
val () = cv_rule return_statement_def;
val () = cv_rule return_values_def;
val () = cv_rule event_arguments_def;
val () = cv_rule emit_statement_def;
val () = cv_rule revert_statement_def;
val () = cv_rule assembly_statement_def;
val () = cv_rule unsupported_statement_def;

val elab_stmts_pre_def = cv_auto_trans_pre_rec
  "elab_stmts_pre elab_stmt_pre elab_for_init_pre elab_catches_pre" elab_stmts_def (
  WF_REL_TAC ‘measure (λx. case x of
     INL (ctx, n, ss) => cv_size ss
   | INR (INL (ctx, n, st)) => cv_size st
   | INR (INR (INL (ctx, n, st))) => cv_size st
   | INR (INR (INR (ctx, n, failure, write_selector, cs))) => cv_size cs)’ >>
  cv_termination_tac
);

val unfold_elab_stmts_pre_tac = PURE_ONCE_REWRITE_TAC [elab_stmts_pre_def];

(* By the size of the syntax, so that each hypothesis is for every context;
 * the precondition is unfolded once before splitting on the statement. *)
Theorem elab_stmts_pre_bounded[local]:
  !b.
  (!ctx n ss. list_size src_stmt_size ss < b ==> elab_stmts_pre ctx n ss) /\
  (!ctx n st. src_stmt_size st < b ==> elab_stmt_pre ctx n st) /\
  (!ctx n st. option_size src_stmt_size st < b ==> elab_for_init_pre ctx n st) /\
  (!ctx n failure write_selector cs.
      list_size src_catch_size cs < b ==>
      elab_catches_pre ctx n failure write_selector cs)
Proof
  completeInduct_on ‘b’ >> rpt conj_tac >> rpt gen_tac >> disch_tac >>
  qpat_x_assum ‘!m. m < b ==> _’ (drule_then strip_assume_tac) >>
  FIRST [unfold_elab_stmts_pre_tac >> rpt conj_tac >>
         FIRST [rpt gen_tac >> rpt (disch_then strip_assume_tac) >>
                rpt BasicProvers.VAR_EQ_TAC >>
                ASM_SIMP_TAC elab_size_ss
                  [elab_expr_pre, elab_arg_values_pre, declare_values_pre,
                   elab_assembly_references_pre, bind_failed_pre]]]
QED

Theorem elab_stmts_pre[cv_pre,local]:
  (∀ctx n ss. elab_stmts_pre ctx n ss) ∧
  (∀ctx n st. elab_stmt_pre ctx n st) ∧
  (∀ctx n st. elab_for_init_pre ctx n st) ∧
  (∀ctx n failure write_selector cs.
      elab_catches_pre ctx n failure write_selector cs)
Proof
  rpt conj_tac >> rpt gen_tac >| [
    irule (cj 1 elab_stmts_pre_bounded) >>
    qexists_tac ‘list_size src_stmt_size ss + 1’,
    irule (cj 2 elab_stmts_pre_bounded) >>
    qexists_tac ‘src_stmt_size st + 1’,
    irule (cj 3 elab_stmts_pre_bounded) >>
    qexists_tac ‘option_size src_stmt_size st + 1’,
    irule (cj 4 elab_stmts_pre_bounded) >>
    qexists_tac ‘list_size src_catch_size cs + 1’] >>
  FIRST [simp[]]
QED

val () = cv_auto_trans variable_binding_def;
val () = cv_auto_trans core_bindings_def;
val () = cv_auto_trans define_parameters_def;
val () = cv_rule bind_parameters_def;
val () = cv_auto_trans getter_parameters_def;
val elab_modifier_args_pre_def =
  cv_auto_trans_pre "elab_modifier_args_pre" elab_modifier_args_def;

Theorem elab_modifier_args_pre[cv_pre,local]:
  ∀ctx n id tys es. elab_modifier_args_pre ctx n id tys es
Proof
  ho_match_mp_tac elab_modifier_args_ind >> rpt strip_tac >>
  simp[Once elab_modifier_args_pre_def, elab_expr_pre]
QED
val () = cv_rule modifier_args_def;
val () = cv_rule level_procedure_def;
val () = cv_rule modifier_body_def;
val () = cv_rule level_entry_def;
val () = cv_rule prepend_level_def;
val elab_levels_pre_def = cv_auto_trans_pre "elab_levels_pre" elab_levels_def;

Theorem elab_levels_pre[cv_pre,local]:
  ∀ms ctx modifiers ps rps qs entry rs x n ss.
    elab_levels_pre ctx modifiers ps rps qs entry rs x n ms ss
Proof
  Induct >- simp[Once elab_levels_pre_def, elab_stmts_pre] >>
  Cases >>
  simp[Once elab_levels_pre_def, elab_stmts_pre, elab_modifier_args_pre]
QED

val () = cv_rule function_entry_def;
val () = cv_rule function_levels_def;
val () = cv_auto_trans function_ctx_def;
val () = cv_auto_trans bound_variables_def;
val () = cv_rule elab_function_def;
val () = cv_rule prepend_procedures_def;
val () = cv_auto_trans contract_ctx_def;
val () = cv_auto_trans elab_functions_def;
val () = cv_rule getter_step_def;
val () = cv_auto_trans getter_location_def;
val () = cv_rule getter_read_def;
val () = cv_rule prepend_atoms_def;
val () = cv_auto_trans getter_reads_def;
val () = cv_rule getter_body_def;
val () = cv_auto_trans elab_getter_def;
val () = cv_auto_trans elab_getters_def;
val () = cv_rule constant_procedure_def;
val () = cv_rule elab_constant_procedures_def;
val () = cv_auto_trans elab_constant_def;
val () = cv_auto_trans elab_constants_def;
val () = cv_auto_trans number_constants_def;
val () = cv_auto_trans constant_bindings_def;
val () = cv_auto_trans external_functions_def;
val () = cv_auto_trans special_function_def;
val () = cv_auto_trans base_arguments_def;
val elab_base_arguments_pre_def =
  cv_auto_trans_pre "elab_base_arguments_pre" elab_base_arguments_def;

Theorem elab_base_arguments_pre[cv_pre,local]:
  ∀ctx fs n v. elab_base_arguments_pre ctx fs n v
Proof
  ho_match_mp_tac elab_base_arguments_ind >> rw[] >>
  simp[Once elab_base_arguments_pre_def] >> rw[] >>
  Cases_on ‘ctx’ >> gvs[fetch "-" "elab_ctx_fn_updates"]
QED

val () = cv_auto_trans variable_with_id_def;
val () = cv_rule initializer_statement_def;
val elab_initializers_pre_def =
  cv_auto_trans_pre "elab_initializers_pre" elab_initializers_def;

Theorem elab_initializers_pre[cv_pre,local]:
  ∀ctx n x vs inits. elab_initializers_pre ctx n x vs inits
Proof
  ho_match_mp_tac elab_initializers_ind >> rw[] >>
  simp[Once elab_initializers_pre_def] >> rw[] >> gvs[]
QED
val () = cv_rule constructor_body_def;
val () = cv_auto_trans elab_constructors_def;
val () = cv_rule elab_creation_def;
val () = cv_auto_trans creation_payable_def;
val () = cv_auto_trans elaborated_functions_def;
val () = cv_auto_trans elaborated_library_functions_def;
val () = cv_auto_trans unsupported_functions_def;
val () = cv_auto_trans unsupported_creation_def;
val () = cv_auto_trans constant_entries_def;
val () = cv_auto_trans resolve_constant_bindings_def;
val () = cv_auto_trans live_constants_def;
val () = cv_auto_trans dropped_constants_def;
val () = cv_auto_trans operation_references_def;
val () = cv_auto_trans stmt_references_def;
val () = cv_auto_trans reference_name_def;
val () = cv_auto_trans reference_values_def;
val () = cv_auto_trans procedure_references_def;
val () = cv_auto_trans reached_procedures_def;
val () = cv_auto_trans creation_dispatch_def;
val () = cv_auto_trans contract_type_blockers_def;
val () = cv_auto_trans elaborate_contract_def;
val () = cv_auto_trans table_blockers_def;
val () = cv_auto_trans contract_blockers_def;
val () = cv_auto_trans elaborate_unit_reason_def;
val () = cv_auto_trans elaborate_unit_def;
val () = cv_auto_trans diagnostic_function_def;
val () = cv_auto_trans contract_elaboration_failures_def;
val () = cv_auto_trans unit_elaboration_failures_def;
