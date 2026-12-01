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
 * runs the most derived override of the function it names (call_table), and
 * a super call the function super_table finds along the bases after the
 * caller's; the functions no other overrides are elaborated, and the external
 * and public ones among them, receive and fallback form the dispatch table.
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

(* What an expression or statement sees: the functions callable by id, and
 * those super calls run, by the declaration they name; the struct, enum
 * (member count) and event declarations; the variables in lexical scope; the
 * state variables it may read and write (none in a pure or library
 * function), and those inline assembly may name by slot and offset; the
 * immutables and constants (with the id of the constant's wrapping
 * procedure); the enclosing function's return variables and, in a modifier,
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
    supers : (num # src_function) list;
    structs : src_struct list;
    enums : (num # num) list;
    events : (num # src_event) list;
    variables : (num # sol_type) list;
    state : (num # sol_type) list;
    locations : (num # sol_type) list;
    immutables : (num # sol_type) list;
    constants : (num # sol_type # num) list;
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
            | ElabTuple (sol_type list)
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
  reject (b : num # string) r = INR (b :: blockers r)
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
  (expr_id (SrcSuperCall info _ _ _ _ _) = info.node_id) ∧
  (expr_id (SrcBaseCall info _ _ _ _ _) = info.node_id) ∧
  (expr_id (SrcStaticFunction info _ _ _) = info.node_id) ∧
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
    | ElabTuple _ => INR "tuple used as a value"
End

(* A copy of a local, so that later writes in the same expression do not
 * change the value already evaluated.
 *)
Definition snapshot_def:
  snapshot n a vt =
    case (a, vt) of
      (BoundAtom _, ElabType ty) =>
        (bind_value n ty (ConvertOperation ty a), n + 1)
    | _ => (([], a), n)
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

(* The variable an identifier annotated with tid names, of that type. *)
Definition variable_destination_def:
  variable_destination ctx (n : num) x tid =
    case ALOOKUP ctx.variables x of
      SOME ty =>
        if source_type_matches ty tid then SOME (([], LocalDestination x ty), n)
        else NONE
    | NONE =>
        (case ALOOKUP ctx.state x of
           SOME ty =>
             if ¬source_type_matches ty tid then NONE else
             SOME (([DefineStmt (AstId n) (ReferenceType ty)
                       (StateReferenceOperation (AstId x))],
                    ReferenceDestination (BoundAtom (AstId n)) ty), n + 1)
         | NONE =>
             case ALOOKUP ctx.immutables x of
               SOME ty =>
                 if ¬source_type_matches ty tid then NONE else
                 SOME (([DefineStmt (AstId n) (ReferenceType ty)
                           (ImmutableReferenceOperation (AstId x))],
                        ImmutableDestination (BoundAtom (AstId n)) ty), n + 1)
             | NONE => NONE)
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

(* A captured location is read with its type, retaining aggregate references. *)
Definition read_location_def:
  read_location (id : num) result =
    case result of
      INL ((ss, ref, ty), n) =>
        if is_stored_scalar_type ty ∨
           located_object_shape StorageLoc ty then
          let (rs, a) = bind_value n (read_value_type ty) (ReadOperation ty ref) in
          INL ((ss ++ rs, a, ElabType (read_value_type ty)), n + 1)
        else INR [(id, "read of a value of this type")]
    | INR bs => INR bs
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

Definition write_destination_def:
  write_destination t target a =
    capture_destination t target ++ [store_target t (destination_type target) a]
End

(* Assigning a storage byte sequence or array copies contents, converting an
 * array's elements as copy_convertible allows; a literal is copied from its
 * bytes, with no copy in memory first, as the compiler does. Binding a local
 * storage pointer continues to use the ordinary alias-preserving local
 * assignment. *)
Definition plain_assignment_def:
  plain_assignment n target a vt =
    case target of
      ReferenceDestination ref ty =>
        if copy_convertible (StorageLoc, ty) (StorageLoc, ty) then
          let source =
            case vt of
              ElabBytesLiteral =>
                if byte_sequence_type ty then INL (([], a), n)
                else INR "string literal conversion"
            | ElabType (LocatedT loc element) =>
                if copy_convertible (loc, element) (StorageLoc, ty) then INL (([], a), n)
                else INR "storage copy between these types"
            | _ => INR "storage copy between these types" in
          (case source of
             INR why => INR why
           | INL ((cs, src), n1) =>
               let source_ty = case vt of
                 ElabType src_ty => src_ty
               | _ => LocatedT MemoryLoc ty in
               let dst_ty = LocatedT StorageLoc ty in
               let (ds, dst) = bind_value n1 dst_ty (ReadOperation ty ref) in
               INL ((cs ++ ds ++ [CopyContentsStmt source_ty dst_ty src dst],
                     dst, dst_ty), n1 + 1))
        else if is_fixed_point_type ty then INR "store of a fixed-point value"
        else (case coerce n ty a vt of
           INL ((cs, value), n1) =>
             INL ((cs ++ write_destination n1 target value, value, ty), n1 + 1)
         | INR why => INR why)
    | _ =>
        let ty = destination_type target in
        (case coerce n ty a vt of
           INL ((cs, value), n1) =>
             INL ((cs ++ write_destination n1 target value, value, ty), n1 + 1)
         | INR why => INR why)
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

Definition compare_value_def:
  compare_value n ty cop x y =
    bind_value n BoolT (ScalarOperation ty UncheckedArithmetic cop [x; y])
End

Definition negate_value_def:
  negate_value n (ss, a) =
    let (ss', a') = bind_value n BoolT
                      (ScalarOperation BoolT UncheckedArithmetic BoolNotOp [a])
    in ((ss ++ ss', a'), n + 1)
End

(* The value of op applied to args at type ty, when op has a signature at
 * ty. The compiler's type checker leaves only fixed-point operations
 * without one, which its code generator refuses. *)
Definition operation_value_def:
  operation_value n ty mode op args =
    if IS_SOME (scalar_operator_signature op ty)
    then SOME (bind_value n ty (ScalarOperation ty mode op args))
    else NONE
End

(* Comparisons of two operands of type ty, by equality and less-than, when
 * the comparison has a signature at ty. *)
Definition comparison_def:
  comparison n ty op al ar =
    if IS_NONE (scalar_operator_signature
                  (if op = SrcEq ∨ op = SrcNe then EqualOp else LessThanOp) ty)
    then NONE
    else if op = SrcEq then SOME (compare_value n ty EqualOp al ar, n + 1)
    else if op = SrcNe then
      SOME (negate_value (n + 1) (compare_value n ty EqualOp al ar))
    else if op = SrcLt then SOME (compare_value n ty LessThanOp al ar, n + 1)
    else if op = SrcGt then SOME (compare_value n ty LessThanOp ar al, n + 1)
    else if op = SrcLe then
      SOME (negate_value (n + 1) (compare_value n ty LessThanOp ar al))
    else if op = SrcGe then
      SOME (negate_value (n + 1) (compare_value n ty LessThanOp al ar))
    else NONE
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
  (expr_assigns (SrcSuperCall _ _ _ args _ _) ⇔ exprs_assign args) ∧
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
  (call_value [] = ElabTuple []) ∧
  (call_value [ty] = ElabType ty) ∧
  (call_value tys = ElabTuple tys)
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
Definition external_call_value_def:
  external_call_value n kind selector params rets ss target opts atoms args =
    let value = option_value opts atoms in
    let gas = option_atom GasOption opts atoms in
    ((ss ++ [DefineStmt (AstId n) (call_result_type rets)
               (ExternalCallOperation kind selector params rets target value gas args)],
      BoundAtom (AstId n), call_value rets), n + 1)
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
    case target of
      ReferenceDestination _ ty =>
        if copy_convertible (StorageLoc, ty) (StorageLoc, ty) then
          (case plain_assignment n target a vt of
             INL ((ss, _, _), n1) => INL (ss, n1)
           | INR why => INR [(id, why)])
        else if is_fixed_point_type ty then INR [(id, "store of a fixed-point value")]
        else
          (case coerce n ty a vt of
             INL ((ss, value), n1) => INL (ss ++ [store_target t ty value], n1)
           | INR why => INR [(id, why)])
    | ElementDestination _ _ _ =>
        (case plain_assignment n target a vt of
           INL ((ss, _, _), n1) => INL (ss, n1)
         | INR why => INR [(id, why)])
    | _ =>
        let ty = destination_type target in
        (case coerce n ty a vt of
           INL ((ss, value), n1) => INL (ss ++ [store_target t ty value], n1)
         | INR why => INR [(id, why)])
End

Definition tuple_writes_def:
  (tuple_writes n (id : num) [] [] = INL ([], n)) ∧
  (tuple_writes n id (NONE :: cs) (_ :: vs) = tuple_writes n id cs vs) ∧
  (tuple_writes n id (SOME (t, target) :: cs) ((a, vt) :: vs) =
    case tuple_writes n id cs vs of
      INL (ws, n1) =>
        (case tuple_write n1 id t target a vt of
           INL (ss, n2) => INL (ws ++ ss, n2)
         | INR bs => INR bs)
    | INR bs => INR (blockers (tuple_write n id t target a vt) ++ bs)) ∧
  (tuple_writes n id _ _ = INR [(id, "unsupported tuple assignment")])
End

(* A conditional's components are joined through separate locals. Branch
 * preludes and conversions run only in the selected arm. *)
Definition conditional_targets_def:
  (conditional_targets n [] [] [] = SOME ([], [], [], [], n)) ∧
  (conditional_targets n (ty :: tys) (a :: as) (b :: bs) =
    case (join_operation ty, conditional_targets (n + 3) tys as bs) of
      (SOME op, SOME (ds, ts, fs, vs, n1)) =>
        let (ss, v) = bind_value n ty op in
        SOME (ss ++ ds, assign_local (n + 1) n ty a ++ ts,
              assign_local (n + 2) n ty b ++ fs, v :: vs, n1)
    | _ => NONE) ∧
  (conditional_targets n _ _ _ = NONE)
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

(* The destination groups of a hole: none for each value of the right-hand
 * expression r, which a nested tuple's leaves each give one of, so the values
 * are evaluated and discarded. NONE: an empty component. *)
Definition hole_groups_def:
  (hole_groups r =
    case r of
      SrcTupleExpression _ [SOME r'] _ =>
        if tuple_destination r' then hole_groups r' else SOME [[]]
    | SrcTupleExpression _ rs _ => hole_components rs
    | _ => SOME [[]]) ∧
  (hole_components [] = SOME []) ∧
  (hole_components (SOME r :: rs) =
    case (hole_groups r, hole_components rs) of
      (SOME gs, SOME hs) => SOME (gs ++ hs)
    | _ => NONE) ∧
  (hole_components _ = NONE)
Termination
  WF_REL_TAC ‘measure (λx. case x of
     INL r => src_expr_size r
   | INR rs => list_size (option_size src_expr_size) rs)’ >>
  rw[src_expr_size_def, listTheory.list_size_def, basicSizeTheory.option_size_def]
End

(* The components of a tuple-typed value that is not a tuple expression (a
 * call, a conditional) fill a tuple of destinations, which cannot nest. *)
Definition spread_group_def:
  spread_group ds =
    if EVERY (λd. case d of SOME e => ¬tuple_destination e | NONE => T) ds
    then SOME [ds] else NONE
End

(* A tuple assignment's destinations d matched against its right-hand side r
 * level by level, as the compiler matches them: for each value of the
 * right-hand side, in source order, the destinations it fills. A nested
 * right-hand tuple's leaves give one value each, a call several only to a
 * tuple of destinations. A hole takes all the values of its right-hand
 * subtree. NONE: the shapes differ. *)
Definition tuple_groups_def:
  (tuple_groups d r =
    case d of
      NONE =>
        (case hole_groups r of
           SOME (_ :: gs) => SOME ([NONE] :: gs)
         | _ => NONE)
    | SOME (SrcTupleExpression _ [SOME d'] _) =>
        if tuple_destination d' then tuple_groups (SOME d') r else SOME [[d]]
    | SOME (SrcTupleExpression _ ds _) =>
        (case r of
           SrcTupleExpression _ [SOME r'] _ =>
             if tuple_destination r' then tuple_groups d r' else spread_group ds
         | SrcTupleExpression _ rs _ => component_groups ds rs
         | _ => spread_group ds)
    | SOME _ => SOME [[d]]) ∧
  (component_groups [] [] = SOME []) ∧
  (component_groups (d :: ds) (SOME r :: rs) =
    case (tuple_groups d r, component_groups ds rs) of
      (SOME gs, SOME hs) => SOME (gs ++ hs)
    | _ => NONE) ∧
  (component_groups _ _ = NONE)
Termination
  WF_REL_TAC ‘measure (λx. case x of
     INL (d, r) => option_size src_expr_size d + src_expr_size r
   | INR (ds, rs) =>
       list_size (option_size src_expr_size) ds + list_size (option_size src_expr_size) rs)’ >>
  rw[src_expr_size_def, listTheory.list_size_def, basicSizeTheory.option_size_def]
End

(* The values for the destination groups: a value filling no destination
 * dropped, one filling one as it is, one filling several split into its
 * components. *)
Definition spread_values_def:
  (spread_values n [] [] = SOME ([], [], n)) ∧
  (spread_values n ((ds : src_expr option list) :: dss) ((a, vt) :: vs) =
    case (if ds = [] then SOME ([], [], n)
          else if LENGTH ds = 1 then SOME ([], [(a, vt)], n)
          else case vt of
                 ElabTuple tys =>
                   if LENGTH tys = LENGTH ds then SOME (tuple_components n a 0 tys)
                   else NONE
               | _ => NONE) of
      SOME (ss, vs1, n1) =>
        (case spread_values n1 dss vs of
           SOME (ss', vs2, n2) => SOME (ss ++ ss', vs1 ++ vs2, n2)
         | NONE => NONE)
    | NONE => NONE) ∧
  (spread_values n _ _ = NONE)
End

(* Snapshots of the bound values of a tuple right-hand side. *)
Definition snapshot_values_def:
  (snapshot_values n [] = ([], [], n)) ∧
  (snapshot_values n ((a, vt) :: vs) =
    case snapshot n a vt of
      ((ss, a'), n') =>
        case snapshot_values n' vs of
          (ss', vs', n'') => (ss ++ ss', (a', vt) :: vs', n''))
End

(* A failure without a message has no argument evaluation or encoding. *)
Definition builtin_failure_def:
  builtin_failure builtin =
    if builtin = AssertBuiltin then PanicStmt 1 else
    RevertStmt (ConstantAtom (BytesValue []))
End

(* A built-in call returns the empty tuple after its conditional failure. *)
Definition builtin_result_def:
  builtin_result n ss condition failure =
    ((ss ++ (case condition of NONE => [failure]
                  | SOME c => [IfStmt c [] [failure]]) ++
            [DefineStmt (AstId n) (ProductType []) (TupleOperation [])],
          BoundAtom (AstId n), ElabTuple []), n + 1)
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

(* Every operand list goes through here: the operands' outcomes, each its
 * value or the blockers of its elaboration, converted to their targets in
 * order, ids being the operands' node ids and id the node's, for a count
 * mismatch. Every operand that fails, to elaborate or to convert, is
 * reported, under its own id. *)
Definition convert_operands_def:
  (convert_operands n (id : num) [] [] [] = INL ([], [], [], n)) ∧
  (convert_operands n id (i :: ids) (t :: ts) (INL (a, vt) :: os) =
    case convert_operand n t a vt of
      INL ((ss, ty, a'), n1) =>
        (case convert_operands n1 id ids ts os of
           INL (ss', tys, as, n2) => INL (ss ++ ss', ty :: tys, a' :: as, n2)
         | INR bs => INR bs)
    | INR why => INR ((i, why) :: blockers (convert_operands n id ids ts os))) ∧
  (convert_operands n id (_ :: ids) (_ :: ts) (INR bs :: os) =
    INR (bs ++ blockers (convert_operands n id ids ts os))) ∧
  (convert_operands n id _ _ os =
    INR ((id, "call with this argument count") :: FLAT (MAP blockers os)))
End

(* The operands' values when every outcome is one, else the blockers of
 * every operand that failed. *)
Definition outcome_values_def:
  (outcome_values [] = INL []) ∧
  (outcome_values (INL v :: os) =
    case outcome_values os of
      INL vs => INL (v :: vs)
    | INR bs => INR bs) ∧
  (outcome_values (INR bs :: os) = INR (bs ++ blockers (outcome_values os)))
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

(* A builtin on its operands' outcomes, folded on a literal when applicable
 * or bound after converting the operands to their targets. *)
Definition elab_builtin_def:
  elab_builtin n id ids op os =
    let (operands, result) = builtin_signature op in
    let literal = case os of
          [INL (ConstantAtom (BytesValue bs), ElabBytesLiteral)] =>
            builtin_literal_value op bs
        | _ => NONE in
    case literal of
      SOME value => INL (([], ConstantAtom value), n)
    | NONE =>
      case convert_operands n id ids (builtin_targets operands) os of
        INL (cs, _, atoms, n1) =>
          let (rs, r) = bind_value n1 result (BuiltinOperation op atoms) in
          INL ((cs ++ rs, r), n1 + 1)
      | INR bs => INR bs
End

(* The operation of abi.encode* on the values of its arguments, after any
 * statements converting the arguments: a selector given as an argument
 * converts to a bytes4 (a hex literal binds its bytes), a signature as
 * AbiSignature converts it, and the other arguments convert as abi_argument
 * does. *)
Definition selector_encoding_def:
  selector_encoding target (i : num) so r =
    case (so, r) of
      (INL (s, svt), INL (css, tys, args, n1)) =>
        (case convert_operand n1 target s svt of
           INL ((ss, _, s'), n2) =>
             INL ((css ++ ss, AbiEncodeOperation (SOME s') tys args), n2)
         | INR why => INR [(i, why)])
    | (INL (s, svt), INR bs) =>
        INR ((case convert_operand 0 target s svt of
                INL _ => []
              | INR why => [(i, why)]) ++ bs)
    | (INR sbs, _) => INR (sbs ++ blockers r)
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
               (INR ((id, "abi encoding of this type") :: FLAT (MAP blockers rest))))
    | (AbiWithSelector, _, _) => INR [(id, "missing selector")]
    | (AbiCall _, _, _) => INR [(id, "missing selector")]
    | (AbiWithSignature, _, _) => INR [(id, "missing signature")]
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

(* A call of an internal function or a super call, annotated with tid: as
 * many arguments as parameters, in a valid order, a callee that is not
 * external, and the callee's return types as its type. *)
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
Definition bind_internal_function_def:
  bind_internal_function n (callee : src_function) ty =
    bind_value n ty
      (ConvertOperation ty
         (ConstantAtom (InternalFunctionValue (INL (AstId callee.fn_info.node_id)))))
End

Definition function_value_def:
  function_value n id (callee : src_function) tid =
    case function_value_type callee tid of
      SOME ty =>
        let (ss, a) = bind_internal_function n callee ty in
        INL ((ss, a, ElabType ty), n + 1)
    | NONE => INR [(id, "unsupported function value")]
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

(* A missing named target has a call-site diagnostic. A computed callee that
 * failed already supplies its own blockers. *)
Definition callee_failure_def:
  callee_failure (id : num) callee prior =
    case callee of
      SrcIdentifier finfo _ _ _ =>
        (finfo.node_id, "call of an unsupported function") ::
          (case prior of NONE => [] | SOME bs => bs)
    | _ => case prior of NONE => [(id, "unsupported callee")] | SOME bs => bs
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

(* An elaborated member access root that is a memory or calldata struct: its
 * prelude, atom, location and struct id. A separate definition, so
 * elab_expr's fallback to elab_location is one case, not one per other root
 * type. *)
Definition struct_root_def:
  struct_root (r : ((core_stmt list # core_atom # elab_type) # num) +
                    (num # string) list) =
    case r of
      INL ((ss, ref, ElabType (LocatedT loc (StructT (AstId id)))), n1) =>
        if loc = StorageLoc then NONE else SOME ((ss, ref, loc, id), n1)
    | _ => NONE
End

(* Keep the recursive fallback outside the patterns on elaborated types. *)
Definition indexed_root_def:
  indexed_root (r : ((core_stmt list # core_atom # elab_type) # num) +
                     (num # string) list) =
    case r of
      INL ((ss, ref, ElabType ty), n) =>
        OPTION_MAP (λelement. (ss, ref, ty, element, n)) (indexed_element_type ty)
    | _ => NONE
End

Definition bytes_reference_root_def:
  bytes_reference_root (r : ((core_stmt list # core_atom # elab_type) # num) +
                             (num # string) list) =
    case r of
      INL ((ss, ref, ElabType (LocatedT loc BytesT)), n) => SOME (ss, ref, loc, n)
    | _ => NONE
End

Definition memory_reference_root_def:
  memory_reference_root (r : ((core_stmt list # core_atom # elab_type) # num) +
                              (num # string) list) =
    case r of
      INL ((ss, ref, ElabType (LocatedT MemoryLoc ty)), n) => SOME (ss, ref, ty, n)
    | _ => NONE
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
                    SOME (<| struct_id := AstId s.struct_info.node_id;
                             struct_fields := cvs; struct_slots := bytes DIV 32 |>
                          :: layouts))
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
Definition field_values_def:
  (field_values [] = []) ∧
  (field_values ((_, ty) :: fields) =
    ValueOf (element_type MemoryLoc ty) :: field_values fields)
End

(* Writes of the values as to the fields of the memory struct s, in order;
 * n numbers the captured targets. *)
Definition field_writes_def:
  (field_writes n s ((f, ty) :: fields) (a :: as) =
    let (ws, n1) = field_writes (n + 1) s fields as in
    ([CaptureReferenceFieldStmt (AstId n) s (FieldNavigation (AstId f));
      store_target n (element_type MemoryLoc ty) a] ++ ws, n1)) ∧
  (field_writes n s _ _ = ([], n))
End

(* Writes each value to its element of the memory array a, in order. *)
Definition element_writes_def:
  (element_writes n a element (i : num) (x :: xs) =
    let (ws, n1) = element_writes (n + 1) a element (i + 1) xs in
    ([CaptureReferenceFieldStmt (AstId n) a
        (IndexNavigation (ConstantAtom (IntegerValue (&i))));
      store_target n (element_type MemoryLoc element) x] ++ ws, n1)) ∧
  (element_writes n a element i [] = ([], n))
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
      case (arrange order vs, arrange order ids) of
        (SOME values, SOME nodes) =>
          (case convert_operands n id nodes (encoded_as params) (MAP INL values) of
             INL (ss, _, atoms, n1) =>
               INL (ss, RevertErrorStmt selector params atoms, n1)
           | INR bs => INR bs)
      | _ => INR [(id, "argument order")]
End

(* An expression the compiler annotated with tid may elaborate to a value of
 * type vt: a scalar of the annotated type, a storage pointer annotated as
 * a pointer or as the storage it refers to, or anything else whose
 * annotation decodes. *)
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
    INL ((ss ++ capture_destination n target ++
            [ResetTargetStmt (AstId n) ty],
          ConstantAtom (BoolValue F), ElabTuple []), n + 1)
End

Definition finish_transfer_def:
  finish_transfer revert_on_failure (id : num) (value_id : num) ss vs n =
    case vs of
      [(target, target_type); (value, value_type)] =>
        if target_type ≠ ElabType (AddressT PayableAddress)
        then INR [(id, "transfer operands")] else
        (case coerce n (UintT 256) value value_type of
           INL ((cs, value'), n1) =>
             INL ((ss ++ cs ++
                   [DefineStmt (AstId n1)
                      (if revert_on_failure then ProductType []
                       else SingleType BoolT)
                      (TransferOperation revert_on_failure target value')],
                   BoundAtom (AstId n1),
                   if revert_on_failure then ElabTuple []
                   else ElabType BoolT), n1 + 1)
         | INR why => INR [(value_id, why)])
    | _ => INR [(id, "transfer operands")]
End

(* Finish the source selfdestruct after its beneficiary has been elaborated.
 * The recursive expression call stays in elab_expr; this helper only checks
 * and lowers its result. *)
Definition finish_selfdestruct_def:
  finish_selfdestruct (id : num) (beneficiary_id : num) tid r =
    if tid ≠ "t_tuple$__$" then INR [(id, "unsupported selfdestruct call")] else
    case r of
      INL ((ss, a, vt), n) =>
        (case coerce n (AddressT PayableAddress) a vt of
           INL ((cs, a'), n1) =>
             INL ((ss ++ cs ++
                    [DefineStmt (AstId n1) (ProductType [])
                       (SelfDestructOperation a')],
                   ConstantAtom (BoolValue F), ElabTuple []), n1 + 1)
         | INR why => INR [(beneficiary_id, why)])
    | INR bs => INR bs
End

(* NONE requests the storage-location fallback. *)
Definition finish_array_length_def:
  finish_array_length (id : num) tid r =
    case r of
      INL ((ss, _, ElabType (FixedBytesT k)), n) =>
        SOME (if tid ≠ "t_uint8" then INR [(id, "type annotation mismatch")] else
          let (rs, a) = bind_value n (UintT 8)
            (ConvertOperation (UintT 8) (ConstantAtom (IntegerValue (&k)))) in
          INL ((ss ++ rs, a, ElabType (UintT 8)), n + 1))
    | _ =>
      if tid ≠ "t_uint256" then SOME (INR [(id, "type annotation mismatch")]) else
      case r of
        INL ((ss, ref, ElabType (LocatedT _ BytesT)), n) =>
          let (rs, a) = bind_value n (UintT 256) (ArrayLengthOperation ref) in
          SOME (INL ((ss ++ rs, a, ElabType (UintT 256)), n + 1))
      | INL ((ss, _, ElabType (LocatedT _ (ArrayT _ (SOME length)))), n) =>
          SOME (INL ((ss, ConstantAtom (IntegerValue (&length)),
                      ElabType (UintT 256)), n))
      | INL ((ss, ref, ElabType (LocatedT _ (ArrayT _ NONE))), n) =>
          let (rs, a) = bind_value n (UintT 256) (ArrayLengthOperation ref) in
          SOME (INL ((ss ++ rs, a, ElabType (UintT 256)), n + 1))
      | _ => NONE
End

Definition finish_array_location_length_def:
  finish_array_location_length (id : num) value_result location_result =
    case location_result of
      INL ((ss, _, ArrayT _ (SOME length)), n) =>
        INL ((ss, ConstantAtom (IntegerValue (&length)), ElabType (UintT 256)), n)
    | INL ((ss, ref, ArrayT _ NONE), n) =>
        let (rs, a) = bind_value n (UintT 256) (ArrayLengthOperation ref) in
        INL ((ss ++ rs, a, ElabType (UintT 256)), n + 1)
    | INL _ => INR [(id, ".length of this storage location")]
    | INR _ => reject (id, ".length of this expression") value_result
End

Definition finish_selector_def:
  finish_selector n ty ss bs =
    let (rs, a) = bind_value n ty (ConvertOperation ty (ConstantAtom (BytesValue bs))) in
    INL ((ss ++ rs, a, ElabType ty), n + 1)
End

(* A callee whose types are supported and that the call matches. *)
Definition checked_callee_def:
  checked_callee ctx id callee args order tid =
    case callee_types callee of
      SOME (params, rets) =>
        if ¬EVERY (memory_binding_ok ctx.enums ctx.structs) (params ++ rets)
        then INR (id, "unsupported parameter type")
        else if internal_call_ok callee rets args order tid
        then INL (callee, params, rets)
        else INR (id, "unsupported internal call signature")
    | NONE => INR (id, "unsupported parameter type")
End

(* The internal function an ordinary, super or explicit base call calls, with its
 * parameter and return types, or the reason it is not supported. *)
Definition call_target_def:
  call_target ctx e =
    case e of
      SrcFunctionCall info _ (SrcIdentifier finfo _ f _) args order tid =>
        (case ALOOKUP ctx.functions f of
           SOME callee => checked_callee ctx info.node_id callee args order tid
         | NONE => INR (finfo.node_id, "call of an unsupported function"))
    | SrcSuperCall info _ r args order tid =>
        (case ALOOKUP ctx.supers r of
           SOME callee => checked_callee ctx info.node_id callee args order tid
         | NONE => INR (info.node_id, "unresolved super call"))
    | SrcBaseCall info _ r args order tid =>
        (case ALOOKUP ctx.static_functions r of
           SOME callee => checked_callee ctx info.node_id callee args order tid
         | NONE => INR (info.node_id, "static call of an unsupported function"))
    | _ => INR (expr_id e, "unsupported callee")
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

Definition bind_call_def:
  bind_call through_value (callee : src_function) params rets r =
    case r of
      INL ((sa, atoms), n1) =>
        let f = AstId callee.fn_info.node_id in
        let (ss, op, n2) =
          if through_value then
            let ty = internal_function_type callee params rets in
            let (gs, g) = bind_internal_function n1 callee ty in
              (gs, FunctionValueCallOperation g atoms, n1 + 1)
          else ([], InternalCallOperation f atoms, n1) in
        INL ((ss ++ sa ++ [DefineStmt (AstId n2) (call_result_type rets) op],
              BoundAtom (AstId n2), call_value rets), n2 + 1)
    | INR bs => INR bs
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
             (case callee_types callee of
                SOME (ty :: ts, rs) =>
                  let fn_ty = internal_function_type callee (ty :: ts) rs in
                  if callee.fn_visibility = ExternalVisibility ∨
                     ¬memory_binding_ok ctx.enums ctx.structs fn_ty then
                    INR [(id, "unsupported function value")]
                  else INL (ty, SOME (callee, fn_ty))
              | _ => INR [(id, "unsupported function value")]))
End

Definition finish_attached_function_def:
  finish_attached_function ctx id target receiver =
    case receiver of
      INR bs => INR bs
    | INL ((ss, a, vt), n) =>
        case attached_function_target ctx id target of
          INR bs => INR bs
        | INL (ty, dispatch) =>
            if ¬memory_binding_ok ctx.enums ctx.structs ty then
              INR [(id, "unsupported receiver type")]
            else
              case coerce n ty a vt of
                INR why => INR [(id, why)]
              | INL ((cs, _), n1) =>
                  let (fs, n2) = case dispatch of
                    NONE => ([], n1)
                  | SOME (callee, fn_ty) =>
                      let (fs, _) = bind_internal_function n1 callee fn_ty in
                      (fs, n1 + 1) in
                  INL ((ss ++ cs ++ fs, ConstantAtom (BoolValue F), ElabTuple []), n2)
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
        INL (external_call_value next callee.ext_kind
               (ConstantAtom (BytesValue callee.ext_selector))
               params rets ss t opts (TAKE (LENGTH opts) atoms)
               (DROP (LENGTH opts) atoms))
    | _ => INR [(info.node_id, "unsupported external call")]
End

(* Capture both components of the callee before evaluating the operands. *)
Definition external_function_call_def:
  external_function_call n m params rets ss f opts r =
    case r of
      INL ((as_, atoms), next) =>
        let kind = if m = PureMut ∨ m = ViewMut then ExternalStaticCall
                   else ExternalCall in
        let (ts, target) = bind_value n (function_member_type FunctionAddress)
                            (FunctionMemberOperation FunctionAddress f) in
        let (qs, selector) = bind_value (n + 1) (function_member_type FunctionSelector)
                              (FunctionMemberOperation FunctionSelector f) in
        INL (external_call_value next kind selector params rets (ss ++ ts ++ qs ++ as_)
               target opts (TAKE (LENGTH opts) atoms) (DROP (LENGTH opts) atoms))
    | INR bs => INR bs
End

(* Creation shares external-call argument conversion and ABI admission. *)
Definition create_contract_def:
  create_contract ctx (info : node_info) callee opts operands order tid r =
    let shape =
      case all_some (MAP call_variable_type callee.create_parameters) of
        NONE => NONE
      | SOME params =>
          if ¬MEM GasOption opts ∧ ALL_DISTINCT opts ∧
             (MEM ValueOption opts ⇒ callee.create_mutability = PayableMut) ∧
             LENGTH operands = LENGTH opts + LENGTH params ∧
             argument_order_ok order (LENGTH params) ∧
             source_type_matches (AddressT NonpayableAddress) tid ∧
             EVERY (abi_binding_ok ctx.enums ctx.structs) params
          then SOME params else NONE in
    case (shape, r) of
      (NONE, _) => reject (info.node_id, "unsupported contract creation") r
    | (_, INR bs) => INR bs
    | (SOME params, INL ((ss, vs0), next)) =>
        (case (arrange order vs0, arrange order (expr_ids operands)) of
           (SOME vs, SOME ids) =>
             (case convert_operands next info.node_id ids
                (encoded_as ((MAP (λk. if k = SaltOption then FixedBytesT 32
                                      else UintT 256) opts) ++ params)) (MAP INL vs) of
                INL (cs, _, atoms, n1) =>
                  let options = TAKE (LENGTH opts) atoms in
                  let address = AddressT NonpayableAddress in
                  let code = callee.create_bytecode in
                  let value = option_value opts options in
                  let salt = option_atom SaltOption opts options in
                  let args = DROP (LENGTH opts) atoms in
                  INL ((ss ++ cs ++
                        [DefineStmt (AstId n1) (SingleType address)
                           (CreateContractOperation code params value salt args)],
                        BoundAtom (AstId n1), ElabType address), n1 + 1)
              | INR bs => INR bs)
         | _ => INR [(info.node_id, "argument order")])
End

Definition inline_array_type_def:
  inline_array_type tid =
    case decode_elementary_identifier tid of
      SOME (LocatedT MemoryLoc (ArrayT element (SOME k))) => SOME (element, k)
    | _ => NONE
End

Definition conditional_tuple_types_def:
  conditional_tuple_types tid =
    case decode_type_identifier tid of
      SOME (SrcTupleType tys) => SOME tys
    | _ => NONE
End

(* A storage component is a reference, as a read gives it. *)
Definition read_memory_types_def:
  read_memory_types enums structs tys =
    let ts = MAP read_value_type tys in
    if EVERY (memory_binding_ok enums structs) ts then SOME ts else NONE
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

Definition tuple_copy_targets_ok_def:
  tuple_copy_targets_ok enums structs targets =
    EVERY (λc. case c of
                   SOME (_, target) => copy_target_ok enums structs target
                 | NONE => T) targets
End

Definition slice_bounds_ok_def:
  slice_bounds_ok vs = EVERY (λ(a, vt). index_value_ok a vt) vs
End

Definition struct_constructor_fields_def:
  struct_constructor_fields structs id =
    OPTION_BIND (source_struct_members structs id) struct_field_types
End

(* Finish an argument list after its recursive operand walk has returned. *)
Definition finish_elab_args_def:
  finish_elab_args id order tys es r =
    case r of
      ((ss, os), n1) =>
        case (arrange order os, arrange order (expr_ids es)) of
          (SOME os', SOME ids) =>
            (case convert_operands n1 id ids tys os' of
               INL (cs, _, as, n2) =>
                 if EVERY ISL os then INL ((ss ++ cs, as), n2)
                 else INR (FLAT (MAP blockers os))
             | INR bs =>
                 (* an order that isn't a permutation can drop an operand *)
                 INR (if argument_order_ok order (LENGTH order) then bs
                      else bs ++ FLAT (MAP blockers os)))
        | _ => INR ((id, "argument order") :: FLAT (MAP blockers os))
End

Definition finish_builtin_operation_def:
  finish_builtin_operation id result args op r =
    case r of
      ((ss, os), n1) =>
        (case elab_builtin n1 id (expr_ids args) op os of
           INL ((cs, a), n2) => INL ((ss ++ cs, a, ElabType result), n2)
         | INR bs => INR bs)
End

Definition finish_modular_operation_def:
  finish_modular_operation id op args r =
    case r of
      ((ss, os), n1) =>
        (case convert_operands n1 id (expr_ids args)
               (values_of [UintT 256; UintT 256; UintT 256]) os of
           INL (cs, _, as, n2) =>
             let (rs, a) = bind_value n2 (UintT 256)
                             (ScalarOperation (UintT 256) CheckedArithmetic op as) in
             INL ((ss ++ cs ++ rs, a, ElabType (UintT 256)), n2 + 1)
         | INR bs => INR bs)
End

Definition finish_abi_encode_def:
  finish_abi_encode enums structs id ty form args r =
    case r of
      ((ss, os), n1) =>
        (case checked_abi_encoding enums structs n1 id (expr_ids args) form os of
           INL ((cs, op), n2) =>
             let (es, a) = bind_value n2 ty op in
             INL ((ss ++ cs ++ es, a, ElabType ty), n2 + 1)
         | INR bs => INR bs)
End

Definition prepend_elab_arg_def:
  prepend_elab_arg ss saved outcome r =
    let ((ss', os), n) = r in
    ((ss ++ saved ++ ss', outcome :: os), n)
End

(* The expressions elab_location takes as locations; a storage root of any
 * other form is a value, which must be a storage reference. *)
Definition location_form_def:
  location_form e =
    case e of
      SrcIdentifier _ _ _ _ => T
    | SrcMemberAccess _ _ _ _ => T
    | SrcIndexAccess _ _ _ _ => T
    | SrcFunctionCall _ _ (SrcArrayMember _ _ _ _) [] [] _ => T
    | SrcTupleExpression _ [SOME _] _ => T
    | SrcUnsupportedExpr _ _ _ => T
    | _ => F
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
        (case variable_destination ctx n x tid of
           SOME ((ls, target), n1) =>
             let ty = destination_type target in
             if ¬(is_stored_scalar_type ty ∨
                  located_object_shape StorageLoc ty ∨ located_value_type ty)
             then INR [(info.node_id, "read of a value of this type")] else
             let (read, n2) = read_destination n1 target in
             let (ss, a) = read in
             INL ((ls ++ ss, a, ElabType (read_value_type ty)), n2)
         | NONE =>
             case ALOOKUP ctx.constants x of
               SOME (ty, w) =>
                 if ¬source_type_matches ty tid
                 then INR [(info.node_id, "type annotation mismatch")] else
                 let p = if ctx.mode = CheckedArithmetic then x else w in
                 let (ss, a) = bind_value n ty (InternalCallOperation (AstId p) []) in
                 INL ((ss, a, ElabType ty), n + 1)
             | NONE =>
                 case ALOOKUP ctx.functions x of
                   SOME callee => function_value n info.node_id callee tid
                 | NONE => unknown_reference ctx info.node_id "unsupported identifier" x)
    | SrcStaticFunction info is_super r tid =>
        (case ALOOKUP (if is_super then ctx.supers else ctx.static_functions) r of
           SOME callee => function_value n info.node_id callee tid
         | NONE => INR [(info.node_id, "unsupported function value")])
    | SrcAttachedFunction info receiver target =>
        finish_attached_function ctx info.node_id target (elab_expr ctx n receiver)
    | SrcArrayLength info root_expr tid =>
        let r = elab_expr ctx n root_expr in
        (case finish_array_length info.node_id tid r of
           SOME result => result
         | NONE => finish_array_location_length info.node_id r
                     (elab_root ctx n root_expr))
    | SrcLiteral info kind value tid =>
        (if kind = BoolLiteral then
           if (value = "true" ∨ value = "false") ∧ tid = "t_bool" then
             INL (([], ConstantAtom (BoolValue (value = "true")), ElabType BoolT), n)
           else INR [(info.node_id, "unsupported literal")]
         else if kind ≠ NumberLiteral ∧ isPREFIX "t_stringliteral_" tid then
           INL (([], ConstantAtom (BytesValue (MAP (n2w o ORD) value)),
                 ElabBytesLiteral), n)
         else if kind ≠ NumberLiteral then INR [(info.node_id, "unsupported literal")]
         else if tid = "t_address" then
           (case fromDecString value of
              SOME i =>
                if i < 2 ** 160 then
                  INL (([], ConstantAtom (AddressValue (n2w i)),
                        ElabType (AddressT NonpayableAddress)), n)
                else INR [(info.node_id, "unsupported literal")]
            | NONE => INR [(info.node_id, "unsupported literal")])
         else
           case rational_constant tid of
             SOME (a, k) => INL (([], a, k), n)
           | NONE => INR [(info.node_id, "unsupported literal")])
    | SrcMemberAccess info root_expr member_id tid =>
        (case struct_root (elab_expr ctx n root_expr) of
           SOME ((ss, ref, loc, id), n1) =>
             (case source_struct_field ctx.structs id member_id of
                SOME fty =>
                  let ety = element_type loc fty in
                  ensure (source_type_matches ety tid) (info.node_id, "type annotation mismatch")
                  (let (rs, a) = bind_value (n1 + 1) ety
                                   (ReadOperation ety (BoundAtom (AstId n1))) in
                   INL ((ss ++ DefineStmt (AstId n1) (ReferenceType ety)
                                 (NavigateOperation ety ref (FieldNavigation (AstId member_id))) ::
                               rs, a, ElabType ety), n1 + 2))
              | NONE => INR [(info.node_id, "unsupported struct member")])
         | NONE => read_location info.node_id (elab_location ctx n expression))
    | SrcIndexAccess info root_expr index tid =>
        (case indexed_root (elab_expr ctx n root_expr) of
           SOME (ss, root, ty, element, n1) =>
             let (captured, next) = snapshot n1 root (ElabType ty) in
             let (saved, root') = captured in
             (* Storage aggregate elements have an unlocated source annotation. *)
             let source_element = case element of
               LocatedT StorageLoc t => t | _ => element in
             ensure (source_type_matches source_element tid)
               (info.node_id, "type annotation mismatch")
               (case elab_expr ctx next index of
                  INL ((si, i, vt), n2) =>
                    if ¬index_value_ok i vt then INR [(expr_id index, "index of this type")] else
                    (case coerce n2 (UintT 256) i vt of
                       INL ((cs, i'), n3) =>
                         let (rs, a) = bind_value n3 element (ArrayIndexOperation root' i') in
                         INL ((ss ++ saved ++ si ++ cs ++ rs, a, ElabType element), n3 + 1)
                     | INR why => INR [(expr_id index, why)])
                | INR bs => INR bs)
         | NONE => read_location info.node_id (elab_location ctx n expression))
    | SrcIndexRangeAccess info base_expr start end_bound tid =>
        (case elab_expr ctx n base_expr of
           INL ((ss, ref, ElabType (LocatedT CalldataLoc ty)), n1) =>
             if ¬(source_type_matches (LocatedT CalldataLoc ty) tid ∧
                  (byte_sequence_type ty ∨ case ty of
                     ArrayT element NONE =>
                       static_binding_ok ctx.enums ctx.structs element | _ => F))
             then INR [(info.node_id, "unsupported calldata slice type")] else
             let (saved, n2) = snapshot n1 ref (ElabType (LocatedT CalldataLoc ty)) in
             let (sc, ref') = saved in
             let es = case (start, end_bound) of
                        (NONE, NONE) => []
                      | (SOME a, NONE) => [a]
                      | (NONE, SOME b) => [b]
                      | (SOME a, SOME b) => [a; b] in
             (case operand_values (elab_arg_values ctx n2 es) of
                INL ((bs, vs), n3) =>
                  if ¬slice_bounds_ok vs
                  then INR [(info.node_id, "slice bound of this type")] else
                  (case convert_operands n3 info.node_id (expr_ids es)
                          (REPLICATE (LENGTH es) (ValueOf (UintT 256))) (MAP INL vs) of
                     INL (cs, _, atoms, n4) =>
                       (case (case (start, end_bound, atoms) of
                                (NONE, NONE, []) =>
                                  SOME (ConstantAtom (IntegerValue 0), NONE)
                              | (SOME _, NONE, [a]) => SOME (a, NONE)
                              | (NONE, SOME _, [b]) =>
                                  SOME (ConstantAtom (IntegerValue 0), SOME b)
                              | (SOME _, SOME _, [a; b]) => SOME (a, SOME b)
                              | _ => NONE) of
                          NONE => INR [(info.node_id, "invalid slice bounds")]
                        | SOME (first, last) =>
                          let result_ty = LocatedT CalldataLoc ty in
                          let (rs, value) = bind_value n4 result_ty
                                             (CalldataSliceOperation ref' first last) in
                          INL ((ss ++ sc ++ bs ++ cs ++ rs, value, ElabType result_ty), n4 + 1))
                   | INR bs => INR bs)
              | INR bs => INR bs)
         | INL _ => INR [(info.node_id, "slice of a non-calldata array")]
         | INR bs => INR bs)
    | SrcUnaryOperation info op prefix e tid =>
        (if op = SrcDelete then
           ensure (tid = "t_tuple$__$") (info.node_id, "type annotation mismatch")
           (case elab_destination ctx n e of
              INL ((ss, target), n1) => finish_delete ctx info.node_id ss target n1
            | INR bs => INR bs)
         else case rational_constant tid of
           SOME (a, k) =>
             (* folded by the compiler: the operand is a literal operation *)
             (case elab_expr ctx n e of
                INL (([], _, _), _) => INL (([], a, k), n)
              | INL _ => INR [(info.node_id, "folded operand not a literal")]
              | INR bs => INR bs)
         | NONE =>
         if op = SrcIncrement ∨ op = SrcDecrement then
           case elab_destination ctx n e of
             INL ((ls, target), n1) =>
               let ty = destination_type target in
               if ¬annotation_matches tid (ElabType ty)
               then INR [(info.node_id, "type annotation mismatch")] else
               let (read, n2) = read_destination n1 target in
               let (rs, cur) = read in
               let (old, n3) = if prefix then (([], cur), n2)
                               else snapshot n2 cur (ElabType ty) in
               let (ss, old_atom) = old in
               (case operation_value n3 ty ctx.mode
                       (if op = SrcIncrement then AddOp else SubtractOp)
                       [cur; ConstantAtom (IntegerValue 1)] of
                  SOME (us, new_atom) =>
                    INL ((ls ++ rs ++ ss ++ us ++
                            write_destination (n3 + 1) target new_atom,
                          (if prefix then new_atom else old_atom), ElabType ty), n3 + 2)
                | NONE => INR [(info.node_id, "unsupported operator type")])
           | INR bs => INR bs
         else
           case elab_expr ctx n e of
             INL ((ss, a, vt), n') =>
               (case (unary_operator op, identifier_type tid) of
                  (SOME uop, SOME ty) =>
                    (case coerce n' ty a vt of
                       INL ((cs, a'), n'') =>
                         (case operation_value n'' ty ctx.mode uop [a'] of
                            SOME (ss', v) => INL ((ss ++ cs ++ ss', v, ElabType ty), n'' + 1)
                          | NONE => INR [(info.node_id, "unsupported operator type")])
                     | INR why => INR [(expr_id e, why)])
                | (NONE, _) => INR [(info.node_id, "unsupported unary operator")]
                | _ => INR [(info.node_id, "unsupported operator type")])
           | INR bs => INR bs)
    | SrcBinaryOperation info op l r common tid =>
        (case rational_constant tid of
           SOME (a, k) =>
             (* folded by the compiler: the operands are literal operations *)
             (case (elab_expr ctx n l, elab_expr ctx n r) of
                (INL (([], _, _), _), INL (([], _, _), _)) => INL (([], a, k), n)
              | (INL _, INL _) => INR [(info.node_id, "folded operand not a literal")]
              | (rl, rr) => INR (blockers rl ++ blockers rr))
         | NONE =>
         case elab_expr ctx n l of
           INR bl => INR (bl ++ blockers (elab_expr ctx n r))
         | INL ((sl, al, vl), n1) =>
         case (identifier_type common, identifier_type tid) of
           (SOME ty, SOME _) =>
             if op = SrcAnd ∨ op = SrcOr then
               (case coerce n1 BoolT al vl of
                  INL ((cl, al'), n2) =>
                    (case elab_expr ctx (n2 + 2) r of
                       INL ((sr, ar, vr), n3) =>
                         (case coerce n3 BoolT ar vr of
                            INL ((cr, ar'), n4) =>
                              if ¬annotation_matches tid (ElabType BoolT)
                              then INR [(info.node_id, "type annotation mismatch")] else
                              let (rs, res) =
                                bind_value n2 BoolT (ConvertOperation BoolT al') in
                              let rhs = sr ++ cr ++
                                        assign_local (n2 + 1) n2 BoolT ar' in
                              INL ((sl ++ cl ++ rs ++
                                    [if op = SrcAnd then IfStmt res rhs []
                                     else IfStmt res [] rhs],
                                    res, ElabType BoolT), n4)
                          | INR why => INR [(expr_id r, why)])
                     | INR bs => INR bs)
                | INR why =>
                    reject (expr_id l, why)
                      (case elab_expr ctx n r of
                         INL ((_, ar, vr), n2) =>
                           (case coerce n2 BoolT ar vr of
                              INL x => INL x
                            | INR why' => INR [(expr_id r, why')])
                       | INR bs => INR bs))
             else
               (* flat let patterns: nested ones do not cv-translate here *)
               let (copied, n2) =
                 if expr_assigns r then snapshot n1 al vl else (([], al), n1) in
               let (sl', al') = copied in
               (case elab_expr ctx n2 r of
                  INL ((sr, ar, vr), n3) =>
                    (case arithmetic_operator op of
                       SOME aop =>
                         ensure (annotation_matches tid (ElabType ty))
                           (info.node_id, "type annotation mismatch")
                         (case convert_operands n3 info.node_id [expr_id l; expr_id r]
                                 [ValueOf ty; ValueOf (right_operand_type aop ty)]
                                 [INL (al', vl); INL (ar, vr)] of
                            INL (cs, _, [al''; ar'], n5) =>
                              (case operation_value n5 ty ctx.mode aop [al''; ar'] of
                                 SOME (ss, v) =>
                                   INL ((sl ++ sl' ++ sr ++ cs ++ ss, v, ElabType ty), n5 + 1)
                               | NONE => INR [(info.node_id, "unsupported operator type")])
                          | INL _ => INR [(info.node_id, "value count mismatch")]
                          | INR bs => INR bs)
                     | NONE =>
                         ensure (annotation_matches tid (ElabType BoolT))
                           (info.node_id, "type annotation mismatch")
                         (case convert_operands n3 info.node_id [expr_id l; expr_id r]
                                 [ValueOf ty; ValueOf ty] [INL (al', vl); INL (ar, vr)] of
                            INL (cs, _, [al''; ar'], n5) =>
                              (case comparison n5 ty op al'' ar' of
                                 SOME ((ss, v), n6) =>
                                   INL ((sl ++ sl' ++ sr ++ cs ++ ss, v, ElabType BoolT), n6)
                               | NONE => INR [(info.node_id, "unsupported binary operator")])
                          | INL _ => INR [(info.node_id, "value count mismatch")]
                          | INR bs => INR bs))
                | INR bs => INR bs)
         | _ => reject (info.node_id, "unsupported operator type") (elab_expr ctx n1 r))
    | SrcAssignment info op lhs rhs tid =>
        if tuple_destination lhs then
        (* Each destination checks its own annotation and each value its
         * own; holes have no type in the enclosing tuple identifier. *)
        if op ≠ NONE then INR [(info.node_id, "unsupported tuple assignment")] else
        (case lhs of
           SrcTupleExpression linfo cs ltid =>
           (case tuple_groups (SOME lhs) rhs of
              NONE => INR [(info.node_id, "unsupported tuple assignment")]
            | SOME gs =>
             (* A right-hand tuple gives one value per leaf, as gs groups
              * them; any other right-hand side, its values. *)
             (case elab_values ctx n rhs of
                INL ((sr, vs0), n1) =>
                  (case (if tuple_destination rhs then spread_values n1 gs vs0
                         else SOME ([], vs0, n1)) of
                     NONE => INR [(info.node_id, "value count mismatch")]
                   | SOME (vcs, vs, n1') =>
                       let (ss, vs', n2) = snapshot_values n1' vs in
                       (case elab_destinations ctx n2 cs of
                          INL ((ls, targets), n3) =>
                            if ¬tuple_copy_targets_ok ctx.enums ctx.structs targets
                            then INR [(info.node_id, "storage copy of this type")] else
                            (case tuple_writes n3 linfo.node_id targets vs' of
                               INL (ws, n4) =>
                                 INL ((sr ++ vcs ++ ss ++ ls ++ ws, ConstantAtom (BoolValue F),
                                       ElabTuple []), n4)
                             | INR bs => INR bs)
                        | INR bs => INR bs))
              | INR bs => INR bs))
         | _ => INR [(info.node_id, "unsupported tuple assignment")])
        else
             (case elab_expr ctx n rhs of
                INL ((sr, ar, vr), n1) =>
                  let (copied, n2) = case lhs of
                      SrcIdentifier _ _ _ _ => (([], ar), n1)
                    | _ => snapshot n1 ar vr in
                  let (sc, ar') = copied in
                  (case elab_destination ctx n2 lhs of
                     INL ((ls, target), n3) =>
                       let ty = destination_type target in
                       if op = NONE then
                         if ¬copy_target_ok ctx.enums ctx.structs target
                         then INR [(info.node_id, "storage copy of this type")] else
                         (case plain_assignment n3 target ar' vr of
                            INL ((cr, a, value_ty), n4) =>
                              if annotation_matches tid (ElabType value_ty) then
                                INL ((sr ++ sc ++ ls ++ cr, a, ElabType value_ty), n4)
                              else INR [(info.node_id, "type annotation mismatch")]
                          | INR why => INR [(expr_id rhs, why)])
                       else
                         (case compound_operator op of
                            SOME aop =>
                              if ¬annotation_matches tid (ElabType ty)
                              then INR [(info.node_id, "type annotation mismatch")] else
                              (case coerce n3 (right_operand_type aop ty) ar' vr of
                                 INL ((cr, a), n4) =>
                                   let (read, n5) = read_destination n4 target in
                                   let (rs, cur) = read in
                                   (case operation_value n5 ty ctx.mode aop [cur; a] of
                                      SOME (us, v) =>
                                        INL ((sr ++ sc ++ ls ++ cr ++ rs ++ us ++
                                                write_destination (n5 + 1) target v,
                                              v, ElabType ty), n5 + 2)
                                    | NONE => INR [(info.node_id, "unsupported operator type")])
                               | INR why => INR [(expr_id rhs, why)])
                          | NONE => INR [(info.node_id, "unsupported compound assignment")])
                   | INR bs => INR bs)
              | INR bs => INR (bs ++ blockers (elab_destination ctx n lhs)))
    | SrcTupleExpression info [SOME e] tid =>
        (case elab_expr ctx n e of
           INL ((ss, a, vt), n1) =>
             if annotation_matches tid vt then INL ((ss, a, vt), n1)
             else INR [(info.node_id, "type annotation mismatch")]
         | INR bs => INR bs)
    | SrcTupleExpression info cs tid =>
        (case (decode_type_identifier tid, elab_components ctx n cs) of
           (SOME (SrcTupleType tys0), INL ((ss, vs), n1)) =>
             if MEM NONE cs then INR [(info.node_id, "tuple with an empty component")] else
             (case read_memory_types ctx.enums ctx.structs tys0 of
                NONE => INR [(info.node_id, "unsupported tuple type")]
              | SOME tys =>
                  case convert_operands n1 info.node_id
                         (MAP (λc. case c of NONE => info.node_id | SOME e => expr_id e) cs)
                         (values_of tys) (MAP INL vs) of
                    INL (cs', _, atoms, n2) =>
                      INL ((ss ++ cs' ++ [DefineStmt (AstId n2) (ProductType (MAP SingleType tys))
                               (TupleOperation atoms)], BoundAtom (AstId n2), ElabTuple tys), n2 + 1)
                  | INR bs => INR bs)
         | (_, INR bs) => INR bs
         | _ => INR [(info.node_id, "unsupported tuple type")])
    | SrcArrayMember info _ _ _ => INR [(info.node_id, "array member as a value")]
    | SrcFunctionCall info through_value callee args order tid =>
        (* the other callees are not matched as patterns, which would copy
           their code into a clause per callee constructor *)
        if is_array_member callee then
        (case callee of
           SrcArrayMember _ member root_expr _ =>
             (case elab_root ctx n root_expr of
                INL ((ss, ref, rty), n1) =>
                  (case pushed_element rty of
                     NONE =>
                       reject (info.node_id, "unsupported array member call")
                         (operand_values (elab_arg_values ctx n args))
                   | SOME element =>
                     if order ≠ []
                     then reject (info.node_id, "unsupported array member call")
                            (operand_values (elab_arg_values ctx n args)) else
                     if member = "push" then
                       (case args of
                          [] =>
                            if ¬source_type_matches element tid
                            then INR [(info.node_id, "type annotation mismatch")] else
                            let target = BoundAtom (AstId n1) in
                            let ty = read_value_type element in
                            let (rs, a) = bind_value (n1 + 1) ty
                                            (ReadOperation element target) in
                            INL ((ss ++ [DefineStmt (AstId n1) (ReferenceType element)
                                           (ArrayPushOperation T ref)] ++ rs,
                                  a, ElabType ty), n1 + 2)
                        | [arg] =>
                            ensure (tid = "t_tuple$__$") (info.node_id, "type annotation mismatch")
                            (let (saved, array) = bind_value n1 (LocatedT StorageLoc rty)
                               (ReadOperation rty ref) in
                             case elab_expr ctx (n1 + 1) arg of
                               INL ((sa, a, vt), n2) =>
                                 let target = ReferenceDestination (BoundAtom (AstId n2)) element in
                                 if ¬copy_target_ok ctx.enums ctx.structs target
                                 then INR [(info.node_id, "storage copy of this type")] else
                                 (case plain_assignment (n2 + 1) target a vt of
                                    INL ((cs, _, _), n3) =>
                                      INL ((ss ++ saved ++ sa ++
                                              [DefineStmt (AstId n2) (ReferenceType element)
                                                 (ArrayPushOperation F array)] ++ cs,
                                            ConstantAtom (BoolValue F), ElabTuple []), n3)
                                  | INR why => INR [(expr_id arg, why)])
                             | INR bs => INR bs)
                        | _ => reject (info.node_id, "unsupported array member call")
                                 (operand_values (elab_arg_values ctx n args)))
                     else if member = "pop" ∧ args = [] ∧ tid = "t_tuple$__$" then
                       if is_fixed_point_type element
                       then INR [(info.node_id, "store of a fixed-point value")] else
                       INL ((ss ++ [DefineStmt (AstId n1) (ProductType [])
                                      (ArrayPopOperation ref)],
                             ConstantAtom (BoolValue F), ElabTuple []), n1 + 1)
                     else reject (info.node_id, "unsupported array member call")
                            (operand_values (elab_arg_values ctx n args)))
              | INR bs => INR (bs ++ blockers (operand_values (elab_arg_values ctx n args))))
         | _ => INR [(info.node_id, "unsupported callee")])
        else
             (case direct_callee ctx callee of
                SOME _ =>
                  (case call_target ctx expression of
                     INL (callee, params, rets) =>
                       bind_call through_value callee params rets
                         (elab_args ctx n info.node_id (early_call_arguments expression)
                            order (values_of params) args)
                   | INR b => reject b (operand_values (elab_arg_values ctx n args)))
              | NONE =>
                  (* a call through an internal function value: the callee,
                     copied before the arguments can change it, then the
                     arguments *)
                  case elab_expr ctx n callee of
                    INL ((cs, g, vt), n1) =>
                      (case function_signature vt of
                         SOME (gty, ps, rs) =>
                           if order ≠ [] ∨ LENGTH args ≠ LENGTH ps ∨
                              ¬EVERY (memory_binding_ok ctx.enums ctx.structs) (ps ++ rs) ∨
                              ¬call_type_ok rs tid
                           then reject (info.node_id, "unsupported call of a function value")
                                  (operand_values (elab_arg_values ctx n args)) else
                           let (gs, g') = bind_value n1 gty (ConvertOperation gty g) in
                           (case elab_args ctx (n1 + 1) info.node_id 0 [] (values_of ps) args of
                              INL ((sa, atoms), n2) =>
                                INL ((cs ++ gs ++ sa ++
                                        [DefineStmt (AstId n2) (call_result_type rs)
                                           (FunctionValueCallOperation g' atoms)],
                                      BoundAtom (AstId n2), call_value rs), n2 + 1)
                            | INR bs => INR bs)
                       | NONE =>
                           INR (callee_failure info.node_id callee NONE ++
                                blockers (operand_values (elab_arg_values ctx n args))))
                  | INR cbs =>
                      INR (callee_failure info.node_id callee (SOME cbs) ++
                           blockers (operand_values (elab_arg_values ctx n args))))
    | SrcSuperCall info through_value _ args order _ =>
        (case call_target ctx expression of
           INL (callee, params, rets) =>
             bind_call through_value callee params rets (elab_args ctx n info.node_id 0 order (values_of params) args)
         | INR b => reject b (operand_values (elab_arg_values ctx n args)))
    | SrcBaseCall info through_value _ args order _ =>
        (case call_target ctx expression of
           INL (callee, params, rets) =>
             bind_call through_value callee params rets (elab_args ctx n info.node_id 0 order (values_of params) args)
         | INR b => reject b (operand_values (elab_arg_values ctx n args)))
    | SrcBuiltinCall info _ builtin condition message tid =>
        if builtin = SelfDestructBuiltin then
          if tid ≠ "t_tuple$__$" then
            INR [(info.node_id, "unsupported selfdestruct call")]
          else
            (case condition of
               SOME beneficiary =>
                 if IS_NONE message then
                   finish_selfdestruct info.node_id (expr_id beneficiary) tid
                     (elab_expr ctx n beneficiary)
                 else INR [(info.node_id, "unsupported selfdestruct call")]
             | NONE => INR [(info.node_id, "unsupported selfdestruct call")])
        else if ¬(builtin_shape builtin condition message ∧ tid = "t_tuple$__$") then
          INR ((info.node_id, "unsupported builtin call") ::
               (case condition of NONE => [] | SOME c => blockers (elab_expr ctx n c)) ++
               (case message of NONE => [] | SOME m => blockers (elab_expr ctx n m)))
        else
          (case condition of
             NONE =>
               (case message of
                  NONE => INL (builtin_result n [] NONE (builtin_failure builtin))
                | SOME m =>
                    (case operand_values (elab_arg_values ctx n [m]) of
                       INL ((ss, vs), n1) =>
                         (case revert_arguments ctx.enums ctx.structs n1 info.node_id [0x08w; 0xc3w; 0x79w; 0xa0w]
                                 [LocatedT MemoryLoc StringT] [] [expr_id m] vs of
                            INL (cs, failure, n2) => INL (builtin_result n2 (ss ++ cs) NONE failure)
                          | INR bs => INR bs)
                     | INR bs => INR bs))
           | SOME c =>
               (case message of
                  NONE =>
                    (case elab_expr ctx n c of
                       INL ((ss, v, ElabType BoolT), n1) =>
                         INL (builtin_result n1 ss (SOME v) (builtin_failure builtin))
                     | INL _ => INR [(expr_id c, "condition not a bool")]
                     | INR bs => INR bs)
                | SOME m =>
                    (case operand_values (elab_arg_values ctx n [c; m]) of
                       INL ((ss, (v, ElabType BoolT) :: vs), n1) =>
                         (case revert_arguments ctx.enums ctx.structs n1 info.node_id [0x08w; 0xc3w; 0x79w; 0xa0w]
                                 [LocatedT MemoryLoc StringT] [] [expr_id m] vs of
                            INL (cs, failure, n2) => INL (builtin_result n2 (ss ++ cs) (SOME v) failure)
                          | INR bs => INR bs)
                     | INL _ => INR [(expr_id c, "condition not a bool")]
                     | INR bs => INR bs)))
    | SrcRequireError info _ condition err args order tid =>
        (case error_argument_types err of
           INR bs => INR (bs ++ blockers (operand_values (elab_arg_values ctx n (condition :: args))))
         | INL params =>
             if tid ≠ "t_tuple$__$" ∨
                ¬revert_shape ctx.enums ctx.structs err.error_selector params order (LENGTH args) then
               reject (info.node_id, "require does not match the error")
                 (operand_values (elab_arg_values ctx n (condition :: args)))
             else
               (case operand_values (elab_arg_values ctx n (condition :: args)) of
                  INL ((ss, (v, ElabType BoolT) :: vs), n1) =>
                    (case revert_arguments ctx.enums ctx.structs n1 info.node_id err.error_selector params order
                            (expr_ids args) vs of
                       INL (cs, failure, n2) => INL (builtin_result n2 (ss ++ cs) (SOME v) failure)
                     | INR bs => INR bs)
                | INL _ => INR [(expr_id condition, "condition not a bool")]
                | INR bs => INR bs))
    | SrcExternalCall info callee opts operands order tid =>
        external_call ctx info callee opts operands order tid
          (elab_args ctx n info.node_id (if callee.ext_bound then 2 else 0)
             (external_operand_order opts order)
             (external_operand_targets ctx.structs callee opts) operands)
    | SrcExternalFunctionCall info f opts operands tid =>
        (case elab_expr ctx n f of
           INL ((ss, a, ElabType (FunctionT ExternalFn m params rets)), n1) =>
             if ¬MEM SaltOption opts ∧
                (MEM ValueOption opts ⇒ m = PayableMut) ∧
                LENGTH operands = LENGTH opts + LENGTH params ∧
                call_type_ok rets tid ∧
                EVERY (abi_binding_ok ctx.enums ctx.structs) (params ++ rets)
             then
               external_function_call n1 m params rets ss a opts
                 (elab_args ctx (n1 + 2) info.node_id 0 []
                    (encoded_as (REPLICATE (LENGTH opts) (UintT 256) ++ params))
                    operands)
             else reject (info.node_id, "unsupported external function value call")
                    (operand_values (elab_arg_values ctx n1 operands))
         | r => INR ((case r of INR bs => bs
                         | INL _ => [(info.node_id, "unsupported external function callee")]) ++
                     blockers (operand_values (elab_arg_values ctx n operands))))
    (* f{gas: g, value: v} as a value: f, then the options in source order,
       which leave the function value as it is *)
    | SrcCallOptions info f opts values =>
        (case elab_expr ctx n f of
           INL ((ss, a, ElabType (FunctionT ExternalFn m params rets)), n1) =>
             let vt = ElabType (FunctionT ExternalFn m params rets) in
             if ¬MEM SaltOption opts ∧ (MEM ValueOption opts ⇒ m = PayableMut) ∧
                LENGTH opts = LENGTH values
             then
               let (captured, n2) =
                 if exprs_assign values then snapshot n1 a vt else (([], a), n1) in
               let (saved, a') = captured in
               (case operand_values (elab_arg_values ctx n2 values) of
                  INL ((oss, _), n3) => INL ((ss ++ saved ++ oss, a', vt), n3)
                | INR bs => INR bs)
             else reject (info.node_id, "unsupported call options")
                    (operand_values (elab_arg_values ctx n1 values))
         | r => INR ((case r of INR bs => bs
                         | INL _ => [(info.node_id, "call options on a non-external function")]) ++
                     blockers (operand_values (elab_arg_values ctx n values))))
    | SrcCreate info callee opts operands order tid =>
        create_contract ctx info callee opts operands order tid
          (operand_values (elab_arg_values ctx n operands))
    (* S(args): the arguments in the call's order, then the struct is
       allocated, and each field converted and written in declaration order *)
    | SrcStructConstructor info id args order tid =>
        let sty = LocatedT MemoryLoc (StructT (AstId id)) in
        (case struct_constructor_fields ctx.structs id of
           NONE => INR [(info.node_id, "unsupported struct constructor")]
         | SOME fields =>
           ensure (source_type_matches sty tid ∧ LENGTH args = LENGTH fields ∧
                   argument_order_ok order (LENGTH args) ∧
                   memory_binding_ok ctx.enums ctx.structs sty)
             (info.node_id, "unsupported struct constructor")
           (case operand_values (elab_arg_values ctx n args) of
              INL ((ss, vs), n1) =>
                (case (arrange order vs, arrange order (expr_ids args)) of
                   (SOME vs', SOME ids) =>
                     let (cs, a) = bind_value n1 sty
                       (AllocateMemoryOperation (StructT (AstId id))
                          (ConstantAtom (IntegerValue (&LENGTH fields)))) in
                     (case convert_operands (n1 + 1) info.node_id ids (field_values fields) (MAP INL vs') of
                        INL (css, _, as, n2) =>
                          let (ws, n3) = field_writes n2 a fields as in
                          INL ((ss ++ cs ++ css ++ ws, a, ElabType sty), n3)
                      | INR bs => INR bs)
                 | _ => INR [(info.node_id, "argument order")])
            | INR bs => INR bs))
    (* [e0, ..., ek-1]: the array is allocated, then each element in
       order is evaluated, converted and written *)
    | SrcInlineArray info es tid =>
        (case inline_array_type tid of
           SOME (element, k) =>
             let ty = LocatedT MemoryLoc (ArrayT element (SOME k)) in
             ensure (k = LENGTH es ∧ memory_binding_ok ctx.enums ctx.structs ty)
               (info.node_id, "unsupported inline array")
             (let (cs, a) = bind_value n ty
                    (AllocateMemoryOperation (ArrayT element (SOME k))
                       (ConstantAtom (IntegerValue (&k)))) in
              case elab_inline_elements ctx (n + 1) a element 0 es of
                INL (ss, n1) => INL ((cs ++ ss, a, ElabType ty), n1)
              | INR bs => INR bs)
         | NONE => INR ((info.node_id, "unsupported inline array type") ::
                        blockers (operand_values (elab_arg_values ctx n es))))
    (* new T(n) of a byte sequence or dynamic memory array type *)
    | SrcNew info tn e tid =>
        (case elab_expr ctx n e of
           INL ((ss, a, vt), n1) =>
             (case normalize_type_name tn of
                SOME ty =>
                  if ¬((byte_sequence_type ty ∨
                        (located_object_shape MemoryLoc ty ∧ case ty of ArrayT _ NONE => T | _ => F)) ∧
                       memory_binding_ok ctx.enums ctx.structs (LocatedT MemoryLoc ty) ∧
                       index_value_ok a vt ∧
                       source_type_matches (LocatedT MemoryLoc ty) tid)
                  then INR [(info.node_id, "unsupported new expression")] else
                  (case coerce n1 (UintT 256) a vt of
                     INL ((cs, a'), n2) =>
                       let (rs, v) = bind_value n2 (LocatedT MemoryLoc ty)
                                       (AllocateMemoryOperation ty a') in
                       INL ((ss ++ cs ++ rs, v, ElabType (LocatedT MemoryLoc ty)), n2 + 1)
                   | INR why => INR [(expr_id e, why)])
              | NONE => INR (type_name_blockers (info.node_id, "unsupported type name") tn))
         | INR bs =>
             INR (bs ++ type_name_blockers (info.node_id, "unsupported type name") tn))
    | SrcEnvironment info f tid =>
        if ¬source_type_matches (environment_type f) tid
        then INR [(info.node_id, "type annotation mismatch")] else
        let (ss, a) = bind_value n (environment_type f) (EnvironmentOperation f) in
        INL ((ss, a, ElabType (environment_type f)), n + 1)
    | SrcEnumValue info tn index tid =>
        (case normalize_type_name tn of
           SOME (EnumT (AstId id)) =>
             (case ALOOKUP ctx.enums id of
                SOME members =>
                  if ¬(index < members ∧ source_type_matches (EnumT (AstId id)) tid)
                  then INR [(info.node_id, "unsupported enum value")] else
                  let ty = EnumT (AstId id) in
                  let (ss, a) = bind_value n ty
                                  (ConvertOperation ty (ConstantAtom (IntegerValue (&index)))) in
                  INL ((ss, a, ElabType ty), n + 1)
              | NONE => INR [(info.node_id, "unsupported enum value")])
         | SOME _ => INR [(info.node_id, "unsupported enum value")]
         | NONE => INR (type_name_blockers (info.node_id, "unsupported enum value") tn))
    | SrcConditional info c t f tid =>
        (case conditional_tuple_types tid of
           SOME tys0 =>
             (case read_memory_types ctx.enums ctx.structs tys0 of
                NONE => INR [(info.node_id, "unsupported conditional type")]
              | SOME tys => (case elab_expr ctx n c of
                INL ((sc, cond, ElabType BoolT), n1) =>
                  (case elab_values ctx n1 t of
                     INL ((st, vt), n2) =>
                       (case elab_values ctx n2 f of
                          INL ((sf, vf), n3) =>
                            (case convert_operands n3 info.node_id
                                    (REPLICATE (LENGTH vt) (expr_id t)) (values_of tys) (MAP INL vt) of
                               INL (ct, _, at, n4) =>
                                 (case convert_operands n4 info.node_id
                                         (REPLICATE (LENGTH vf) (expr_id f)) (values_of tys) (MAP INL vf) of
                                    INL (cf, _, af, n5) =>
                                      (case conditional_targets n5 tys at af of
                                         SOME (ds, ts, fs, atoms, n6) =>
                                           INL ((sc ++ ds ++
                                             [IfStmt cond (st ++ ct ++ ts) (sf ++ cf ++ fs);
                                              DefineStmt (AstId n6) (ProductType (MAP SingleType tys))
                                                (TupleOperation atoms)],
                                             BoundAtom (AstId n6), ElabTuple tys), n6 + 1)
                                       | NONE => INR [(info.node_id, "unsupported conditional type")])
                                  | INR bs => INR bs)
                             | INR bs => INR bs)
                        | INR bs => INR bs)
                   | INR bs => INR (bs ++ blockers (elab_values ctx n f)))
              | INL _ => INR [(expr_id c, "condition not a bool")]
              | INR bs => INR bs))
         | NONE =>
        (* the result is declared first, and each branch writes it: a value
           or a memory reference, which the result local can hold *)
        (case elab_expr ctx n c of
           INL ((sc, ac', vc), n2) =>
             if vc ≠ ElabType BoolT then
               INR ((expr_id c, "condition not a bool") ::
                    blockers (elab_expr ctx n t) ++ blockers (elab_expr ctx n f))
             else
             (case elab_expr ctx (n2 + 2) t of
                INL ((st, at, vt), n3) =>
                  (case conditional_value_type tid vt of
                     SOME ty =>
                       if ¬(located_value_type ty ∨ is_stored_scalar_type ty) ∨
                          ¬memory_binding_ok ctx.enums ctx.structs ty
                       then reject (info.node_id, "unsupported conditional type")
                              (elab_expr ctx n f) else
                       (case join_operation ty of
                          SOME op =>
                            (case coerce n3 ty at vt of
                               INL ((ct, at'), n4) =>
                                 (case elab_expr ctx (n4 + 1) f of
                                    INL ((sf, af, vf), n5) =>
                                      (case coerce n5 ty af vf of
                                         INL ((cf, af'), n6) =>
                                           let (rs, res) = bind_value n2 ty op in
                                           INL ((sc ++ rs ++
                                                 [IfStmt ac'
                                                    (st ++ ct ++ assign_local (n2 + 1) n2 ty at')
                                                    (sf ++ cf ++ assign_local n4 n2 ty af')],
                                                 res, ElabType ty), n6)
                                       | INR why => INR [(expr_id f, why)])
                                  | INR bs => INR bs)
                             | INR why =>
                                 reject (expr_id t, why)
                                   (case elab_expr ctx n f of
                                      INL ((_, af, vf), n4) =>
                                        (case coerce n4 ty af vf of
                                           INL x => INL x
                                         | INR why' => INR [(expr_id f, why')])
                                    | INR bs => INR bs))
                        | NONE =>
                            reject (info.node_id, "unsupported conditional type")
                              (elab_expr ctx n f))
                   | NONE =>
                       reject (info.node_id, "unsupported conditional type")
                         (elab_expr ctx n f))
              | INR bs => INR (bs ++ blockers (elab_expr ctx n f)))
         | INR bs =>
             INR (bs ++ blockers (elab_expr ctx n t) ++ blockers (elab_expr ctx n f))))
    | SrcBuiltinOperation info _ op args tid =>
        let result = SND (builtin_signature op) in
        ensure (source_type_matches result tid) (info.node_id, "type annotation mismatch")
        (finish_builtin_operation info.node_id result args op
           (elab_arg_values ctx n args))
    | SrcModular info _ op args tid =>
        (* the operands in order, then the modulus check and the operation *)
        ensure (source_type_matches (UintT 256) tid) (info.node_id, "type annotation mismatch")
        (finish_modular_operation info.node_id op args
           (elab_arg_values ctx n args))
    | SrcAbiEncode info _ form args tid =>
        (let ty = LocatedT MemoryLoc
                    (if form = AbiStringConcat then StringT else BytesT) in
         ensure (source_type_matches ty tid) (info.node_id, "type annotation mismatch")
         (finish_abi_encode ctx.enums ctx.structs info.node_id ty form args
            (elab_arg_values ctx n args)))
    (* The operands are the target, the call options in source order and
       the data, evaluated in that order. Only call sends value. *)
    | SrcLowLevelCall info _ kind opts operands tid =>
        if ¬(decode_type_identifier tid =
               SOME (call_value_type [BoolT; LocatedT MemoryLoc BytesT]) ∧
             LENGTH operands = LENGTH opts + 2 ∧
             ¬MEM SaltOption opts ∧
             (kind ≠ LowLevelCall ⇒ ¬MEM ValueOption opts))
        then reject (info.node_id, "unsupported low-level call")
               (operand_values (elab_arg_values ctx n operands)) else
        (case operand_values (elab_arg_values ctx n operands) of
           INL ((ss, vs), n1) =>
             (case (REVERSE vs, REVERSE (expr_ids operands)) of
                ((d, dvt) :: rvs, did :: rids) =>
                  (case (convert_operands n1 info.node_id (REVERSE rids)
                           (ValueOf (AddressT NonpayableAddress) ::
                            REPLICATE (LENGTH opts) (ValueOf (UintT 256)))
                           (MAP INL (REVERSE rvs)),
                         low_level_data d dvt) of
                     (INL (cs, _, t :: atoms, n2), SOME d') =>
                       let tys = [BoolT; LocatedT MemoryLoc BytesT] in
                       INL ((ss ++ cs ++
                             [DefineStmt (AstId n2) (call_result_type tys)
                                (LowLevelCallOperation (low_level_external_kind kind)
                                   t (option_value opts atoms)
                                   (option_atom GasOption opts atoms) d')],
                             BoundAtom (AstId n2), call_value tys), n2 + 1)
                   | (INR bs, _) => INR bs
                   | (_, NONE) => INR [(did, "low-level call data not bytes")]
                   | _ => INR [(info.node_id, "unsupported low-level call")])
              | _ => INR [(info.node_id, "unsupported low-level call")])
         | INR bs => INR bs)
    | SrcAbiDecode info _ e tns tid =>
        (* solc decodes calldata in place and converts other inputs to memory. *)
        (case elab_expr ctx n e of
           INL ((ss, a, vt), n1) =>
             let calldata = LocatedT CalldataLoc BytesT in
             let ty =
               if vt = ElabType calldata then calldata
               else LocatedT MemoryLoc BytesT in
             (case coerce n1 ty a vt of
                INL ((cs, data), n2) =>
                  (case normalize_type_names (info.node_id, "unsupported type name") tns of
                     INL tys =>
                       let out_tys =
                         (case decode_type_identifier tid of
                            SOME (SrcType ty) => [ty]
                          | SOME (SrcTupleType ts) => ts
                          | _ => []) in
                       if ¬EVERY (abi_binding_ok ctx.enums ctx.structs) out_tys ∨
                          ¬decoded_types_match tys out_tys ∨
                          decode_type_identifier tid ≠ SOME (call_value_type out_tys)
                       then INR [(info.node_id, "abi decoding of these types")] else
                       INL ((ss ++ cs ++ [DefineStmt (AstId n2) (call_result_type out_tys)
                                            (AbiDecodeOperation out_tys data)],
                             BoundAtom (AstId n2), call_value out_tys), n2 + 1)
                   | INR bs => INR bs)
              | INR why => INR [(expr_id e, why)])
         | INR bs => INR bs)
    | SrcTransfer info _ revert_on_failure target value tid =>
        ensure (tid = if revert_on_failure then "t_tuple$__$" else "t_bool")
          (info.node_id, "type annotation mismatch")
        (case elab_expr ctx n target of
           INL ((ss, target_atom, target_type), n1) =>
             let (captured, n2) =
               if expr_assigns value then snapshot n1 target_atom target_type
               else (([], target_atom), n1) in
             let (saved, target') = captured in
             (case elab_expr ctx n2 value of
                INL ((vs, value_atom, value_type), n3) =>
                  finish_transfer revert_on_failure info.node_id (expr_id value)
                    (ss ++ saved ++ vs)
                    [(target', target_type); (value_atom, value_type)] n3
              | INR bs => INR bs)
         | INR bs => INR (bs ++ blockers (elab_expr ctx n value)))
    (* The declaration's selector, after any receiver effects; bound so a
       later conversion retains its fixed-byte width. *)
    | SrcSelector info bs receiver tid =>
        let ty = FixedBytesT (LENGTH bs) in
        if ¬((LENGTH bs = 4 ∨ LENGTH bs = 32) ∧ source_type_matches ty tid)
        then INR [(info.node_id, "unsupported selector")] else
        (case receiver of
           NONE => finish_selector n ty [] bs
         | SOME e =>
             case elab_expr ctx n e of
               INL ((ss, _, _), n1) => finish_selector n1 ty ss bs
             | INR bs => INR bs)
    | SrcContractCode info code tid =>
        let ty = LocatedT MemoryLoc BytesT in
        if ¬source_type_matches ty tid
        then INR [(info.node_id, "unsupported contract code")] else
        let (ss, a) = bind_value n ty (CodeCopyOperation code) in
        INL ((ss, a, ElabType ty), n + 1)
    | SrcExternalFunction info target selector tid =>
        (case (elab_expr ctx n target, function_type_identifier tid) of
           (INL ((ss, a, ElabType (AddressT NonpayableAddress)), n1),
            SOME (FunctionT ExternalFn m ps rs)) =>
             let ty = FunctionT ExternalFn m ps rs in
             if LENGTH selector ≠ 4 then
               INR [(info.node_id, "invalid external function selector")]
             else if ¬memory_binding_ok ctx.enums ctx.structs ty then
               INR [(info.node_id, "unsupported external function signature")]
             else
               let (fs, f) = bind_value n1 ty
                 (ExternalFunctionOperation a (ConstantAtom (BytesValue selector))) in
               INL ((ss ++ fs, f, ElabType ty), n1 + 1)
         | (INR bs, _) => INR bs
         | _ => INR [(info.node_id, "unsupported external function value")])
    | SrcFunctionMember info member e tid =>
        (case elab_expr ctx n e of
           INL ((ss, a, ElabType (FunctionT ExternalFn _ _ _)), n1) =>
             let ty = function_member_type member in
             if source_type_matches ty tid then
               let (fs, f) = bind_value n1 ty (FunctionMemberOperation member a) in
               INL ((ss ++ fs, f, ElabType ty), n1 + 1)
             else INR [(info.node_id, "type annotation mismatch")]
         | INL _ => INR [(info.node_id, "member of a non-external function")]
         | INR bs => INR bs)
    | SrcTypeMember info member tn tid =>
        (case normalize_type_name tn of
           SOME ty =>
             if ¬source_type_matches ty tid
             then INR [(info.node_id, "type annotation mismatch")] else
             (* bound to a local of type T, the source type of any
                later conversion *)
             (case type_bound member ty of
                SOME i =>
                  let (ss, a) = bind_value n ty
                                  (ConvertOperation ty (ConstantAtom (IntegerValue i))) in
                  INL ((ss, a, ElabType ty), n + 1)
              | NONE => INR [(info.node_id, "unsupported type member")])
         | NONE => INR (type_name_blockers (info.node_id, "unsupported type name") tn))
    (* to the target type, or a byte sequence to the annotated location *)
    | SrcTypeConversion info tn e tid =>
        (case elab_expr ctx n e of
           INL ((ss, a, vt), n1) =>
             (case (normalize_type_name tn, identifier_type tid) of
                (SOME target, SOME ty) =>
                  (* A conversion to a reference type keeps the operand's
                     location; apart from bytes and string it is the identity. *)
                  if ¬(ty = target ∨
                       case ty of
                         LocatedT _ element =>
                           target = element ∧
                           (byte_sequence_type target ∨ vt = ElabType ty)
                       | _ => F)
                  then INR [(info.node_id, "unsupported type conversion")] else
                  (* the compiler converts a fixed-point value only to itself *)
                  if (is_fixed_point_type ty ∨
                      case vt of ElabType src => is_fixed_point_type src | _ => F) ∧
                     vt ≠ ElabType ty
                  then INR [(info.node_id, "unsupported type conversion")] else
                  (case (vt, ty, a) of
                     (ElabTuple _, _, _) => INR [(expr_id e, "tuple used as a value")]
                   | (ElabRational, _, _) => INR [(expr_id e, "rational number value")]
                   | (ElabType (LocatedT _ BytesT), FixedBytesT k, _) =>
                       let (cs, v) = bind_value n1 ty (BytesToFixedOperation k a) in
                       INL ((ss ++ cs, v, ElabType ty), n1 + 1)
                   | (ElabType (LocatedT _ _), FixedBytesT _, _) =>
                       INR [(info.node_id, "unsupported type conversion")]
                   | (ElabBytesLiteral, _, _) =>
                       (case coerce n1 ty a vt of
                          INL ((cs, v), n2) => INL ((ss ++ cs, v, ElabType ty), n2)
                        | INR why => INR [(expr_id e, why)])
                   | (ElabLiteral, AddressT _, ConstantAtom (IntegerValue i)) =>
                     (* address(0): the literal is the address, as in solc *)
                     if 0 ≤ i ∧ i < 2 ** 160 then
                       INL ((ss, ConstantAtom (AddressValue (n2w (Num i))),
                             ElabType ty), n1)
                     else INR [(info.node_id, "unsupported type conversion")]
                   | (ElabLiteral, FixedBytesT k, ConstantAtom (IntegerValue i)) =>
                     (* bytesN(0) or a hex literal of N bytes: the literal is the
                        bytes, as in solc; bound like the min/max members above *)
                     if 0 ≤ i ∧ i < 2 ** (8 * k) then
                       let (cs, v) = bind_value n1 ty
                             (ConvertOperation ty
                                (ConstantAtom (BytesValue (num_to_bytes k (Num i))))) in
                       INL ((ss ++ cs, v, ElabType ty), n1 + 1)
                     else INR [(info.node_id, "unsupported type conversion")]
                   | (ElabType src, _, ConstantAtom s) =>
                     if src = ty then
                       let (cs, v) = bind_value n1 ty
                             (ConvertOperation ty (ConstantAtom s)) in
                       INL ((ss ++ cs, v, ElabType ty), n1 + 1)
                     else
                       let (bs, b) = bind_value n1 src
                             (ConvertOperation src (ConstantAtom s)) in
                       let (cs, v) = bind_value (n1 + 1) ty (ConvertOperation ty b) in
                       INL ((ss ++ bs ++ cs, v, ElabType ty), n1 + 2)
                   | _ =>
                     let (cs, v) = bind_value n1 ty (ConvertOperation ty a) in
                     INL ((ss ++ cs, v, ElabType ty), n1 + 1))
              | (NONE, _) =>
                  INR (type_name_blockers (info.node_id, "unsupported type name") tn)
              | _ => INR [(info.node_id, "unsupported conversion result type")])
         | INR bs =>
             INR (bs ++ type_name_blockers (info.node_id, "unsupported type name") tn))
    | SrcUnsupportedExpr info msg es =>
        INR ((info.node_id, msg) :: blockers (operand_values (elab_arg_values ctx n es)))) ∧
  (* The early prefix is evaluated and converted one argument at a time: the
   * arguments forming the callee, or all of a base constructor's. Remaining
   * arguments are all evaluated before conversion, in source order, then
   * arranged in parameter order. Both schedules use assignment's coerce. *)
  (elab_args ctx n (id : num) early order tys es =
    if early = 0 then
      finish_elab_args id order tys es (elab_arg_values ctx n es)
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
          (case elab_expr ctx n e of
             INL ((ss, a, vt), n1) =>
               (case (case ty of
                       EncodedAs expected =>
                         (case coerce n1 expected a vt of
                            INL ((cs, a'), next) =>
                              (case convert_operand next ty a' (ElabType expected) of
                                 INL ((ds, actual, value), stop) =>
                                   INL ((cs ++ ds, actual, value), stop)
                               | INR why => INR why)
                          | INR why => INR why)
                     | _ => convert_operand n1 ty a vt) of
                  INL ((cs, actual, a'), n2) =>
                    let (captured, next) =
                      if exprs_assign rest then snapshot n2 a' (ElabType actual)
                      else (([], a'), n2) in
                    let (saved, value) = captured in
                    (case elab_args ctx next id (early - 1)
                            remaining ts rest of
                       INL ((ss', as), n3) =>
                         INL ((ss ++ cs ++ saved ++ ss', value :: as), n3)
                     | INR bs => INR bs)
                | INR why =>
                    INR ((expr_id e, why) ::
                         blockers (elab_args ctx n id (early - 1) remaining ts rest)))
           | INR bs =>
               INR (bs ++ blockers (elab_args ctx n id (early - 1) remaining ts rest)))) ∧
  (* Multiple values: tuple expressions, and calls with several returns. A
   * parenthesized value is its operand, which checks its own annotation. *)
  (elab_values ctx n e =
    case e of
      SrcTupleExpression info [SOME e'] tid => elab_values ctx n e'
    | SrcTupleExpression info cs tid =>
        (* each component checks its own annotation, and each consumer
         * converts each value *)
        (case elab_components ctx n cs of
           INL r =>
             if MEM NONE cs then INR [(info.node_id, "tuple with an empty component")]
             else INL r
         | INR bs => INR bs)
    | _ =>
      case elab_expr ctx n e of
        INL ((ss, a, ElabTuple tys), n1) =>
          let (cs, vs, n2) = tuple_components n1 a 0 tys in
          INL ((ss ++ cs, vs), n2)
      | INL ((ss, a, vt), n1) =>
          INL ((ss, [(a, vt)]), n1)
      | INR bs => INR bs) ∧
  (* The components of a tuple, its holes (which it rejects) left out. *)
  (elab_components ctx n [] = INL (([], []), n)) ∧
  (* A nested tuple, a right-hand side matched against nested destinations,
   * gives its components' values. *)
  (elab_components ctx n (SOME e :: cs) =
    if tuple_destination e then
      (case elab_values ctx n e of
         INL ((ss, vs), n1) =>
           let (ss1, vs1, n2) =
             if components_assign cs then snapshot_values n1 vs else ([], vs, n1) in
           (case elab_components ctx n2 cs of
              INL ((ss', vs'), n3) => INL ((ss ++ ss1 ++ ss', vs1 ++ vs'), n3)
            | INR bs => INR bs)
       | INR bs => INR (bs ++ blockers (elab_components ctx n cs)))
    else
    case elab_expr ctx n e of
      INL ((ss, a, vt), n1) =>
        let (copied, n2) =
          if components_assign cs then snapshot n1 a vt else (([], a), n1) in
        let (ss1, a1) = copied in
        (case elab_components ctx n2 cs of
           INL ((ss', vs), n3) =>
             INL ((ss ++ ss1 ++ ss', (a1, vt) :: vs), n3)
         | INR bs => INR bs)
    | INR bs => INR (bs ++ blockers (elab_components ctx n cs))) ∧
  (elab_components ctx n (NONE :: cs) = elab_components ctx n cs) ∧
  (* Only state roots and indexed suffixes are storage locations. Index keys
   * are converted and consumed immediately, before later keys can mutate them.
   *)
  (elab_location ctx n e =
    case e of
      SrcIdentifier info _ x tid =>
        (case ALOOKUP ctx.variables x of
           SOME (LocatedT StorageLoc ty) =>
             (* A storage pointer local holds the reference: a copy of it, so
                an index or argument that rebinds the local after this
                evaluates leaves the location as it was. *)
             if ¬source_type_matches (LocatedT StorageLoc ty) tid
             then INR [(info.node_id, "type annotation mismatch")] else
             let (copied, n1) = snapshot n (BoundAtom (AstId x))
                                  (ElabType (LocatedT StorageLoc ty)) in
             let (ss, a) = copied in
             INL ((ss, a, ty), n1)
         | SOME _ => INR [(info.node_id, "local variable used as a storage location")]
         | NONE =>
           case ALOOKUP ctx.state x of
             SOME ty =>
               if ¬source_type_matches ty tid
               then INR [(info.node_id, "type annotation mismatch")] else
               INL (([DefineStmt (AstId n) (ReferenceType ty)
                        (StateReferenceOperation (AstId x))],
                     BoundAtom (AstId n), ty), n + 1)
           | NONE => unknown_reference ctx info.node_id "identifier is not a state variable" x)
    | SrcMemberAccess info root_expr member_id tid =>
        (case elab_root ctx n root_expr of
           INL ((ss, ref, StructT (AstId id)), n1) =>
             (case source_struct_field ctx.structs id member_id of
                SOME ty =>
                  if ¬source_type_matches ty tid
                  then INR [(info.node_id, "type annotation mismatch")] else
                  INL ((ss ++
                    [DefineStmt (AstId n1) (ReferenceType ty)
                      (NavigateOperation ty ref (FieldNavigation (AstId member_id)))],
                    BoundAtom (AstId n1), ty), n1 + 1)
              | NONE => INR [(info.node_id, "unsupported struct member")])
         | INL _ => INR [(info.node_id, "member access on a non-struct")]
         | INR bs => INR bs)
    | SrcIndexAccess info root_expr index tid =>
        (let r = elab_expr ctx n root_expr in
         case bytes_reference_root r of
           SOME (ss, ref, loc, n1) =>
             let (captured, next) = snapshot n1 ref (ElabType (LocatedT loc BytesT)) in
             let (saved, ref') = captured in
             ensure (loc ≠ CalldataLoc) (info.node_id, "write to calldata")
             (ensure (tid = "t_bytes1") (info.node_id, "type annotation mismatch")
              (case elab_expr ctx next index of
                 INL ((si, a, vt), n2) =>
                   if ¬index_value_ok a vt then INR [(expr_id index, "index of this type")] else
                   (case coerce n2 (UintT 256) a vt of
                      INL ((cs, a'), n3) =>
                        INL ((ss ++ saved ++ si ++ cs ++
                          [DefineStmt (AstId n3) (ReferenceType (FixedBytesT 1))
                            (NavigateOperation (FixedBytesT 1) ref' (IndexNavigation a'))],
                          BoundAtom (AstId n3), FixedBytesT 1), n3 + 1)
                    | INR why => INR [(expr_id index, why)])
               | INR bs => INR bs))
         | NONE =>
           (* a storage root is a location: when that fails too, the reason
              is the value's, unless the value was elaborated *)
           case elab_root ctx n root_expr of
           INL ((ss, ref, MappingT key value), n1) =>
             ensure (source_type_matches value tid) (info.node_id, "type annotation mismatch")
             (ensure (¬is_fixed_point_type key) (info.node_id, "index by a fixed-point key")
             (case elab_expr ctx n1 index of
                INL ((si, a, vt), n2) =>
                  (case convert_operand n2 (EncodedAs (mapping_key_type key)) a vt of
                     INL ((cs, _, a'), n3) =>
                       INL ((ss ++ si ++ cs ++
                             [DefineStmt (AstId n3) (ReferenceType value)
                               (NavigateOperation value ref (IndexNavigation a'))],
                             BoundAtom (AstId n3), value), n3 + 1)
                   | INR why => INR [(expr_id index, why)])
              | INR bs => INR bs))
         | INL ((ss, ref, ArrayT element _), n1) =>
             ensure (source_type_matches element tid) (info.node_id, "type annotation mismatch")
             (case elab_expr ctx n1 index of
                INL ((si, a, vt), n2) =>
                  if ¬index_value_ok a vt then INR [(expr_id index, "index of this type")] else
                  (case coerce n2 (UintT 256) a vt of
                     INL ((cs, a'), n3) =>
                       INL ((ss ++ si ++ cs ++
                             [DefineStmt (AstId n3) (ReferenceType element)
                               (NavigateOperation element ref (IndexNavigation a'))],
                             BoundAtom (AstId n3), element), n3 + 1)
                   | INR why => INR [(expr_id index, why)])
              | INR bs => INR bs)
         | INL _ => INR [(info.node_id, "index access on this type")]
         | INR _ =>
             INR ((case r of
                     INL _ => [(info.node_id, "index access on this type")]
                   | INR bs => bs) ++
                  blockers (elab_expr ctx n index)))
    | SrcFunctionCall info _ (SrcArrayMember _ member root_expr _) [] [] tid =>
        (case elab_root ctx n root_expr of
           INL ((ss, ref, rty), n1) =>
             (case pushed_element rty of
                SOME element =>
                  if ¬(member = "push" ∧
                       source_type_matches element tid)
                  then INR [(info.node_id, "unsupported array member call")] else
                  INL ((ss ++ [DefineStmt (AstId n1) (ReferenceType element)
                                 (ArrayPushOperation T ref)],
                        BoundAtom (AstId n1), element), n1 + 1)
              | NONE => INR [(info.node_id, "unsupported array member call")])
         | INR bs => INR bs)
    | SrcTupleExpression info [SOME e'] tid =>
        (case elab_root ctx n e' of
           INL ((ss, ref, ty), n1) =>
             if annotation_matches tid (ElabType (LocatedT StorageLoc ty))
             then INL ((ss, ref, ty), n1)
             else INR [(info.node_id, "type annotation mismatch")]
         | INR bs => INR bs)
    | SrcUnsupportedExpr info msg es =>
        INR ((info.node_id, msg) :: blockers (operand_values (elab_arg_values ctx n es)))
    | _ => INR [(expr_id e, "unsupported expression as a storage location")]) ∧
  (elab_destination ctx n e =
    case e of
      SrcTupleExpression info [SOME e'] tid =>
        (case elab_destination ctx n e' of
           INL ((ss, target), n1) =>
             if annotation_matches tid (ElabType (read_value_type (destination_type target)))
             then INL ((ss, target), n1)
             else INR [(info.node_id, "type annotation mismatch")]
         | INR bs => INR bs)
    | SrcIdentifier info _ x tid =>
        (case variable_destination ctx n x tid of
           SOME d => INL d
         | NONE => unknown_reference ctx info.node_id "assignment to this target" x)
    | SrcIndexAccess info root_expr index tid =>
          (case memory_reference_root (elab_expr ctx n root_expr) of
             SOME (ss, ref, ty, n1) =>
               if ¬(ty = BytesT ∨ case ty of ArrayT _ _ => T | _ => F)
               then INR [(info.node_id, "index access on this type")] else
               let (captured, next) =
                 snapshot n1 ref (ElabType (LocatedT MemoryLoc ty)) in
               let (saved, ref') = captured in
               ensure (source_type_matches
                         (destination_type (ElementDestination ref' ref' ty)) tid)
                 (info.node_id, "type annotation mismatch")
               (case elab_expr ctx next index of
                  INL ((si, i, vt), n2) =>
                    if ¬index_value_ok i vt then INR [(expr_id index, "index of this type")] else
                    (case coerce n2 (UintT 256) i vt of
                       INL ((cs, i'), n3) =>
                         INL ((ss ++ saved ++ si ++ cs,
                               ElementDestination ref' i' ty), n3)
                     | INR why => INR [(expr_id index, why)])
                | INR bs => INR bs)
           | NONE =>
             (* elab_location reports the value's reason when both fail *)
             case elab_location ctx n e of
               INL ((ss, ref, ty), n1) =>
                 INL ((ss, ReferenceDestination ref ty), n1)
             | INR bs => INR bs)
    | SrcMemberAccess info root_expr member_id tid =>
          (case struct_root (elab_expr ctx n root_expr) of
             SOME ((ss, ref, loc, id), n1) =>
               let (captured, n2) =
                 snapshot n1 ref (ElabType (LocatedT MemoryLoc (StructT (AstId id)))) in
               let (saved, ref') = captured in
               ensure (loc = MemoryLoc) (info.node_id, "write to calldata")
               (case source_struct_field ctx.structs id member_id of
                  SOME fty =>
                    let ety = element_type MemoryLoc fty in
                    ensure (source_type_matches ety tid) (info.node_id, "type annotation mismatch")
                    (INL ((ss ++ saved, FieldDestination ref' (AstId member_id) ety), n2))
                | NONE => INR [(info.node_id, "unsupported struct member")])
           | NONE =>
             case elab_location ctx n e of
               INL ((ss, ref, ty), n1) =>
                 INL ((ss, ReferenceDestination ref ty), n1)
             | INR bs => INR bs)
    | _ =>
        case elab_location ctx n e of
          INL ((ss, ref, ty), n1) =>
            INL ((ss, ReferenceDestination ref ty), n1)
        | INR bs => INR bs)
  ∧
  (* Each operand's outcome, in source order: its value, or the blockers of
   * its elaboration. The statements are those of the operands that
   * elaborate, for a node to use when all of them do. *)
  (elab_arg_values ctx n [] = (([], []), n)) ∧
  (elab_arg_values ctx n (e :: es) =
    case elab_expr ctx n e of
      INL ((ss, a, vt), n1) =>
        let (captured, n2) =
          if exprs_assign es then snapshot n1 a vt else (([], a), n1) in
        let (saved, a') = captured in
        prepend_elab_arg ss saved (INL (a', vt))
          (elab_arg_values ctx n2 es)
    | INR bs =>
        prepend_elab_arg [] [] (INR bs) (elab_arg_values ctx n es)) ∧
  (elab_destinations ctx n [] = INL (([], []), n)) ∧
  (elab_destinations ctx n (NONE :: cs) =
    case elab_destinations ctx n cs of
      INL ((ss, targets), n1) => INL ((ss, NONE :: targets), n1)
    | INR bs => INR bs) ∧
  (* A nested destination tuple gives its components' destinations. *)
  (elab_destinations ctx n (SOME e :: cs) =
    if tuple_destination e then
      (case e of
         SrcTupleExpression _ [SOME e'] _ => elab_destinations ctx n (SOME e' :: cs)
       | SrcTupleExpression _ ds _ =>
           (case elab_destinations ctx n ds of
              INL ((ss, targets), n1) =>
                (case elab_destinations ctx n1 cs of
                   INL ((ss', targets'), n2) => INL ((ss ++ ss', targets ++ targets'), n2)
                 | INR bs => INR bs)
            | INR bs => INR (bs ++ blockers (elab_destinations ctx n cs)))
       | _ => INR [(expr_id e, "unsupported tuple assignment")])
    else
    case elab_destination ctx n e of
      INL ((ss, target), n1) =>
        let (saved, target', next) = case target of
          ElementDestination ref index ty =>
            let (captured, n2) = snapshot n1 index (ElabType (UintT 256)) in
            let (is, i) = captured in
            (is, ElementDestination ref i ty, n2)
        | ReferenceDestination _ ty =>
            (if copy_convertible (StorageLoc, ty) (StorageLoc, ty) then []
             else capture_destination n1 target,
             target, n1 + 1)
        | _ => (capture_destination n1 target, target, n1 + 1) in
        (case elab_destinations ctx next cs of
           INL ((ss', targets), n2) =>
             INL ((ss ++ saved ++ ss', SOME (n1, target') :: targets), n2)
         | INR bs => INR bs)
    | INR bs => INR (bs ++ blockers (elab_destinations ctx n cs))) ∧
  (* Each element of an inline array evaluated, converted to the element
   * type and written to element i of the memory array a before the next. *)
  (elab_inline_elements ctx n a element (i : num) [] = INL ([], n)) ∧
  (elab_inline_elements ctx n a element i (e :: es) =
    case elab_args ctx n (expr_id e) 1 [] [ValueOf (element_type MemoryLoc element)] [e] of
      INL ((ss, as), n1) =>
        let (ws, n2) = element_writes n1 a element i as in
        (case elab_inline_elements ctx n2 a element (i + 1) es of
           INL (ss', n3) => INL (ss ++ ws ++ ss', n3)
         | INR bs => INR bs)
    | INR bs => INR (bs ++ blockers (elab_inline_elements ctx n a element (i + 1) es))) ∧
  (* A storage location's root: a location form is a location; any other
   * expression (a call, a conditional, an assignment, a conversion) is its
   * value, which must be a storage reference. *)
  (elab_root ctx n e =
    if location_form e then elab_location ctx n e
    else call_location (expr_id e) (elab_expr ctx n e))
Termination
  qexists_tac ‘measure (λx. case x of
     INL (ctx, n, e) => 4 * src_expr_size e + 2
   | INR (INL (ctx, n, id, early, order, tys, es)) => 4 * list_size src_expr_size es + 1
   | INR (INR (INL (ctx, n, e))) => 4 * src_expr_size e + 3
   | INR (INR (INR (INL (ctx, n, cs)))) =>
       4 * list_size (option_size src_expr_size) cs
   | INR (INR (INR (INR (INL (ctx, n, e))))) => 4 * src_expr_size e + 1
   | INR (INR (INR (INR (INR (INL (ctx, n, e)))))) => 4 * src_expr_size e + 2
   | INR (INR (INR (INR (INR (INR (INL (ctx, n, es))))))) => 4 * list_size src_expr_size es
   | INR (INR (INR (INR (INR (INR (INR (INL (ctx, n, cs)))))))) =>
       4 * list_size (option_size src_expr_size) cs + 3
   | INR (INR (INR (INR (INR (INR (INR (INR (INL (ctx, n, a, element, i, es))))))))) =>
       4 * list_size src_expr_size es + 2
   | INR (INR (INR (INR (INR (INR (INR (INR (INR (ctx, n, e))))))))) =>
       4 * src_expr_size e + 3)’ >>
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
  elab_condition ctx n c =
    case elab_expr ctx n c of
      INL ((ss, a, ElabType BoolT), n1) => INL ((ss, a), n1)
    | INL _ => INR [(expr_id c, "condition not a bool")]
    | INR bs => INR bs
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
Definition declare_values_def:
  (declare_values ctx n (id : num) [] [] = INL ([], ctx, n)) ∧
  (declare_values ctx n id (NONE :: ds) (_ :: vs) = declare_values ctx n id ds vs) ∧
  (declare_values ctx n id (SOME (v : src_variable) :: ds) ((a, vt) :: vs) =
    case variable_type v of
      SOME ty =>
        (case coerce n ty a vt of
           INL ((cs, a'), n1) =>
             (case declare_values
                     (ctx with variables :=
                        (v.var_info.node_id, ty) :: ctx.variables)
                     n1 id ds vs of
                INL (ss, ctx', n2) =>
                  INL (cs ++ [DefineStmt (AstId v.var_info.node_id)
                                (SingleType ty) (ConvertOperation ty a')] ++
                       ss, ctx', n2)
              | INR bs => INR bs)
         | INR why =>
             INR ((v.var_info.node_id, why) :: blockers (declare_values ctx n id ds vs)))
    | NONE =>
        INR (variable_blockers "unsupported variable type" v ++
             blockers (declare_values ctx n id ds vs))) ∧
  (declare_values ctx n id _ _ = INR [(id, "declaration count differs from values")])
End

Definition return_atoms_def:
  (return_atoms [] = []) ∧
  (return_atoms ((x, _) :: rs) = BoundAtom (AstId x) :: return_atoms rs)
End

(* A boolean flag set to T, and a write setting it to b. *)
Definition flag_def:
  flag (n : num) =
    DefineStmt (AstId n) (SingleType BoolT)
      (ConvertOperation BoolT (ConstantAtom (BoolValue T)))
End

Definition set_flag_def:
  set_flag (t : num) (n : num) a = assign_local t n BoolT a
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

(* Writes of a call's values to return variables. *)
Definition return_writes_def:
  (return_writes n ((x, ty) :: rs) ((a, _) :: vs) =
    assign_local n x ty a ++ return_writes (n + 1) rs vs) ∧
  (return_writes n _ _ = [])
End

(* The placeholder of a modifier: a call of the procedure of the rest of the
 * function with the function's parameters and incoming return values, whose
 * values become the return variables.
 *)
Definition placeholder_call_def:
  placeholder_call n next ps rs =
    let call = DefineStmt (AstId n) (call_result_type (MAP SND rs))
                 (InternalCallOperation (AstId next) (return_atoms ps)) in
    let (ss, vs, n1) =
      case rs of
        [(_, ty)] => ([], [(BoundAtom (AstId n), ElabType ty)], n + 1)
      | _ => tuple_components (n + 1) (BoundAtom (AstId n)) 0 (MAP SND rs) in
    (call :: ss ++ return_writes n1 rs vs, n1 + LENGTH rs)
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
        SOME (ty, w) =>
          if assembly_value_type (elab_enum_environment ctx) ty then
            let p = if ctx.mode = CheckedArithmetic then x else w in
            let (ss, a) = bind_value n ty (InternalCallOperation (AstId p) []) in
            INL ((ss, AssemblyConstant a ty), n + 1)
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

Definition elab_assembly_references_def:
  (elab_assembly_references ctx n (id : num) [] = INL (([], []), n)) ∧
  (elab_assembly_references ctx n id ((name, r) :: refs) =
    case elab_assembly_reference ctx n id r of
      INL ((ss, r'), n1) =>
        (case elab_assembly_references ctx n1 id refs of
           INL ((ss', rs), n2) => INL ((ss ++ ss', (name, r') :: rs), n2)
         | INR bs => INR bs)
    | INR bs => INR (bs ++ blockers (elab_assembly_references ctx n id refs)))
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
    case r of
      INL ((ss, BoundAtom x, vt), n) =>
        (case REVERSE ss of
           DefineStmt y _ op :: rest =>
             (case caught_operation op of
                SOME (ty, caught) =>
                  if y = x then
                    INL ((REVERSE rest ++ [DefineStmt x ty caught], BoundAtom x, vt), n)
                  else INR [(id, "unsupported try statement")]
              | NONE => INR [(id, "unsupported try statement")])
         | _ => INR [(id, "unsupported try statement")])
    | INL _ => INR [(id, "unsupported try statement")]
    | INR bs => INR bs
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
  (call_types (ElabTuple tys) = SOME tys) ∧
  (call_types _ = NONE)
End

(* A caught call's success flag, results and raw revert data, projected from
 * its result r, of value type vt, after its statements ss. All callee returns
 * are decoded even when the success clause binds none of them. *)
Definition try_call_def:
  try_call n vt ok ps body ss r =
    case (call_types vt, all_some (MAP (scoped_variable ok) ps)) of
      (SOME rets, SOME locals) =>
        if ¬((ps = [] ∨ rets = MAP SND locals) ∧
             ¬is_declaration body)
        then NONE else
        let types = BoolT :: rets in
        let (xs, values, n1) = tuple_components n r 0 types in
        (case values of
           (condition, _) :: rest =>
             SOME (ss ++ xs ++
               [DefineStmt (AstId n1) RevertDataType
                  (TupleComponentOperation (LENGTH types) r)],
               condition, (if ps = [] then [] else rest),
               BoundAtom (AstId n1), n1 + 1)
         | [] => NONE)
    | _ => NONE
End

(* The bindings supplied to one handler. A bare catch neither decodes nor
 * materializes the raw failure data. *)
Definition catch_binding_def:
  catch_binding write_selector n (info : node_info) kind ps failure =
    case all_some (MAP (scoped_variable info.node_id) ps) of
      NONE => NONE
    | SOME locals =>
        if kind = GenericCatch ∧ ps = [] then SOME ([], NONE, [], n)
        else if MAP SND locals ≠ [catch_parameter_type kind] then NONE
        else if kind = GenericCatch then
          let ty = LocatedT MemoryLoc BytesT in
          let (ss, a) = bind_value n ty (MaterializeRevertDataOperation failure) in
          SOME (ss, NONE, [(a, ElabType ty)], n + 1)
        else
          let types = [BoolT; catch_parameter_type kind] in
          let r = BoundAtom (AstId n) in
          let ss = [DefineStmt (AstId n) (ProductType (MAP SingleType types))
                      (TryDecodeErrorOperation kind write_selector failure)] in
          let (xs, vs, n1) = tuple_components (n + 1) r 0 types in
          case vs of
            [(condition, _); value] => SOME (ss ++ xs, SOME condition, [value], n1)
          | _ => NONE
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

Definition elab_stmts_def:
  (elab_stmts ctx n [] = INL (([], ctx), n)) ∧
  (elab_stmts ctx n (st :: ss) =
    case elab_stmt ctx n st of
      INL ((cs, ctx'), n1) =>
        (case elab_stmts ctx' n1 ss of
           INL ((cs', ctx''), n2) => INL ((cs ++ cs', ctx''), n2)
         | INR bs => INR bs)
    | INR bs => INR (bs ++ blockers (elab_stmts (after_failure ctx st) n ss))) ∧
  (elab_stmt ctx n (SrcBlock info ss) =
    case elab_stmts (ctx with scope := info.node_id) n ss of
      INL ((cs, _), n1) => INL ((cs, ctx), n1)
    | INR bs => INR bs) ∧
  (elab_stmt ctx n (SrcUncheckedBlock info ss) =
    case elab_stmts (ctx with <| mode := UncheckedArithmetic;
                                 scope := info.node_id |>) n ss of
      INL ((cs, _), n1) => INL ((cs, ctx), n1)
    | INR bs => INR bs) ∧
  (elab_stmt ctx n (SrcExpressionStatement _ e) =
    (* Discard a tuple's components without converting them to runtime values. *)
    if tuple_destination e then
      (case elab_values ctx n e of
         INL ((ss, _), n1) => INL ((ss, ctx), n1)
       | INR bs => INR bs)
    else
      (case elab_expr ctx n e of
         INL ((ss, _, _), n1) => INL ((ss, ctx), n1)
       | INR bs => INR bs)) ∧
  (elab_stmt ctx n (SrcTryStatement info call ok ps body handlers) =
    case try_operation ctx n info.node_id call of
      INR bs =>
        INR (bs ++ blockers (elab_stmt (bind_failed ctx (MAP SOME ps)) n body) ++
             blockers (elab_catches ctx n (ConstantAtom (BytesValue [])) T handlers))
    | INL ((ss, r, vt), n1) =>
    case try_call n1 vt ok.node_id ps body ss r of
      NONE =>
        INR ((case variables_blockers (MAP SOME ps) of
                [] => [(info.node_id, "unsupported try statement")]
              | bs => bs) ++
             blockers (elab_stmt (bind_failed ctx (MAP SOME ps)) n body) ++
             blockers (elab_catches ctx n (ConstantAtom (BytesValue [])) T handlers))
    | SOME (cs, condition, values, failure, n2) =>
        (case declare_values ctx n2 info.node_id
                (MAP (λv. if v.var_name = "" then NONE else SOME v) ps) values of
           INL (ds, ctx1, n3) =>
             (case elab_stmt ctx1 n3 body of
                INL ((bs, _), n4) =>
                  (case elab_catches ctx n4 failure T handlers of
                     INL ((hs, _), n5) =>
                       INL ((cs ++ [IfStmt condition (ds ++ bs) hs], ctx), n5)
                   | INR bs => INR bs)
              | INR bs => INR (bs ++ blockers (elab_catches ctx n failure T handlers)))
         | INR bs =>
             INR (bs ++ blockers (elab_stmt (bind_failed ctx (MAP SOME ps)) n body) ++
                  blockers (elab_catches ctx n failure T handlers)))) ∧
  (elab_stmt ctx n (SrcVariableDeclarationStatement info assigned [SOME v] NONE) =
    case variable_type v of
      SOME ty =>
        if ¬declaration_ok ctx assigned [SOME v]
        then INR [(info.node_id, "unsupported declaration")] else
        (case default_operation ty of
           SOME op =>
             INL (([DefineStmt (AstId v.var_info.node_id) (SingleType ty) op],
                   ctx with variables := (v.var_info.node_id, ty) :: ctx.variables), n)
         | NONE => INR [(v.var_info.node_id, "local of this type without a value")])
    | NONE => INR (variable_blockers "unsupported variable type" v)) ∧
  (elab_stmt ctx n (SrcVariableDeclarationStatement info assigned decls (SOME e)) =
    case elab_values ctx n e of
      INL ((ss, vs), n1) =>
        if ¬declaration_ok ctx assigned decls
        then INR [(info.node_id, "unsupported declaration")] else
        (case declare_values ctx n1 info.node_id decls vs of
           INL (ds, ctx', n2) => INL ((ss ++ ds, ctx'), n2)
         | INR bs => INR bs)
    | INR bs => INR (bs ++ variables_blockers decls)) ∧
  (elab_stmt ctx n (SrcVariableDeclarationStatement info _ _ _) =
    INR [(info.node_id, "declaration without a value")]) ∧
  (elab_stmt ctx n (SrcIfStatement info c t e) =
    ensure (¬(is_declaration t ∨ (case e of SOME e => is_declaration e | NONE => F)))
      (info.node_id, "declaration as a body")
    (case elab_condition ctx n c of
       INL ((cs, a), n1) =>
         (case elab_stmt ctx n1 t of
            INL ((ts, _), n2) =>
              (case e of
                 NONE => INL ((cs ++ [IfStmt a ts []], ctx), n2)
               | SOME e =>
                   (case elab_stmt ctx n2 e of
                      INL ((es, _), n3) =>
                        INL ((cs ++ [IfStmt a ts es], ctx), n3)
                    | INR bs => INR bs))
          | INR bs => INR (bs ++ blockers (elab_for_init ctx n e)))
     | INR bs =>
         INR (bs ++ blockers (elab_stmt ctx n t) ++ blockers (elab_for_init ctx n e)))) ∧
  (elab_stmt ctx n (SrcWhileStatement info c bd) =
    ensure (¬is_declaration bd) (info.node_id, "declaration as a body")
    (case elab_condition ctx n c of
       INL ((cs, a), n1) =>
         (case elab_stmt (ctx with in_loop := T) n1 bd of
            INL ((bs, _), n2) => INL (([WhileStmt cs a bs], ctx), n2)
          | INR bs => INR bs)
     | INR bs => INR (bs ++ blockers (elab_stmt (ctx with in_loop := T) n bd)))) ∧
  (elab_stmt ctx n (SrcDoWhileStatement info bd c) =
    (* n: first-iteration flag; n + 1: condition result; n + 2, n + 3: targets *)
    ensure (¬is_declaration bd) (info.node_id, "declaration as a body")
    (case elab_condition ctx (n + 4) c of
       INL ((cs, a), n1) =>
         (case elab_stmt (ctx with in_loop := T) n1 bd of
            INL ((bs, _), n2) =>
              INL (([flag n; flag (n + 1);
                     WhileStmt
                       ([IfStmt (BoundAtom (AstId n)) []
                           (cs ++ set_flag (n + 2) (n + 1) a)] ++
                        set_flag (n + 3) n (ConstantAtom (BoolValue F)))
                       (BoundAtom (AstId (n + 1))) bs], ctx), n2)
          | INR bs => INR bs)
     | INR bs => INR (bs ++ blockers (elab_stmt (ctx with in_loop := T) n bd)))) ∧
  (* for (init; c; next): init a declaration or an expression statement,
     next an expression statement, in the scope of the for statement *)
  (elab_stmt ctx n (SrcForStatement info ini c nx bd) =
    ensure ((case ini of
               NONE => T
             | SOME (SrcVariableDeclarationStatement _ _ _ _) => T
             | SOME (SrcExpressionStatement _ _) => T
             | _ => F) ∧
            (case nx of NONE => T | SOME (SrcExpressionStatement _ _) => T | _ => F) ∧
            ¬is_declaration bd)
      (info.node_id, "unsupported for statement")
    (case elab_for_init (ctx with scope := info.node_id) n ini of
       INL ((is, ctx1), n1) =>
         (* n1: first-iteration flag; n1 + 1: its target *)
         (case (case c of
                  NONE => INL (([], ConstantAtom (BoolValue T)), n1 + 2)
                | SOME c => elab_condition ctx1 (n1 + 2) c) of
            INL ((cs, a), n2) =>
              (case elab_for_init ctx1 n2 nx of
                 INL ((ns, _), n3) =>
                   (case elab_stmt (ctx1 with in_loop := T) n3 bd of
                      INL ((bs, _), n4) =>
                        INL ((is ++
                              [flag n1;
                               WhileStmt
                                 ([IfStmt (BoundAtom (AstId n1)) [] ns] ++
                                  set_flag (n1 + 1) n1
                                    (ConstantAtom (BoolValue F)) ++ cs)
                                 a bs], ctx), n4)
                    | INR bs => INR bs)
               | INR bs =>
                   INR (bs ++ blockers (elab_stmt (ctx1 with in_loop := T) n bd)))
          | INR bs =>
              INR (bs ++ blockers (elab_for_init ctx1 n nx) ++
                   blockers (elab_stmt (ctx1 with in_loop := T) n bd)))
     | INR bs =>
         let ctx1 = (case ini of
                       SOME st => after_failure (ctx with scope := info.node_id) st
                     | NONE => ctx with scope := info.node_id) in
         INR (bs ++
              (case c of NONE => [] | SOME c => blockers (elab_condition ctx1 n c)) ++
              blockers (elab_for_init ctx1 n nx) ++
              blockers (elab_stmt (ctx1 with in_loop := T) n bd)))) ∧
  (elab_stmt ctx n (SrcPlaceholder info) =
    case ctx.placeholder of
      SOME (next, ps) =>
        let (ss, n1) = placeholder_call n next ps ctx.returns in
        INL ((ss, ctx), n1)
    | NONE => INR [(info.node_id, "placeholder outside a modifier")]) ∧
  (elab_stmt ctx n (SrcBreak info) =
    if ctx.in_loop then INL (([BreakStmt], ctx), n)
    else INR [(info.node_id, "break outside a loop")]) ∧
  (elab_stmt ctx n (SrcContinue info) =
    if ctx.in_loop then INL (([ContinueStmt], ctx), n)
    else INR [(info.node_id, "continue outside a loop")]) ∧
  (* a return names the enclosing function's return list (none, 0, in a
     modifier) *)
  (elab_stmt ctx n (SrcReturn info returns_id NONE) =
    if returns_id = ctx.returns_id
    then INL (([ReturnStmt (return_atoms ctx.returns)], ctx), n)
    else INR [(info.node_id, "return of another function")]) ∧
  (elab_stmt ctx n (SrcReturn info returns_id (SOME e)) =
    ensure (returns_id = ctx.returns_id) (info.node_id, "return of another function")
    (case elab_values ctx n e of
       INL ((ss, vs), n1) =>
         (case convert_operands n1 (expr_id e) (return_ids e (LENGTH vs))
                 (values_of (MAP SND ctx.returns)) (MAP INL vs) of
            INL (cs, _, as, n2) => INL ((ss ++ cs ++ [ReturnStmt as], ctx), n2)
          | INR bs => INR (if MEM ctx.returns_id ctx.bad_ids then [] else bs))
     | INR bs => INR bs)) ∧
  (elab_stmt ctx n (SrcEmit info ev args order) =
    let event =
      (case ALOOKUP ctx.events ev of
         NONE => INR (info.node_id, "unknown event")
       | SOME e =>
           if LENGTH args ≠ LENGTH e.event_parameters ∨
              ¬argument_order_ok order (LENGTH args)
           then INR (info.node_id, "emit does not match the event") else
           (case all_some (MAP event_parameter e.event_parameters) of
              SOME ps =>
                if EVERY (abi_binding_ok ctx.enums ctx.structs o FST) ps then INL (e, ps)
                else INR (info.node_id, "unsupported event parameter type")
            | NONE => INR (info.node_id, "unsupported event parameter type"))) in
    case (event, operand_values (elab_arg_values ctx n args)) of
      (INR b, r) => reject b r
    | (INL _, INR bs) => INR bs
    | (INL (e, ps), INL ((ss, vs0), next)) =>
        case (arrange order vs0, arrange order (expr_ids args)) of
          (SOME vs, SOME ids) =>
            (case convert_operands next info.node_id ids (encoded_as (MAP FST ps)) (MAP INL vs) of
               INL (cs, _, as, n1) =>
                 INL ((ss ++ cs ++ [EmitStmt (event_topic e) (emit_arguments ps as)],
                       ctx), n1)
             | INR bs => INR bs)
        | _ => INR [(info.node_id, "argument order")]) ∧
  (elab_stmt ctx n (SrcRevertError info err args order) =
    case error_argument_types err of
      INR bs => INR (bs ++ blockers (operand_values (elab_arg_values ctx n args)))
    | INL params =>
        if ¬revert_shape ctx.enums ctx.structs err.error_selector params order (LENGTH args)
        then reject (info.node_id, "revert does not match the error")
               (operand_values (elab_arg_values ctx n args))
        else
          (case operand_values (elab_arg_values ctx n args) of
             INR bs => INR bs
           | INL ((ss, vs), n1) =>
               (case revert_arguments ctx.enums ctx.structs n1 info.node_id err.error_selector params order
                       (expr_ids args) vs of
                  INL (cs, failure, n2) => INL ((ss ++ cs ++ [failure], ctx), n2)
                | INR bs => INR bs))) ∧
  (elab_stmt ctx n (SrcInlineAssembly info code refs) =
    let own =
      (if ¬assembly_stmts_ok assembly_unsupported code
       then [(info.node_id, "unsupported assembly instruction")]
       else []) ++
      (if assembly_gas_ok code then []
       else [(info.node_id, "unsupported assembly gas or return data use")]) ++
      (if ALL_DISTINCT (MAP FST refs) then []
       else [(info.node_id, "repeated assembly reference")]) in
    case elab_assembly_references ctx n info.node_id refs of
      INL ((ss, rs), n1) =>
        if own = [] then INL ((ss ++ [AssemblyStmt code rs], ctx), n1) else INR own
    | INR bs => INR (own ++ bs)) ∧
  (elab_stmt ctx n (SrcUnsupportedStmt info msg es ss) =
    INR ((info.node_id, msg) :: blockers (operand_values (elab_arg_values ctx n es)) ++
         blockers (elab_stmts ctx n ss))) ∧
  (* An optional for initialization or loop expression. *)
  (elab_for_init ctx n NONE = INL (([], ctx), n)) ∧
  (elab_for_init ctx n (SOME st) = elab_stmt ctx n st) ∧
  (elab_catches ctx n failure write_selector [] = INL (([RevertStmt failure], ctx), n)) ∧
  (elab_catches ctx n failure write_selector (SrcCatchClause info kind ps body :: rest) =
    case catch_binding write_selector n info kind ps failure of
      NONE =>
        INR ((case variables_blockers (MAP SOME ps) of
                [] => [(info.node_id, "unsupported catch parameters")]
              | bs => bs) ++
             blockers (elab_stmt (bind_failed ctx (MAP SOME ps)) n body) ++
             blockers (elab_catches ctx n failure F rest))
    | SOME (pre, condition, values, n1) =>
      case declare_values ctx n1 info.node_id (MAP SOME ps) values of
        INR bs =>
          INR (bs ++ blockers (elab_stmt (bind_failed ctx (MAP SOME ps)) n body) ++
               blockers (elab_catches ctx n failure F rest))
      | INL (ds, ctx1, n2) =>
        case elab_stmt ctx1 n2 body of
          INR bs => INR (bs ++ blockers (elab_catches ctx n failure F rest))
        | INL ((hs, _), n3) =>
          case elab_catches ctx n3 failure F rest of
            INR bs => INR bs
          | INL ((tail, _), n4) =>
              INL ((pre ++ (case condition of NONE => ds ++ hs
                           | SOME c => [IfStmt c (ds ++ hs) tail]), ctx), n4))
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

(* Parameters defined by arguments. *)
Definition define_parameters_def:
  (define_parameters ((x, ty) :: ps) (a :: as) =
    DefineStmt (AstId x) (SingleType ty) (ConvertOperation ty a) ::
    define_parameters ps as) ∧
  (define_parameters _ _ = [])
End

(* A modifier invocation's arguments, each evaluated, converted to its
 * parameter's type and bound to the parameter before the next is evaluated:
 * the compiler binds a modifier's parameters one by one, where an internal
 * call evaluates every argument before converting any.
 *)
Definition elab_modifier_args_def:
  (elab_modifier_args ctx n (id : num) [] [] = INL ([], n)) ∧
  (elab_modifier_args ctx n id ((x, ty) :: ps) (e :: es) =
    case elab_args ctx n (expr_id e) 0 [] (values_of [ty]) [e] of
      INL ((ss, as), n1) =>
        (case elab_modifier_args ctx n1 id ps es of
           INL (ss', n2) =>
             INL (ss ++ define_parameters [(x, ty)] as ++ ss', n2)
         | INR bs => INR bs)
    | INR bs => INR (bs ++ blockers (elab_modifier_args ctx n id ps es))) ∧
  (elab_modifier_args ctx n id _ _ = INR [(id, "modifier argument count")])
End

(* Bindings of fresh ids n, n + 1, ... of the types of bindings rs. *)
Definition fresh_bindings_def:
  (fresh_bindings (n : num) [] = []) ∧
  (fresh_bindings n ((_, ty : sol_type) :: rs) = (n, ty) :: fresh_bindings (n + 1) rs)
End

(* A modifier invocation's arguments, with the function's parameters ps and
 * return variables rs in scope. The compiler's modifier frame copies the
 * incoming return values rps to its own before the arguments run, the
 * arguments write the incoming ones, and its placeholder passes those on:
 * when an argument assigns, rs and rps swap after the arguments (through
 * fresh copies), so rps holds what the arguments wrote and rs the values
 * before them, which the frame returns if the placeholder never runs. *)
Definition modifier_args_def:
  modifier_args ctx n m mps ps rs rps args =
    case elab_modifier_args (ctx with variables := ps ++ rs) n m mps args of
      INL (ss, n1) =>
        if exprs_assign args then
          let ts = fresh_bindings n1 rs in
          let n2 = n1 + LENGTH rs in
          INL (ss ++ define_parameters ts (return_atoms rps) ++
               return_writes n2 rps
                 (MAP (λ(r, ty). (BoundAtom (AstId r), ElabType ty)) rs) ++
               return_writes (n2 + LENGTH rs) rs
                 (MAP (λ(t, ty). (BoundAtom (AstId t), ElabType ty)) ts),
               n2 + 2 * LENGTH rs)
        else INL (ss, n1)
    | INR bs => INR bs
End

(* A static memory array or memory struct return variable starts as a zeroed
 * one, allocated on entry. *)
Definition allocated_return_def:
  (allocated_return (LocatedT MemoryLoc (ArrayT element (SOME k))) =
    SOME (ArrayT element (SOME k))) ∧
  (allocated_return (LocatedT MemoryLoc (StructT s)) = SOME (StructT s)) ∧
  (allocated_return _ = NONE)
End

Definition return_defaults_def:
  (return_defaults n [] = ([], n)) ∧
  (return_defaults n ((x, ty) :: rs) =
    case allocated_return ty of
      SOME element =>
        let (ss, n1) = return_defaults (n + 2) rs in
          (DefineStmt (AstId n) (SingleType ty) (DefaultMemoryOperation element) ::
           assign_local (n + 1) x ty (BoundAtom (AstId n)) ++ ss, n1)
    | NONE => return_defaults n rs)
End

(* Keep the resolved target only if this pass can call it. Resolving before
 * filtering prevents a call from falling through an unsupported override. *)
Definition callable_supers_def:
  callable_supers fs bases strict scope refs =
    case super_table fs bases scope refs of
      SOME t => FILTER (λ(_, g). ¬strict ∨ g.fn_unsupported = NONE) t
    | NONE => []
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
 * modifier body has no return values (return list id 0). Its super calls
 * resolve from the modifier's declaring contract.
 *)
Definition elab_levels_def:
  (elab_levels ctx modifiers ps rps qs entry rs x n [] ss =
    case elab_stmts ctx n ss of
      INL ((code, _), n1) =>
        INL ([<| procedure_id := AstId x; parameters := core_bindings (ps ++ qs);
                 return_bindings := core_bindings rs; body := entry ++ code |>], n1)
    | INR bs => INR bs) ∧
  (elab_levels ctx modifiers ps rps qs entry rs x n ((m, args) :: ms) ss =
    let inner = return_writes (n + 1) rs
                  (MAP (λ(r, ty). (BoundAtom (AstId r), ElabType ty)) rps) in
    let n0 = n + 1 + LENGTH rs in
    case ALOOKUP modifiers m of
      NONE =>
        INR ((m, "unknown modifier") ::
             blockers (elab_levels ctx modifiers ps rps rps inner rs n n0 ms ss))
    | SOME ((md : src_modifier), supers) =>
        case (all_some (MAP variable_binding md.modifier_parameters),
              md.modifier_body) of
          (SOME mps, SrcBlock minfo mss) =>
            let own = if EVERY (λ(_, ty). memory_binding_ok ctx.enums ctx.structs ty) mps
                      then [] else [(m, "unsupported modifier parameter type")] in
            let mctx = ctx with <| supers := supers; variables := mps;
                                   placeholder := SOME (n, ps ++ rps);
                                   scope := minfo.node_id;
                                   returns_id := 0 |> in
            (case modifier_args ctx n0 m mps ps rs rps args of
               INL (sa, n1) =>
                 (case elab_stmts mctx n1 mss of
                    INL ((code, _), n2) =>
                      (case elab_levels ctx modifiers ps rps rps inner rs n n2 ms ss of
                         INL (levels, n3) =>
                           if own ≠ [] then INR own else
                           INL (<| procedure_id := AstId x;
                                   parameters := core_bindings (ps ++ qs);
                                   return_bindings := core_bindings rs;
                                   body := entry ++ sa ++ code |> :: levels, n3)
                       | INR bs => INR (own ++ bs))
                  | INR bs =>
                      INR (own ++ bs ++
                           blockers (elab_levels ctx modifiers ps rps rps inner rs n n0 ms ss)))
             | INR bs =>
                 INR (own ++ bs ++ blockers (elab_stmts mctx n0 mss) ++
                      blockers (elab_levels ctx modifiers ps rps rps inner rs n n0 ms ss)))
        | (NONE, _) =>
            INR (variables_blockers (MAP SOME md.modifier_parameters) ++
                 blockers (elab_levels ctx modifiers ps rps rps inner rs n n0 ms ss))
        | _ =>
            INR ((m, "unsupported modifier") ::
                 blockers (elab_levels ctx modifiers ps rps rps inner rs n n0 ms ss)))
End

(* A function's procedures: the first allocates the return variables and,
 * when modifiers follow, copies them as the incoming return values rps of
 * the rest. *)
Definition function_levels_def:
  function_levels ctx modifiers ps rs x n ms ss =
    let (ds, n0) = return_defaults n rs in
    if NULL ms then elab_levels ctx modifiers ps [] [] ds rs x n0 ms ss else
    let rps = fresh_bindings n0 rs in
    elab_levels ctx modifiers ps rps [] (ds ++ define_parameters rps (return_atoms rs))
      rs x (n0 + LENGTH rs) ms ss
End

(* A function's context, with the parameters and return variables vs. *)
Definition function_ctx_def:
  function_ctx ctx library (f : src_function) supers vs rs scope =
    ctx with <| supers := supers; variables := vs;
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
       static_functions := MAP (λf. (f.fn_info.node_id, f))
         (FILTER (λf. f.fn_unsupported = NONE) c.contract_functions);
       supers := []; structs := c.contract_structs;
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
 * When strict, every super call must reach a supported function. A function
 * whose variables fail is elaborated with those that bind, for the blockers
 * of its modifiers and body; a failed return variable marks the return list
 * failed, so that its return statements add no blocker.
 *)
Definition elab_function_def:
  elab_function ctx (c : src_contract) strict library n (f : src_function) =
    let (fs, bases) = if library then (c.contract_library_functions, c.contract_libraries)
                      else (c.contract_functions, c.contract_bases) in
    let modifiers = MAP (λm.
      (m.modifier_info.node_id, (m,
       callable_supers fs bases strict m.modifier_scope m.modifier_super_calls)))
      c.contract_modifiers in
    case (all_some (MAP variable_binding f.fn_parameters),
          all_some (MAP variable_binding f.fn_returns), f.fn_body,
          super_table fs bases f.fn_scope f.fn_super_calls) of
      (SOME ps, SOME rs, SrcBlock info ss, SOME supers) =>
        ensure (¬strict ∨ EVERY (λ(_, g). g.fn_unsupported = NONE) supers)
          (f.fn_info.node_id, "super call of an unsupported function")
        (ensure (f.fn_kind ≠ FallbackKind ∨
                 fallback_signature_ok (MAP SND ps) (MAP SND rs))
           (f.fn_info.node_id, "fallback with parameters or returns")
        (ensure ((f.fn_selector = NONE ∧
                  (f.fn_kind ≠ ConstructorKind ∨ f.fn_scope ≠ c.contract_info.node_id)) ∨
                 EVERY (λ(_, ty). case ty of
                                    LocatedT StorageLoc _ => T
                                  | _ => abi_binding_ok c.contract_enums c.contract_structs ty)
                   (ps ++ rs))
           (f.fn_info.node_id, "unsupported ABI parameter or return type")
        (ensure (EVERY (λ(_, ty). memory_binding_ok c.contract_enums c.contract_structs ty)
                   (ps ++ rs))
           (f.fn_info.node_id, "unsupported parameter or return type")
        (function_levels (function_ctx ctx library f supers (ps ++ rs) rs info.node_id)
          modifiers ps rs f.fn_info.node_id n f.fn_modifiers ss))))
    | (SOME _, SOME _, SrcBlock _ _, NONE) =>
        INR [(f.fn_info.node_id, "unresolved super call")]
    | (SOME _, SOME _, _, _) => INR [(f.fn_info.node_id, "function body not a block")]
    | (_, _, SrcBlock info ss, SOME supers) =>
        let vs = MAP SOME (f.fn_parameters ++ f.fn_returns) in
        let ps = bound_variables f.fn_parameters in
        let rs = bound_variables f.fn_returns in
        let fctx = function_ctx ctx library f supers [] rs info.node_id in
        let fctx = if LENGTH rs = LENGTH f.fn_returns then fctx
                   else fctx with bad_ids := f.fn_returns_id :: fctx.bad_ids in
        INR (variables_blockers vs ++
             blockers (ensure (¬strict ∨ EVERY (λ(_, g). g.fn_unsupported = NONE) supers)
               (f.fn_info.node_id, "super call of an unsupported function")
               (function_levels (bind_failed fctx vs)
                  modifiers ps rs f.fn_info.node_id n f.fn_modifiers ss)))
    | _ => INR (variables_blockers (MAP SOME (f.fn_parameters ++ f.fn_returns)))
End

Definition elab_functions_def:
  (elab_functions ctx c strict library n [] = INL ([], n)) ∧
  (elab_functions ctx c strict library n (f :: fs) =
    case elab_function ctx c strict library n f of
      INL (ps, n1) =>
        (case elab_functions ctx c strict library n1 fs of
           INL (ps', n2) => INL (ps ++ ps', n2)
         | INR bs => INR bs)
    | INR bs => INR (bs ++ blockers (elab_functions ctx c strict library n fs)))
End

(* Getters. The location a getter reads, from the state variable's
 * reference ref of type ty, one parameter per mapping key or array index:
 * an index past an array's length reverts with no data, as the compiler's
 * getters do.
 *)
Definition getter_location_def:
  (getter_location n ref ty [] = (([], ref, ty), n)) ∧
  (getter_location n ref ty (p :: ps) =
    case ty of
      MappingT key value =>
        let ((ss, r, t), n1) = getter_location (n + 1) (BoundAtom (AstId n)) value ps in
        (([DefineStmt (AstId n) (ReferenceType value)
             (NavigateOperation value ref (IndexNavigation (BoundAtom (AstId p))))] ++ ss,
          r, t), n1)
    | ArrayT element len =>
        let ((ss, r, t), n1) = getter_location (n + 3) (BoundAtom (AstId (n + 2))) element ps in
        let (ls, length) =
          case len of
            SOME k => ([], ConstantAtom (IntegerValue (&k)))
          | NONE => ([DefineStmt (AstId n) (SingleType (UintT 256)) (ArrayLengthOperation ref)],
                     BoundAtom (AstId n)) in
        ((ls ++
          [DefineStmt (AstId (n + 1)) (SingleType BoolT)
             (ScalarOperation (UintT 256) UncheckedArithmetic LessThanOp
                [BoundAtom (AstId p); length]);
           IfStmt (BoundAtom (AstId (n + 1))) [] [RevertStmt (ConstantAtom (BytesValue []))];
           DefineStmt (AstId (n + 2)) (ReferenceType element)
             (NavigateOperation element ref (IndexNavigation (BoundAtom (AstId p))))] ++ ss,
          r, t), n1)
    | _ => (([], ref, ty), n))
End

(* A getter's parameters: fresh ids from n, one per key. *)
Definition getter_parameters_def:
  (getter_parameters (n : num) [] = []) ∧
  (getter_parameters n (k :: ks) = (n, k) :: getter_parameters (n + 1) ks)
End

(* A getter's read of one result from ref, the location it reached: the
 * value there, or a struct member there, a byte sequence copied to memory. *)
Definition getter_read_def:
  getter_read n ref (field, ty) =
    let (ns, r, n1) =
      case field of
        NONE => ([], ref, n)
      | SOME f => ([DefineStmt (AstId n) (ReferenceType ty)
                      (NavigateOperation ty ref (FieldNavigation (AstId f)))],
                   BoundAtom (AstId n), n + 1) in
    let (rs, a) = bind_value n1 (read_value_type ty) (ReadOperation ty r) in
    case coerce (n1 + 1) (getter_result ty) a (ElabType (read_value_type ty)) of
      INR _ => NONE
    | INL ((cs, a'), n2) => SOME ((ns ++ rs ++ cs, a'), n2)
End

Definition getter_reads_def:
  (getter_reads n ref [] = SOME (([], []), n)) ∧
  (getter_reads n ref (r :: rs) =
    case getter_read n ref r of
      NONE => NONE
    | SOME ((ss, a), n1) =>
        case getter_reads n1 ref rs of
          NONE => NONE
        | SOME ((ss', as), n2) => SOME ((ss ++ ss', a :: as), n2))
End

(* The getter of the public state variable or immutable x of type ty, the
 * procedure its selector reaches: it returns what getter_results says of the
 * location its arguments name, each result a value the ABI can encode. *)
Definition elab_getter_def:
  elab_getter enums structs state immutables n (x : num) =
    case ALOOKUP (state ++ immutables) x of
      NONE => NONE
    | SOME ty =>
        case getter_shape structs ty of
          NONE => NONE
        | SOME (keys, results) =>
            if ¬EVERY (abi_binding_ok enums structs o getter_result o SND) results
            then NONE else
            let params = getter_parameters n keys in
            let root = n + LENGTH keys in
            let ((nav, ref, _), n1) =
                  getter_location (root + 1) (BoundAtom (AstId root)) ty (MAP FST params) in
            case getter_reads n1 ref results of
              NONE => NONE
            | SOME ((rs, as), n2) =>
                SOME (<| procedure_id := AstId x;
                         parameters := core_bindings params;
                         return_bindings :=
                           core_bindings (getter_parameters n2 (MAP (getter_result o SND) results));
                         body := [DefineStmt (AstId root) (ReferenceType ty)
                                    (if IS_SOME (ALOOKUP state x)
                                     then StateReferenceOperation (AstId x)
                                     else ImmutableReferenceOperation (AstId x))] ++
                                 nav ++ rs ++ [ReturnStmt as] |>, n2 + LENGTH results)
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
    case elab_expr ctx n e of
      INL ((ss, a, vt), n1) =>
        (case coerce n1 ty a vt of
           INL ((cs, a'), n2) =>
             INL (<| procedure_id := AstId p; parameters := [];
                     return_bindings := [(AstId n2, ty)];
                     body := ss ++ cs ++ [ReturnStmt [a']] |>, n2 + 1)
         | INR why => INR [(expr_id e, why)])
    | INR bs => INR bs
End

Definition elab_constant_def:
  elab_constant ctx n ((v : src_variable), e) =
    case ALOOKUP ctx.constants v.var_info.node_id of
      SOME (ty, w) =>
        (case constant_procedure (ctx with mode := CheckedArithmetic) n
                v.var_info.node_id ty e of
           INL (checked, n1) =>
             (case constant_procedure (ctx with mode := UncheckedArithmetic) n1 w ty e of
                INL (wrapping, n2) => INL ([checked; wrapping], n2)
              | INR bs => INR bs)
         | INR bs => INR bs)
    | NONE => INR [(v.var_info.node_id, "unsupported constant")]
End

Definition elab_constants_def:
  (elab_constants ctx n [] = INL ([], n)) ∧
  (elab_constants ctx n (c :: cs) =
    case elab_constant ctx n c of
      INL (ps, n1) =>
        (case elab_constants ctx n1 cs of
           INL (ps', n2) => INL (ps ++ ps', n2)
         | INR bs => INR bs)
    | INR bs => INR (bs ++ blockers (elab_constants ctx n cs)))
End

(* The constants with fresh ids from n for their wrapping procedures. *)
Definition number_constants_def:
  (number_constants n [] = []) ∧
  (number_constants n ((x, ty) :: cs) =
    (x, (ty : sol_type), (n : num)) :: number_constants (n + 1) cs)
End

(* The dispatch table: the functions with a selector, which the compiler
 * gives exactly the external and public ones. *)
Definition external_functions_def:
  (external_functions [] = []) ∧
  (external_functions ((f : src_function) :: fs) =
    case f.fn_selector of
      SOME selector =>
        <| selector := selector; external_procedure := AstId f.fn_info.node_id;
           payable := (f.fn_mutability = PayableMut) |> :: external_functions fs
    | NONE => external_functions fs)
End

(* The receive or fallback function, and whether it is payable. *)
Definition special_function_def:
  (special_function kind [] = NONE) ∧
  (special_function kind ((f : src_function) :: fs) =
    if f.fn_kind = kind then
      SOME (AstId f.fn_info.node_id, f.fn_mutability = PayableMut)
    else special_function kind fs)
End

Definition creation_scope_supers_def:
  creation_scope_supers supers (x : num) =
    case ALOOKUP supers x of
      SOME (t : (num # src_function) list) => t
    | NONE => []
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
Definition elab_base_arguments_def:
  (elab_base_arguments ctx fs supers n [] = INL ([], n)) ∧
  (elab_base_arguments ctx fs supers n ((x, b, args) :: rest) =
    case (constructor_parameters x fs, constructor_parameters b fs) of
      (SOME xps, SOME bps) =>
        (case elab_args (ctx with <| variables := xps;
                               supers := creation_scope_supers supers x |>)
                n b (LENGTH args) []
                (values_of (MAP SND bps)) args of
           INL ((ss, atoms), n1) =>
             (case elab_base_arguments ctx fs supers n1 rest of
                INL (ss', n2) => INL (ss ++ define_parameters bps atoms ++ ss', n2)
              | INR bs => INR bs)
         | INR bs => INR (bs ++ blockers (elab_base_arguments ctx fs supers n rest)))
    | _ =>
        INR ((b, "unsupported constructor parameters") ::
             blockers (elab_base_arguments ctx fs supers n rest)))
End

Definition variable_with_id_def:
  (variable_with_id y [] = NONE) ∧
  (variable_with_id y ((v : src_variable) :: vs) =
    if v.var_info.node_id = y then SOME v else variable_with_id y vs)
End

(* The initializers of the state variables and immutables vs that base x
 * declares, in declaration order. *)
Definition elab_initializers_def:
  (elab_initializers ctx n x vs [] = INL ([], n)) ∧
  (elab_initializers ctx n x vs ((y, e) :: inits) =
    case variable_with_id y vs of
      NONE =>
        INR ((y, "initializer of an unknown variable") ::
             blockers (elab_initializers ctx n x vs inits))
    | SOME v =>
        if v.var_scope ≠ x then elab_initializers ctx n x vs inits else
        case elab_expr ctx n
               (SrcAssignment v.var_info NONE
                  (SrcIdentifier v.var_info v.var_name v.var_info.node_id
                     v.var_type_id) e v.var_type_id) of
          INL ((ss, _, _), n1) =>
            (case elab_initializers ctx n1 x vs inits of
               INL (ss', n2) => INL (ss ++ ss', n2)
             | INR bs => INR bs)
        | INR bs => INR (bs ++ blockers (elab_initializers ctx n x vs inits)))
End

(* Bases, base first. *)
Definition elab_constructors_def:
  (elab_constructors ctx (c : src_contract) supers n [] = INL ([], n)) ∧
  (elab_constructors ctx c supers n (x :: xs) =
    case elab_initializers
           (ctx with supers := creation_scope_supers supers x) n x
           (c.contract_state_variables ++ c.contract_immutables)
           c.contract_initializers of
      INR bs => INR (bs ++ blockers (elab_constructors ctx c supers n xs))
    | INL (ss, n1) =>
        let call =
          case contract_constructor x c.contract_functions of
            NONE => []
          | SOME f =>
              [DefineStmt (AstId n1) (call_result_type [])
                 (InternalCallOperation (AstId f.fn_info.node_id)
                    (MAP (λv. BoundAtom (AstId v.var_info.node_id))
                       f.fn_parameters))] in
        case elab_constructors ctx c supers (n1 + 1) xs of
          INL (ss', n2) => INL (ss ++ call ++ ss', n2)
        | INR bs => INR bs)
End

(* The creation procedure takes the parameters of the contract's own
 * constructor. *)
Definition elab_creation_def:
  elab_creation ctx (c : src_contract) strict n =
    let supers = MAP (λscope.
      (scope, callable_supers c.contract_functions c.contract_bases strict scope
        (MAP SND (FILTER (λ(x, _). x = scope) c.contract_super_calls))))
      c.contract_bases in
    case (constructor_parameters c.contract_info.node_id c.contract_functions,
          elab_base_arguments ctx c.contract_functions supers n
            c.contract_base_arguments) of
      (SOME ps, INL (sa, n1)) =>
        (case elab_constructors ctx c supers (n1 + 1) (REVERSE c.contract_bases) of
           INL (sc, n2) =>
             INL (<| procedure_id := AstId n1; parameters := core_bindings ps;
                     return_bindings := []; body := sa ++ sc |>, n2)
         | INR bs => INR bs)
    | (ps, ra) =>
        INR ((if IS_SOME ps then []
              else [(c.contract_info.node_id, "unsupported constructor parameters")]) ++
             blockers ra ++
             blockers (elab_constructors ctx c supers n (REVERSE c.contract_bases)))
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

(* The contract without the constants whose values do not elaborate, given
 * the constants that remain: a constant may read another, so dropping one can
 * make another fail; each round drops one or more, or ends. A function
 * reading a dropped constant then fails to elaborate on its own.
 *)
Definition live_constants_def:
  (live_constants 0 c = c) ∧
  (live_constants (SUC k) (c : src_contract) =
    case constant_table c of
      NONE => c
    | SOME table =>
        let ctx = contract_ctx c [] [] [] (number_constants 0 table) in
        let cs = FILTER (λx. ISL (elab_constant ctx 0 x)) c.contract_constants in
        if LENGTH cs = LENGTH c.contract_constants then c
        else live_constants k (c with contract_constants := cs))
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
          elab_functions ctx c T F n (elaborated_functions c)) of
      (SOME decls, SOME layouts, SOME cvs, INL (cfps, n00)) =>
        if ¬NULL (contract_type_blockers decls layouts cvs immutables) then NONE else
        (case elab_functions ctx c T T n00 (elaborated_library_functions c) of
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
          else case elab_creation ctx c T n of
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
                  external_functions fs ++
                  MAP (λ(x, selector).
                         <| selector := selector;
                            external_procedure := AstId x;
                            payable := F |>) c.contract_getters;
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
    blockers (elab_functions ctx c T F n (elaborated_functions c)) ++
    blockers (elab_functions ctx c T T n (elaborated_library_functions c)) ++
    MAP (λx. (x, "unsupported getter"))
      (FILTER (λx. IS_SOME (ALOOKUP (state ++ immutables) x) ∧
                   IS_NONE (elab_getter c.contract_enums c.contract_structs state immutables n x))
         (MAP FST c.contract_getters)) ++
    blockers (elab_constants (contract_ctx c [] [] [] ctx.constants) n
                c.contract_constants) ++
    (if unsupported_creation c then []
     else blockers (elab_creation ctx c T n))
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
        let c = live_constants (LENGTH c0.contract_constants) c0 in
        let calls = function_table (c.contract_functions ++
                                    c.contract_library_functions) in
        (case (all_some (MAP (state_variable c.contract_bases) c.contract_state_variables),
               constant_table c, immutable_table c) of
           (SOME state, SOME table, SOME immutables) =>
             let constants = number_constants (MAX_LIST (unit_ids u) + 1) table in
             let ctx = contract_ctx c calls state immutables constants in
             let n = MAX_LIST (unit_ids u) + 1 + LENGTH table in
             (case elaborate_contract ctx c0 c state immutables n of
                SOME p => INL p
              | NONE =>
                  INR (case contract_blockers ctx c state immutables n of
                         [] => [(c0.contract_info.node_id,
                                 "no supported function or creation")]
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

(* A contract's failures, as unit_elaboration_failures lists them: its own
 * blockers under its id, then each function that fails. Its tables leave out
 * the entries that do not elaborate, whose references then fail with no
 * blocker of their own; a constant is reported only if it fails with every
 * typed constant in scope. *)
Definition contract_elaboration_failures_def:
  contract_elaboration_failures strict n0 several (c0 : src_contract) =
    let typed = FILTER (λx. IS_SOME (constant_variable
                                       (c0.contract_bases ++ c0.contract_libraries) (FST x)))
                  c0.contract_constants in
    let c = live_constants (LENGTH typed) (c0 with contract_constants := typed) in
    let table = (case constant_table c of SOME t => t | NONE => []) in
    let state = FLAT (MAP (λv. case state_variable c.contract_bases v of
                                 SOME b => [b] | NONE => [])
                        c.contract_state_variables) in
    let immutables = FLAT (MAP (λv. case immutable_variable c.contract_bases v of
                                      SOME b => [b] | NONE => [])
                             c.contract_immutables) in
    let live = MAP (λx. (FST x).var_info.node_id) c.contract_constants in
    let bad = MAP (λv. v.var_info.node_id)
                (FILTER (λv. IS_NONE (state_variable c.contract_bases v))
                   c.contract_state_variables ++
                 FILTER (λv. IS_NONE (immutable_variable c.contract_bases v))
                   c.contract_immutables ++
                 MAP FST (FILTER (λx. ¬MEM (FST x).var_info.node_id live)
                            c0.contract_constants)) in
    let fs = c.contract_functions ++ c.contract_library_functions in
    let ctx = (contract_ctx c (if strict then function_table fs else call_table fs)
                 state immutables (number_constants n0 table)) with
      <| bad_ids := bad;
         static_functions := MAP (λf. (f.fn_info.node_id, f))
           (FILTER (λf. ¬strict ∨ f.fn_unsupported = NONE) c.contract_functions) |> in
    let n = n0 + LENGTH table in
    let typed_ctx = contract_ctx c [] [] []
                      (number_constants 0
                         (case constant_table (c0 with contract_constants := typed) of
                            SOME t => t | NONE => [])) in
    let own = (if several then [(c0.contract_info.node_id, "more than one contract")]
               else []) ++
              table_blockers c0 ++
              FLAT (MAP (λx. if MEM (FST x).var_info.node_id live then []
                             else blockers (elab_constant typed_ctx 0 x)) typed) ++
              blockers (elab_creation ctx c strict n) in
    (if own = [] then [] else [(c0.contract_info.node_id, own)]) ++
    FLAT (MAP (λf. case elab_function ctx c strict F n f of
                     INL _ => []
                   | INR bs => [(f.fn_info.node_id, bs)])
            (checked_contract_functions c)) ++
    FLAT (MAP (λf. case elab_function ctx c strict T n f of
                     INL _ => []
                   | INR bs => [(f.fn_info.node_id, bs)])
            c.contract_library_functions)
End

(* Every part of a unit that fails to elaborate, with its blockers: each
 * contract, by id, for its own blockers (its tables, constants and creation),
 * and each function, supported or not, elaborated as elaborate_unit elaborates
 * it when strict. When not strict, calls and super calls may reach unsupported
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
val () = cv_auto_trans ensure_def;
val () = cv_auto_trans reject_def;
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
val () = cv_auto_trans annotation_matches_def;
val () = cv_auto_trans is_declaration_def;
val () = cv_auto_trans snapshot_def;
val () = cv_auto_trans store_target_def;
val () = cv_auto_trans assign_local_def;
val () = cv_auto_trans variable_destination_def;
val () = cv_auto_trans destination_type_def;
val () = cv_auto_trans read_value_type_def;
val () = cv_auto_trans read_destination_def;
val () = cv_auto_trans read_location_def;
val () = cv_auto_trans capture_destination_def;
val () = cv_auto_trans write_destination_def;
val () = cv_auto_trans plain_assignment_def;
val () = cv_auto_trans arithmetic_operator_def;
val () = cv_auto_trans right_operand_type_def;
val () = cv_auto_trans compound_operator_def;
val () = cv_auto_trans compare_value_def;
val () = cv_auto_trans negate_value_def;
val () = cv_auto_trans operation_value_def;
val () = cv_auto_trans comparison_def;
val () = cv_auto_trans unary_operator_def;
val () = cv_auto_trans callee_types_def;
val () = cv_auto_trans call_value_def;
val () = cv_auto_trans tuple_components_def;
val () = cv_auto_trans tuple_write_def;
val () = cv_auto_trans tuple_writes_def;
val () = cv_auto_trans conditional_targets_def;
val () = cv_auto_trans_rec tuple_destination_def (
  WF_REL_TAC ‘measure cv_size’ >> cv_termination_tac
);
val () = cv_auto_trans_rec hole_groups_def (
  WF_REL_TAC ‘measure (λx. case x of
     INL r => cv_size r
   | INR rs => cv_size rs)’ >> cv_termination_tac
);
val () = cv_auto_trans spread_group_def;
val () = cv_auto_trans_rec tuple_groups_def (
  WF_REL_TAC ‘measure (λx. case x of
     INL (d, r) => cv_size d + cv_size r
   | INR (ds, rs) => cv_size ds + cv_size rs)’ >> cv_termination_tac
);
val spread_values_pre_def =
  cv_auto_trans_pre "spread_values_pre" spread_values_def;

Theorem spread_values_pre[cv_pre,local]:
  ∀n dss vs. spread_values_pre n dss vs
Proof
  ho_match_mp_tac spread_values_ind >> rw[] >>
  simp[Once spread_values_pre_def] >> rw[] >> gvs[AllCaseEqs()]
QED
val snapshot_values_pre_def =
  cv_auto_trans_pre "snapshot_values_pre" snapshot_values_def;

Theorem snapshot_values_pre[cv_pre,local]:
  ∀vs n. snapshot_values_pre n vs
Proof
  Induct >> simp[Once snapshot_values_pre_def] >> rw[] >> fs[]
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
val () = cv_auto_trans builtin_result_def;
val () = cv_auto_trans finish_selfdestruct_def;

val () = cv_auto_trans values_of_def;
val () = cv_auto_trans encoded_as_def;
val () = cv_auto_trans builtin_targets_def;
val () = cv_auto_trans expr_ids_def;
val () = cv_auto_trans abi_argument_def;
val () = cv_auto_trans convert_operand_def;

val convert_operands_pre_def =
  cv_auto_trans_pre "convert_operands_pre" convert_operands_def;

Theorem convert_operands_pre[cv_pre,local]:
  ∀n id ids ts vs. convert_operands_pre n id ids ts vs
Proof
  ho_match_mp_tac convert_operands_ind >> rpt strip_tac >>
  simp[Once convert_operands_pre_def] >> rw[] >> fs[]
QED

val () = cv_auto_trans outcome_values_def;
val () = cv_auto_trans operand_values_def;
val () = cv_auto_trans return_ids_def;
val () = cv_auto_trans elab_builtin_def;
val () = cv_auto_trans selector_encoding_def;
val () = cv_auto_trans abi_encoding_def;
val () = cv_auto_trans decoded_types_match_def;
val () = cv_auto_trans arrange_def;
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
val () = cv_auto_trans struct_root_def;
val () = cv_auto_trans indexed_root_def;
val () = cv_auto_trans bytes_reference_root_def;
val () = cv_auto_trans memory_reference_root_def;
val () = cv_auto_trans struct_field_types_def;
val () = cv_auto_trans field_values_def;
val () = cv_auto_trans field_writes_def;
val () = cv_auto_trans element_writes_def;
val () = cv_auto_trans revert_shape_def;
val () = cv_auto_trans revert_arguments_def;
val () = cv_auto_trans checked_callee_def;
val () = cv_auto_trans call_target_def;
val () = cv_auto_trans external_operand_targets_def;
val () = cv_auto_trans external_operand_order_def;
val () = cv_auto_trans external_function_call_def;

val sublist_pre_def = cv_auto_trans_pre_rec "sublist_pre"
  (INST_TYPE [alpha |-> “:char”] rich_listTheory.IS_SUBLIST)
  (WF_REL_TAC ‘measure (λ(xs,ys). cv_size xs)’ >> cv_termination_tac);

Theorem sublist_pre[cv_pre,local]:
  ∀xs ys. sublist_pre xs ys
Proof
  Induct_on ‘xs’ >> Cases_on ‘ys’ >> simp[Once sublist_pre_def]
QED

val () = cv_auto_trans early_call_arguments_def;
val () = cv_auto_trans bind_internal_function_def;
val () = cv_auto_trans internal_function_type_def;
val () = cv_auto_trans bind_call_def;
val () = cv_auto_trans attached_function_target_def;
val () = cv_auto_trans finish_attached_function_def;
val () = cv_auto_trans call_location_def;
val () = cv_auto_trans create_contract_def;

val () = cv_auto_trans finish_delete_def;
val () = cv_auto_trans finish_transfer_def;
val () = cv_auto_trans finish_array_length_def;
val () = cv_auto_trans finish_array_location_length_def;
val () = cv_auto_trans finish_selector_def;
val () = cv_auto_trans inline_array_type_def;
val () = cv_auto_trans conditional_tuple_types_def;
val () = cv_auto_trans rational_constant_def;
val () = cv_auto_trans conditional_value_type_def;
val () = cv_auto_trans tuple_copy_targets_ok_def;
val () = cv_auto_trans slice_bounds_ok_def;
val () = cv_auto_trans struct_constructor_fields_def;
val () = cv_auto_trans finish_elab_args_def;
val () = cv_auto_trans finish_builtin_operation_def;
val () = cv_auto_trans finish_modular_operation_def;
val () = cv_auto_trans finish_abi_encode_def;
val () = cv_auto_trans prepend_elab_arg_def;

(* A missing dependency restarts the expression mutual translation. *)
val () = cv_auto_trans function_value_type_def;
val () = cv_auto_trans function_value_def;
val () = cv_auto_trans is_array_member_def;
val () = cv_auto_trans location_form_def;
val () = cv_auto_trans direct_callee_def;
val () = cv_auto_trans function_signature_def;
val () = cv_auto_trans callee_failure_def;
val () = cv_auto_trans external_call_def;
val () = cv_auto_trans low_level_data_def;
val () = cv_auto_trans low_level_external_kind_def;
val () = cv_auto_trans (DB.fetch "-" "recordtype_elab_ctx_seldef_constants_def");
val () = cv_auto_trans (DB.fetch "-" "recordtype_elab_ctx_seldef_mode_def");
val () = cv_auto_trans (DB.fetch "solidityImport" "recordtype_src_error_seldef_error_parameters_def");
val () = cv_auto_trans (DB.fetch "solidityImport" "recordtype_src_error_seldef_error_selector_def");
val () = cv_auto_trans read_memory_types_def;
val () = cv_auto_trans error_argument_types_def;
val () = cv_auto_trans normalize_type_names_def;
val () = cv_auto_trans call_argument_suffix_order_def;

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
  "elab_expr_pre elab_args_pre elab_values_pre elab_components_pre elab_location_pre elab_destination_pre elab_arg_values_pre elab_destinations_pre elab_inline_elements_pre elab_root_pre"
  elab_expr_def (
  WF_REL_TAC ‘measure (λx. case x of
     INL (ctx, n, e) => 4 * cv_size e + 2
   | INR (INL (ctx, n, id, early, order, tys, es)) => 4 * cv_size es + 1
   | INR (INR (INL (ctx, n, e))) => 4 * cv_size e + 3
   | INR (INR (INR (INL (ctx, n, cs)))) => 4 * cv_size cs
   | INR (INR (INR (INR (INL (ctx, n, e))))) => 4 * cv_size e + 1
   | INR (INR (INR (INR (INR (INL (ctx, n, e)))))) => 4 * cv_size e + 2
   | INR (INR (INR (INR (INR (INR (INL (ctx, n, es))))))) => 4 * cv_size es
   | INR (INR (INR (INR (INR (INR (INR (INL (ctx, n, cs)))))))) => 4 * cv_size cs + 3
   | INR (INR (INR (INR (INR (INR (INR (INR (INL (ctx, n, a, element, i, es))))))))) =>
       4 * cv_size es + 2
   | INR (INR (INR (INR (INR (INR (INR (INR (INR (ctx, n, e))))))))) =>
       4 * cv_size e + 3)’ >>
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
  (!ctx n e. 4 * src_expr_size e + 1 < b ==> elab_location_pre ctx n e) /\
  (!ctx n e. 4 * src_expr_size e + 2 < b ==> elab_destination_pre ctx n e) /\
  (!ctx n es. 4 * list_size src_expr_size es < b ==> elab_arg_values_pre ctx n es) /\
  (!ctx n cs. 4 * list_size (option_size src_expr_size) cs + 3 < b ==>
     elab_destinations_pre ctx n cs) /\
  (!ctx n a element i es. 4 * list_size src_expr_size es + 2 < b ==>
     elab_inline_elements_pre ctx n a element i es) /\
  (!ctx n e. 4 * src_expr_size e + 3 < b ==> elab_root_pre ctx n e)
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
  (∀ctx n e. elab_location_pre ctx n e) ∧
  (∀ctx n e. elab_destination_pre ctx n e)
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
  conj_tac >-
    (rpt gen_tac >> irule (cj 5 elab_pre_bounded) >>
     qexists_tac ‘4 * src_expr_size e + 2’ >> simp[]) >>
  rpt gen_tac >> irule (cj 6 elab_pre_bounded) >>
  qexists_tac ‘4 * src_expr_size e + 3’ >> simp[]
QED

Theorem elab_arg_values_pre[cv_pre,local]:
  ∀ctx n es. elab_arg_values_pre ctx n es
Proof
  rpt gen_tac >> irule (cj 7 elab_pre_bounded) >>
  qexists_tac ‘4 * list_size src_expr_size es + 1’ >> simp[]
QED

Theorem elab_destinations_pre[cv_pre,local]:
  ∀ctx n cs. elab_destinations_pre ctx n cs
Proof
  rpt gen_tac >> irule (cj 8 elab_pre_bounded) >>
  qexists_tac ‘4 * list_size (option_size src_expr_size) cs + 4’ >> simp[]
QED

Theorem elab_root_pre[cv_pre,local]:
  ∀ctx n e. elab_root_pre ctx n e
Proof
  rpt gen_tac >> irule (cj 10 elab_pre_bounded) >>
  qexists_tac ‘4 * src_expr_size e + 4’ >> simp[]
QED

val () = cv_auto_trans elab_condition_def;
val () = cv_auto_trans
  (REWRITE_RULE [GSYM byteTheory.word_of_bytes_be_def] event_topic_def);
val () = cv_auto_trans event_parameter_def;
val () = cv_auto_trans emit_arguments_def;

val declare_values_pre_def =
  cv_auto_trans_pre "declare_values_pre" declare_values_def;

Theorem declare_values_pre[cv_pre,local]:
  ∀ctx n id ds vs. declare_values_pre ctx n id ds vs
Proof
  ho_match_mp_tac declare_values_ind >> rpt strip_tac >>
  simp[Once declare_values_pre_def] >> rw[] >> fs[] >>
  (* a record update appears as a case on the context it updates *)
  Cases_on ‘ctx’ >> gvs[fetch "-" "elab_ctx_fn_updates"] >>
  rpt (CASE_TAC >> gvs[fetch "-" "elab_ctx_fn_updates"])
QED

val () = cv_auto_trans return_atoms_def;
val () = cv_auto_trans elab_enum_environment_def;
val () = cv_auto_trans elab_assembly_function_member_def;
val () = cv_auto_trans elab_assembly_reference_def;
val elab_assembly_references_pre_def =
  cv_auto_trans_pre "elab_assembly_references_pre" elab_assembly_references_def;

Theorem elab_assembly_references_pre[cv_pre,local]:
  ∀ctx n id refs. elab_assembly_references_pre ctx n id refs
Proof
  ho_match_mp_tac elab_assembly_references_ind >> rpt strip_tac >>
  simp[Once elab_assembly_references_pre_def] >> rw[] >> gvs[]
QED
val () = cv_auto_trans return_writes_def;
val () = cv_auto_trans placeholder_call_def;
val return_defaults_pre_def =
  cv_auto_trans_pre "return_defaults_pre" return_defaults_def;

Theorem return_defaults_pre[cv_pre,local]:
  ∀rs n. return_defaults_pre n rs
Proof
  Induct >> simp[Once return_defaults_pre_def]
QED

val () = cv_auto_trans flag_def;
val () = cv_auto_trans set_flag_def;

val () = cv_auto_trans caught_operation_def;
val () = cv_auto_trans caught_call_def;
val () = cv_auto_trans call_types_def;
val () = cv_auto_trans try_call_def;
val () = cv_auto_trans catch_binding_def;
val bind_failed_pre_def = cv_auto_trans_pre "bind_failed_pre" bind_failed_def;

Theorem bind_failed_pre[cv_pre,local]:
  ∀ds ctx. bind_failed_pre ctx ds
Proof
  Induct >> simp[Once bind_failed_pre_def]
QED

val () = cv_auto_trans after_failure_def;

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
val () = cv_auto_trans fresh_bindings_def;
val () = cv_auto_trans define_parameters_def;
val elab_modifier_args_pre_def =
  cv_auto_trans_pre "elab_modifier_args_pre" elab_modifier_args_def;

Theorem elab_modifier_args_pre[cv_pre,local]:
  ∀ctx n id tys es. elab_modifier_args_pre ctx n id tys es
Proof
  ho_match_mp_tac elab_modifier_args_ind >> rpt strip_tac >>
  simp[Once elab_modifier_args_pre_def, elab_expr_pre]
QED
val () = cv_auto_trans modifier_args_def;
val () = cv_auto_trans callable_supers_def;
val elab_levels_pre_def = cv_auto_trans_pre "elab_levels_pre" elab_levels_def;

Theorem elab_levels_pre[cv_pre,local]:
  ∀ms ctx modifiers ps rps qs entry rs x n ss.
    elab_levels_pre ctx modifiers ps rps qs entry rs x n ms ss
Proof
  Induct >- simp[Once elab_levels_pre_def, elab_stmts_pre] >>
  Cases >>
  simp[Once elab_levels_pre_def, elab_stmts_pre, elab_modifier_args_pre]
QED

val () = cv_auto_trans function_levels_def;
val () = cv_auto_trans function_ctx_def;
val () = cv_auto_trans bound_variables_def;
val () = cv_auto_trans elab_function_def;
val () = cv_auto_trans contract_ctx_def;
val () = cv_auto_trans elab_functions_def;
val () = cv_auto_trans getter_location_def;
val () = cv_auto_trans getter_parameters_def;
val () = cv_auto_trans getter_read_def;
val () = cv_auto_trans getter_reads_def;
val () = cv_auto_trans elab_getter_def;
val () = cv_auto_trans elab_getters_def;
val () = cv_auto_trans constant_procedure_def;
val () = cv_auto_trans elab_constant_def;
val () = cv_auto_trans elab_constants_def;
val () = cv_auto_trans number_constants_def;
val () = cv_auto_trans external_functions_def;
val () = cv_auto_trans special_function_def;
val () = cv_auto_trans creation_scope_supers_def;
val elab_base_arguments_pre_def =
  cv_auto_trans_pre "elab_base_arguments_pre" elab_base_arguments_def;

Theorem elab_base_arguments_pre[cv_pre,local]:
  ∀ctx fs supers n v. elab_base_arguments_pre ctx fs supers n v
Proof
  ho_match_mp_tac elab_base_arguments_ind >> rw[] >>
  simp[Once elab_base_arguments_pre_def] >> rw[] >>
  Cases_on ‘ctx’ >> gvs[fetch "-" "elab_ctx_fn_updates"]
QED

val () = cv_auto_trans variable_with_id_def;
val elab_initializers_pre_def =
  cv_auto_trans_pre "elab_initializers_pre" elab_initializers_def;

Theorem elab_initializers_pre[cv_pre,local]:
  ∀ctx n x vs inits. elab_initializers_pre ctx n x vs inits
Proof
  ho_match_mp_tac elab_initializers_ind >> rw[] >>
  simp[Once elab_initializers_pre_def] >> rw[] >> gvs[]
QED
val () = cv_auto_trans elab_constructors_def;
val () = cv_auto_trans elab_creation_def;
val () = cv_auto_trans creation_payable_def;
val () = cv_auto_trans elaborated_functions_def;
val () = cv_auto_trans elaborated_library_functions_def;
val () = cv_auto_trans unsupported_functions_def;
val () = cv_auto_trans unsupported_creation_def;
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
val () = cv_auto_trans contract_elaboration_failures_def;
val () = cv_auto_trans unit_elaboration_failures_def;
