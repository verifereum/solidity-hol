Theory solidityElabStmtRules
Ancestors solidityImport solidityEvaluator solidityElabBase solidityElabCalls
Libs cv_transLib wordsLib solidityElabLib

val () = monadsyntax.enable_monad "elab_rule";
val () = monadsyntax.enable_monadsyntax ();

(* A declaration is a statement of a block, never the body of an if, a loop
 * or a try clause. *)
Definition is_declaration_def:
  (is_declaration (SrcVariableDeclarationStatement _ _ _ _) ⇔ T) ∧
  (is_declaration _ ⇔ F)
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

Definition placeholder_call_def:
  placeholder_call ctx n next ps =
    let rets = ctx.returns in
    with1 (run_rule n (do
      r <- rule_fresh_binding (call_result_type (MAP SND rets))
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
    | LinkCreateContractOperation F image params value salt args =>
        SOME (ProductType [SingleType BoolT; SingleType (AddressT NonpayableAddress);
                           RevertDataType],
              LinkCreateContractOperation T image params value salt args)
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
            r <- rule_fresh_binding (ProductType (MAP SingleType types))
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
    case r of
      INR bs => INR (bs ++ variables_blockers decls)
    | INL ((ss, vs), n) =>
        require [(declaration_ok ctx assigned decls, (id, "unsupported declaration"))]
          (prepend_statement (INL ((ss, ctx), n)) (declare_values ctx n id decls vs))
End

Definition optional_after_failure_def:
  optional_after_failure ctx st =
    case st of NONE => ctx | SOME st => after_failure ctx st
End

Definition if_statement_def:
  if_statement ctx id t e condition th el =
    let shape = require [(¬(is_declaration t ∨ (case e of NONE => F | SOME e => is_declaration e)),
                          (id, "declaration as a body"))] (INL ()) in
    let arms = with2 th el (λt e. INL (t, e)) in
    with3 shape condition arms (λ_ ((cs, a), _) (((ts, _), _), ((es, _), n)).
      run_rule n (do
        rule_splice cs;
        rule_splice [IfStmt a ts es];
        return ctx
      od))
End

Definition while_statement_def:
  while_statement ctx id first bd condition body =
    let parts = if first then with2 body condition (λb c. INL (c, b, SND c))
                         else with2 condition body (λc b. INL (c, b, SND b)) in
    let shape = require [(¬is_declaration bd, (id, "declaration as a body"))] (INL ()) in
    with2 shape parts (λ_ (((cs, a), _), ((bs, _), _), n).
        run_rule n (do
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
        od))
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
    let shape = require [(valid_for_part T ini ∧ valid_for_part F nx ∧ ¬is_declaration bd,
                          (id, "unsupported for statement"))] (INL ()) in
    with3 shape parts body (λ_ (((is, _), _), ((cs, a), _), ((ns, _), _)) ((bs, _), n).
        run_rule n (do
          rule_splice is;
          flag <- rule_flag;
          clear <- rule_reserve;
          rule_splice [WhileStmt
            ([IfStmt (BoundAtom (AstId flag)) [] ns] ++
             assign_local clear flag BoolT (ConstantAtom (BoolValue F)) ++ cs) a bs];
          return ctx
        od))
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
    ensure (returns_id = ctx.returns_id) (id, "return of another function")
      (with1 r (λ((ss, vs), n).
        case convert_operands n (expr_id e) (return_ids e (LENGTH vs))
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
    argument_statement ctx id ids order (event_arguments ctx id ev order (LENGTH ids)) args
      (λ(e, ps). MAP FST ps) (λ(e, ps) atoms. EmitStmt (event_topic e) (emit_arguments ps atoms))
End

Definition revert_statement_def:
  revert_statement ctx id err ids order args =
    let types = with1 (error_argument_types err) (λparams.
          require [(revert_shape ctx.enums ctx.structs err.error_selector params order (LENGTH ids),
                    (id, "revert does not match the error"))] (INL params)) in
    argument_statement ctx id ids order types args (λps. ps)
      (λps atoms. RevertErrorStmt err.error_selector ps atoms)
End

Definition assembly_statement_def:
  assembly_statement ctx id code (refs : (string # src_assembly_reference) list) r =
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

val () = cv_auto_trans is_declaration_def;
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

Theorem declare_values_pre[cv_pre]:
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

Theorem elab_assembly_references_pre[cv_pre]:
  ∀ctx n id refs. elab_assembly_references_pre ctx n id refs
Proof
  ho_match_mp_tac elab_assembly_references_ind >> rpt strip_tac >>
  simp[Once elab_assembly_references_pre_def] >> rw[] >> gvs[]
QED

val () = cv_rule return_write_def;
val () = cv_auto_trans return_writes_def;
val () = cv_rule placeholder_call_def;
val () = cv_auto_trans caught_operation_def;
val () = cv_rule caught_call_def;
val () = cv_auto_trans call_types_def;
val () = cv_auto_trans handler_blockers_def;
val () = cv_rule try_call_def;
val () = cv_rule catch_binding_def;

val bind_failed_pre_def = cv_auto_trans_pre "bind_failed_pre" bind_failed_def;

Theorem bind_failed_pre[cv_pre]:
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
