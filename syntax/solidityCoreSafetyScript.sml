Theory solidityCoreSafety
Ancestors
  solidityCoreWf
Libs
  cv_transLib

Definition core_stmts_assembly_free_def:
  (core_stmts_assembly_free [] ⇔ T) ∧
  (core_stmts_assembly_free (stmt :: rest) ⇔
    (case stmt of
       AssemblyStmt _ _ => F
     | IfStmt _ yes no =>
         core_stmts_assembly_free yes ∧ core_stmts_assembly_free no
     | WhileStmt prelude _ body =>
         core_stmts_assembly_free prelude ∧ core_stmts_assembly_free body
     | _ => T) ∧
    core_stmts_assembly_free rest)
Termination
  WF_REL_TAC ‘measure (list_size core_stmt_size)’ >>
  rw[solidityCoreTheory.core_stmt_size_def, listTheory.list_size_def]
End

Definition wf_core_function_ids_def:
  wf_core_function_ids env ⇔
    ALL_DISTINCT (MAP FST env.function_ids) ∧
    ALL_DISTINCT (MAP SND env.function_ids) ∧
    EVERY (λ(_, word). 0 < word ∧ word < 2 ** 64) env.function_ids
End

Theorem wf_core_function_ids_lookup:
  wf_core_function_ids env ∧ ALOOKUP env.function_ids f = SOME word ⇒
    0 < word ∧ word < 2 ** 64
Proof
  strip_tac >>
  imp_res_tac alistTheory.ALOOKUP_MEM >>
  gvs[wf_core_function_ids_def, listTheory.EVERY_MEM] >>
  first_x_assum drule >> simp[]
QED

val () = cv_auto_trans core_stmts_assembly_free_def;
val () = cv_auto_trans wf_core_function_ids_def;

(* Indirect calls can receive function values through state, so literal
 * references in the body alone do not determine the reachable procedures. *)
Definition core_operation_callees_def:
  core_operation_callees env creation ctx oper =
    case oper of
      InternalCallOperation f _ => [f]
    | FunctionValueCallOperation (BoundAtom x) _ =>
        (case ALOOKUP ctx.bindings x of
           SOME (SingleType (FunctionT InternalFn _ ps rs)) =>
             MAP FST (FILTER (λ(f, p).
               MAP SND p.parameters = ps ∧ MAP SND p.return_bindings = rs ∧
               IS_SOME (ALOOKUP env.function_ids f) ∧
               (creation ⇒ MEM f env.creation_function_ids)) env.procedures)
         | _ => [])
    | _ => []
End

Definition core_stmts_callees_def:
  (core_stmts_callees env creation ctx [] = []) ∧
  (core_stmts_callees env creation ctx (stmt :: rest) =
    (case stmt of
       DefineStmt _ _ oper => core_operation_callees env creation ctx oper
     | IfStmt _ yes no =>
         core_stmts_callees env creation ctx yes ++
         core_stmts_callees env creation ctx no
     | WhileStmt prelude _ body =>
         let pre_ctx = ctx with in_loop := F in
         core_stmts_callees env creation pre_ctx prelude ++
         (case check_core_stmts env pre_ctx prelude of
            SOME next => core_stmts_callees env creation
                           (next with in_loop := T) body
          | NONE => [])
     | _ => []) ++
     (case check_core_stmts env ctx [stmt] of
        SOME next => core_stmts_callees env creation next rest
      | NONE => []))
Termination
  WF_REL_TAC ‘measure (λ(env, creation, ctx, stmts). list_size core_stmt_size stmts)’ >>
  rw[solidityCoreTheory.core_stmt_size_def, listTheory.list_size_def]
End

Definition core_procedure_callees_def:
  core_procedure_callees env creation f =
    case lookup_procedure env f of
      SOME p => core_stmts_callees env creation (procedure_check_context p) p.body
    | NONE => []
End

Definition core_reachable_ids_def:
  (core_reachable_ids 0 env creation reached = reached) ∧
  (core_reachable_ids (SUC fuel) env creation reached =
    let next = nub (reached ++ FLAT (MAP (core_procedure_callees env creation) reached))
    in if LENGTH next = LENGTH reached then reached
       else core_reachable_ids fuel env creation next)
End

(* Check closure explicitly, independent of the worklist's iteration bound. *)
Definition core_entry_assembly_free_def:
  core_entry_assembly_free env prog creation root ⇔
    case root of
      NONE => T
    | SOME f =>
        if MEM f prog.unsupported_procedures then T
        else
          let reached = core_reachable_ids (LENGTH env.procedures)
                          env creation [f] in
          EVERY (λg. case lookup_procedure env g of
                       NONE => F
                     | SOME p =>
                         core_stmts_assembly_free p.body ∧
                         EVERY (λcallee. MEM callee reached)
                           (core_procedure_callees env creation g)) reached
End

Theorem core_operation_callees_indirect:
  ALOOKUP ctx.bindings x = SOME (SingleType (FunctionT InternalFn m ps rs)) ∧
  lookup_procedure env f = SOME p ∧
  MAP SND p.parameters = ps ∧ MAP SND p.return_bindings = rs ∧
  IS_SOME (ALOOKUP env.function_ids f) ∧ (creation ⇒ MEM f env.creation_function_ids) ⇒
  MEM f (core_operation_callees env creation ctx
           (FunctionValueCallOperation (BoundAtom x) atoms))
Proof
  rw[core_operation_callees_def, lookup_procedure_def, listTheory.MEM_MAP,
     listTheory.MEM_FILTER] >>
  imp_res_tac alistTheory.ALOOKUP_MEM >>
  qexists_tac ‘(f,p)’ >> simp[]
QED

Theorem core_reachable_ids_mono:
  ∀fuel reached. MEM f reached ⇒ MEM f (core_reachable_ids fuel env creation reached)
Proof
  Induct >> rw[core_reachable_ids_def] >>
  first_x_assum irule >> simp[]
QED

Theorem core_entry_assembly_free_lookup:
  core_entry_assembly_free env prog creation (SOME f) ∧
  ¬MEM f prog.unsupported_procedures ∧
  MEM g (core_reachable_ids (LENGTH env.procedures) env creation [f]) ⇒
  ∃p. lookup_procedure env g = SOME p ∧ core_stmts_assembly_free p.body ∧
      EVERY
        (λcallee. MEM callee (core_reachable_ids (LENGTH env.procedures)
                               env creation [f]))
        (core_procedure_callees env creation g)
Proof
  rw[core_entry_assembly_free_def, listTheory.EVERY_MEM] >>
  first_x_assum drule >> Cases_on ‘lookup_procedure env g’ >> simp[]
QED

val () = cv_auto_trans core_operation_callees_def;
val core_stmts_callees_pre_def = cv_auto_trans_pre_rec "core_stmts_callees_pre"
  (SPEC_ALL core_stmts_callees_def) (
  WF_REL_TAC ‘measure (λ(env, creation, ctx, stmts). cv_size stmts)’ >>
  cv_termination_tac
);

Theorem core_stmts_callees_pre[cv_pre,local]:
  ∀env creation ctx stmts. core_stmts_callees_pre env creation ctx stmts
Proof
  ho_match_mp_tac core_stmts_callees_ind >> rpt strip_tac >>
  simp[Once core_stmts_callees_pre_def, check_core_stmts_pre,
       core_check_context_in_loop_update] >>
  rw[] >> fs[]
QED

val () = cv_auto_trans core_procedure_callees_def;
val () = cv_auto_trans core_reachable_ids_def;
val () = cv_auto_trans core_entry_assembly_free_def;

Theorem check_core_stmts_cons:
  check_core_stmts env ctx (stmt :: stmts) =
    OPTION_BIND (check_core_stmts env ctx [stmt])
      (λnext. check_core_stmts env next stmts)
Proof
  Cases_on ‘stmt’ >>
  TRY (rename1 ‘CaptureReferenceFieldStmt _ _ nav’ >> Cases_on ‘nav’) >>
  simp[solidityCoreWfTheory.check_core_stmts_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[])
QED

Definition core_context_extends_def:
  core_context_extends ctx next ⇔
    next.returns = ctx.returns ∧ next.in_loop = ctx.in_loop ∧
    (∀x ty. ALOOKUP ctx.bindings x = SOME ty ⇒ ALOOKUP next.bindings x = SOME ty) ∧
    (∀x ty. ALOOKUP ctx.targets x = SOME ty ⇒ ALOOKUP next.targets x = SOME ty)
End

Theorem check_core_stmt_extends:
  check_core_stmts env ctx [stmt] = SOME next ⇒ core_context_extends ctx next
Proof
  Cases_on ‘stmt’ >>
  TRY (rename1 ‘CaptureReferenceFieldStmt _ _ nav’ >> Cases_on ‘nav’) >>
  simp[solidityCoreWfTheory.check_core_stmts_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  rw[core_context_extends_def, solidityCoreWfTheory.bind_core_id_def,
     solidityCoreWfTheory.capture_core_target_def, alistTheory.ALOOKUP_def] >>
  fs[solidityCoreWfTheory.fresh_core_id_def] >> rw[] >> gvs[]
QED

Theorem check_core_stmts_extends:
  ∀ctx stmts next.
    check_core_stmts env ctx stmts = SOME next ⇒ core_context_extends ctx next
Proof
  Induct_on ‘stmts’ >>
  simp[solidityCoreWfTheory.check_core_stmts_def, core_context_extends_def] >>
  simp[Once check_core_stmts_cons] >>
  rpt gen_tac >>
  rename1 ‘check_core_stmts env ctx [stmt]’ >>
  Cases_on ‘check_core_stmts env ctx [stmt]’ >> simp[] >>
  strip_tac >>
  first_x_assum drule >> strip_tac >>
  drule check_core_stmt_extends >>
  rw[core_context_extends_def] >>
  metis_tac[core_context_extends_def]
QED

Triviality check_core_stmt_binding_prefix:
  check_core_stmts env ctx [stmt] = SOME next ∧ ALL_DISTINCT (MAP FST ctx.bindings) ⇒
  ∃added. next.bindings = added ++ ctx.bindings ∧ ALL_DISTINCT (MAP FST next.bindings)
Proof
  Cases_on ‘stmt’ >>
  TRY (rename1 ‘CaptureReferenceFieldStmt _ _ nav’ >> Cases_on ‘nav’) >>
  simp[solidityCoreWfTheory.check_core_stmts_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  rw[solidityCoreWfTheory.bind_core_id_def, solidityCoreWfTheory.capture_core_target_def] >>
  fs[solidityCoreWfTheory.fresh_core_id_def, alistTheory.ALOOKUP_NONE, listTheory.MEM_MAP] >>
  FIRST [qexists_tac ‘[]’ >> simp[], qexists_tac ‘[(a,c)]’ >> simp[]]
QED

Theorem check_core_stmts_binding_prefix:
  ∀stmts ctx next.
    check_core_stmts env ctx stmts = SOME next ∧ ALL_DISTINCT (MAP FST ctx.bindings) ⇒
    ∃added. next.bindings = added ++ ctx.bindings ∧ ALL_DISTINCT (MAP FST next.bindings)
Proof
  Induct >- simp[solidityCoreWfTheory.check_core_stmts_def] >>
  rpt gen_tac >> simp[Once check_core_stmts_cons] >>
  rename1 ‘check_core_stmts env ctx [stmt]’ >>
  Cases_on ‘check_core_stmts env ctx [stmt]’ >> simp[] >> strip_tac >>
  drule_all check_core_stmt_binding_prefix >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  qexists_tac ‘added' ++ added’ >> simp[]
QED

Definition core_scalar_stmts_def:
  (core_scalar_stmts [] ⇔ T) ∧
  (core_scalar_stmts (stmt :: rest) ⇔
    (case stmt of
       DefineStmt _ _ (ScalarOperation _ _ _ _) => T
     | DefineStmt _ _ (TupleOperation _) => T
     | DefineStmt _ _ (TupleComponentOperation _ _) => T
     | DefineStmt _ _ (InternalCallOperation _ _) => T
     | DefineStmt _ _ (FunctionValueCallOperation _ _) => T
     | IfStmt _ yes no => core_scalar_stmts yes ∧ core_scalar_stmts no
     | WhileStmt prelude _ body => core_scalar_stmts prelude ∧ core_scalar_stmts body
     | ReturnStmt _ => T
     | BreakStmt => T
     | ContinueStmt => T
     | PanicStmt _ => T
     | _ => F) ∧ core_scalar_stmts rest)
Termination
  WF_REL_TAC ‘measure (list_size core_stmt_size)’ >>
  rw[solidityCoreTheory.core_stmt_size_def, listTheory.list_size_def]
End
