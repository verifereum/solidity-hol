Theory solidityScalarControl
Ancestors
  solidityTypeSafety solidityEvaluatorProps solidityEvaluator solidityCoreSafety
  solidityCoreWf solidityCore solidityState

Definition core_scalar_procedures_def:
  core_scalar_procedures env ⇔
    wf_core_environment env ∧ wf_core_function_ids env ∧
    ∀f p. lookup_procedure env f = SOME p ⇒
      wf_core_procedure env p ∧ core_scalar_stmts p.body ∧
      EVERY (λ(_,ty). core_scalar_type env ty) p.return_bindings
End

Theorem frame_eval_atom:
  core_scope_frame_typed (value_has_type env) ctx outer st ∧
  wf_core_atom env ctx ty a ⇒
  ∃v. eval_atom st.scopes a = SOME v ∧ value_has_type env ty v
Proof
  strip_tac >> drule core_scope_frame_bindings_typed >> strip_tac >>
  irule eval_core_atom_typed >> simp[] >> metis_tac[value_has_type_def]
QED

Theorem frame_eval_atoms:
  core_scope_frame_typed (value_has_type env) ctx outer st ∧
  wf_core_atoms env ctx tys atoms ⇒
  ∃vs. eval_atoms st.scopes atoms = SOME vs ∧
       LIST_REL (value_has_type env) tys vs
Proof
  strip_tac >> drule core_scope_frame_bindings_typed >> strip_tac >>
  irule eval_core_atoms_typed >> simp[] >> metis_tac[value_has_type_def]
QED

Theorem frame_eval_branch:
  core_scope_frame_typed (value_has_type env) ctx outer st ∧
  wf_core_atom env ctx (SingleType BoolT) c ⇒
  ∃b. branch_of st c = SOME b
Proof
  metis_tac[core_scope_frame_bindings_typed, branch_of_typed]
QED

Theorem frame_same_scopes:
  r.scopes = st.scopes ⇒
  (core_scope_frame_typed has_core_type ctx outer r ⇔
   core_scope_frame_typed has_core_type ctx outer st)
Proof
  simp[core_scope_frame_typed_def]
QED

Theorem frame_set_loop[local,simp]:
  core_scope_frame_typed has_core_type (ctx with in_loop := b) outer st ⇔
  core_scope_frame_typed has_core_type ctx outer st
Proof
  simp[core_scope_frame_typed_def]
QED

Theorem frame_complete_call:
  core_scope_frame_typed (value_has_type env) ctx outer st ∧
  r.state.scopes = st.scopes ∧
  core_call_completion_typed (value_has_type env) (λ_. F) tys r.completion ⇒
  core_control_result_typed (value_has_type env) (λ_. F)
    (bind_core_id x (call_result_type tys) ctx) outer
    (bind_call_result x (call_result_type tys) r)
Proof
  strip_tac >> irule core_control_result_bind_call >>
  simp[] >> metis_tac[frame_same_scopes]
QED

Theorem scalar_procedure_entry:
  core_scalar_procedures env ∧ lookup_procedure env f = SOME p ∧
  LIST_REL (value_has_type env) (MAP (λ(_,ty). SingleType ty) p.parameters) args ⇒
  ∃scope. entry_scope env p args = SOME scope ∧
    core_scope_frame_typed (value_has_type env) (procedure_check_context p) []
      (enter_procedure st scope)
Proof
  strip_tac >> irule entry_scope_frame_typed >> simp[] >>
  gvs[core_scalar_procedures_def] >> first_x_assum drule >>
  simp[listTheory.EVERY_MEM, pairTheory.FORALL_PROD] >> strip_tac >>
  rpt strip_tac >> first_x_assum drule >> strip_tac >>
  drule_all default_runtime_scalar_typed >> metis_tac[value_has_type_def]
QED

Theorem frame_pop_checked:
  check_core_stmts env ctx ss = SOME next ∧
  ctx.bindings = local_types ++ FLAT outer ∧
  core_control_result_typed has_core_type boundary next (local_types :: outer) r ⇒
  core_control_result_typed has_core_type boundary ctx outer (pop_result r)
Proof
  strip_tac >> drule check_core_stmts_extends >>
  simp[core_context_extends_def] >> strip_tac >>
  irule core_control_result_pop >> simp[] >> metis_tac[]
QED

Theorem internal_function_value_typed:
  value_has_type env (SingleType (FunctionT InternalFn m ps rs)) v ⇒
  ∃w. v = ScalarValue (InternalFunctionValue w) ∧
      ∀f. w = INL f ⇒
        ∃p. lookup_procedure env f = SOME p ∧
            MAP SND p.parameters = ps ∧ MAP SND p.return_bindings = rs
Proof
  Cases_on `v` >> simp[value_has_type_def]
  >- (rename1 `scalar_has_type _ _ s` >> Cases_on `s` >> simp[scalar_has_type_def] >>
      strip_tac >> gvs[AllCasePreds()]) >>
  rename1 `ReferenceValue ref` >> Cases_on `ref` >> simp[value_has_type_def]
QED

Theorem map_parameter_types[local]:
  MAP (λ(_,ty). SingleType ty) params = MAP SingleType (MAP SND params)
Proof
  Induct_on `params` >> simp[] >> gen_tac >> Cases_on `h` >> simp[]
QED

(* Even for break and continue, the frame below the loop's scope has
   the original types; the interrupted loop scope need not be complete. *)
Theorem scalar_loop_pop_frame:
  core_control_result_typed has_core_type boundary inner (local_types :: outer) r ∧
  ctx.bindings = local_types ++ FLAT outer ∧
  loop_after_body r.completion ≠ LoopStop ⇒
  core_scope_frame_typed has_core_type ctx outer (pop_result r).state
Proof
  Cases_on `r.completion` >>
  simp[loop_after_body_def, core_control_result_typed_def] >>
  strip_tac >> gvs[core_scope_frame_typed_def, pop_result_def, pop_scopes_def] >>
  metis_tac[]
QED

Theorem scalar_loop_body_typed[local]:
  core_control_result_typed (value_has_type env) (λ_. F)
    (ctx with in_loop := T) outer r ∧
  (loop_after_body r.completion ≠ LoopStop ⇒
   core_scope_frame_typed (value_has_type env) ctx outer r.state) ∧
  (loop_after_body r.completion = LoopNext ∧ n ≠ 0 ∧
   core_scope_frame_typed (value_has_type env) ctx outer r.state ⇒
   core_control_result_typed (value_has_type env) (λ_. F) ctx outer
     (eval_loop (n - 1) env prelude c bd r.state r.unused_gas_evidence)) ⇒
  core_control_result_typed (value_has_type env) (λ_. F) ctx outer
    (loop_body n env prelude c bd r)
Proof
  Cases_on `r.completion` >> Cases_on `n = 0` >>
  simp[loop_body_def, loop_after_body_def, core_control_result_typed_def] >>
  strip_tac >> gvs[core_scope_frame_typed_def] >> metis_tac[]
QED

Theorem eval_core_scalar_typed:
  (∀n env ss st gas ctx next outer.
     core_scalar_procedures env ∧ core_scalar_stmts ss ∧
     check_core_stmts env ctx ss = SOME next ∧
     core_scope_frame_typed (value_has_type env) ctx outer st ⇒
     core_control_result_typed (value_has_type env) (λ_. F) next outer
       (eval_block n env ss st gas)) ∧
  (∀n env stmt st gas ctx next outer.
     core_scalar_procedures env ∧ core_scalar_stmts [stmt] ∧
     check_core_stmts env ctx [stmt] = SOME next ∧
     core_scope_frame_typed (value_has_type env) ctx outer st ⇒
     core_control_result_typed (value_has_type env) (λ_. F) next outer
       (eval_stmt n env stmt st gas)) ∧
  (∀n env prelude c body st gas ctx pre_ctx body_ctx outer.
     core_scalar_procedures env ∧ core_scalar_stmts prelude ∧ core_scalar_stmts body ∧
     check_core_stmts env (ctx with in_loop := F) prelude = SOME pre_ctx ∧
     wf_core_atom env pre_ctx (SingleType BoolT) c ∧
     check_core_stmts env (pre_ctx with in_loop := T) body = SOME body_ctx ∧
     core_scope_frame_typed (value_has_type env) ctx outer st ⇒
     core_control_result_typed (value_has_type env) (λ_. F) ctx outer
       (eval_loop n env prelude c body st gas)) ∧
  (∀n env f args st gas p.
     core_scalar_procedures env ∧ lookup_procedure env f = SOME p ∧
     LIST_REL (value_has_type env) (MAP (λ(_,ty). SingleType ty) p.parameters) args ⇒
     core_call_completion_typed (value_has_type env) (λ_. F) (MAP SND p.return_bindings)
       (invoke_source n env f args st gas).completion ∧
     (invoke_source n env f args st gas).state.scopes = st.scopes ∧
     (invoke_source n env f args st gas).state.targets = st.targets)
Proof
  ho_match_mp_tac eval_block_ind >>
  rpt conj_tac >>
  simp[core_scalar_stmts_def] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac)
  >- gvs[Once eval_block_def, check_core_stmts_def]
  >- suspend "block_cons"
  >- suspend "direct_call"
  >- suspend "indirect_call"
  >- suspend "if_stmt"
  >- suspend "while_stmt"
  >- suspend "scalar_op"
  >- suspend "tuple_op"
  >- suspend "component_op"
  >- suspend "return_stmt"
  >- (pure_once_rewrite_tac[eval_block_def] >>
      gvs[check_core_stmts_def, simple_stmt_def, abrupt_result_def,
          completion_memory_def, core_control_result_typed_def, core_scope_frame_typed_def] >>
      metis_tac[])
  >- (pure_once_rewrite_tac[eval_block_def] >>
      gvs[check_core_stmts_def, simple_stmt_def, abrupt_result_def,
          completion_memory_def, core_control_result_typed_def, core_scope_frame_typed_def] >>
      metis_tac[])
  >- simp[Once eval_block_def, simple_stmt_def, abrupt_result_def,
          core_control_result_typed_def]
  >- suspend "loop"
  >> suspend "invoke"
QED

Resume eval_core_scalar_typed[block_cons]:
  `core_scalar_stmts [stmt] ∧ core_scalar_stmts ss` by
    fs[core_scalar_stmts_def] >>
  qpat_x_assum `check_core_stmts env ctx (stmt::ss) = SOME next` mp_tac >>
  simp[Once check_core_stmts_cons, optionTheory.OPTION_BIND_EQUALS_OPTION] >>
  strip_tac >> rename1 `check_core_stmts env ctx [stmt] = SOME mid` >>
  `core_control_result_typed (value_has_type env) (λ_. F) mid outer
     (eval_stmt n env stmt st gas)` by
    (first_x_assum irule >> simp[] >> qexists_tac `ctx` >> simp[]) >>
  simp[eval_block_cons] >> irule core_control_result_next >>
  reverse conj_tac
  >- (qexists_tac `mid` >> simp[] >> metis_tac[check_core_stmts_extends]) >>
  strip_tac >>
  qpat_x_assum `_ = NormalCompletion ⇒ ∀ctx next outer. _` drule >>
  disch_then irule >> simp[] >> qexists_tac `mid` >>
  fs[core_control_result_typed_def]
QED

Resume eval_core_scalar_typed[while_stmt]:
  gvs[check_core_stmts_def, AllCaseEqs(), optionTheory.IS_SOME_EXISTS] >>
  simp[Once eval_block_def] >> first_x_assum irule >> metis_tac[]
QED

Resume eval_core_scalar_typed[scalar_op]:
  gvs[check_core_stmts_def, AllCaseEqs()] >>
  drule core_scope_frame_bindings_typed >> strip_tac >>
  drule_all eval_scalar_core_operation_typed >> strip_tac >>
  pure_once_rewrite_tac[eval_block_def] >>
  simp[simple_stmt_def, eval_operation_def, outcome_result_def,
       abrupt_result_def, normal_result_def, core_control_result_typed_def,
       core_scope_frame_define]
QED

Resume eval_core_scalar_typed[tuple_op]:
  gvs[check_core_stmts_def, AllCaseEqs()] >>
  drule core_scope_frame_bindings_typed >> strip_tac >>
  drule_all eval_tuple_operation_typed >> strip_tac >>
  pure_once_rewrite_tac[eval_block_def] >>
  simp[simple_stmt_def, eval_operation_def, outcome_result_def,
       core_scope_frame_define]
QED

Resume eval_core_scalar_typed[component_op]:
  gvs[check_core_stmts_def, AllCaseEqs()] >>
  drule core_scope_frame_bindings_typed >> strip_tac >>
  drule_all eval_tuple_component_operation_typed >> strip_tac >>
  pure_once_rewrite_tac[eval_block_def] >>
  simp[simple_stmt_def, eval_operation_def, outcome_result_def,
       core_scope_frame_define]
QED

Resume eval_core_scalar_typed[return_stmt]:
  gvs[check_core_stmts_def, AllCaseEqs()] >>
  drule_all frame_eval_atoms >> strip_tac >>
  pure_once_rewrite_tac[eval_block_def] >>
  simp[simple_stmt_def, abrupt_result_def, core_control_result_typed_def]
QED

Resume eval_core_scalar_typed[invoke]:
  pure_once_rewrite_tac[invoke_source_unfold] >>
  Cases_on `n = 0`
  >- simp[abrupt_result_def, completion_memory_def, core_call_completion_typed_def] >>
  drule_all scalar_procedure_entry >> disch_then (qspec_then `st` strip_assume_tac) >>
  simp[] >>
  `wf_core_procedure env p ∧ core_scalar_stmts p.body` by
    metis_tac[core_scalar_procedures_def] >>
  `∃next. check_core_stmts env (procedure_check_context p) p.body = SOME next` by
    fs[wf_core_procedure_def, wf_core_stmts_def, optionTheory.IS_SOME_EXISTS] >>
  rename1 `core_scope_frame_typed _ _ [] (enter_procedure st scope)` >>
  qmatch_goalsub_abbrev_tac `call_finish p st r` >>
  `core_control_result_typed (value_has_type env) (λ_. F) next [] r` by
    (simp[Abbr `r`] >> metis_tac[]) >>
  drule_all procedure_completion_typed >>
  simp[call_finish_def, abrupt_result_def] >> disch_tac >>
  Cases_on `procedure_completion p r` >>
  simp[completion_memory_def, restore_caller_def,
       solidityMemoryTheory.memory_write_def, solidityMemoryTheory.memory_touch_def]
QED

Resume eval_core_scalar_typed[direct_call]:
  gvs[check_core_stmts_def, AllCaseEqs()] >>
  qpat_x_assum `wf_core_operation _ _ _ _` mp_tac >>
  simp[wf_core_operation_def, AllCasePreds(), PULL_EXISTS] >> rpt strip_tac >>
  drule_all frame_eval_atoms >> strip_tac >>
  pure_once_rewrite_tac[eval_block_def] >> simp[] >>
  irule frame_complete_call >> metis_tac[]
QED

Resume eval_core_scalar_typed[indirect_call]:
  gvs[check_core_stmts_def, AllCaseEqs()] >>
  qpat_x_assum `wf_core_operation _ _ _ _` mp_tac >>
  simp[wf_core_operation_def, AllCasePreds(), PULL_EXISTS] >> rpt strip_tac >>
  rename1 `ALOOKUP ctx.bindings xg = SOME (SingleType (FunctionT InternalFn m ps rs))` >>
  `wf_core_atom env ctx (SingleType (FunctionT InternalFn m ps rs)) (BoundAtom xg)` by
    simp[wf_core_atom_def] >>
  drule_all frame_eval_atom >> strip_tac >>
  drule_all frame_eval_atoms >> strip_tac >>
  drule internal_function_value_typed >> strip_tac >>
  pure_once_rewrite_tac[eval_block_def] >> gvs[] >>
  Cases_on `w` >> gvs[]
  >- (IF_CASES_TAC >- simp[abrupt_result_def, core_control_result_typed_def] >>
      irule frame_complete_call >> gvs[map_parameter_types] >> metis_tac[]) >>
  simp[abrupt_result_def, core_control_result_typed_def]
QED

Resume eval_core_scalar_typed[if_stmt]:
  gvs[check_core_stmts_def, AllCaseEqs(), optionTheory.IS_SOME_EXISTS] >>
  drule_all frame_eval_branch >> strip_tac >>
  qpat_x_assum `core_scope_frame_typed _ _ _ _` mp_tac >>
  simp[core_scope_frame_typed_def] >> strip_tac >>
  `core_scope_frame_typed (value_has_type env) ctx (local_types :: outer) (push_scope st)` by
    (irule core_scope_frame_push >> simp[]) >>
  pure_once_rewrite_tac[eval_block_def] >> Cases_on `b` >> gvs[] >>
  metis_tac[frame_pop_checked]
QED

Resume eval_core_scalar_typed[loop]:
  rename1 `eval_loop n env prelude c bd st gas` >>
  qpat_x_assum `core_scope_frame_typed _ _ _ _` mp_tac >>
  simp[core_scope_frame_typed_def] >> strip_tac >>
  `core_scope_frame_typed (value_has_type env) (ctx with in_loop := F)
     (local_types :: outer) (push_scope st)` by
    (simp[] >> irule core_scope_frame_push >> simp[]) >>
  pure_once_rewrite_tac[eval_loop_unfold] >>
  qmatch_goalsub_abbrev_tac `loop_prelude n env prelude c bd r1` >>
  `core_control_result_typed (value_has_type env) (λ_. F) pre_ctx
     (local_types :: outer) r1` by
    (simp[Abbr `r1`] >> first_x_assum irule >> simp[] >>
     qexists_tac `ctx with in_loop := F` >> simp[]) >>
  imp_res_tac check_core_stmts_extends >>
  fs[core_context_extends_def] >>
  `core_control_result_typed (value_has_type env) (λ_. F) ctx outer (pop_result r1)` by
    (irule core_control_result_pop >> simp[] >> metis_tac[]) >>
  Cases_on `r1.completion = NormalCompletion` >> simp[loop_prelude_def] >>
  `core_scope_frame_typed (value_has_type env) pre_ctx (local_types :: outer) r1.state` by
    fs[core_control_result_typed_def] >>
  drule_all frame_eval_branch >> strip_tac >>
  Cases_on `b` >> simp[] >>
  qmatch_goalsub_abbrev_tac `loop_body n env prelude c bd r2` >>
  `core_control_result_typed (value_has_type env) (λ_. F) body_ctx (local_types :: outer)
     (eval_block n env bd r1.state r1.unused_gas_evidence)` by
    (qpat_x_assum `_ ⇒ ∀ctx' next outer'. _` mp_tac >>
     simp[] >> disch_then irule >>
     qexists_tac `pre_ctx with in_loop := T` >> simp[]) >>
  `core_control_result_typed (value_has_type env) (λ_. F) (ctx with in_loop := T)
     outer r2` by
    (simp[Abbr `r2`] >> irule core_control_result_pop >> simp[] >> metis_tac[]) >>
  irule scalar_loop_body_typed >> simp[] >>
  `∀r. (pop_result r).completion = r.completion` by simp[pop_result_def] >>
  simp[Abbr `r2`] >> strip_tac >>
  irule scalar_loop_pop_frame >> metis_tac[]
QED

Finalise eval_core_scalar_typed
