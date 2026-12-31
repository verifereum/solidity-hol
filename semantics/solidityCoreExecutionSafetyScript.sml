Theory solidityCoreExecutionSafety
Ancestors
  solidityCore solidityCoreFlow solidityCoreSafety solidityCoreWf solidityEvaluator
  solidityEvaluatorProps solidityFlowControl solidityFlowSafety solidityFlowShape
  solidityImmutableSafety solidityMemorySafety solidityState solidityTypeSafety

Definition core_stmts_within_def:
  core_stmts_within env creation reached ctx stmts ⇔
    core_stmts_assembly_free stmts ∧
    EVERY (λf. MEM f reached) (core_stmts_callees env creation ctx stmts)
End

Triviality core_stmts_within_cons:
  check_core_stmts env ctx [stmt] = SOME next ⇒
  (core_stmts_within env creation reached ctx (stmt::rest) ⇔
   core_stmts_within env creation reached ctx [stmt] ∧
   core_stmts_within env creation reached next rest)
Proof
  simp[core_stmts_within_def, Once core_stmts_callees_def, core_stmts_assembly_free_def] >>
  Cases_on ‘stmt’ >> simp[core_stmts_callees_def, core_stmts_assembly_free_def] >> metis_tac[]
QED

Triviality core_stmts_within_loop:
  check_core_stmts env (ctx with in_loop := F) prelude = SOME pre_ctx ⇒
  (core_stmts_within env creation reached ctx [WhileStmt prelude c loop_stmts] ⇔
   core_stmts_within env creation reached (ctx with in_loop := F) prelude ∧
   core_stmts_within env creation reached (pre_ctx with in_loop := T) loop_stmts)
Proof
  simp[core_stmts_within_def, Once core_stmts_callees_def, core_stmts_assembly_free_def,
       listTheory.EVERY_APPEND] >>
  BasicProvers.TOP_CASE_TAC >> simp[core_stmts_callees_def] >> metis_tac[]
QED

Triviality core_stmts_within_if:
  core_stmts_within env creation reached ctx [IfStmt c yes no] ⇔
   core_stmts_within env creation reached ctx yes ∧
   core_stmts_within env creation reached ctx no
Proof
  simp[core_stmts_within_def, Once core_stmts_callees_def, core_stmts_assembly_free_def,
       listTheory.EVERY_APPEND] >>
  BasicProvers.TOP_CASE_TAC >> simp[core_stmts_callees_def] >> metis_tac[]
QED

Triviality core_stmts_within_call:
  core_stmts_within env creation reached ctx [DefineStmt x ty op] ⇒
  EVERY (λf. MEM f reached) (core_operation_callees env creation ctx op)
Proof
  simp[core_stmts_within_def, Once core_stmts_callees_def] >>
  BasicProvers.TOP_CASE_TAC >> simp[core_stmts_callees_def]
QED

Triviality core_stmts_within_procedure:
  wf_core_program env prog ∧ safe_core_entry env prog creation (SOME root) ∧
  ¬MEM root prog.unsupported_procedures ∧ reached =
    core_reachable_ids (LENGTH env.procedures) env creation [root] ∧
  MEM f reached ∧ lookup_procedure env f = SOME p ⇒
  wf_core_procedure env p ∧ core_procedure_flow env creation p ∧
  core_stmts_within env creation reached (procedure_check_context p) p.body
Proof
  strip_tac >> gvs[] >> drule_all safe_core_entry_lookup >> strip_tac >>
  gvs[core_stmts_within_def, core_procedure_callees_def]
QED

Definition core_execution_context_typed_def:
  core_execution_context_typed env creation reserve st ⇔
    core_flow_phase_typed env creation st ∧ LENGTH st.frame.call_data < 2 ** 64 ∧
    st.band.reserve = reserve ∧ (st.band.violated ⇒ reserve ≠ 0)
End

Triviality creation_phase:
  core_execution_context_typed env creation reserve st ⇒ creation = IS_NONE st.immutables
Proof
  Cases_on ‘creation’ >>
  simp[core_execution_context_typed_def, core_flow_phase_typed_def, creation_immutables_typed_def] >>
  strip_tac >> simp[]
QED

Triviality push_scope_execution_context[simp]:
  core_execution_context_typed env creation reserve (push_scope st) ⇔
  core_execution_context_typed env creation reserve st
Proof
  simp[core_execution_context_typed_def, core_flow_phase_typed_def,
       push_scope_def, creation_immutables_typed_def, solidityMemoryTheory.memory_load_def,
       solidityMemoryTheory.memory_read_def, pairTheory.ELIM_UNCURRY] >>
  Cases_on ‘creation’ >> simp[]
QED

Triviality pop_result_execution_context[simp]:
  core_execution_context_typed env creation reserve (pop_result r).state ⇔
  core_execution_context_typed env creation reserve r.state
Proof
  simp[core_execution_context_typed_def, core_flow_phase_typed_def,
       pop_result_def, creation_immutables_typed_def, solidityMemoryTheory.memory_load_def,
       solidityMemoryTheory.memory_read_def, pairTheory.ELIM_UNCURRY] >>
  Cases_on ‘creation’ >> simp[]
QED

Triviality enter_procedure_execution_context[simp]:
  core_execution_context_typed env creation reserve (enter_procedure st scope) ⇔
  core_execution_context_typed env creation reserve st
Proof
  simp[core_execution_context_typed_def, core_flow_phase_typed_def,
       enter_procedure_def, creation_immutables_typed_def, solidityMemoryTheory.memory_load_def,
       solidityMemoryTheory.memory_read_def, pairTheory.ELIM_UNCURRY] >>
  Cases_on ‘creation’ >> simp[]
QED

Definition core_execution_context_after_def:
  core_execution_context_after env creation reserve st r ⇔
    r.state.frame = st.frame ∧
    case r.completion of
      NormalCompletion => core_execution_context_typed env creation reserve r.state
    | ContinueCompletion => core_execution_context_typed env creation reserve r.state
    | BreakCompletion => core_execution_context_typed env creation reserve r.state
    | ReturnCompletion _ => core_execution_context_typed env creation reserve r.state
    | _ => T
End

Definition core_execution_context_transport_def:
  core_execution_context_transport env creation reserve reached ⇔
    (∀n stmts st gas ctx next outer flow exits ghost heap.
      core_stmts_within env creation reached ctx stmts ∧
      check_core_stmts env ctx stmts = SOME next ∧
      check_core_flow env creation ctx flow stmts = SOME exits ∧
      core_flow_state_typed env heap ctx outer flow ghost st ∧
      core_execution_context_typed env creation reserve st ⇒
      core_execution_context_after env creation reserve st (eval_block n env stmts st gas)) ∧
    (∀n stmt st gas ctx next outer flow exits ghost heap.
      core_stmts_within env creation reached ctx [stmt] ∧
      check_core_stmts env ctx [stmt] = SOME next ∧
      check_core_flow_stmt env creation ctx flow stmt = SOME exits ∧
      core_flow_state_typed env heap ctx outer flow ghost st ∧
      core_execution_context_typed env creation reserve st ⇒
      core_execution_context_after env creation reserve st (eval_stmt n env stmt st gas))
End

Triviality core_block_context_after:
  core_execution_context_transport env creation reserve reached ∧
  core_stmts_within env creation reached ctx stmts ∧
  check_core_stmts env ctx stmts = SOME next ∧
  check_core_flow env creation ctx flow stmts = SOME exits ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  core_execution_context_typed env creation reserve st ⇒
  core_execution_context_after env creation reserve st (eval_block n env stmts st gas)
Proof
  metis_tac[core_execution_context_transport_def]
QED

Triviality core_loop_prelude_context_typed:
  core_execution_context_transport env creation reserve reached ∧
  core_stmts_within env creation reached ctx [WhileStmt prelude c loop_stmts] ∧
  check_core_stmts env (ctx with in_loop := F) prelude = SOME pre_ctx ∧
  check_core_flow env creation (ctx with in_loop := F) flow prelude = SOME pre_exit ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  core_execution_context_typed env creation reserve st ∧
  (eval_block n env prelude (push_scope st) gas).completion = NormalCompletion ⇒
  core_execution_context_typed env creation reserve (eval_block n env prelude (push_scope st) gas).state
Proof
  strip_tac >>
  drule core_flow_state_push_scope >> strip_tac >>
  ‘core_stmts_within env creation reached (ctx with in_loop := F) prelude’ by
    metis_tac[core_stmts_within_loop] >>
  ‘core_flow_state_typed env heap (ctx with in_loop := F) (local_types::outer)
      flow ghost (push_scope st)’ by
    simp[] >>
  ‘core_execution_context_after env creation reserve (push_scope st)
     (eval_block n env prelude (push_scope st) gas)’ by
    (irule (Q.INST [‘ctx’ |-> ‘ctx with in_loop := F’] core_block_context_after) >> simp[] >>
     qexistsl_tac [‘ctx’,‘pre_exit’,‘flow’,‘ghost’,‘heap’,‘pre_ctx’,‘local_types::outer’,‘reached’] >>
     simp[]) >>
  gvs[core_execution_context_after_def]
QED

Triviality core_execution_procedure_bindings:
  wf_core_procedure env p ⇒ ALL_DISTINCT (MAP FST (procedure_check_context p).bindings)
Proof
  simp[wf_core_procedure_def, procedure_check_context_def, listTheory.MAP_MAP_o,
       combinTheory.o_DEF, pairTheory.UNCURRY, ETA_THM]
QED

Triviality core_flow_result_checked_leaf:
  wf_core_environment env ∧ safe_core_entry env prog creation root ∧
  core_flow_shape ctx flow ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  core_execution_context_typed env creation reserve st ∧
  check_core_stmts env ctx [stmt] = SOME next ∧
  check_core_flow_stmt env creation ctx flow stmt = SOME exits ∧
  (case stmt of
     IfStmt _ _ _ => F
   | WhileStmt _ _ _ => F
   | DefineStmt _ _ op =>
       (case op of InternalCallOperation _ _ => F | FunctionValueCallOperation _ _ => F | _ => T)
   | _ => T) ⇒
  core_flow_result_typed env (core_evaluation_boundary reserve) heap ctx next outer exits
    (eval_stmt n env stmt st gas)
Proof
  strip_tac >> fs[core_execution_context_typed_def] >>
  qpat_x_assum ‘st.band.reserve = reserve’ (SUBST_ALL_TAC o SYM) >>
  irule core_flow_result_leaf >> simp[] >> reverse conj_tac
  >- (Cases_on ‘stmt’ >> fs[]) >>
  qexistsl_tac [‘creation’,‘flow’,‘ghost’,‘prog’,‘root’] >> simp[] >>
  Cases_on ‘stmt’ >> fs[Once check_core_flow_def]
QED

Theorem eval_core_typed_with_context_transport:
  (∀n env stmts st gas prog creation root reached reserve ctx next outer flow exits heap ghost.
    wf_core_program env prog ∧ safe_core_entry env prog creation (SOME root) ∧
    ¬MEM root prog.unsupported_procedures ∧
    reached = core_reachable_ids (LENGTH env.procedures) env creation [root] ∧
    core_execution_context_transport env creation reserve reached ∧
    core_stmts_within env creation reached ctx stmts ∧
    check_core_stmts env ctx stmts = SOME next ∧
    check_core_flow env creation ctx flow stmts = SOME exits ∧
    ALL_DISTINCT (MAP FST ctx.bindings) ∧ core_flow_shape ctx flow ∧
    core_flow_state_typed env heap ctx outer flow ghost st ∧
    core_execution_context_typed env creation reserve st ⇒
    core_flow_result_typed env (core_evaluation_boundary reserve) heap ctx next outer exits
      (eval_block n env stmts st gas)) ∧
  (∀n env stmt st gas prog creation root reached reserve ctx next outer flow exits heap ghost.
    wf_core_program env prog ∧ safe_core_entry env prog creation (SOME root) ∧
    ¬MEM root prog.unsupported_procedures ∧
    reached = core_reachable_ids (LENGTH env.procedures) env creation [root] ∧
    core_execution_context_transport env creation reserve reached ∧
    core_stmts_within env creation reached ctx [stmt] ∧
    check_core_stmts env ctx [stmt] = SOME next ∧
    check_core_flow_stmt env creation ctx flow stmt = SOME exits ∧
    ALL_DISTINCT (MAP FST ctx.bindings) ∧ core_flow_shape ctx flow ∧
    core_flow_state_typed env heap ctx outer flow ghost st ∧
    core_execution_context_typed env creation reserve st ⇒
    core_flow_result_typed env (core_evaluation_boundary reserve) heap ctx next outer exits
      (eval_stmt n env stmt st gas)) ∧
  (∀n env prelude c loop_stmts st gas prog creation root reached reserve ctx next outer
     flow exits heap ghost.
    wf_core_program env prog ∧ safe_core_entry env prog creation (SOME root) ∧
    ¬MEM root prog.unsupported_procedures ∧
    reached = core_reachable_ids (LENGTH env.procedures) env creation [root] ∧
    core_execution_context_transport env creation reserve reached ∧
    core_stmts_within env creation reached ctx [WhileStmt prelude c loop_stmts] ∧
    check_core_stmts env ctx [WhileStmt prelude c loop_stmts] = SOME next ∧
    check_core_flow_stmt env creation ctx flow (WhileStmt prelude c loop_stmts) = SOME exits ∧
    ALL_DISTINCT (MAP FST ctx.bindings) ∧ core_flow_shape ctx flow ∧
    core_flow_state_typed env heap ctx outer flow ghost st ∧
    core_execution_context_typed env creation reserve st ⇒
    core_flow_result_typed env (core_evaluation_boundary reserve) heap ctx next outer exits
      (eval_loop n env prelude c loop_stmts st gas)) ∧
  (∀n env f args st gas prog creation root reached reserve p heap.
    wf_core_program env prog ∧ safe_core_entry env prog creation (SOME root) ∧
    ¬MEM root prog.unsupported_procedures ∧
    reached = core_reachable_ids (LENGTH env.procedures) env creation [root] ∧
    core_execution_context_transport env creation reserve reached ∧
    MEM f reached ∧ lookup_procedure env f = SOME p ∧ core_heap_typed env heap st ∧
    LIST_REL (value_has_type env) (MAP SingleType (MAP SND p.parameters)) args ∧
    core_ready_values env heap st.frame.self_address args ∧
    core_execution_context_typed env creation reserve st ⇒
    core_flow_invocation_typed env (core_evaluation_boundary reserve) heap (MAP SND p.return_bindings) st
      (invoke_source n env f args st gas))
Proof
  ho_match_mp_tac eval_block_ind >>
  rpt conj_tac >> rpt (gen_tac ORELSE disch_then strip_assume_tac)
  >- (gvs[Once eval_block_def, check_core_stmts_def, Once check_core_flow_def] >>
      irule core_flow_result_normal >> metis_tac[])
  >- suspend "sequence"
  >- suspend "call"
  >- suspend "indirect"
  >- suspend "if"
  >- (simp[Once eval_block_def] >> first_x_assum irule >> metis_tac[])
  >- fs[core_stmts_within_def, core_stmts_assembly_free_def]
  >>~- ([‘eval_loop _ _ _ _ _ _ _’], suspend "loop")
  >>~- ([‘invoke_source _ _ _ _ _ _’], suspend "invoke") >>
  irule core_flow_result_checked_leaf >> simp[wf_core_program_def] >>
  metis_tac[wf_core_program_def]
QED

Resume eval_core_typed_with_context_transport[sequence]:
  rename1 ‘eval_block n env (stmt::rest) st gas’ >>
  ‘∃mid. check_core_stmts env ctx [stmt] = SOME mid ∧
         check_core_stmts env mid rest = SOME next’ by
    fs[Once check_core_stmts_cons, optionTheory.OPTION_BIND_EQUALS_OPTION] >>
  ‘core_stmts_within env creation reached ctx [stmt] ∧
    core_stmts_within env creation reached mid rest’ by
     (drule core_stmts_within_cons >>
      disch_then (qspecl_then [‘rest’,‘reached’,‘creation’] mp_tac) >> simp[]) >>
  ‘ALL_DISTINCT (MAP FST mid.bindings)’ by
    (drule_all check_core_stmts_binding_prefix >> strip_tac >> simp[]) >>
  irule core_flow_result_sequence_at >>
  qpat_assum ‘core_flow_state_typed env heap ctx outer flow ghost st’ (irule_at Any) >>
  qpat_assum ‘check_core_flow env creation ctx flow (stmt::rest) = SOME exits’ (irule_at Any) >>
  simp[] >> reverse conj_tac
  >- (rpt strip_tac >> gvs[] >> first_assum irule >> simp[] >> metis_tac[]) >>
  rpt strip_tac >> gvs[] >>
  rename1 ‘check_core_flow env creation mid out rest = SOME later’ >>
  ‘core_flow_shape mid out’ by
    (drule_all (cj 2 check_core_flow_shape) >>
     simp[core_flow_exit_shape_def]) >>
  ‘core_execution_context_typed env creation reserve (eval_stmt n env stmt st gas).state’ by
    (fs[core_execution_context_transport_def] >>
     qpat_assum ‘∀n stmt st gas ctx next outer flow exits ghost heap.
       _ ⇒ core_execution_context_after _ _ _ _ (eval_stmt _ _ _ _ _)’
       (qspecl_then [‘n’,‘stmt’,‘st’,‘gas’,‘ctx’,‘mid’,‘outer’,‘flow’,‘head_exit’,‘ghost’,‘heap’] mp_tac) >>
     simp[core_execution_context_after_def]) >>
  first_assum irule >> simp[] >> metis_tac[]
QED

Resume eval_core_typed_with_context_transport[call]:
  rename1 ‘eval_stmt n env (DefineStmt x ty (InternalCallOperation f atoms)) st gas’ >>
  ‘MEM f reached’ by fs[core_stmts_within_def, core_stmts_callees_def, core_operation_callees_def] >>
  irule core_flow_result_direct_call >>
  qpat_assum ‘core_flow_state_typed env heap ctx outer flow ghost st’ (irule_at Any) >>
  qpat_assum ‘check_core_flow_stmt env creation ctx flow _ = SOME exits’ (irule_at Any) >>
  simp[] >> rpt strip_tac >> gvs[] >>
  first_assum irule >> simp[] >> conj_tac
  >- fs[core_flow_state_typed_def] >>
  qexistsl_tac [‘creation’,‘prog’,‘root’] >> simp[]
QED

Resume eval_core_typed_with_context_transport[indirect]:
  rename1 ‘eval_stmt n env (DefineStmt x ty (FunctionValueCallOperation a atoms)) st gas’ >>
  drule core_stmts_within_call >> strip_tac >>
  ‘creation = IS_NONE st.immutables’ by metis_tac[creation_phase] >>
  irule core_flow_result_indirect_call >>
  qpat_assum ‘core_flow_state_typed env heap ctx outer flow ghost st’ (irule_at Any) >>
  qpat_assum ‘check_core_flow_stmt env creation ctx flow _ = SOME exits’ (irule_at Any) >>
  simp[] >> rpt strip_tac >>
  ‘MEM f reached’ by fs[listTheory.EVERY_MEM] >>
  ‘¬(IS_NONE st.immutables ∧ ¬MEM f env.creation_function_ids)’ by (Cases_on ‘st.immutables’ >> fs[]) >>
  gvs[] >> first_assum irule >> simp[] >> conj_tac
  >- fs[core_flow_state_typed_def] >>
  qexistsl_tac [‘st.immutables = NONE’,‘prog’,‘root’] >> simp[]
QED

Resume eval_core_typed_with_context_transport[if]:
  irule core_flow_result_if_at >>
  qpat_assum ‘core_flow_state_typed env heap ctx outer flow ghost st’ (irule_at Any) >>
  qpat_assum ‘check_core_flow_stmt env creation ctx flow _ = SOME exits’ (irule_at Any) >>
  simp[] >> rpt strip_tac >> gvs[core_stmts_within_if] >>
  first_assum irule >> simp[]
  >- (qexistsl_tac [‘creation’,‘core_flow_true flow c’,‘ghost’,‘prog’,‘root’] >> simp[]) >>
  qexistsl_tac [‘creation’,‘arm_flow’,‘ghost’,‘prog’,‘root’] >> simp[]
QED

Resume eval_core_typed_with_context_transport[loop]:
  rename1 ‘eval_loop n env prelude c loop_stmts st gas’ >>
  ‘next = ctx’ by fs[check_core_stmts_def, AllCaseEqs(), optionTheory.IS_SOME_EXISTS] >>
  irule core_flow_result_while_at >>
  qpat_assum ‘core_flow_state_typed env heap ctx outer flow ghost st’ (irule_at Any) >>
  qpat_assum ‘check_core_flow_stmt env creation ctx flow _ = SOME exits’ (irule_at Any) >>
  simp[] >> rpt conj_tac
  >- (rpt strip_tac >> gvs[] >>
      ‘ALL_DISTINCT (MAP FST pre_ctx.bindings)’ by
        (mp_tac (Q.SPECL [‘prelude’,‘ctx with in_loop := F’,‘pre_ctx’]
           check_core_stmts_binding_prefix) >> simp[] >> strip_tac >> simp[]) >>
      ‘core_flow_shape pre_ctx pre’ by
        (‘core_flow_exit_shape (ctx with in_loop := F) pre_ctx flow pre_exit’ by
           (irule (cj 1 check_core_flow_shape) >> simp[] >>
            qexistsl_tac [‘creation’,‘env’,‘prelude’] >> simp[]) >>
         fs[core_flow_exit_shape_def]) >>
      drule_all core_loop_prelude_context_typed >> strip_tac >>
      ‘core_stmts_within env creation
         (core_reachable_ids (LENGTH env.procedures) env creation [root])
         (pre_ctx with in_loop := T) loop_stmts’ by
        metis_tac[core_stmts_within_loop] >>
      first_assum irule >> simp[] >>
      qexistsl_tac [‘creation’,‘core_flow_true pre c’,‘witness’,‘prog’,‘root’] >> simp[])
  >- (rpt strip_tac >> gvs[] >>
      ‘core_stmts_within env creation
         (core_reachable_ids (LENGTH env.procedures) env creation [root])
         (ctx with in_loop := F) prelude’ by metis_tac[core_stmts_within_loop] >>
      first_assum irule >> simp[] >>
      qexistsl_tac [‘creation’,‘flow’,‘ghost’,‘prog’,‘root’] >> simp[]) >>
  rpt strip_tac >> gvs[] >>
  drule_all core_loop_prelude_context_typed >> strip_tac >>
  qabbrev_tac ‘r1 = eval_block n env prelude (push_scope st) gas’ >>
  qabbrev_tac ‘r2 = eval_block n env loop_stmts r1.state r1.unused_gas_evidence’ >>
  ‘core_execution_context_after env creation reserve r1.state r2’ by
    (simp[Abbr ‘r2’] >>
     irule (Q.INST [‘ctx’ |-> ‘pre_ctx with in_loop := T’] core_block_context_after) >>
     simp[] >> qexistsl_tac [‘body_exit’,‘core_flow_true pre c’,‘pre_witness’,
       ‘more_pre’,‘inner’,‘types::outer’,‘pre_ctx’,
       ‘core_reachable_ids (LENGTH env.procedures) env creation [root]’] >>
     simp[] >> metis_tac[core_stmts_within_loop]) >>
  ‘core_execution_context_typed env creation reserve r2.state’ by
    (qpat_x_assum ‘core_execution_context_after _ _ _ _ _’ mp_tac >>
     Cases_on ‘r2.completion’ >> fs[core_execution_context_after_def, loop_after_body_def]) >>
  ‘(pop_result r2).unused_gas_evidence = r2.unused_gas_evidence ∧
    (pop_result r2).completion = r2.completion’ by simp[pop_result_def] >>
  gvs[] >> first_assum irule >> simp[] >>
  qexistsl_tac [‘creation’,‘flow’,‘witness’,‘prog’,‘root’] >> simp[]
QED

Resume eval_core_typed_with_context_transport[invoke]:
  rename1 ‘invoke_source n env f args st gas’ >>
  drule_all core_stmts_within_procedure >> strip_tac >>
  ‘wf_core_environment env ∧ wf_core_function_ids env’ by
    fs[wf_core_program_def, safe_core_entry_def] >>
  drule core_execution_procedure_bindings >> strip_tac >>
  irule core_flow_invoke >>
  qpat_assum ‘lookup_procedure env f = SOME p’ (irule_at Any) >>
  qpat_assum ‘core_procedure_flow env creation p’ (irule_at Any) >>
  simp[] >> qexists_tac ‘ARB’ >>
  rpt strip_tac >> rpt conj_tac
  >- (gvs[] >> first_assum irule >> simp[core_procedure_initial_flow_shape] >>
      qexistsl_tac [‘creation’,‘core_procedure_initial_flow p’,‘ARB’,‘prog’,‘root’] >>
      simp[core_procedure_initial_flow_shape]) >>
  ‘core_execution_context_after env creation reserve (enter_procedure st scope)
     (eval_block (n - 1) env p.body (enter_procedure st scope) gas)’ by
    (fs[core_execution_context_transport_def] >>
     qpat_assum ‘∀n stmts st gas ctx next outer flow exits ghost heap.
       _ ⇒ core_execution_context_after _ _ _ _ (eval_block _ _ _ _ _)’
       (qspecl_then [‘n - 1’,‘p.body’,‘enter_procedure st scope’,‘gas’,
         ‘procedure_check_context p’,‘next’,‘[]’,‘core_procedure_initial_flow p’,
         ‘exits’,‘ARB’,‘heap’] mp_tac) >>
     simp[]) >>
  fs[core_execution_context_after_def, enter_procedure_def]
QED

Finalise eval_core_typed_with_context_transport
