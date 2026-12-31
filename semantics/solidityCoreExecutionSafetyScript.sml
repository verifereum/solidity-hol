Theory solidityCoreExecutionSafety
Ancestors
  solidityCore solidityCoreExecutionContext solidityCoreFlow solidityCoreSafety solidityCoreWf solidityEvaluator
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

Definition core_checked_leaf_context_def:
  core_checked_leaf_context env prog creation root reserve ⇔
    ∀n stmt st gas ctx next outer flow exits ghost heap.
      wf_core_environment env ∧ safe_core_entry env prog creation root ∧
      core_flow_shape ctx flow ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
      core_execution_context_typed env creation reserve st ∧
      check_core_stmts env ctx [stmt] = SOME next ∧
      core_flow_check_leaf env creation ctx flow stmt = SOME exits ∧
      (case stmt of DefineStmt _ _ op =>
         (case op of InternalCallOperation _ _ => F | FunctionValueCallOperation _ _ => F | _ => T)
       | _ => T) ⇒
      core_execution_context_preserved env creation reserve st (eval_stmt n env stmt st gas)
End

Triviality core_execution_procedure_bindings:
  wf_core_procedure env p ⇒ ALL_DISTINCT (MAP FST (procedure_check_context p).bindings)
Proof
  simp[wf_core_procedure_def, procedure_check_context_def, listTheory.MAP_MAP_o,
       combinTheory.o_DEF, pairTheory.UNCURRY, ETA_THM]
QED

Triviality core_flow_result_checked_leaf:
  wf_core_environment env ∧ safe_core_entry env prog creation root ∧
  core_checked_leaf_context env prog creation root reserve ∧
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
    (eval_stmt n env stmt st gas) ∧
  core_execution_context_preserved env creation reserve st (eval_stmt n env stmt st gas)
Proof
  strip_tac >> reverse conj_tac
  >- (fs[core_checked_leaf_context_def] >>
      qpat_x_assum ‘∀n stmt st gas ctx next outer flow exits ghost heap. _’ irule >> simp[] >>
      conj_tac
      >- (qexistsl_tac [‘ctx’,‘exits’,‘flow’,‘ghost’,‘heap’,‘next’,‘outer’] >> simp[] >>
          Cases_on ‘stmt’ >> fs[Once check_core_flow_def]) >>
      Cases_on ‘stmt’ >> fs[]) >>
  fs[core_execution_context_typed_def] >>
  qpat_x_assum ‘st.band.reserve = reserve’ (SUBST_ALL_TAC o SYM) >>
  irule core_flow_result_leaf >> simp[] >> reverse conj_tac
  >- (Cases_on ‘stmt’ >> fs[]) >>
  qexistsl_tac [‘creation’,‘flow’,‘ghost’,‘prog’,‘root’] >> simp[] >>
  Cases_on ‘stmt’ >> fs[Once check_core_flow_def]
QED

Theorem eval_core_typed_with_leaf_context:
  (∀n env stmts st gas prog creation root reached reserve ctx next outer flow exits heap ghost.
    wf_core_program env prog ∧ safe_core_entry env prog creation (SOME root) ∧
    ¬MEM root prog.unsupported_procedures ∧
    reached = core_reachable_ids (LENGTH env.procedures) env creation [root] ∧
    core_checked_leaf_context env prog creation (SOME root) reserve ∧
    core_stmts_within env creation reached ctx stmts ∧
    check_core_stmts env ctx stmts = SOME next ∧
    check_core_flow env creation ctx flow stmts = SOME exits ∧
    ALL_DISTINCT (MAP FST ctx.bindings) ∧ core_flow_shape ctx flow ∧
    core_flow_state_typed env heap ctx outer flow ghost st ∧
    core_execution_context_typed env creation reserve st ⇒
    core_flow_result_typed env (core_evaluation_boundary reserve) heap ctx next outer exits
      (eval_block n env stmts st gas) ∧
    core_execution_context_preserved env creation reserve st (eval_block n env stmts st gas)) ∧
  (∀n env stmt st gas prog creation root reached reserve ctx next outer flow exits heap ghost.
    wf_core_program env prog ∧ safe_core_entry env prog creation (SOME root) ∧
    ¬MEM root prog.unsupported_procedures ∧
    reached = core_reachable_ids (LENGTH env.procedures) env creation [root] ∧
    core_checked_leaf_context env prog creation (SOME root) reserve ∧
    core_stmts_within env creation reached ctx [stmt] ∧
    check_core_stmts env ctx [stmt] = SOME next ∧
    check_core_flow_stmt env creation ctx flow stmt = SOME exits ∧
    ALL_DISTINCT (MAP FST ctx.bindings) ∧ core_flow_shape ctx flow ∧
    core_flow_state_typed env heap ctx outer flow ghost st ∧
    core_execution_context_typed env creation reserve st ⇒
    core_flow_result_typed env (core_evaluation_boundary reserve) heap ctx next outer exits
      (eval_stmt n env stmt st gas) ∧
    core_execution_context_preserved env creation reserve st (eval_stmt n env stmt st gas)) ∧
  (∀n env prelude c loop_stmts st gas prog creation root reached reserve ctx next outer
     flow exits heap ghost.
    wf_core_program env prog ∧ safe_core_entry env prog creation (SOME root) ∧
    ¬MEM root prog.unsupported_procedures ∧
    reached = core_reachable_ids (LENGTH env.procedures) env creation [root] ∧
    core_checked_leaf_context env prog creation (SOME root) reserve ∧
    core_stmts_within env creation reached ctx [WhileStmt prelude c loop_stmts] ∧
    check_core_stmts env ctx [WhileStmt prelude c loop_stmts] = SOME next ∧
    check_core_flow_stmt env creation ctx flow (WhileStmt prelude c loop_stmts) = SOME exits ∧
    ALL_DISTINCT (MAP FST ctx.bindings) ∧ core_flow_shape ctx flow ∧
    core_flow_state_typed env heap ctx outer flow ghost st ∧
    core_execution_context_typed env creation reserve st ⇒
    core_flow_result_typed env (core_evaluation_boundary reserve) heap ctx next outer exits
      (eval_loop n env prelude c loop_stmts st gas) ∧
    core_execution_context_preserved env creation reserve st (eval_loop n env prelude c loop_stmts st gas)) ∧
  (∀n env f args st gas prog creation root reached reserve p heap.
    wf_core_program env prog ∧ safe_core_entry env prog creation (SOME root) ∧
    ¬MEM root prog.unsupported_procedures ∧
    reached = core_reachable_ids (LENGTH env.procedures) env creation [root] ∧
    core_checked_leaf_context env prog creation (SOME root) reserve ∧
    MEM f reached ∧ lookup_procedure env f = SOME p ∧ core_heap_typed env heap st ∧
    LIST_REL (value_has_type env) (MAP SingleType (MAP SND p.parameters)) args ∧
    core_ready_values env heap st.frame.self_address args ∧
    core_execution_context_typed env creation reserve st ⇒
    core_flow_invocation_typed env (core_evaluation_boundary reserve) heap (MAP SND p.return_bindings) st
      (invoke_source n env f args st gas) ∧
    core_execution_context_preserved env creation reserve st (invoke_source n env f args st gas))
Proof
  ho_match_mp_tac eval_block_ind >>
  rpt conj_tac >> rpt (gen_tac ORELSE disch_then strip_assume_tac)
  >- (gvs[eval_block_def, check_core_stmts_def, Once check_core_flow_def] >>
      simp[] >> irule core_flow_result_normal >> metis_tac[])
  >- suspend "sequence"
  >- suspend "call"
  >- suspend "indirect"
  >- suspend "if"
  >- (simp[cj 6 eval_block_def] >> first_x_assum irule >> metis_tac[])
  >- fs[core_stmts_within_def, core_stmts_assembly_free_def]
  >>~- ([‘eval_loop _ _ _ _ _ _ _’], suspend "loop")
  >>~- ([‘invoke_source _ _ _ _ _ _’], suspend "invoke") >>
  irule core_flow_result_checked_leaf >> simp[wf_core_program_def] >>
  metis_tac[wf_core_program_def]
QED

Resume eval_core_typed_with_leaf_context[sequence]:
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
  >- (rpt (gen_tac ORELSE disch_then strip_assume_tac) >> gvs[] >> first_assum irule >> simp[] >> metis_tac[]) >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >> gvs[] >>
  rename1 ‘check_core_flow env creation mid out rest = SOME later’ >>
  ‘core_flow_shape mid out’ by
    (drule_all (cj 2 check_core_flow_shape) >>
     simp[core_flow_exit_shape_def]) >>
  first_assum irule >> simp[] >> metis_tac[]
QED

Resume eval_core_typed_with_leaf_context[call]:
  rename1 ‘eval_stmt n env (DefineStmt x ty (InternalCallOperation f atoms)) st gas’ >>
  ‘MEM f reached’ by fs[core_stmts_within_def, core_stmts_callees_def, core_operation_callees_def] >>
  irule core_flow_result_direct_call >>
  qpat_assum ‘core_flow_state_typed env heap ctx outer flow ghost st’ (irule_at Any) >>
  qpat_assum ‘check_core_flow_stmt env creation ctx flow _ = SOME exits’ (irule_at Any) >>
  simp[] >> rpt (gen_tac ORELSE disch_then strip_assume_tac) >> gvs[] >>
  first_assum irule >> simp[] >> conj_tac
  >- fs[core_flow_state_typed_def] >>
  qexistsl_tac [‘prog’,‘root’] >> simp[]
QED

Resume eval_core_typed_with_leaf_context[indirect]:
  rename1 ‘eval_stmt n env (DefineStmt x ty (FunctionValueCallOperation a atoms)) st gas’ >>
  drule core_stmts_within_call >> strip_tac >>
  ‘creation = IS_NONE st.immutables’ by metis_tac[creation_phase] >>
  irule core_flow_result_indirect_call >>
  qpat_assum ‘core_flow_state_typed env heap ctx outer flow ghost st’ (irule_at Any) >>
  qpat_assum ‘check_core_flow_stmt env creation ctx flow _ = SOME exits’ (irule_at Any) >>
  simp[] >> rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  ‘MEM f reached’ by fs[listTheory.EVERY_MEM] >>
  ‘¬(IS_NONE st.immutables ∧ ¬MEM f env.creation_function_ids)’ by (Cases_on ‘st.immutables’ >> fs[]) >>
  gvs[] >> first_assum irule >> simp[] >> conj_tac
  >- fs[core_flow_state_typed_def] >>
  qexistsl_tac [‘prog’,‘root’] >> simp[]
QED

Resume eval_core_typed_with_leaf_context[if]:
  irule core_flow_result_if_at >>
  qpat_assum ‘core_flow_state_typed env heap ctx outer flow ghost st’ (irule_at Any) >>
  qpat_assum ‘check_core_flow_stmt env creation ctx flow _ = SOME exits’ (irule_at Any) >>
  simp[] >> rpt (gen_tac ORELSE disch_then strip_assume_tac) >> gvs[core_stmts_within_if] >>
  first_assum irule >> simp[] >> conj_tac >|
  [qexistsl_tac [‘prog’,‘root’] >> simp[],
   qexistsl_tac [‘core_flow_true flow c’,‘ghost’] >> simp[],
   qexistsl_tac [‘prog’,‘root’] >> simp[],
   qexistsl_tac [‘arm_flow’,‘ghost’] >> simp[]]
QED

Resume eval_core_typed_with_leaf_context[loop]:
  rename1 ‘eval_loop n env prelude c loop_stmts st gas’ >>
  ‘next = ctx’ by fs[check_core_stmts_def, AllCaseEqs(), optionTheory.IS_SOME_EXISTS] >>
  irule core_flow_result_while_at >>
  qpat_assum ‘core_flow_state_typed env heap ctx outer flow ghost st’ (irule_at Any) >>
  qpat_assum ‘check_core_flow_stmt env creation ctx flow _ = SOME exits’ (irule_at Any) >>
  simp[] >> rpt conj_tac
  >- (rpt (gen_tac ORELSE disch_then strip_assume_tac) >> gvs[] >>
      ‘ALL_DISTINCT (MAP FST pre_ctx.bindings)’ by
        (mp_tac (Q.SPECL [‘prelude’,‘ctx with in_loop := F’,‘pre_ctx’]
           check_core_stmts_binding_prefix) >> simp[] >> strip_tac >> simp[]) >>
      ‘core_flow_shape pre_ctx pre’ by
        (‘core_flow_exit_shape (ctx with in_loop := F) pre_ctx (core_flow_loop_head flow) pre_exit’ by
           (irule (cj 1 check_core_flow_shape) >> simp[flow_shape_loop_head] >>
            qexistsl_tac [‘creation’,‘env’,‘prelude’] >> simp[]) >>
         fs[core_flow_exit_shape_def]) >>
      ‘core_stmts_within env creation
         (core_reachable_ids (LENGTH env.procedures) env creation [root])
         (pre_ctx with in_loop := T) loop_stmts’ by
        metis_tac[core_stmts_within_loop] >>
      first_assum irule >> simp[] >>
      conj_tac
      >- (qexistsl_tac [‘prog’,‘root’] >> simp[]) >>
      qexistsl_tac [‘core_flow_true pre c’,‘witness’] >> simp[])
  >- (rpt (gen_tac ORELSE disch_then strip_assume_tac) >> gvs[] >>
      ‘core_stmts_within env creation
         (core_reachable_ids (LENGTH env.procedures) env creation [root])
         (ctx with in_loop := F) prelude’ by metis_tac[core_stmts_within_loop] >>
      first_assum irule >> simp[] >>
      conj_tac
      >- (qexistsl_tac [‘prog’,‘root’] >> simp[]) >>
      qexistsl_tac [‘core_flow_loop_head flow’,‘ghost’] >> simp[flow_shape_loop_head]) >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  ‘∀r. (pop_result r).completion = r.completion ∧
       (pop_result r).unused_gas_evidence = r.unused_gas_evidence’ by simp[pop_result_def] >>
  gvs[] >> first_assum irule >> simp[] >> conj_tac
  >- (qexistsl_tac [‘prog’,‘root’] >> simp[]) >>
  qexistsl_tac [‘core_flow_loop_head flow’,‘witness’] >> simp[flow_shape_loop_head]
QED

Resume eval_core_typed_with_leaf_context[invoke]:
  rename1 ‘invoke_source n env f args st gas’ >>
  drule_all core_stmts_within_procedure >> strip_tac >>
  ‘wf_core_environment env ∧ wf_core_function_ids env’ by
    fs[wf_core_program_def, safe_core_entry_def] >>
  drule core_execution_procedure_bindings >> strip_tac >>
  irule core_flow_invoke >>
  qpat_assum ‘lookup_procedure env f = SOME p’ (irule_at Any) >>
  qpat_assum ‘core_procedure_flow env creation p’ (irule_at Any) >>
  simp[] >> qexists_tac ‘ARB’ >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >> gvs[] >>
  first_assum irule >> simp[core_procedure_initial_flow_shape] >> conj_tac
  >- (qexistsl_tac [‘prog’,‘root’] >> simp[]) >>
  qexistsl_tac [‘core_procedure_initial_flow p’,‘ARB’] >> simp[core_procedure_initial_flow_shape]
QED

Finalise eval_core_typed_with_leaf_context
