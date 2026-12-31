Theory solidityFlowControl
Ancestors
  solidityCore solidityCoreFlow solidityCoreSafety solidityCoreWf
  solidityEvaluator solidityEvaluatorProps solidityFlowSafety solidityFlowShape solidityFlowUpdate
  solidityMemorySafety solidityState solidityTypeSafety

Definition core_flow_exit_state_def:
  core_flow_exit_state env heap ctx outer exit st ⇔
    ∃more flow ghost. exit = SOME flow ∧ core_heap_typing_extends heap more ∧
      core_flow_state_typed env more ctx outer flow ghost st
End

Definition core_flow_result_typed_def:
  core_flow_result_typed env boundary heap ctx next outer exits (r : source_result) ⇔
    case r.completion of
      NormalCompletion => core_flow_exit_state env heap next outer exits.flow_normal r.state
    | BreakCompletion => ctx.in_loop ∧ core_flow_exit_state env heap ctx outer exits.flow_break
        (r.state with scopes := core_flow_scope_view ctx r.state.scopes)
    | ContinueCompletion => ctx.in_loop ∧ core_flow_exit_state env heap ctx outer exits.flow_continue
        (r.state with scopes := core_flow_scope_view ctx r.state.scopes)
    | ReturnCompletion vs =>
        ∃more. core_heap_typing_extends heap more ∧ core_heap_typed env more r.state ∧
          LIST_REL (value_has_type env) (MAP SingleType ctx.returns) vs ∧
          core_ready_values env more r.state.frame.self_address vs
    | InvalidCompletion reason => boundary reason
    | _ => T
End

Theorem core_flow_result_normal:
  core_flow_state_typed env heap ctx outer flow ghost st ⇒
  core_flow_result_typed env boundary heap ctx ctx outer (core_flow_normal (SOME flow))
    (normal_result st gas)
Proof
  rw[core_flow_result_typed_def, core_flow_exit_state_def, normal_result_def, core_flow_normal_def] >>
  qexistsl_tac [‘heap’,‘ghost’] >> simp[]
QED

Theorem core_flow_result_loop_control:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ ctx.in_loop ⇒
  core_flow_result_typed env boundary heap ctx ctx outer
    ((core_flow_normal NONE) with flow_break := SOME flow) (abrupt_result BreakCompletion st gas) ∧
  core_flow_result_typed env boundary heap ctx ctx outer
    ((core_flow_normal NONE) with flow_continue := SOME flow) (abrupt_result ContinueCompletion st gas)
Proof
  strip_tac >>
  ‘core_flow_scope_view ctx st.scopes = st.scopes’ by
    (fs[core_flow_state_typed_def] >> drule core_flow_scope_view_typed >> simp[]) >>
  simp[core_flow_result_typed_def, core_flow_exit_state_def, abrupt_result_def,
       completion_memory_def] >>
  qexistsl_tac [‘heap’,‘ghost’] >> simp[]
QED

Theorem core_flow_result_return:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [ReturnStmt atoms] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (ReturnStmt atoms) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits (eval_stmt n env (ReturnStmt atoms) st gas)
Proof
  strip_tac >> drule_all core_flow_return_progress >>
  disch_then (qspecl_then [‘n’,‘gas’] strip_assume_tac) >>
  simp[eval_block_def, core_flow_result_typed_def, abrupt_result_def, completion_memory_def] >>
  qexists_tac ‘heap’ >> fs[core_flow_state_typed_def]
QED

Theorem core_flow_exit_state_merge_left:
  core_flow_exit_state env heap ctx outer left st ⇒
  core_flow_exit_state env heap ctx outer (core_flow_merge left right) st
Proof
  rw[core_flow_exit_state_def] >> Cases_on ‘right’ >>
  simp[core_flow_merge_def] >>
  map_every qexists_tac [‘more’,‘ghost’] >> simp[core_flow_state_join_left]
QED

Theorem core_flow_result_merge_left:
  core_flow_result_typed env boundary heap ctx next outer left r ⇒
  core_flow_result_typed env boundary heap ctx next outer (core_flow_merge_exits left right) r
Proof
  Cases_on ‘r.completion’ >>
  simp[core_flow_result_typed_def, core_flow_merge_exits_def, core_flow_exit_state_merge_left]
QED

Theorem core_flow_exit_state_merge_right:
  core_flow_exit_state env heap ctx outer right st ∧
  (∀l. left = SOME l ⇒ core_flow_shape ctx l ∧ core_flow_retains_shape ctx before l) ∧
  (∀r. right = SOME r ⇒ core_flow_shape ctx r ∧ core_flow_retains_shape ctx before r) ⇒
  core_flow_exit_state env heap ctx outer (core_flow_merge left right) st
Proof
  rw[core_flow_exit_state_def] >> Cases_on ‘left’ >> gvs[core_flow_merge_def] >>
  qexistsl_tac [‘more’,‘ghost’] >> simp[] >>
  irule core_flow_state_join_right_same_layout >> simp[] >>
  fs[core_flow_shape_def, core_flow_retains_shape_def] >>
  rpt strip_tac
  >- (rename1 ‘OPTION_MAP _ (ALOOKUP left.shells key) = OPTION_MAP _ (ALOOKUP right.shells key)’ >>
      Cases_on ‘core_flow_live ctx key’ >> gvs[] >>
      qpat_assum ‘∀x. IS_SOME (ALOOKUP left.shells x) ⇒ _’ (qspec_then ‘key’ mp_tac) >>
      qpat_assum ‘∀x. IS_SOME (ALOOKUP right.shells x) ⇒ _’ (qspec_then ‘key’ mp_tac) >>
      Cases_on ‘ALOOKUP left.shells key’ >> Cases_on ‘ALOOKUP right.shells key’ >> simp[]) >>
  gvs[optionTheory.IS_SOME_EXISTS]
QED

Theorem core_flow_result_merge_right:
  core_flow_exit_shape ctx next before left ∧ core_flow_exit_shape ctx next before right ∧
  (∀f. left.flow_normal = SOME f ⇒ core_flow_retains_shape next initial f) ∧
  (∀f. right.flow_normal = SOME f ⇒ core_flow_retains_shape next initial f) ∧
  core_flow_result_typed env boundary heap ctx next outer right r ⇒
  core_flow_result_typed env boundary heap ctx next outer (core_flow_merge_exits left right) r
Proof
  Cases_on ‘r.completion’ >>
  rw[core_flow_result_typed_def, core_flow_merge_exits_def, core_flow_exit_shape_def] >>
  irule core_flow_exit_state_merge_right >>
  first_assum (irule_at Any) >>
  metis_tac[]
QED

Theorem core_flow_exit_state_weaken_heap:
  core_heap_typing_extends old heap ∧ core_flow_exit_state env heap ctx outer exit st ⇒
  core_flow_exit_state env old ctx outer exit st
Proof
  rw[core_flow_exit_state_def] >>
  qexistsl_tac [‘more’,‘ghost’] >> simp[] >>
  metis_tac[core_heap_typing_extends_trans]
QED

Theorem core_flow_result_weaken_heap:
  core_heap_typing_extends old heap ∧ core_flow_result_typed env boundary heap ctx next outer exits r ⇒
  core_flow_result_typed env boundary old ctx next outer exits r
Proof
  Cases_on ‘r.completion’ >>
  simp[core_flow_result_typed_def] >>
  metis_tac[core_flow_exit_state_weaken_heap, core_heap_typing_extends_trans]
QED

Theorem core_flow_exit_state_view:
  core_flow_exit_state env heap ctx outer exit st ⇒
  core_flow_exit_state env heap ctx outer exit (st with scopes := core_flow_scope_view ctx st.scopes)
Proof
  rw[core_flow_exit_state_def] >>
  ‘core_flow_scope_view ctx st.scopes = st.scopes’ by
    (fs[core_flow_state_typed_def] >> drule core_flow_scope_view_typed >> simp[]) >>
  qexistsl_tac [‘more’,‘ghost’] >> simp[]
QED

Theorem core_flow_exit_state_project:
  core_flow_exit_state env heap inner outer exit st ∧ core_flow_project ctx exit = SOME out ∧
  inner.bindings = added ++ ctx.bindings ∧ ctx.bindings = types ++ FLAT outer ∧
  ALL_DISTINCT (MAP FST inner.bindings) ∧ core_context_extends ctx inner ⇒
  core_flow_exit_state env heap ctx outer out (st with scopes := core_flow_scope_view ctx st.scopes)
Proof
  rw[core_flow_exit_state_def] >> gvs[core_flow_project_def, AllCaseEqs()] >>
  qexistsl_tac [‘more’,‘ghost’] >> simp[] >>
  irule core_flow_state_project_current >> simp[] >>
  qexistsl_tac [‘added’,‘flow’,‘inner’] >> simp[]
QED

Theorem core_flow_exit_state_pop:
  core_flow_exit_state env heap inner (types::outer) exit st ∧ core_flow_project ctx exit = SOME out ∧
  inner.bindings = added ++ ctx.bindings ∧ ctx.bindings = types ++ FLAT outer ∧
  ALL_DISTINCT (MAP FST inner.bindings) ∧ core_context_extends ctx inner ⇒
  core_flow_exit_state env heap ctx outer out (st with scopes := pop_scopes st.scopes)
Proof
  rw[core_flow_exit_state_def] >> gvs[core_flow_project_def, AllCaseEqs()] >>
  qexistsl_tac [‘more’,‘ghost’] >> simp[] >>
  irule core_flow_state_leave_checked_scope >> simp[] >>
  qexistsl_tac [‘added’,‘flow’,‘inner’] >> simp[]
QED

Triviality core_flow_exit_state_pop_jump:
  core_flow_exit_state env heap ctx (types::outer) exit
    (st with scopes := core_flow_scope_view ctx st.scopes) ∧
  core_flow_project ctx exit = SOME out ∧ ctx.bindings = types ++ FLAT outer ∧
  ALL_DISTINCT (MAP FST ctx.bindings) ⇒
  core_flow_exit_state env heap ctx outer out
    (st with scopes := core_flow_scope_view ctx (pop_scopes st.scopes))
Proof
  strip_tac >>
  drule_all (SIMP_RULE (srw_ss()) [core_context_extends_def]
    (Q.INST [‘inner’ |-> ‘ctx’, ‘added’ |-> ‘[]’] core_flow_exit_state_pop)) >>
  simp[core_flow_scope_view_pop] >> strip_tac >>
  drule core_flow_exit_state_view >> simp[]
QED

Theorem core_flow_result_pop:
  core_flow_result_typed env boundary heap ctx inner (types::outer) exits r ∧
  inner.bindings = added ++ ctx.bindings ∧ ctx.bindings = types ++ FLAT outer ∧
  ALL_DISTINCT (MAP FST inner.bindings) ∧ core_context_extends ctx inner ∧
  core_flow_project_exits ctx exits = SOME out ⇒
  core_flow_result_typed env boundary heap ctx ctx outer out (pop_result r)
Proof
  Cases_on ‘r.completion’ >>
  strip_tac >>
  ‘ALL_DISTINCT (MAP FST ctx.bindings)’ by
    (qpat_x_assum ‘ALL_DISTINCT (MAP FST inner.bindings)’ mp_tac >>
     asm_simp_tac bool_ss [listTheory.MAP_APPEND, listTheory.ALL_DISTINCT_APPEND]) >>
  gvs[core_flow_result_typed_def, pop_result_def, core_flow_project_exits_def, AllCaseEqs()]
  >- (irule core_flow_exit_state_pop >>
      qpat_assum ‘core_flow_exit_state _ _ _ _ _ _’ (irule_at Any) >>
      qexists_tac ‘added’ >> simp[])
  >- (qexists_tac ‘more’ >> simp[]) >>
  irule core_flow_exit_state_pop_jump >>
  qpat_assum ‘core_flow_exit_state _ _ _ _ _ _’ (irule_at Any) >> simp[]
QED

Theorem core_flow_result_pop_checked:
  core_flow_result_typed env boundary heap ctx inner (types::outer) exits r ∧
  check_core_stmts env ctx stmts = SOME inner ∧
  ctx.bindings = types ++ FLAT outer ∧ ALL_DISTINCT (MAP FST ctx.bindings) ∧
  core_flow_project_exits ctx exits = SOME out ⇒
  core_flow_result_typed env boundary heap ctx ctx outer out (pop_result r)
Proof
  strip_tac >> drule_all check_core_stmts_binding_prefix >> strip_tac >>
  drule check_core_stmts_extends >> strip_tac >>
  irule core_flow_result_pop >>
  qpat_assum ‘core_flow_result_typed _ _ _ _ _ _ _ _’ (irule_at Any) >>
  qexists_tac ‘added’ >> simp[]
QED

Triviality core_flow_project_checked_shape:
  core_flow_shape ctx flow ∧ check_core_stmts env ctx stmts = SOME inner ∧
  check_core_flow env creation ctx flow stmts = SOME exits ∧
  core_flow_project_exits ctx exits = SOME out ⇒
  core_flow_exit_shape ctx ctx flow out
Proof
  strip_tac >> drule_all (cj 1 check_core_flow_shape) >> strip_tac >>
  drule check_core_stmts_extends >> strip_tac >>
  irule project_exits_shape >> metis_tac[flow_live_extends]
QED

Theorem core_flow_result_if:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  core_flow_shape ctx flow ∧ ALL_DISTINCT (MAP FST ctx.bindings) ∧
  check_core_stmts env ctx [IfStmt atom yes no] = SOME next ∧
  check_core_flow_stmt env creation ctx flow (IfStmt atom yes no) = SOME exits ∧
  (∀arm arm_flow inner out types.
     (arm = yes ∧ arm_flow = core_flow_true flow atom ∨ arm = no ∧ arm_flow = flow) ∧
     check_core_stmts env ctx arm = SOME inner ∧ check_core_flow env creation ctx arm_flow arm = SOME out ∧
     core_flow_state_typed env heap ctx (types::outer) arm_flow ghost (push_scope st) ⇒
     core_flow_result_typed env boundary heap ctx inner (types::outer) out
       (eval_block n env arm (push_scope st) gas)) ⇒
  core_flow_result_typed env boundary heap ctx next outer exits (eval_stmt n env (IfStmt atom yes no) st gas)
Proof
  simp[check_core_stmts_def, Once check_core_flow_def, AllCaseEqs(), optionTheory.IS_SOME_EXISTS] >>
  strip_tac >> gvs[] >>
  rename1 ‘check_core_stmts env ctx yes = SOME yes_ctx’ >>
  rename1 ‘check_core_stmts env ctx no = SOME no_ctx’ >>
  rename1 ‘core_flow_project_exits ctx yes_exit = SOME left’ >>
  rename1 ‘core_flow_project_exits ctx no_exit = SOME right’ >>
  drule_all core_flow_branch_progress >> strip_tac >>
  simp[eval_block_def] >>
  Cases_on ‘b’ >> gvs[]
  >- (qpat_assum ‘core_flow_state_typed _ _ _ _ (core_flow_true _ _) _ _’
        (strip_assume_tac o MATCH_MP core_flow_state_push_scope) >>
      qpat_x_assum ‘∀arm arm_flow inner out types. _’
        (qspecl_then [‘yes’,‘core_flow_true flow atom’,‘yes_ctx’,‘yes_exit’,‘local_types’] mp_tac) >>
      simp[] >> strip_tac >>
      irule core_flow_result_merge_left >>
      irule core_flow_result_pop_checked >>
      qpat_assum ‘core_flow_result_typed _ _ _ _ _ _ _ _’ (irule_at Any) >>
      simp[] >> metis_tac[]) >>
  drule core_flow_state_push_scope >> strip_tac >>
  qpat_x_assum ‘∀arm arm_flow inner out types. _’
    (qspecl_then [‘no’,‘flow’,‘no_ctx’,‘no_exit’,‘local_types’] mp_tac) >>
  simp[] >> strip_tac >>
  ‘core_flow_exit_shape ctx ctx flow left’ by
    (‘core_flow_shape ctx (core_flow_true flow atom)’ by simp[] >>
     ‘core_flow_exit_shape ctx ctx (core_flow_true flow atom) left’ suffices_by simp[] >>
     drule_all (Q.INST [‘stmts’ |-> ‘yes’] core_flow_project_checked_shape) >> simp[]) >>
  ‘core_flow_exit_shape ctx ctx flow right’ by
    (drule_all (Q.INST [‘stmts’ |-> ‘no’] core_flow_project_checked_shape) >> simp[]) >>
  irule core_flow_result_merge_right >>
  rpt conj_tac
  >- (qexists_tac ‘flow’ >> fs[core_flow_exit_shape_def])
  >- (qexists_tac ‘flow’ >> simp[]) >>
  irule core_flow_result_pop_checked >>
  qpat_assum ‘core_flow_result_typed _ _ _ _ _ _ _ _’ (irule_at Any) >>
  simp[] >> metis_tac[]
QED

Triviality core_flow_exit_state_project_jump:
  core_flow_exit_state env heap mid outer exit (st with scopes := core_flow_scope_view mid st.scopes) ∧
  core_flow_project ctx exit = SOME out ∧
  mid.bindings = added ++ ctx.bindings ∧ ctx.bindings = types ++ FLAT outer ∧
  ALL_DISTINCT (MAP FST mid.bindings) ∧ core_context_extends ctx mid ⇒
  core_flow_exit_state env heap ctx outer out (st with scopes := core_flow_scope_view ctx st.scopes)
Proof
  strip_tac >>
  drule_all core_flow_exit_state_project >> simp[core_flow_scope_view_compose]
QED

Theorem core_flow_result_project_jumps:
  core_flow_result_typed env boundary heap mid next outer exits r ∧
  mid.bindings = added ++ ctx.bindings ∧ ctx.bindings = types ++ FLAT outer ∧
  ALL_DISTINCT (MAP FST mid.bindings) ∧ core_context_extends ctx mid ∧
  core_flow_project ctx exits.flow_break = SOME breaks ∧
  core_flow_project ctx exits.flow_continue = SOME continues ⇒
  core_flow_result_typed env boundary heap ctx next outer
    (exits with <| flow_break := breaks; flow_continue := continues |>) r
Proof
  Cases_on ‘r.completion’ >> strip_tac >>
  gvs[core_flow_result_typed_def]
  >- (qexists_tac ‘more’ >> fs[core_context_extends_def]) >>
  ‘ctx.in_loop’ by fs[core_context_extends_def] >> simp[] >>
  irule core_flow_exit_state_project_jump >>
  qpat_assum ‘core_flow_exit_state _ _ _ _ _ _’ (irule_at Any) >>
  qexistsl_tac [‘types’,‘added’] >> simp[]
QED

Triviality core_flow_result_skip:
  core_flow_result_typed env boundary heap ctx mid outer head_exit r ∧ r.completion ≠ NormalCompletion ⇒
  core_flow_result_typed env boundary heap ctx next outer (head_exit with flow_normal := NONE) r
Proof
  Cases_on ‘r.completion’ >> simp[core_flow_result_typed_def]
QED

Theorem core_flow_result_sequence:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ core_flow_shape ctx flow ∧
  ALL_DISTINCT (MAP FST ctx.bindings) ∧
  check_core_stmts env ctx (stmt::rest) = SOME next ∧
  check_core_flow env creation ctx flow (stmt::rest) = SOME exits ∧
  (∀mid head_exit.
     check_core_stmts env ctx [stmt] = SOME mid ∧
     check_core_flow_stmt env creation ctx flow stmt = SOME head_exit ⇒
     core_flow_result_typed env boundary heap ctx mid outer head_exit (eval_stmt n env stmt st gas)) ∧
  (∀mid out later more witness st' gas'.
     check_core_stmts env mid rest = SOME next ∧
     check_core_flow env creation mid out rest = SOME later ∧
     core_flow_state_typed env more mid outer out witness st' ⇒
     core_flow_result_typed env boundary more mid next outer later (eval_block n env rest st' gas')) ⇒
  core_flow_result_typed env boundary heap ctx next outer exits (eval_block n env (stmt::rest) st gas)
Proof
  simp[Once check_core_stmts_cons, Once check_core_flow_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  qabbrev_tac ‘r = eval_stmt n env stmt st gas’ >>
  simp[eval_block_cons, block_next_def] >>
  rename1 ‘check_core_flow_stmt env creation ctx flow stmt = SOME head_exit’ >>
  rename1 ‘check_core_stmts env ctx [stmt] = SOME mid’ >>
  ‘core_flow_result_typed env boundary heap ctx mid outer head_exit r’ by simp[]
  >- (‘r.completion ≠ NormalCompletion’ by
        (strip_tac >> gvs[core_flow_result_typed_def, core_flow_exit_state_def]) >>
      Cases_on ‘r.completion’ >> fs[core_flow_result_typed_def] >>
      qexists_tac ‘more’ >> simp[]) >>
  Cases_on ‘r.completion = NormalCompletion’ >> simp[]
  >- (‘core_flow_exit_state env heap mid outer head_exit.flow_normal r.state’ by
        fs[core_flow_result_typed_def] >>
      qpat_x_assum ‘core_flow_exit_state _ _ _ _ _ _’
        (strip_assume_tac o PURE_REWRITE_RULE [core_flow_exit_state_def]) >> gvs[] >>
      rename1 ‘core_flow_state_typed env more mid outer out witness r.state’ >>
      qpat_x_assum ‘∀mid out later more witness st gas. _’
        (qspecl_then [‘mid’,‘out’,‘later’,‘more’,‘witness’,‘r.state’,‘r.unused_gas_evidence’] mp_tac) >>
      simp[] >> strip_tac >>
      drule_all core_flow_result_weaken_heap >> strip_tac >>
      drule check_core_stmt_extends >> strip_tac >>
      drule_all check_core_stmts_binding_prefix >> strip_tac >>
      ‘∃types. ctx.bindings = types ++ FLAT outer’ by
        fs[core_flow_state_typed_def, core_scope_frame_typed_def] >>
      ‘core_flow_exit_shape ctx mid flow head_exit’ by
        (drule_all (cj 2 check_core_flow_shape) >> simp[]) >>
      ‘core_flow_shape mid out’ by fs[core_flow_exit_shape_def] >>
      ‘core_flow_exit_shape mid next out later’ by
        (drule_all (cj 1 check_core_flow_shape) >> simp[]) >>
      drule_all sequence_projected_exits_shape >> strip_tac >>
      irule core_flow_result_merge_right >>
      rpt conj_tac
      >- (Cases_on ‘later.flow_normal’ >> simp[] >>
          qexists_tac ‘x’ >> simp[])
      >- (qexists_tac ‘flow’ >> fs[core_flow_exit_shape_def]) >>
      irule core_flow_result_project_jumps >>
      qpat_assum ‘core_flow_result_typed env boundary heap mid next outer later _’ (irule_at Any) >>
      map_every qexists_tac [‘types’,‘added’] >> simp[]) >>
  irule core_flow_result_merge_left >> metis_tac[core_flow_result_skip]
QED
