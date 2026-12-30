(* Preservation at the concrete adapter seam. No source refinement is assumed. *)
Theory solidityEVMBoundaryProps
Ancestors
  solidityEVMCall externalCall solidityCore solidityState
  vfmRunCall vfmTxParams vfmWfState vfmExecutionProp vfmExecution
  vfmStaticCalls vfmSameFrame vfmStepLength vfmStoragePredicates
  vfmAccountDeletion vfmDecreasesGas vfmContext
  vfmState vfmRunWithinFrame vfmAccountFrame
  While pair list combin arithmetic

Theorem stepping_preserves_well_formedness:
  ∀n x. wf_state (SND x) ⇒
    wf_state (SND (FUNPOW (step o SND) n x))
Proof
  Induct
  \\ simp[FUNPOW]
  \\ rpt strip_tac
  \\ first_x_assum irule
  \\ simp[step_preserves_wf_state]
QED

Theorem boundary_preserves_well_formedness:
  wf_state es ∧ execute_boundary instruction es = SOME (result, final) ⇒
  wf_state final
Proof
  strip_tac
  \\ ‘wf_state (SND (step es))’ by metis_tac[step_preserves_wf_state]
  \\ Cases_on ‘step es’
  \\ rename1 ‘(entry_result, entered)’
  \\ Cases_on ‘entry_result’
  \\ fs[execute_boundary_def]
  \\ Cases_on ‘LENGTH entered.contexts > LENGTH es.contexts’
  \\ fs[]
  \\ metis_tac[run_call_preserves_wf_state]
QED

(* Transaction parameters are invariant even on semantic aborts. This uses the
 * unconditional upstream single-step law, not stronger storage hypotheses.
 *)
Theorem subtree_preserves_transaction_parameters:
  run_call es = SOME (result, final) ⇒ final.txParams = es.txParams
Proof
  strip_tac
  \\ fs[run_call_def]
  \\ qsuff_tac
    ‘∀x y. OWHILE
      (λ(r, s). ISL r ∧ LENGTH s.contexts ≥ LENGTH es.contexts)
      (step o SND) x = SOME y ⇒
      (SND y).txParams = (SND x).txParams’
  >- (disch_then drule \\ simp[])
  \\ ho_match_mp_tac OWHILE_IND
  \\ rw[]
  \\ Cases_on ‘step (SND x)’
  \\ fs[]
  \\ metis_tac[step_preserves_txParams, pairTheory.SND]
QED

Theorem boundary_preserves_transaction_parameters:
  execute_boundary instruction es = SOME (result, final) ⇒
  final.txParams = es.txParams
Proof
  strip_tac
  \\ ‘(SND (step es)).txParams = es.txParams’ by
       simp[step_preserves_txParams]
  \\ Cases_on ‘step es’
  \\ rename1 ‘(entry_result, entered)’
  \\ Cases_on ‘entry_result’
  \\ fs[execute_boundary_def]
  \\ Cases_on ‘LENGTH entered.contexts > LENGTH es.contexts’
  \\ fs[]
  \\ metis_tac[subtree_preserves_transaction_parameters]
QED

(* Storage preservation applies to the entered subtree, with precisely the
 * upstream checkpoint assumptions. In particular, saved accounts need not
 * equal current accounts, but their differing slots must be covered by accesses.
 * CREATE may clear an unaccessed slot in a nonce-zero, code-empty account.
 *)
Theorem boundary_subtree_preserves_unaccessed_storage:
  positioned_at_boundary instruction es ∧
  step es = (INL (), entered) ∧
  LENGTH entered.contexts > LENGTH es.contexts ∧
  wf_state entered ∧ (FST (HD entered.contexts)).jumpDest = NONE ∧
  EVERY (λrb. storage_slot_preserved rb entered.rollback)
    (MAP SND (TAKE 2 entered.contexts)) ∧
  execute_boundary instruction es = SOME (result, final) ⇒
  ∀a k. ¬fIN (SK a k) final.rollback.accesses.storageKeys ⇒
    lookup_storage k (lookup_account a final.rollback.accounts).storage =
    lookup_storage k (lookup_account a entered.rollback.accounts).storage ∨
    lookup_storage k (lookup_account a final.rollback.accounts).storage = 0w ∧
    ¬account_already_created (lookup_account a entered.rollback.accounts)
Proof
  rpt strip_tac
  \\ ‘run_call entered = SOME (result, final)’ by
    (qpat_x_assum ‘execute_boundary instruction es = _’ mp_tac
     \\ asm_simp_tac (srw_ss()) [execute_boundary_def])
  \\ metis_tac[run_call_preserves_storage_outside_accessed_slots]
QED

Theorem static_create_preserves_original[local]:
  static_inv a t d l s ∧ step_create two s = (result, out) ⇒
  out.originalAccounts = s.originalAccounts
Proof
  strip_tac
  >> ‘s.contexts ≠ []’ by fs[static_inv_def]
  >> ‘same_frame_or_grow (step_create two)’ by simp[]
  >> pop_assum (mp_tac o REWRITE_RULE [same_frame_or_grow_def])
  >> disch_then drule >> simp[]
  >> strip_tac
  >- fs[same_frame_rel_def]
  >> ‘LENGTH s.contexts < LENGTH out.contexts’ by simp[]
  >> drule_all step_create_growth_effects >> strip_tac
  >> ‘static_inv a t d l out’ by
    metis_tac[guarded_op_preserves_static_inv, pairTheory.SND]
  >> fs[static_inv_def]
  >> Cases_on ‘out.contexts’ >> gvs[]
  >> PairCases_on ‘h’ >> gvs[]
QED

Theorem static_instruction_preserves_original[local]:
  static_inv a t d l s ⇒
  (SND (step_inst op s)).originalAccounts = s.originalAccounts
Proof
  strip_tac
  >> ‘s.contexts ≠ []’ by fs[static_inv_def]
  >> Cases_on ‘step_inst op s’
  >> Cases_on ‘is_call op’
  >- (Cases_on ‘op’
      >> gvs[is_call_def, step_inst_def]
      >> metis_tac[step_call_deletion_projections, static_create_preserves_original])
  >> imp_res_tac preserves_same_frame_step_inst_not_call
  >> fs[preserves_same_frame_def, same_frame_rel_def]
  >> metis_tac[same_frame_rel_def]
QED

Theorem static_step_inner_preserves_original[local]:
  static_inv a t d l s ⇒ (SND (step_inner s)).originalAccounts = s.originalAccounts
Proof
  strip_tac
  >> ‘s.contexts ≠ []’ by fs[static_inv_def]
  >> simp[step_inner_def, bind_def, get_current_context_def, return_def]
  >> Cases_on ‘FLOOKUP (FST (HD s.contexts)).msgParams.parsed
                        (FST (HD s.contexts)).pc’ >> simp[]
  >- (rw[] >> metis_tac[static_instruction_preserves_original])
  >> simp[ignore_bind_def, bind_def]
  >> Cases_on ‘step_inst x s’
  >> ‘r.originalAccounts = s.originalAccounts’ by
    metis_tac[static_instruction_preserves_original, pairTheory.SND]
  >> ‘static_inv a t d l r’ by
    metis_tac[step_inst_preserves_static_inv, pairTheory.SND]
  >> ‘r.contexts ≠ []’ by fs[static_inv_def]
  >> Cases_on ‘q’ >> simp[]
  >> Cases_on ‘inc_pc_or_jump x r’
  >> metis_tac[cp_inc_pc_or_jump, cp_def, pairTheory.SND]
QED

Theorem static_step_preserves_original[local]:
  static_inv a t d l s ⇒ (SND (step s)).originalAccounts = s.originalAccounts
Proof
  strip_tac
  >> ‘s.contexts ≠ []’ by fs[static_inv_def]
  >> simp[step_eq_handle_step_inner, handle_def]
  >> Cases_on ‘step_inner s’
  >> ‘r.originalAccounts = s.originalAccounts’ by
    metis_tac[static_step_inner_preserves_original, pairTheory.SND]
  >> Cases_on ‘q’ >> simp[]
  >> rename1 ‘step_inner s = (INR error,r)’
  >> ‘static_inv a t d l r’ by
    (irule inner_preserves_static_inv >> qexistsl_tac [‘INR error’, ‘s’] >>
     gvs[step_inner_def])
  >> ‘r.contexts ≠ []’ by fs[static_inv_def]
  >> Cases_on ‘handle_step error r’
  >> metis_tac[handle_step_deletion_projections, pairTheory.SND]
QED

Theorem static_run_tr_preserves_original[local]:
  ∀q s. static_inv a t d l s ⇒
       (SND (run_tr (q,s))).originalAccounts = s.originalAccounts
Proof
  recInduct run_tr_ind
  >> gen_tac >> gen_tac >> strip_tac >> strip_tac
  >> once_rewrite_tac[run_tr_def]
  >> reverse (Cases_on ‘r’) >- simp[]
  >> simp[]
  >> ‘(SND (step s)).originalAccounts = s.originalAccounts’ by
    metis_tac[static_step_preserves_original]
  >> ‘static_inv a t d l (SND (step s))’ by metis_tac[step_preserves_static_inv]
  >> Cases_on ‘step s’ >> Cases_on ‘q’ >> gvs[]
  >> once_rewrite_tac[run_tr_def] >> simp[]
QED

Theorem static_run_call_preserves_original:
  static_inv a t d l s ∧ LENGTH s.contexts = 1 ∧
  run_call s = SOME (result, out) ⇒ out.originalAccounts = s.originalAccounts
Proof
  strip_tac
  >> ‘run s = SOME (result,out)’ by metis_tac[run_call_eq_run_single_context]
  >> ‘static_inv a t d l (SND (step s))’ by metis_tac[step_preserves_static_inv]
  >> ‘(SND (step s)).originalAccounts = s.originalAccounts’ by
    metis_tac[static_step_preserves_original]
  >> fs[run_eq_tr]
  >> Cases_on ‘step s’ >> gvs[]
  >> Cases_on ‘run_tr (q,r)’ >> gvs[]
  >> drule static_run_tr_preserves_original
  >> disch_then (qspec_then ‘q’ mp_tac) >> simp[]
QED

Theorem external_result_projects_world[local]:
  external_call_result accounts original transient finished = SOME result ⇒
  (result.call_success ⇒
   FST finished = INR NONE ∧
   result.call_accounts = (SND finished).rollback.accounts ∧
   result.call_transient = (SND finished).rollback.tStorage ∧
   result.call_original = (SND finished).originalAccounts ∧
   result.call_to_delete = (SND finished).rollback.toDelete ∧
   ∃ctxt rb. (SND finished).contexts = [(ctxt, rb)] ∧ result.call_logs = ctxt.logs) ∧
  (¬result.call_success ⇒
   result.call_accounts = accounts ∧ result.call_transient = transient ∧
   result.call_original = original ∧ result.call_logs = [] ∧
   result.call_to_delete = [])
Proof
  Cases_on ‘finished’ >> simp[]
  >> rename1 ‘external_call_result _ _ _ (status,out) = _ ⇒ _’
  >> Cases_on ‘out.contexts’ >> simp[externalCallTheory.external_call_result_def]
  >> Cases_on ‘t’ >> simp[externalCallTheory.external_call_result_def]
  >> PairCases_on ‘h’ >> simp[externalCallTheory.external_call_result_def]
  >> Cases_on ‘status’ >> simp[]
  >> Cases_on ‘y’ >> simp[]
  >> rpt (BasicProvers.TOP_CASE_TAC >> gvs[])
  >> rw[externalCallTheory.call_outcome_accessors, externalCallTheory.call_outcome_accfupds]
  >> RULE_ASSUM_TAC (CONV_RULE EVAL) >> EVAL_TAC >> fs[]
QED

Theorem static_adapter_preserves_world[local]:
  s.contexts = [(ctxt, rb)] ∧ ctxt.msgParams.static ∧
  (∀a. ctxt.msgParams.outputTo ≠ Code a) ∧ ctxt.logs = [] ∧
  s.rollback.accounts = w.accounts ∧ s.rollback.tStorage = w.transient ∧
  s.rollback.toDelete = [] ∧ s.originalAccounts = w.original ∧
  (if fIN target precompile_addresses then
     external_call_result w.accounts w.original w.transient
       (dispatch_precompiles target s)
   else case run_call s of
     SOME out => external_call_result w.accounts w.original w.transient out
   | NONE => NONE) = SOME result ∧ result.call_success ⇒
  result.call_accounts = w.accounts ∧
  result.call_transient = w.transient ∧
  result.call_original = w.original ∧
  result.call_logs = [] ∧ result.call_to_delete = []
Proof
  strip_tac
  >> Cases_on ‘fIN target precompile_addresses’ >> fs[]
  >- (Cases_on ‘dispatch_precompiles target s : unit execution_result’
      >> drule external_result_projects_world >> simp[] >> strip_tac
      >> ‘cp (dispatch_precompiles target : unit execution)’ by simp[]
      >> pop_assum (mp_tac o REWRITE_RULE [cp_def])
      >> disch_then (qspecl_then [‘s’, ‘q’, ‘r’] mp_tac) >> gvs[])
  >> Cases_on ‘run_call s’ >> gvs[]
  >> PairCases_on ‘x’ >> fs[]
  >> drule external_result_projects_world >> simp[] >> strip_tac >> gvs[]
  >> ‘LENGTH s.contexts = 1’ by simp[]
  >> ‘run s = SOME (INR NONE,x1)’ by
    metis_tac[run_call_eq_run_single_context]
  >> drule_all run_static_preserves >> simp[]
  >> ‘static_inv w.accounts w.transient [] [] s’ by
    simp[static_inv_def, listTheory.FRONT_DEF]
  >> drule_all static_run_call_preserves_original >> simp[]
QED

Theorem concrete_source_call_admitted:
  concrete_source_call fr w (CallRequest kind target data value (SOME limit)) = SOME result ∧
  ((kind = ExternalStaticCall ∨ fr.static_context) ⇒
   kind = ExternalDelegateCall ∨ value = 0) ⇒
  source_call_admitted kind fr w result
Proof
  strip_tac
  >> rewrite_tac[source_call_admitted_def]
  >> disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
  >> Cases_on ‘kind = ExternalDelegateCall’
  >- (gvs[concrete_source_call_def, externalCallTheory.run_delegate_call_def]
      >> irule static_adapter_preserves_world
      >> simp[]
      >> qabbrev_tac ‘s0 = delegate_call_state fr.self_address fr.sender_address
              fr.call_value target data T limit w.accounts w.original w.transient
              fr.tx_params’
      >> qexistsl_tac [‘FST (HD s0.contexts)’, ‘SND (HD s0.contexts)’, ‘s0’, ‘target’]
      >> simp[]
      >> simp[Abbr ‘s0’, externalCallTheory.delegate_call_state_def,
              initial_context_def, initial_msg_params_def, empty_return_destination_def])
  >> ‘value = 0’ by metis_tac[]
  >> gvs[concrete_source_call_def, externalCallTheory.run_external_call_def]
  >> irule static_adapter_preserves_world
  >> simp[]
  >> qabbrev_tac ‘s0 = external_call_state fr.self_address target data 0 T limit
             w.accounts w.original w.transient fr.tx_params’
  >> qexistsl_tac [‘FST (HD s0.contexts)’, ‘SND (HD s0.contexts)’, ‘s0’, ‘target’]
  >> simp[]
  >> simp[Abbr ‘s0’, externalCallTheory.external_call_state_def,
          initial_context_def, initial_msg_params_def, empty_return_destination_def,
          transfer_value_def]
QED

Theorem select_source_call_agrees:
  concrete_source_call fr w (CallRequest kind target data value (SOME limit)) = SOME result ∧
  ((kind = ExternalStaticCall ∨ fr.static_context) ⇒
   kind = ExternalDelegateCall ∨ value = 0) ⇒
  select_source_call kind target data value limit fr w (SOME (result::rest)) sites =
    INL (result,SOME rest,
      <| request := CallRequest kind target data value (SOME limit); caller := fr;
         caller_world := w; outcome := result |> :: sites)
Proof
  strip_tac
  >> drule_all concrete_source_call_admitted
  >> simp[select_source_call_def]
QED

Triviality create_frame_result:
  run_create_frame caller addr initcode value limit acc orig trans tx = SOME r ⇒
  (r.create_address = SOME addr ∧ r.create_return = []) ∨
  (r.create_address = NONE ∧ r.create_accounts = acc ∧
   r.create_original = orig ∧ r.create_transient = trans ∧
   r.create_logs = [] ∧ r.create_to_delete = [])
Proof
  rw[run_create_frame_def, AllCaseEqs()] >>
  PairCases_on ‘outcome’ >>
  gvs[create_call_result_def, AllCaseEqs()] >>
  rw[] >> gvs[]
QED

Theorem create_prelude_address:
  create_prelude caller salt initcode value acc = SOME (INR (addr,acc1)) ⇒
  addressed_create_request caller acc1 (CreateRequest initcode value limit salt) = SOME addr
Proof
  Cases_on ‘salt’ >>
  simp[create_prelude_def, LET_THM] >>
  rpt (COND_CASES_TAC >> simp[addressed_create_request_def, increment_nonce_lookup]) >>
  strip_tac >> gvs[increment_nonce_lookup]
QED

Theorem select_source_create_replay:
  select_source_create salt initcode value limit fr w (SOME tape) hist =
    INL (addr,data,out,left,hist') ⇒
  (∃rest prefix. left = SOME rest ∧ hist' = prefix ++ hist) ∧
  (EVERY (λsite. concrete_source_call site.caller site.caller_world site.request =
                SOME site.outcome) hist' ⇒
   ∀fr' hist0. fr'.self_address = fr.self_address ∧ fr'.tx_params = fr.tx_params ⇒
     select_source_create salt initcode value limit fr' w NONE hist0 =
       INL (addr,data,out,NONE,hist0))
Proof
  Cases_on ‘create_prelude fr.self_address salt initcode value w.accounts’ >>
  simp[select_source_create_def] >>
  rename1 ‘_ = SOME prelude’ >> Cases_on ‘prelude’
  >- (simp[run_create_call_def, source_world_component_equality] >> metis_tac[]) >>
  rename1 ‘SOME (INR reached)’ >> PairCases_on ‘reached’ >>
  Cases_on ‘tape’ >> simp[run_create_call_def] >>
  strip_tac >> gvs[] >>
  ‘addressed_create_request fr.self_address reached1
      (CreateRequest initcode value (SOME limit) salt) = SOME reached0’
    by (drule create_prelude_address >> simp[]) >>
  simp[concrete_source_call_def] >>
  Cases_on ‘run_create_frame fr.self_address reached0 initcode value limit
              reached1 w.original w.transient fr.tx_params’ >>
  simp[] >> strip_tac >>
  drule create_frame_result >> strip_tac >>
  gvs[create_result_outcome_def, source_call_world_def,
      source_world_component_equality]
QED

Theorem concrete_source_call_failed_world:
  concrete_source_call fr w request = SOME result ∧ ¬result.call_success ⇒
  result.call_accounts = w.accounts ∧ result.call_transient = w.transient ∧
  result.call_original = w.original ∧ result.call_logs = [] ∧
  result.call_to_delete = []
Proof
  Cases_on ‘request’
  >- (simp[concrete_source_call_def] >>
      CASE_TAC >> simp[] >>
      rw[run_external_call_def, run_delegate_call_def, CaseEq "bool",
         CaseEq "option", call_outcome_accessors] >>
      FIRST [drule external_result_projects_world >> simp[],
             RULE_ASSUM_TAC (CONV_RULE EVAL) >> EVAL_TAC >> fs[]]) >>
  simp[concrete_source_call_def] >>
  CASE_TAC >> simp[] >> CASE_TAC >> simp[] >>
  rw[AllCaseEqs(), create_result_outcome_def] >>
  drule create_frame_result >> gvs[]
QED

Theorem static_call_code_preserves_world:
  run_call_code self value target data T limit w.accounts w.original
    w.transient tx = SOME result ⇒
  result.call_accounts = w.accounts ∧ result.call_transient = w.transient ∧
  result.call_original = w.original ∧ result.call_logs = [] ∧ result.call_to_delete = []
Proof
  rewrite_tac[externalCallTheory.run_call_code_def] >> IF_CASES_TAC
  >- (simp[] >> strip_tac >> gvs[]) >>
  strip_tac >>
  qabbrev_tac `caller : source_frame =
    <| self_address := self; code_address := target; sender_address := self;
       call_value := value; call_data := data; static_context := T; tx_params := tx |>` >>
  `concrete_source_call caller w
     (CallRequest ExternalDelegateCall target data 0
        (SOME (limit + (if value = 0 then 0 else call_stipend)))) = SOME result` by
    (simp[Abbr `caller`, concrete_source_call_def] >> gvs[]) >>
  Cases_on `result.call_success`
  >- (drule concrete_source_call_admitted >>
      simp[source_call_admitted_def, Abbr `caller`]) >>
  metis_tac[concrete_source_call_failed_world]
QED

(* A return can restore a saved account. A code deposit at a requires
   a positive nonce, and a frame pushed by this step returns to memory. *)
Triviality terminal_step_preserves_created_account:
  wf_state es ∧ step es = (INR NONE, final) ∧
  account_already_created (lookup_account a es.rollback.accounts) ∧
  ((FST (HD es.contexts)).msgParams.outputTo = Code a ⇒
    0 < (lookup_account a es.rollback.accounts).nonce) ∧
  (2 ≤ LENGTH es.contexts ⇒
    account_already_created (lookup_account a (SND (HD es.contexts)).accounts)) ⇒
  account_already_created (lookup_account a final.rollback.accounts)
Proof
  strip_tac >>
  ‘es.contexts ≠ []’ by fs[wf_state_def] >>
  qpat_x_assum ‘step _ = _’ mp_tac >>
  simp[step_eq_handle_step_inner, handle_def] >>
  Cases_on ‘step_inner es’ >> rename1 ‘step_inner es = (status,mid)’ >>
  Cases_on ‘status’ >> simp[] >>
  rename1 ‘step_inner es = (INR e, mid)’ >> strip_tac >>
  ‘same_frame_or_grow step_inner’ by simp[] >>
  ‘LENGTH es.contexts ≤ LENGTH mid.contexts’ by
    (drule_all same_frame_or_grow_length >> simp[]) >>
  ‘mid.contexts ≠ []’ by (strip_tac >> gvs[]) >>
  ‘(lookup_account a es.rollback.accounts).nonce ≤
   (lookup_account a mid.rollback.accounts).nonce ∧
   (lookup_account a mid.rollback.accounts).code =
   (lookup_account a es.rollback.accounts).code’ by
    (irule (SRULE [] step_inner_nonce_code) >> simp[] >>
     qexists_tac ‘INR e’ >> fs[step_inner_def]) >>
  rewrite_tac[account_already_created_def, DE_MORGAN_THM] >>
  irule handle_step_protected_account >>
  qexistsl_tac [‘e’, ‘INR NONE’, ‘mid’] >>
  simp[] >>
  Cases_on ‘LENGTH mid.contexts = LENGTH es.contexts’
  >- (drule_all same_frame_or_grow_eq_length >>
      simp[same_frame_rel_def] >> strip_tac >>
      gvs[account_already_created_def] >> metis_tac[LESS_LESS_EQ_TRANS]) >>
  fs[step_inner_def] >>
  ‘LENGTH es.contexts < LENGTH mid.contexts’ by decide_tac >>
  drule_at (Pat ‘bind _ _ _ = _’) step_inner_inr_grow_protected_head >>
  disch_then (qspec_then ‘a’ mp_tac) >>
  fs[account_already_created_def] >> rw[] >> fs[] >> decide_tac
QED

(* The outermost frame keeps its return destination across nested calls. *)
Triviality step_preserves_root_destination:
  wf_state es ∧ step es = (r,final) ⇒
  (FST (LAST final.contexts)).msgParams.outputTo =
  (FST (LAST es.contexts)).msgParams.outputTo
Proof
  strip_tac >>
  ‘es.contexts ≠ []’ by fs[wf_state_def] >>
  ‘final.contexts ≠ []’ by metis_tac[step_preserves_nonempty_contexts, SND] >>
  Cases_on ‘LENGTH es.contexts = 1’
  >- (Cases_on ‘LENGTH final.contexts = 1’
      >- (‘outputTo_consistent es’ by
            metis_tac[wf_state_def, outputTo_consistent_stack_imp_consistent] >>
          drule step_same_frame >> simp[same_frame_rel_def] >>
          strip_tac >> gvs[LENGTH_EQ_NUM_compute]) >>
      ‘LENGTH es.contexts < LENGTH final.contexts’ by
        (‘0 < LENGTH final.contexts’ by simp[LENGTH_NON_NIL] >> decide_tac) >>
      drule_all step_push_foreign >>
      strip_tac >> gvs[LENGTH_EQ_NUM_compute]) >>
  ‘1 < LENGTH es.contexts’ by
    (‘0 < LENGTH es.contexts’ by simp[LENGTH_NON_NIL] >> decide_tac) >>
  drule_at (Pat ‘step _ = _’) step_outer_msgParams >>
  disch_then (qspec_then ‘1’ mp_tac) >> simp[] >> strip_tac >>
  qpat_x_assum ‘DROP _ _ = _’
    (mp_tac o AP_TERM “HD : message_parameters list -> message_parameters”) >>
  simp[HD_DROP, EL_MAP, LAST_EL, PRE_SUB1]
QED

(* At depth one the saved rollbacks and creation certificates are needed
   only above the root. The deletion invariant covers continuing steps. *)
Triviality run_call_preserves_original_and_created:
  wf_state es ∧ LENGTH es.contexts = 1 ∧
  (FST (HD es.contexts)).msgParams.outputTo ≠ Code a ∧
  ¬MEM a es.rollback.toDelete ∧
  ¬account_empty (lookup_account a es.originalAccounts) ∧
  account_already_created (lookup_account a es.rollback.accounts) ∧
  run_call es = SOME (INR NONE, final) ⇒
  lookup_account a final.originalAccounts = lookup_account a es.originalAccounts ∧
  account_already_created (lookup_account a final.rollback.accounts)
Proof
  strip_tac >>
  mp_tac (Q.INST [‘s’ |-> ‘es’, ‘a’ |-> ‘a’] deletion_run_inv_initial) >>
  simp[GSYM account_already_created_def] >> strip_tac >>
  fs[run_call_def] >>
  ‘(λp. (FST p = (INR NONE : unit + exception option) ⇒
      lookup_account a (SND p).originalAccounts = lookup_account a es.originalAccounts ∧
      account_already_created (lookup_account a (SND p).rollback.accounts)) ∧
    (ISL (FST p) ⇒
       wf_state (SND p) ∧ 1 ≤ LENGTH (SND p).contexts ∧
       (FST (LAST (SND p).contexts)).msgParams.outputTo ≠ Code a ∧
       ((lookup_account a (SND p).rollback.accounts).nonce ≠ 0 ∨
        ¬NULL (lookup_account a (SND p).rollback.accounts).code) ∧
       lookup_account a (SND p).originalAccounts = lookup_account a es.originalAccounts ∧
       ¬MEM a (SND p).rollback.toDelete ∧
       (∀i. i < LENGTH (SND p).contexts - 1 ⇒
          ¬MEM a (SND (EL i (SND p).contexts)).toDelete) ∧
       (∀i. i < LENGTH (SND p).contexts - 1 ⇒
          (lookup_account a (SND (EL i (SND p).contexts)).accounts).nonce ≠ 0 ∨
          ¬NULL (lookup_account a (SND (EL i (SND p).contexts)).accounts).code) ∧
       (∀i. i < LENGTH (SND p).contexts - 1 ∧
            (FST (EL i (SND p).contexts)).msgParams.outputTo = Code a ⇒
          0 < (lookup_account a (SND p).rollback.accounts).nonce ∧
          ∀j. j < i ⇒
            0 < (lookup_account a (SND (EL j (SND p).contexts)).accounts).nonce)))
    (INR NONE, final)’ suffices_by simp[] >>
  irule (MP_CANON OWHILE_INV_IND) >>
  goal_assum $ drule_at Any >>
  simp[account_already_created_def] >> conj_tac
  >- (Cases_on ‘es.contexts’ >> gvs[]) >>
  rpt gen_tac >> pairarg_tac >> simp[] >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  rename1 ‘LENGTH current.contexts ≥ 1’ >>
  qpat_x_assum ‘ISL _ ⇒ _’ mp_tac >> simp[] >> strip_tac >>
  Cases_on ‘step current’ >> rename1 ‘step current = (status,next)’ >>
  Cases_on ‘status’ >> simp[]
  >- (‘wf_state next’ by metis_tac[step_preserves_wf_state, SND] >>
      ‘1 ≤ LENGTH next.contexts’ by (Cases_on ‘next.contexts’ >> fs[wf_state_def]) >>
      ‘(FST (LAST next.contexts)).msgParams.outputTo ≠ Code a’ by
        (drule_all step_preserves_root_destination >> simp[]) >>
      mp_tac (Q.INST [‘s’ |-> ‘current’, ‘t’ |-> ‘next’, ‘n’ |-> ‘1’,
                      ‘a’ |-> ‘a’, ‘original’ |-> ‘lookup_account a es.originalAccounts’]
                step_deletion_continuing_inv) >> simp[] >> metis_tac[]) >>
  strip_tac >>
  ‘current.contexts ≠ []’ by fs[wf_state_def] >>
  conj_tac
  >- (drule_at (Pat ‘step _ = _’) step_protected_original >>
      disch_then (qspec_then ‘a’ mp_tac) >> simp[]) >>
  ‘account_already_created (lookup_account a next.rollback.accounts)’
    suffices_by simp[account_already_created_def] >>
  irule terminal_step_preserves_created_account >>
  qexists_tac ‘current’ >> simp[account_already_created_def] >>
  reverse conj_tac >> strip_tac
  >- (Cases_on ‘LENGTH current.contexts = 1’
      >- (Cases_on ‘current.contexts’ >> gvs[]) >>
      irule (Q.INST [‘n’ |-> ‘1’] deletion_head_creation_certificate) >>
      simp[] >> metis_tac[]) >>
  qpat_x_assum ‘∀i. _ ⇒ (lookup_account _ _).nonce = 0 ⇒ _’
    (qspec_then ‘0’ mp_tac) >> simp[EL] >> decide_tac
QED

Triviality successful_adapter_preserves_account:
  wf_state es ∧ LENGTH es.contexts = 1 ∧
  (FST (HD es.contexts)).msgParams.outputTo ≠ Code a ∧
  es.rollback.toDelete = [] ∧
  ¬account_empty (lookup_account a es.originalAccounts) ∧
  account_already_created (lookup_account a es.rollback.accounts) ∧
  (if fIN target precompile_addresses then
     external_call_result accounts original transient (dispatch_precompiles target es)
   else case run_call es of
     SOME finished => external_call_result accounts original transient finished
   | NONE => NONE) = SOME out ∧ out.call_success ⇒
  ¬MEM a out.call_to_delete ∧ wf_accounts out.call_accounts ∧
  lookup_account a out.call_original = lookup_account a es.originalAccounts ∧
  account_already_created (lookup_account a out.call_accounts)
Proof
  strip_tac >> Cases_on ‘fIN target precompile_addresses’ >> fs[]
  >- (Cases_on ‘dispatch_precompiles target es : unit execution_result’ >>
      drule external_result_projects_world >> simp[] >> strip_tac >>
      rename1 ‘dispatch_precompiles target es = (status,final)’ >>
      ‘cp (dispatch_precompiles target : unit execution)’ by simp[] >>
      pop_assum (mp_tac o REWRITE_RULE [cp_def]) >>
      disch_then (qspecl_then [‘es’, ‘status’, ‘final’] mp_tac) >>
      gvs[wf_state_def, all_accounts_def]) >>
  Cases_on ‘run_call es’ >> gvs[] >>
  rename1 ‘run_call es = SOME finished’ >> PairCases_on ‘finished’ >> fs[] >>
  drule external_result_projects_world >> simp[] >> strip_tac >> gvs[] >>
  drule_all run_call_preserves_wf_state >> simp[wf_state_def, all_accounts_def] >>
  strip_tac >>
  drule_at (Pat ‘run_call _ = _’) run_call_preserves_original_and_created >>
  disch_then (qspec_then ‘a’ mp_tac) >> simp[] >>
  strip_tac >>
  drule_at (Pat ‘run_call _ = _’) run_call_to_delete >>
  disch_then (qspec_then ‘a’ mp_tac) >>
  fs[account_already_created_def] >> metis_tac[]
QED

Theorem concrete_source_call_keeps_account:
  concrete_source_call fr w (CallRequest kind target data value (SOME limit)) = SOME out ∧
  wf_accounts w.accounts ∧
  ¬account_empty (lookup_account a w.original) ∧
  account_already_created (lookup_account a w.accounts) ⇒
  ¬MEM a out.call_to_delete ∧
  wf_accounts (source_call_world w out).accounts ∧
  ¬account_empty (lookup_account a (source_call_world w out).original) ∧
  account_already_created (lookup_account a (source_call_world w out).accounts)
Proof
  strip_tac >> Cases_on ‘out.call_success’
  >- (simp[source_call_world_def] >>
      Cases_on ‘kind = ExternalDelegateCall’
      >- (gvs[concrete_source_call_def, run_delegate_call_def] >>
          drule_at (Pat ‘_ = SOME out’) successful_adapter_preserves_account >>
          disch_then (qspec_then ‘a’ mp_tac) >>
          simp[delegate_call_state_def, initial_context_def, initial_msg_params_def,
               empty_return_destination_def, wf_context_def, wf_state_def,
               all_accounts_def, stack_room_ok_def, gas_stack_ok_def,
               outputTo_consistent_stack_def, outputTo_consistent_ctx_def]) >>
      qpat_x_assum ‘concrete_source_call _ _ _ = _’ mp_tac >>
      simp[concrete_source_call_def, run_external_call_def] >>
      IF_CASES_TAC >- (strip_tac >> gvs[call_outcome_accessors]) >>
      IF_CASES_TAC >> simp[] >> strip_tac >>
      drule_at (Pat ‘_ = SOME out’) successful_adapter_preserves_account >>
      disch_then (qspec_then ‘a’ mp_tac) >>
      simp[external_call_state_def, initial_context_def, initial_msg_params_def,
           empty_return_destination_def, wf_context_def, wf_state_def,
           all_accounts_def, stack_room_ok_def, gas_stack_ok_def,
           outputTo_consistent_stack_def, outputTo_consistent_ctx_def,
           transfer_value_preserves_code, transfer_value_preserves_nonce,
           account_already_created_def] >>
      fs[account_already_created_def]) >>
  drule_all concrete_source_call_failed_world >> simp[source_call_world_def]
QED

Theorem select_source_call_replay:
  select_source_call kind target data value limit fr w (SOME tape) hist =
    INL (r,left,hist') ⇒
  (∃rest site. left = SOME rest ∧ hist' = site::hist) ∧
  (EVERY (λsite. concrete_source_call site.caller site.caller_world site.request =
                SOME site.outcome) hist' ⇒
   (∀fr' hist0.
      concrete_source_call fr' w (CallRequest kind target data value (SOME limit)) =
      concrete_source_call fr w (CallRequest kind target data value (SOME limit)) ⇒
      select_source_call kind target data value limit fr' w NONE hist0 =
        INL (r,NONE,hist0)) ∧
   (¬r.call_success ⇒
    r.call_accounts = w.accounts ∧ r.call_transient = w.transient ∧
    r.call_original = w.original ∧ r.call_logs = [] ∧ r.call_to_delete = []))
Proof
  Cases_on `tape` >> simp[select_source_call_def] >>
  rename1 `source_call_admitted kind fr w head` >>
  Cases_on `source_call_admitted kind fr w head` >> gvs[] >>
  rw[] >>
  metis_tac[concrete_source_call_failed_world]
QED

Theorem select_source_call_static:
  select_source_call kind target data value limit fr w outcomes sites =
    INL (r,rest,sites') ∧
  (kind = ExternalStaticCall ∨ fr.static_context) ∧
  (kind = ExternalDelegateCall ∨ value = 0) ⇒
  source_call_world w r = w ∧
  ((r.call_success ∨ rest = NONE) ⇒
   r.call_accounts = w.accounts ∧ r.call_transient = w.transient ∧
   r.call_original = w.original ∧ r.call_logs = [] ∧ r.call_to_delete = [])
Proof
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  Cases_on `outcomes`
  >- (gvs[select_source_call_def, AllCaseEqs()] >>
      drule concrete_source_call_admitted >> simp[] >> strip_tac >>
      Cases_on `r.call_success` >>
      gvs[source_call_admitted_def, source_call_world_def, source_world_component_equality] >>
      drule_all concrete_source_call_failed_world >>
      simp[source_call_world_def]) >>
  rename1 `SOME tape` >> Cases_on `tape` >>
  gvs[select_source_call_def, AllCaseEqs()] >>
  rename1 `source_call_admitted _ fr w answer` >>
  `source_call_world w answer = w` by metis_tac[source_call_static_world] >>
  gvs[source_call_admitted_def]
QED
