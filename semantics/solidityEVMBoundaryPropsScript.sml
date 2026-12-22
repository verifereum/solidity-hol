(* Preservation at the concrete adapter seam. No source refinement is assumed. *)
Theory solidityEVMBoundaryProps
Ancestors
  solidityEVMCall externalCall solidityCore solidityState
  vfmRunCall vfmTxParams vfmWfState vfmExecutionProp vfmExecution
  vfmStaticCalls vfmSameFrame vfmStepLength vfmStoragePredicates
  vfmAccountDeletion vfmDecreasesGas vfmContext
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
