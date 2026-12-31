Theory solidityFlowUpdate
Ancestors
  solidityCore solidityCoreFlow solidityCoreSafety solidityCoreWf solidityEvaluator solidityFlowSafety solidityFlowShape
  solidityMemory solidityMemorySafety solidityScalar solidityScalarControl solidityState solidityTypeSafety

Triviality core_flow_value_lookup_update:
  ALOOKUP (core_flow_set_value x value flow).values y =
    if x = y then SOME value else ALOOKUP flow.values y
Proof
  simp[core_flow_set_value_def, flow_forget_lookup]
QED

Triviality core_scope_binding_define_lookup:
  lookup_binding y (define_binding x ty v st).scopes =
    if x = y then SOME <|binding_type := ty; binding_value := v|>
    else lookup_binding y st.scopes
Proof
  Cases_on ‘st.scopes’ >> Cases_on ‘x = y’ >>
  simp[define_binding_def, bind_local_def, lookup_binding_def, ast_key_injective,
       finite_mapTheory.FLOOKUP_UPDATE, finite_mapTheory.FLOOKUP_EMPTY]
QED

Theorem core_flow_state_define:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ ALOOKUP ctx.bindings x = NONE ∧
  core_runtime_value_type env heap ty v ∧
  core_flow_value_typed env heap st.frame.self_address flow ghost fact v ⇒
  core_flow_state_typed env heap (bind_core_id x ty ctx) outer
    (core_flow_set_value x fact flow) ghost (define_binding x ty v st)
Proof
  strip_tac >> fs[core_flow_state_typed_def] >>
  ‘core_scope_frame_typed (core_runtime_value_type env heap) (bind_core_id x ty ctx) outer
    (define_binding x ty v st)’ by simp[core_scope_frame_define] >>
  ‘core_flow_witness_typed env heap (core_flow_set_value x fact flow) ghost’ by
    fs[core_flow_witness_typed_def, core_flow_set_value_def] >>
  ‘∀f w. core_flow_value_typed env heap st.frame.self_address (core_flow_set_value x fact flow)
       ghost f w ⇔ core_flow_value_typed env heap st.frame.self_address flow ghost f w’ by
    (rpt gen_tac >> irule (CONJUNCT1 core_flow_value_same_shells) >> simp[core_flow_set_value_def]) >>
  ‘(core_flow_set_value x fact flow).captured = flow.captured’ by simp[core_flow_set_value_def] >>
  ‘(define_binding x ty v st).frame = st.frame ∧ (define_binding x ty v st).targets = st.targets’ by
    simp[define_binding_def] >>
  ‘core_heap_typed env heap (define_binding x ty v st)’ by simp[define_binding_def] >>
  simp[bind_core_id_def, core_scope_binding_define_lookup, core_flow_value_lookup_update] >> rpt conj_tac
  >- (gen_tac >> rename1 ‘ALOOKUP flow.values y’ >> Cases_on ‘x = y’ >> gvs[])
  >- (rpt strip_tac >> rename1 ‘ALOOKUP ctx.bindings y’ >>
      Cases_on ‘x = y’ >> gvs[] >>
      first_x_assum drule >> strip_tac >> simp[] >> metis_tac[]) >>
  rpt strip_tac >>
  qpat_x_assum ‘∀t ty. ALOOKUP ctx.targets t = SOME ty ⇒ _’ drule >>
  Cases_on ‘ALOOKUP flow.captured t’ >> simp[] >>
  rename1 ‘ALOOKUP flow.captured t = SOME cap’ >> Cases_on ‘cap’ >>
  simp[] >> rpt strip_tac >> gvs[] >> Cases_on ‘x = a’ >> gvs[]
QED

Triviality core_flow_value_fresh_call_success:
  (∀env heap self flow ghost fact v live x success.
     ¬live x ∧ core_flow_anchored flow.shells live fact ⇒
     (core_flow_value_typed env heap self flow
        (ghost with call_success := (x =+ success) ghost.call_success) fact v ⇔
      core_flow_value_typed env heap self flow ghost fact v)) ∧
  (∀env heap self flow ghost facts vs live x success.
     ¬live x ∧ core_flow_anchored_values flow.shells live facts ⇒
     (core_flow_values_typed env heap self flow
        (ghost with call_success := (x =+ success) ghost.call_success) facts vs ⇔
      core_flow_values_typed env heap self flow ghost facts vs))
Proof
  ho_match_mp_tac core_flow_value_typed_ind >>
  rw[core_flow_value_typed_def, core_flow_anchored_def, combinTheory.APPLY_UPDATE_THM] >>
  metis_tac[]
QED

Theorem core_flow_state_fresh_call_success:
  core_flow_shape ctx flow ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  ¬core_flow_live ctx x ⇒
  core_flow_state_typed env heap ctx outer flow
    (ghost with call_success := (x =+ success) ghost.call_success) st
Proof
  strip_tac >>
  ‘∀y. MEM y flow.succeeded ⇒ x ≠ y’ by
    (fs[core_flow_shape_def, listTheory.EVERY_MEM] >> metis_tac[]) >>
  fs[core_flow_state_typed_def, core_flow_witness_typed_def, listTheory.EVERY_MEM,
     combinTheory.APPLY_UPDATE_THM] >>
  conj_tac
  >- (rpt strip_tac >> first_x_assum drule >> strip_tac >> simp[] >>
      irule (iffRL (cj 1 core_flow_value_fresh_call_success)) >> simp[] >>
      qexists_tac ‘core_flow_live ctx’ >> fs[core_flow_shape_def] >> metis_tac[]) >>
  rpt strip_tac >>
  qpat_assum ‘∀t ty. ALOOKUP ctx.targets t = SOME ty ⇒ _’ (drule_then mp_tac) >>
  Cases_on ‘ALOOKUP flow.captured t’ >> simp[] >>
  rename1 ‘ALOOKUP flow.captured t = SOME cap’ >> Cases_on ‘cap’ >> simp[] >>
  rename1 ‘ALOOKUP flow.captured t = SOME (CoreValueTarget fact)’ >>
  qpat_assum ‘core_flow_shape _ _’
    (mp_tac o Q.SPECL [‘t’,‘CoreValueTarget fact’] o cj 7 o REWRITE_RULE [core_flow_shape_def]) >>
  Cases_on ‘fact’ >> simp[core_flow_value_typed_def]
QED

Theorem core_heap_typed_targets_update[simp]:
  core_heap_typed env heap (st with targets := targets) ⇔ core_heap_typed env heap st
Proof
  simp[core_heap_typed_def, core_heap_header_def, core_heap_allocation_typed_def,
       core_heap_word_typed_def, solidityMemoryTheory.read_memory_word_def,
       solidityMemoryTheory.memory_load_def, solidityMemoryTheory.memory_read_def]
QED

Triviality core_flow_value_add_shell:
  (∀env heap self flow ghost fact v x shell p ty.
     ALOOKUP flow.shells x = NONE ∧ core_flow_value_typed env heap self flow ghost fact v ⇒
     core_flow_value_typed env heap self
       (flow with shells := (x,shell)::core_flow_forget x flow.shells)
       (ghost with shell_locations := (x =+ (p,ty)) ghost.shell_locations) fact v) ∧
  (∀env heap self flow ghost facts vs x shell p ty.
     ALOOKUP flow.shells x = NONE ∧ core_flow_values_typed env heap self flow ghost facts vs ⇒
     core_flow_values_typed env heap self
       (flow with shells := (x,shell)::core_flow_forget x flow.shells)
       (ghost with shell_locations := (x =+ (p,ty)) ghost.shell_locations) facts vs)
Proof
  ho_match_mp_tac core_flow_value_typed_ind >>
  simp[core_flow_value_typed_def, combinTheory.APPLY_UPDATE_THM] >>
  rw[] >> gvs[] >> metis_tac[]
QED

Theorem core_flow_state_add_shell:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  ALOOKUP flow.shells x = NONE ∧ core_shell_state_typed env heap p ty shell ⇒
  core_flow_state_typed env heap ctx outer
    (flow with shells := (x,shell)::core_flow_forget x flow.shells)
    (ghost with shell_locations := (x =+ (p,ty)) ghost.shell_locations) st
Proof
  strip_tac >>
  ‘core_flow_witness_typed env heap
     (flow with shells := (x,shell)::core_flow_forget x flow.shells)
     (ghost with shell_locations := (x =+ (p,ty)) ghost.shell_locations)’ by
    (fs[core_flow_state_typed_def, core_flow_witness_typed_def] >>
     rw[combinTheory.APPLY_UPDATE_THM] >> metis_tac[]) >>
  fs[core_flow_state_typed_def] >>
  conj_tac
  >- (rpt strip_tac >> first_x_assum drule >> strip_tac >> simp[] >>
      metis_tac[CONJUNCT1 core_flow_value_add_shell]) >>
  rpt strip_tac >> last_x_assum drule >>
  Cases_on ‘ALOOKUP flow.captured t’ >> simp[] >>
  rename1 ‘ALOOKUP flow.captured t = SOME cap’ >> Cases_on ‘cap’ >> simp[] >>
  metis_tac[CONJUNCT1 core_flow_value_add_shell]
QED

Theorem core_flow_state_capture:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  (case cap of
     CoreBindingTarget x => dest = BindTarget x ∧ ALOOKUP ctx.bindings x = SOME (SingleType ty)
   | CoreValueTarget fact =>
       ∃ref. dest = ValueTarget ref ∧ core_reference_type env heap ty ref ∧
         core_flow_value_typed env heap st.frame.self_address flow ghost fact (ReferenceValue ref)) ⇒
  core_flow_state_typed env heap (capture_core_target t ty ctx) outer
    (core_flow_capture t cap flow) ghost (st with targets := set_target t dest st.targets)
Proof
  strip_tac >> fs[core_flow_state_typed_def] >>
  ‘core_scope_frame_typed (core_runtime_value_type env heap) (capture_core_target t ty ctx) outer
    (st with targets := set_target t dest st.targets)’ by
    fs[core_scope_frame_typed_def, capture_core_target_def] >>
  ‘core_flow_witness_typed env heap (core_flow_capture t cap flow) ghost’ by
    fs[core_flow_witness_typed_def, core_flow_capture_def] >>
  ‘∀fact v. core_flow_value_typed env heap st.frame.self_address
     (core_flow_capture t cap flow) ghost fact v ⇔
     core_flow_value_typed env heap st.frame.self_address flow ghost fact v’ by
    (rpt gen_tac >> irule (CONJUNCT1 core_flow_value_same_shells) >> simp[core_flow_capture_def]) >>
  simp[capture_core_target_def, core_flow_capture_def, flow_forget_lookup,
       set_target_def, finite_mapTheory.FLOOKUP_UPDATE, ast_key_injective] >>
  rpt gen_tac >> rename1 ‘ALOOKUP ctx.targets u’ >>
  Cases_on ‘t = u’ >> gvs[]
  >- (strip_tac >> gvs[]) >>
  strip_tac >> first_x_assum drule >>
  Cases_on ‘ALOOKUP flow.captured u’ >> simp[] >>
  rename1 ‘ALOOKUP flow.captured u = SOME target’ >> Cases_on ‘target’ >> simp[]
QED

Theorem core_flow_state_update_binding:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  ALOOKUP ctx.bindings x = SOME ty ∧ core_runtime_value_type env heap ty v ∧
  core_flow_value_typed env heap st.frame.self_address flow ghost fact v ⇒
  ∃scopes. update_binding x v st.scopes = SOME scopes ∧
    core_flow_state_typed env heap ctx outer (core_flow_set_value x fact flow) ghost
      (st with scopes := scopes)
Proof
  strip_tac >> fs[core_flow_state_typed_def] >>
  ‘∃scopes. update_binding x v st.scopes = SOME scopes ∧
      core_scope_frame_typed (core_runtime_value_type env heap) ctx outer
        (st with scopes := scopes)’ by
    (qpat_x_assum ‘core_scope_frame_typed _ _ _ _’
       (strip_assume_tac o REWRITE_RULE [core_scope_frame_typed_def]) >>
     ‘ALOOKUP (FLAT (local_types::outer)) x = SOME ty’ by fs[] >>
     drule_all core_scope_layers_update >> strip_tac >>
     qexists_tac ‘scopes'’ >> conj_tac >- simp[] >>
     pure_rewrite_tac[core_scope_frame_typed_def] >> qexists_tac ‘local_types’ >> gvs[]) >>
  qpat_assum ‘∀x ty. ALOOKUP ctx.bindings x = SOME ty ⇒ _’ drule >> strip_tac >>
  drule lookup_binding_after_update >> disch_then (qspec_then ‘v’ strip_assume_tac) >>
  qexists_tac ‘scopes’ >> gvs[] >>
  ‘core_flow_witness_typed env heap (core_flow_set_value x fact flow) ghost’ by
    fs[core_flow_witness_typed_def, core_flow_set_value_def] >>
  ‘∀f w. core_flow_value_typed env heap st.frame.self_address
     (core_flow_set_value x fact flow) ghost f w ⇔
     core_flow_value_typed env heap st.frame.self_address flow ghost f w’ by
    (rpt gen_tac >> irule (CONJUNCT1 core_flow_value_same_shells) >> simp[core_flow_set_value_def]) >>
  ‘(core_flow_set_value x fact flow).captured = flow.captured’ by simp[core_flow_set_value_def] >>
  simp[core_flow_value_lookup_update] >> rpt conj_tac
  >- (gen_tac >> rename1 ‘ALOOKUP flow.values y’ >> Cases_on ‘x = y’ >> gvs[])
  >- (rpt strip_tac >> rename1 ‘ALOOKUP ctx.bindings y = SOME _’ >>
      Cases_on ‘x = y’ >> gvs[] >>
      first_x_assum drule >> strip_tac >> simp[] >> metis_tac[]) >>
  rpt strip_tac >> first_x_assum drule >>
  Cases_on ‘ALOOKUP flow.captured t’ >> simp[] >>
  rename1 ‘ALOOKUP flow.captured t = SOME cap’ >> Cases_on ‘cap’ >> simp[]
QED

Theorem core_flow_bound_value:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ ALOOKUP ctx.bindings x = SOME ty ⇒
  ∃v. eval_atom st.scopes (BoundAtom x) = SOME v ∧ core_runtime_value_type env heap ty v ∧
    core_flow_value_typed env heap st.frame.self_address flow ghost (core_flow_atom flow (BoundAtom x)) v
Proof
  strip_tac >>
  ‘core_bindings_typed (core_runtime_value_type env heap) ctx st.scopes’ by
    metis_tac[core_flow_state_typed_def, core_scope_frame_bindings_typed] >>
  fs[core_flow_state_typed_def, core_bindings_typed_def] >>
  qpat_x_assum ‘∀x ty. ALOOKUP ctx.bindings x = SOME ty ⇒
    ∃b. lookup_binding x st.scopes = SOME b ∧ _’ drule >> strip_tac >>
  qpat_x_assum ‘∀x ty. ALOOKUP ctx.bindings x = SOME ty ⇒
    ∃fact b. ALOOKUP flow.values x = SOME fact ∧ _’ drule >> strip_tac >>
  gvs[eval_atom_def, core_flow_atom_def]
QED

Theorem core_capture_binding_progress:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [CaptureBindingStmt t x] = SOME next ⇒
  ∃result out.
    simple_stmt n env (CaptureBindingStmt t x) st gas = normal_result result gas ∧
    core_flow_check_leaf env creation ctx flow (CaptureBindingStmt t x) =
      SOME (core_flow_normal (SOME out)) ∧
    core_flow_state_typed env heap next outer out ghost result
Proof
  rw[check_core_stmts_def, AllCaseEqs(), simple_stmt_def, core_flow_check_leaf_def] >>
  simp[normal_result_def, core_flow_normal_def] >>
  irule core_flow_state_capture >> simp[]
QED

Theorem core_capture_value_progress:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [CaptureValueStmt t a] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (CaptureValueStmt t a) = SOME exits ⇒
  ∃result out.
    simple_stmt n env (CaptureValueStmt t a) st gas = normal_result result gas ∧
    exits = core_flow_normal (SOME out) ∧
    core_flow_state_typed env heap next outer out ghost result
Proof
  rw[check_core_stmts_def, AllCaseEqs()] >>
  drule_all core_flow_bound_value >> strip_tac >>
  Cases_on ‘v’ >> fs[core_runtime_value_type_def, value_has_type_def] >>
  rename1 ‘ReferenceValue ref’ >>
  Cases_on ‘core_flow_atom flow (BoundAtom x)’ >>
  fs[core_flow_check_leaf_def, simple_stmt_def] >>
  gvs[normal_result_def, core_flow_normal_def] >>
  irule core_flow_state_capture >> simp[]
QED

Theorem core_runtime_single_types:
  ∀tys vs. LIST_REL (core_runtime_value_type env heap) (MAP SingleType tys) vs ⇔
    LIST_REL (value_has_type env) (MAP SingleType tys) vs
Proof
  Induct >> Cases_on ‘vs’ >> simp[core_runtime_value_type_def]
QED

Theorem core_flow_branch_progress:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  wf_core_atom env ctx (SingleType BoolT) atom ∧ core_flow_check_atoms env flow [atom] ⇒
  ∃b. branch_of st atom = SOME b ∧
    (b ⇒ core_flow_state_typed env heap ctx outer (core_flow_true flow atom) ghost st)
Proof
  strip_tac >> drule_all core_flow_atom_ready >> strip_tac >>
  ‘core_scalar_type env BoolT’ by
    simp[core_scalar_type_def, solidityASTTheory.is_value_type_def,
         solidityASTTheory.valid_type_shape_def, function_type_ok_def,
         declared_type_ok_def] >>
  ‘∃b. v = ScalarValue (BoolValue b)’ by
    (fs[core_runtime_value_type_def] >>
     drule_all scalar_value_has_type >> simp[scalar_has_type_cases] >> metis_tac[]) >>
  qexists_tac ‘b’ >>
  ‘branch_of st atom = SOME b’ by simp[branch_of_def] >>
  simp[] >> strip_tac >> irule core_flow_true_typed >> simp[]
QED

Theorem core_flow_return_progress:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [ReturnStmt atoms] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (ReturnStmt atoms) = SOME exits ⇒
  ∃vs. simple_stmt n env (ReturnStmt atoms) st gas =
         abrupt_result (ReturnCompletion vs) st gas ∧
    LIST_REL (value_has_type env) (MAP SingleType ctx.returns) vs ∧
    core_ready_values env heap st.frame.self_address vs ∧
    exits = core_flow_normal NONE
Proof
  rw[check_core_stmts_def, core_flow_check_leaf_def, AllCaseEqs()] >>
  drule_all core_flow_values_ready_eval >> strip_tac >>
  fs[core_runtime_single_types] >>
  qexists_tac ‘vs’ >> simp[simple_stmt_def]
QED

Triviality return_atoms_eval:
  ∀rs. eval_atoms scopes (MAP (λ(x,_). BoundAtom x) rs) = read_returns scopes rs
Proof
  Induct >> simp[eval_atoms_def, read_returns_def, pairTheory.FORALL_PROD]
QED

Triviality return_atoms_wf:
  ∀rs.
    EVERY (λ(x,ty). ALOOKUP ctx.bindings x = SOME (SingleType ty)) rs ⇒
    wf_core_atoms env ctx (MAP SingleType (MAP SND rs))
      (MAP (λ(x,_). BoundAtom x) rs)
Proof
  Induct >> simp[pairTheory.FORALL_PROD, wf_core_atoms_def, wf_core_atom_def]
QED

Triviality return_atoms_function_word_ok:
  ∀rs. EVERY (core_atom_literal_ok env) (MAP (λ(x,_). BoundAtom x) rs)
Proof
  Induct >> simp[pairTheory.FORALL_PROD, core_atom_literal_ok_def]
QED

Theorem core_flow_read_returns_progress:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  EVERY (λ(x,ty). ALOOKUP ctx.bindings x = SOME (SingleType ty)) rs ∧
  core_flow_operands_ready flow (MAP (λ(x,_). BoundAtom x) rs) ⇒
  ∃vs. read_returns st.scopes rs = SOME vs ∧
    LIST_REL (value_has_type env) (MAP SingleType (MAP SND rs)) vs ∧
    core_ready_values env heap st.frame.self_address vs
Proof
  strip_tac >>
  ‘wf_core_atoms env ctx (MAP SingleType (MAP SND rs))
    (MAP (λ(x,_). BoundAtom x) rs)’ by simp[return_atoms_wf] >>
  ‘core_flow_check_atoms env flow (MAP (λ(x,_). BoundAtom x) rs)’ by
    simp[core_flow_check_atoms_def, return_atoms_function_word_ok] >>
  drule_all core_flow_values_ready_eval >> strip_tac >>
  qexists_tac ‘vs’ >> fs[return_atoms_eval, core_runtime_single_types]
QED

Triviality scalar_operation_result_ready:
  scalar_operator_signature oper ty = SOME (params,result) ∧
  scalar_has_type env result s ⇒ core_ready_value env heap self (ScalarValue s)
Proof
  Cases_on ‘s’ >> simp[core_ready_value_def] >>
  Cases_on ‘oper’ >>
  rw[scalar_operator_signature_def, AllCaseEqs()] >>
  gvs[scalar_has_type_def, elementary_scalar_has_type_def] >>
  rename1 ‘sol_type_CASE item _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _’ >>
  Cases_on ‘item’ >> gvs[scalar_has_type_def, elementary_scalar_has_type_def,
      is_integer_type_def, is_bitwise_type_def]
QED

Theorem core_flow_scalar_progress:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty (ScalarOperation t mode oper atoms)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (ScalarOperation t mode oper atoms)) =
    SOME exits ⇒
  (∃res out.
     eval_stmt n env (DefineStmt x ty (ScalarOperation t mode oper atoms)) st gas =
       normal_result res gas ∧ exits = core_flow_normal (SOME out) ∧
     core_flow_state_typed env heap next outer out ghost res) ∨
  ∃code. eval_stmt n env (DefineStmt x ty (ScalarOperation t mode oper atoms)) st gas =
           abrupt_result (PanicCompletion code) st gas
Proof
  Cases_on ‘scalar_operator_signature oper t’ >>
  simp[check_core_stmts_def, wf_core_operation_def] >>
  rename1 ‘scalar_operator_signature oper t = SOME sig_types’ >> PairCases_on ‘sig_types’ >>
  rw[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def,
     core_operation_atoms_def, wf_core_operation_def, AllCaseEqs()] >>
  ‘core_flow_check_atoms env flow atoms’ by
    fs[core_flow_check_atoms_def, listTheory.EVERY_MEM] >>
  drule_all core_flow_values_ready_eval >> strip_tac >>
  fs[core_runtime_single_types] >>
  drule_all scalar_operator_signature_operand_types >> strip_tac >>
  drule_all scalar_values_typed >> strip_tac >>
  ‘eval_scalar_operation env t mode oper ss ≠ ScalarInvalid’ by
    (drule_all eval_scalar_operation_progress >> simp[]) >>
  Cases_on ‘eval_scalar_operation env t mode oper ss’ >>
  gvs[eval_block_def, simple_stmt_def, eval_operation_def, eval_pure_operation_def,
      scalar_outcome_value_def, outcome_result_def, normal_result_def, abrupt_result_def,
      core_flow_normal_def] >>
  drule_all eval_scalar_operation_canonical >> strip_tac >>
  drule_all scalar_operation_result_ready >> strip_tac >>
  irule core_flow_state_define >>
  fs[fresh_core_id_def, core_runtime_value_type_def, value_has_type_def,
    core_flow_value_typed_def]
QED

Theorem core_flow_atom_value:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ wf_core_atom env ctx ty a ∧
  core_atom_literal_ok env a ⇒
  ∃v. eval_atom st.scopes a = SOME v ∧ core_runtime_value_type env heap ty v ∧
    core_flow_value_typed env heap st.frame.self_address flow ghost (core_flow_atom flow a) v
Proof
  Cases_on ‘a’
  >- (strip_tac >> fs[wf_core_atom_def] >> drule_all core_flow_bound_value >> simp[]) >>
  simp[core_flow_atom_def, core_flow_value_typed_def] >>
  strip_tac >> irule core_flow_atom_ready >>
  first_assum (irule_at Any) >> simp[core_flow_check_atoms_def, core_flow_operands_ready_def,
    core_flow_atom_def, core_flow_ready_def] >>
  metis_tac[]
QED

Theorem core_flow_atoms_values:
  ∀tys atoms.
    core_flow_state_typed env heap ctx outer flow ghost st ∧ wf_core_atoms env ctx tys atoms ∧
    EVERY (core_atom_literal_ok env) atoms ⇒
    ∃vs. eval_atoms st.scopes atoms = SOME vs ∧
      core_runtime_values_type env heap tys vs ∧
      core_flow_values_typed env heap st.frame.self_address flow ghost
        (MAP (core_flow_atom flow) atoms) vs
Proof
  Induct >> Cases_on ‘atoms’ >>
  simp[wf_core_atoms_def, eval_atoms_def, core_runtime_value_type_def, core_flow_value_typed_def] >>
  rpt strip_tac >> drule_all core_flow_atom_value >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  simp[core_runtime_value_type_def, core_flow_value_typed_def]
QED

Theorem core_flow_tuple_progress:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty (TupleOperation atoms)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (TupleOperation atoms)) = SOME exits ⇒
  ∃res out.
    eval_stmt n env (DefineStmt x ty (TupleOperation atoms)) st gas = normal_result res gas ∧
    exits = core_flow_normal (SOME out) ∧
    core_flow_state_typed env heap next outer out ghost res
Proof
  Cases_on ‘ty’ >>
  simp[check_core_stmts_def, wf_core_operation_def] >>
  rw[core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def, AllCaseEqs()] >>
  ‘EVERY (core_atom_literal_ok env) atoms’ by fs[listTheory.EVERY_MEM] >>
  drule_all core_flow_atoms_values >> strip_tac >>
  simp[eval_block_def, simple_stmt_def, eval_operation_def, eval_pure_operation_def,
    normal_result_def, core_flow_normal_def, outcome_result_def] >>
  irule core_flow_state_define >>
  fs[fresh_core_id_def, core_runtime_value_type_def, core_flow_value_typed_def]
QED

Theorem core_runtime_values_type_list_rel:
  ∀tys vs. core_runtime_values_type env heap tys vs ⇔
    LIST_REL (core_runtime_value_type env heap) tys vs
Proof
  Induct >> Cases_on ‘vs’ >> simp[core_runtime_value_type_def]
QED

Theorem core_flow_values_type_list_rel:
  ∀facts vs. core_flow_values_typed env heap self flow ghost facts vs ⇔
    LIST_REL (core_flow_value_typed env heap self flow ghost) facts vs
Proof
  Induct >> Cases_on ‘vs’ >> simp[core_flow_value_typed_def]
QED

Theorem core_ready_values_every:
  ∀vs. core_ready_values env heap self vs ⇔ EVERY (core_ready_value env heap self) vs
Proof
  Induct >> simp[core_ready_value_def]
QED

Triviality default_elementary_ready:
  default_elementary ty = SOME s ⇒ core_ready_value env heap self (ScalarValue s)
Proof
  Cases_on ‘ty’ >>
  rw[solidityMemoryTheory.default_elementary_def, AllCaseEqs()] >>
  simp[core_ready_value_def]
QED

Theorem default_scalar_ready:
  default_scalar env ty = SOME s ⇒ core_ready_value env heap self (ScalarValue s)
Proof
  Cases_on ‘ty’ >>
  rw[default_scalar_def, AllCaseEqs(), core_ready_value_def] >>
  metis_tac[default_elementary_ready]
QED

Theorem core_default_flow_typed:
  default_runtime_value env ty = SOME v ⇒
  core_flow_value_typed env heap self flow ghost (core_default_flow ty) v
Proof
  Cases_on ‘ty’
  >~ [‘LocatedT _ _’] >-
    (rename1 ‘LocatedT loc element’ >> Cases_on ‘loc’ >>
     simp[default_runtime_value_def, core_default_flow_def, AllCaseEqs(), core_flow_value_typed_def] >>
     Cases_on ‘element’ >>
     rw[core_flow_value_typed_def, core_ready_value_def, core_ready_reference_def,
        core_heap_reference_ready_def, byte_sequence_type_def, AllCaseEqs()] >>
     gvs[core_ready_value_def, core_ready_reference_def, core_heap_reference_ready_def,
         byte_sequence_type_def] >>
     rename1 ‘ArrayT _ length’ >> Cases_on ‘length’ >> fs[]) >>
  rw[default_runtime_value_def, core_default_flow_def, core_flow_value_typed_def,
     optionTheory.OPTION_MAP_EQ_SOME] >>
  metis_tac[default_scalar_ready]
QED

Theorem core_heap_typed_enter_procedure[simp]:
  core_heap_typed env heap (enter_procedure st scope) ⇔ core_heap_typed env heap st
Proof
  simp[core_heap_typed_def, core_heap_header_def, core_heap_allocation_typed_def,
       core_heap_word_typed_def, read_memory_word_def, memory_load_def, memory_read_def,
       enter_procedure_def]
QED

Theorem core_flow_procedure_entry:
  wf_core_environment env ∧ wf_core_function_ids env ∧ wf_core_procedure env p ∧
  core_heap_typed env heap st ∧
  LIST_REL (value_has_type env) (MAP SingleType (MAP SND p.parameters)) args ∧
  core_ready_values env heap st.frame.self_address args ⇒
  ∃scope. entry_scope env p args = SOME scope ∧
    core_flow_state_typed env heap (procedure_check_context p) []
      (core_procedure_initial_flow p) ghost (enter_procedure st scope)
Proof
  strip_tac >>
  ‘MAP SingleType (MAP SND p.parameters) = MAP (λ(_,ty). SingleType ty) p.parameters’ by
    simp[listTheory.MAP_MAP_o, combinTheory.o_DEF, pairTheory.ELIM_UNCURRY] >>
  ‘LIST_REL (core_runtime_value_type env heap) (MAP (λ(_,ty). SingleType ty) p.parameters) args’ by
    (qpat_assum ‘MAP SingleType _ = _’ (SUBST1_TAC o GSYM) >>
     simp[core_runtime_single_types]) >>
  ‘EVERY (λ(_,ty). ∃v. default_runtime_value env ty = SOME v ∧
                         core_runtime_value_type env heap (SingleType ty) v) p.return_bindings’ by
    (fs[wf_core_procedure_def, listTheory.EVERY_MEM, pairTheory.FORALL_PROD,
        core_runtime_value_type_def] >> metis_tac[default_runtime_value_typed]) >>
  drule_all entry_scope_frame_typed >> disch_then (qspec_then ‘st’ strip_assume_tac) >>
  ‘LIST_REL (λty v. core_ready_value env heap st.frame.self_address v)
       (MAP (λ(_,ty). SingleType ty) p.parameters) args’ by
    fs[core_ready_values_every, listTheory.EVERY_EL, listTheory.LIST_REL_EL_EQN] >>
  drule (SIMP_RULE (srw_ss()) [] (Q.INST [‘has_core_type’ |->
     ‘λty v. core_ready_value env heap st.frame.self_address v’] bind_parameters_typed)) >>
  strip_tac >>
  ‘EVERY (λ(_,ty). ∃v. default_runtime_value env ty = SOME v) p.return_bindings’ by
    (fs[listTheory.EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]) >>
  drule (SIMP_RULE (srw_ss()) [] (Q.INST [‘has_core_type’ |->
      ‘λty v. ∃item. ty = SingleType item ∧ default_runtime_value env item = SOME v’]
    bind_defaults_typed)) >> strip_tac >>
  gvs[entry_scope_def] >>
  simp[core_flow_state_typed_def, core_flow_witness_typed_def,
       core_procedure_initial_flow_def] >>
  simp[procedure_check_context_def, listTheory.MAP_APPEND,
       alistTheory.ALOOKUP_APPEND, alistTheory.ALOOKUP_MAP, alistTheory.ALOOKUP_MAP_2] >>
  conj_tac
  >- (gen_tac >> Cases_on ‘ALOOKUP p.parameters x’ >>
      Cases_on ‘ALOOKUP p.return_bindings x’ >> simp[]) >>
  rpt gen_tac >>
  Cases_on ‘ALOOKUP p.parameters x’ >> simp[]
  >- (Cases_on ‘ALOOKUP p.return_bindings x’ >> simp[] >>
      strip_tac >> drule_all bind_parameters_lookup_none >> strip_tac >>
      first_x_assum drule >> strip_tac >>
      simp[enter_procedure_def, lookup_binding_def, finite_mapTheory.FLOOKUP_FUNION,
           single_binding_def] >>
      irule core_default_flow_typed >> simp[]) >>
  strip_tac >> first_x_assum drule >> strip_tac >>
  simp[enter_procedure_def, lookup_binding_def, finite_mapTheory.FLOOKUP_FUNION,
       single_binding_def, core_flow_value_typed_def]
QED

Theorem core_flow_procedure_fallthrough:
  wf_core_procedure env p ∧ core_procedure_flow env creation p ∧
  check_core_stmts env (procedure_check_context p) p.body = SOME next ∧
  check_core_flow env creation (procedure_check_context p)
    (core_procedure_initial_flow p) p.body = SOME exits ∧
  exits.flow_normal = SOME out ∧ r.completion = NormalCompletion ∧
  core_flow_state_typed env heap next [] out ghost r.state ⇒
  ∃vs. procedure_completion p r = ReturnCompletion vs ∧
    LIST_REL (value_has_type env) (MAP SingleType (MAP SND p.return_bindings)) vs ∧
    core_ready_values env heap r.state.frame.self_address vs
Proof
  strip_tac >> drule check_core_stmts_extends >> strip_tac >>
  drule_all procedure_returns_in_context >> strip_tac >>
  fs[core_procedure_flow_def] >>
  drule_all core_flow_read_returns_progress >> strip_tac >>
  qexists_tac ‘vs’ >> simp[procedure_completion_def]
QED

Theorem core_flow_bind_return:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ fresh_core_id ctx x ∧
  core_heap_typing_extends heap more ∧ core_heap_typed env more r.state ∧
  r.state.scopes = st.scopes ∧ r.state.targets = st.targets ∧
  r.state.frame.self_address = st.frame.self_address ∧ r.completion = ReturnCompletion vs ∧
  LIST_REL (value_has_type env) (MAP SingleType tys) vs ∧
  core_ready_values env more r.state.frame.self_address vs ⇒
  core_flow_state_typed env more (bind_core_id x (call_result_type tys) ctx) outer
    (core_flow_set_value x CoreReady flow) ghost
    (bind_call_result x (call_result_type tys) r).state
Proof
  strip_tac >> drule_all core_flow_state_heap_extends >> strip_tac >>
  ‘core_ready_values env more st.frame.self_address vs’ by metis_tac[] >>
  simp[bind_call_result_def, normal_result_def] >>
  irule core_flow_state_define >> fs[core_flow_value_typed_def, fresh_core_id_def] >>
  Cases_on ‘tys’ >> Cases_on ‘vs’ >>
  fs[pack_results_def, core_runtime_value_type_def, core_ready_value_def] >>
  rename1 ‘LIST_REL _ (MAP SingleType types) values’ >>
  Cases_on ‘types’ >> Cases_on ‘values’ >>
  fs[pack_results_def, core_runtime_value_type_def, core_ready_value_def,
     core_runtime_values_type_list_rel, core_runtime_single_types]
QED

Theorem core_flow_internal_call_args:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty (InternalCallOperation f atoms)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (InternalCallOperation f atoms)) =
    SOME exits ⇒
  ∃p args.
    lookup_procedure env f = SOME p ∧ eval_atoms st.scopes atoms = SOME args ∧
    LIST_REL (value_has_type env) (MAP SingleType (MAP SND p.parameters)) args ∧
    core_ready_values env heap st.frame.self_address args ∧
    ty = call_result_type (MAP SND p.return_bindings) ∧ fresh_core_id ctx x ∧
    next = bind_core_id x ty ctx ∧
    exits = core_flow_normal (SOME (core_flow_set_value x CoreReady flow))
Proof
  Cases_on ‘lookup_procedure env f’ >> simp[check_core_stmts_def, wf_core_operation_def] >>
  rename1 ‘lookup_procedure env f = SOME p’ >>
  rw[check_core_stmts_def, wf_core_operation_def, core_flow_check_leaf_def,
     core_flow_define_def, core_operation_atoms_def, AllCaseEqs()] >>
  ‘core_flow_check_atoms env flow atoms’ by
    fs[core_flow_check_atoms_def, listTheory.EVERY_MEM] >>
  ‘MAP SingleType (MAP SND p.parameters) = MAP (λ(_,ty). SingleType ty) p.parameters’ by
    simp[listTheory.MAP_MAP_o, combinTheory.o_DEF, pairTheory.ELIM_UNCURRY] >>
  ‘wf_core_atoms env ctx (MAP SingleType (MAP SND p.parameters)) atoms’ by simp[] >>
  qpat_x_assum ‘wf_core_atoms env ctx (MAP (λ(_,ty). _) _) _’ kall_tac >>
  drule_all core_flow_values_ready_eval >> strip_tac >>
  qexists_tac ‘vs’ >> fs[core_runtime_single_types]
QED

Theorem core_flow_function_call_args:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty (FunctionValueCallOperation a atoms)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (FunctionValueCallOperation a atoms)) =
    SOME exits ⇒
  ∃key mutability ps rs choice args.
    a = BoundAtom key ∧ ALOOKUP ctx.bindings key = SOME (SingleType (FunctionT InternalFn mutability ps rs)) ∧
    eval_atom st.scopes a = SOME (ScalarValue (InternalFunctionValue choice)) ∧
    eval_atoms st.scopes atoms = SOME args ∧
    LIST_REL (value_has_type env) (MAP SingleType ps) args ∧
    core_ready_values env heap st.frame.self_address args ∧
    (∀f. choice = INL f ⇒
      IS_SOME (ALOOKUP env.function_ids f) ∧
      ∃p. lookup_procedure env f = SOME p ∧ MAP SND p.parameters = ps ∧ MAP SND p.return_bindings = rs) ∧
    ty = call_result_type rs ∧ fresh_core_id ctx x ∧ next = bind_core_id x ty ctx ∧
    exits = core_flow_normal (SOME (core_flow_set_value x CoreReady flow))
Proof
  Cases_on ‘a’ >> simp[check_core_stmts_def, wf_core_operation_def] >>
  rw[check_core_stmts_def, wf_core_operation_def, core_flow_check_leaf_def,
     core_flow_define_def, core_operation_atoms_def, AllCaseEqs()] >>
  gvs[core_flow_operands_ready_def, AllCasePreds()] >>
  ‘core_flow_check_atoms env flow atoms’ by
    fs[core_flow_check_atoms_def, core_flow_operands_ready_def, listTheory.EVERY_MEM] >>
  drule_all core_flow_values_ready_eval >> strip_tac >>
  drule_all core_flow_bound_value >> strip_tac >>
  fs[core_runtime_value_type_def, core_runtime_single_types] >>
  drule internal_function_value_typed >> strip_tac >>
  qexists_tac ‘w’ >> simp[] >>
  ‘core_ready_value env heap st.frame.self_address v’ by
    (irule (cj 1 core_flow_ready_sound) >> first_assum (irule_at Any) >>
     fs[core_flow_state_typed_def] >> metis_tac[]) >>
  Cases_on ‘w’ >> gvs[core_ready_value_def]
QED

Triviality tuple_component_flow_typed:
  core_flow_witness_typed env heap flow ghost ∧
  core_flow_value_typed env heap self flow ghost fact (TupleValue vs) ∧ i < LENGTH vs ∧
  (case fact of CoreProduct facts => oEL i facts
              | _ => if core_flow_ready flow fact then SOME CoreReady else NONE) = SOME component ⇒
  core_flow_value_typed env heap self flow ghost component (EL i vs)
Proof
  strip_tac >> Cases_on ‘fact’
  >~ [‘CoreProduct _’] >-
    gvs[core_flow_value_typed_def, core_flow_values_type_list_rel,
      listTheory.LIST_REL_EL_EQN, listTheory.oEL_THM] >>
  rfs[] >>
  ‘core_ready_value env heap self (TupleValue vs)’ by
    (irule (cj 1 core_flow_ready_sound) >> first_assum (irule_at Any) >> simp[] >> qexists_tac ‘ghost’ >> simp[]) >>
  fs[core_ready_value_def, core_ready_values_every, listTheory.EVERY_EL,
     core_flow_value_typed_def]
QED

Theorem core_flow_tuple_component_progress:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty (TupleComponentOperation i a)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (TupleComponentOperation i a)) =
    SOME exits ⇒
  ∃res out.
    eval_stmt n env (DefineStmt x ty (TupleComponentOperation i a)) st gas = normal_result res gas ∧
    exits = core_flow_normal (SOME out) ∧
    core_flow_state_typed env heap next outer out ghost res
Proof
  Cases_on ‘a’ >> simp[check_core_stmts_def, wf_core_operation_def] >>
  rename1 ‘ALOOKUP ctx.bindings source’ >> Cases_on ‘ALOOKUP ctx.bindings source’ >> simp[] >>
  rename1 ‘ALOOKUP ctx.bindings source = SOME source_type’ >>
  Cases_on ‘source_type’ >> simp[] >> rpt strip_tac >>
  gvs[AllCaseEqs()] >>
  drule_all core_flow_bound_value >> strip_tac >>
  Cases_on ‘v’ >> gvs[core_runtime_value_type_def, value_has_type_def, core_runtime_values_type_list_rel] >>
  drule listTheory.LIST_REL_LENGTH >> strip_tac >>
  fs[core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def,
    core_atom_literal_ok_def, listTheory.oEL_THM] >>
  ‘∃component.
      (case core_flow_atom flow (BoundAtom source) of CoreProduct facts => oEL i facts
        | fact => if core_flow_ready flow fact then SOME CoreReady else NONE) = SOME component ∧
      exits = core_flow_normal (SOME (core_flow_set_value x component flow))’ by
    (qpat_x_assum ‘_ = SOME exits’ mp_tac >>
     Cases_on ‘core_flow_atom flow (BoundAtom source)’ >>
     simp[listTheory.oEL_THM] >> rpt (BasicProvers.TOP_CASE_TAC >> gvs[])) >>
  simp[eval_block_def, simple_stmt_def, eval_operation_def, eval_pure_operation_def,
    listTheory.oEL_THM, normal_result_def, core_flow_normal_def, outcome_result_def] >>
  irule core_flow_state_define >>
  fs[fresh_core_id_def, listTheory.LIST_REL_EL_EQN] >>
  irule tuple_component_flow_typed >>
  first_assum (irule_at Any) >> first_assum (irule_at Any) >>
  fs[core_flow_state_typed_def] >>
  Cases_on ‘core_flow_atom flow (BoundAtom source)’ >> fs[]
QED
