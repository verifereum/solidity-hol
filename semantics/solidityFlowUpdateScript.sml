Theory solidityFlowUpdate
Ancestors
  solidityCore solidityCoreFlow solidityCoreWf solidityEvaluator solidityFlowSafety
  solidityMemorySafety solidityState solidityTypeSafety

Triviality core_flow_forget_lookup:
  ALOOKUP (core_flow_forget x entries) y = if x = y then NONE else ALOOKUP entries y
Proof
  Induct_on ‘entries’ >> simp[core_flow_forget_def] >>
  Cases_on ‘h’ >> rw[core_flow_forget_def] >> gvs[core_flow_forget_def]
QED

Triviality core_flow_value_lookup_update:
  ALOOKUP (core_flow_set_value x value flow).values y =
    if x = y then SOME value else ALOOKUP flow.values y
Proof
  simp[core_flow_set_value_def, core_flow_forget_lookup]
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

Triviality core_heap_typed_targets_update[simp]:
  core_heap_typed env heap (st with targets := targets) ⇔ core_heap_typed env heap st
Proof
  simp[core_heap_typed_def, core_heap_header_def, core_heap_allocation_typed_def,
       core_heap_word_typed_def, solidityMemoryTheory.read_memory_word_def,
       solidityMemoryTheory.memory_load_def, solidityMemoryTheory.memory_read_def]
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
  simp[capture_core_target_def, core_flow_capture_def, core_flow_forget_lookup,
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
