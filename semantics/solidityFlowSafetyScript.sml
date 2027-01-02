Theory solidityFlowSafety
Ancestors
  solidityAST solidityCore solidityCoreWf solidityCoreFlow solidityMemory solidityMemorySafety
  solidityMemoryUpdate solidityTypeSafety solidityEvaluator solidityState
  solidityCoreSafety solidityFlowShape finite_map alist rich_list pred_set

Triviality core_array_slots_length:
  LENGTH (nub (FILTER (core_shell_slot (CoreArraySlots n)) slots)) = n ⇒
  ∀i. i < n ⇒ MEM (CoreIndex i) slots
Proof
  strip_tac >>
  qabbrev_tac ‘valid = set (MAP CoreIndex (COUNT_LIST n))’ >>
  qabbrev_tac ‘seen = set (FILTER (core_shell_slot (CoreArraySlots n)) slots)’ >>
  ‘CARD valid = n’ by
    (‘ALL_DISTINCT (MAP CoreIndex (COUNT_LIST n))’ by
       (irule listTheory.ALL_DISTINCT_MAP_INJ >> simp[all_distinct_count_list]) >>
     drule listTheory.ALL_DISTINCT_CARD_LIST_TO_SET >> simp[Abbr ‘valid’, LENGTH_COUNT_LIST]) >>
  ‘CARD seen = n’ by simp[Abbr ‘seen’, listTheory.CARD_LIST_TO_SET_EQN] >>
  ‘seen ⊆ valid’ by
    (simp[Abbr ‘valid’, Abbr ‘seen’, SUBSET_DEF, listTheory.MEM_FILTER] >>
     gen_tac >> Cases_on ‘x’ >>
     simp[core_shell_slot_def, listTheory.MEM_MAP, MEM_COUNT_LIST]) >>
  ‘FINITE valid’ by simp[Abbr ‘valid’] >>
  ‘seen = valid’ by
    (spose_not_then assume_tac >> ‘seen PSUBSET valid’ by simp[PSUBSET_DEF] >>
     drule_all CARD_PSUBSET >> simp[]) >>
  rpt strip_tac >> ‘CoreIndex i ∈ valid’ by
    simp[Abbr ‘valid’, listTheory.MEM_MAP, MEM_COUNT_LIST] >>
  ‘CoreIndex i ∈ seen’ by metis_tac[] >>
  pop_assum mp_tac >> simp[Abbr ‘seen’, listTheory.MEM_FILTER]
QED

Theorem core_shell_ready_slot:
  core_shell_ready shell ∧ core_shell_slot shell.shell_slots slot ⇒ MEM slot shell.initialized
Proof
  Cases_on ‘shell.shell_slots’ >> Cases_on ‘slot’ >>
  simp[core_shell_ready_def, core_shell_slot_def, listTheory.EVERY_MEM] >>
  metis_tac[core_array_slots_length]
QED

Definition core_shell_slot_at_def:
  (core_shell_slot_at (CoreStructSlots fields) i = OPTION_MAP CoreField (oEL i fields)) ∧
  (core_shell_slot_at (CoreArraySlots n) i = if i < n then SOME (CoreIndex i) else NONE)
End

Definition core_shell_layout_def:
  (core_shell_layout env (StructT id) n slots ⇔
    ∃fields. lookup_struct env id = SOME fields ∧ n = LENGTH fields ∧
      slots = CoreStructSlots (MAP FST fields)) ∧
  (core_shell_layout env (ArrayT elem (SOME n)) len slots ⇔ len = n ∧ slots = CoreArraySlots n) ∧
  (core_shell_layout env _ _ _ ⇔ F)
End

Definition core_shell_state_typed_def:
  core_shell_state_typed env heap p ty shell ⇔
    ∃n. FLOOKUP heap.allocations (p,ty) = SOME n ∧ core_shell_layout env ty n shell.shell_slots ∧
      ∀i slot. core_shell_slot_at shell.shell_slots i = SOME slot ∧ MEM slot shell.initialized ⇒
        core_heap_slot_address p ty i ∈ heap.initialized_words
End

Theorem core_shell_slot_at_valid:
  core_shell_slot_at slots i = SOME slot ⇒ core_shell_slot slots slot
Proof
  Cases_on ‘slots’ >>
  simp[core_shell_slot_at_def, core_shell_slot_def, listTheory.oEL_THM, AllCaseEqs()] >>
  rw[] >> simp[core_shell_slot_def, listTheory.EL_MEM]
QED

Theorem core_shell_state_ready:
  core_shell_state_typed env heap p ty shell ∧ core_shell_ready shell ⇒
  core_heap_reference_ready env heap p ty
Proof
  rw[core_shell_state_typed_def, core_heap_reference_ready_def] >>
  ‘memory_allocation_type ty = ty’ by
    (Cases_on ‘ty’ >> fs[core_shell_layout_def, memory_allocation_type_def, byte_sequence_type_def] >>
     rename1 ‘ArrayT _ len’ >> Cases_on ‘len’ >> fs[core_shell_layout_def]) >>
  simp[] >> disj2_tac >> rpt strip_tac >>
  ‘∃slot. core_shell_slot_at shell.shell_slots i = SOME slot’ by
    (Cases_on ‘ty’ >> fs[core_shell_layout_def, core_heap_slot_type_def] >>
     TRY (rename1 ‘ArrayT _ len’ >> Cases_on ‘len’) >>
     gvs[core_shell_layout_def, core_shell_slot_at_def, listTheory.oEL_THM, AllCaseEqs()]) >>
  drule core_shell_slot_at_valid >> strip_tac >>
  drule_all core_shell_ready_slot >> strip_tac >> first_x_assum drule_all >> simp[]
QED

Definition core_memory_word_slot_def:
  core_memory_word_slot env heap a ty ⇔
    ∃p object n i. FLOOKUP heap.allocations (p,object) = SOME n ∧
      core_heap_slot_type env object n i = SOME ty ∧
      a = core_heap_slot_address p object i
End

Definition core_memory_byte_slot_def:
  core_memory_byte_slot heap a ⇔
    ∃p n. FLOOKUP heap.allocations (p,BytesT) = SOME n ∧ p + 32 ≤ a ∧ a < p + 32 + n
End

Definition core_reference_type_def:
  core_reference_type env heap ty ref ⇔
    case ref of
      MemoryWordReference a item =>
        ty = element_type MemoryLoc item ∧ core_memory_word_slot env heap a item
    | MemoryReference a item =>
        ty = FixedBytesT 1 ∧ item = ty ∧ core_memory_byte_slot heap a
    | CalldataReference _ _ item =>
        ty = element_type CalldataLoc item ∧ abi_object_leaves_ok env (LENGTH env.type_declarations) item
    | ImmutableReference x => ALOOKUP env.immutables x = SOME ty
    | StorageReference _ _ _ _ _ _ => value_has_type env (ReferenceType ty) (ReferenceValue ref)
End

Definition core_runtime_value_type_def:
  (core_runtime_value_type env heap (ReferenceType ty) (ReferenceValue ref) ⇔
     core_reference_type env heap ty ref) ∧
  (core_runtime_value_type env heap (ProductType tys) (TupleValue vs) ⇔
     core_runtime_values_type env heap tys vs) ∧
  (core_runtime_value_type env heap ty v ⇔ value_has_type env ty v) ∧
  (core_runtime_values_type env heap [] [] ⇔ T) ∧
  (core_runtime_values_type env heap (ty::tys) (v::vs) ⇔
     core_runtime_value_type env heap ty v ∧ core_runtime_values_type env heap tys vs) ∧
  (core_runtime_values_type env heap _ _ ⇔ F)
Termination
  WF_REL_TAC ‘measure (λx. case x of
    INL (_, _, _, v) => runtime_value_size v
  | INR (_, _, _, vs) => list_size runtime_value_size vs)’ >>
  rw[solidityCoreTheory.runtime_value_size_def, listTheory.list_size_def]
End

Definition core_ready_reference_def:
  core_ready_reference env heap self ref ⇔
    case ref of
      MemoryReference p ty =>
        if ty = FixedBytesT 1 then core_memory_byte_slot heap p
        else core_heap_reference_ready env heap p ty
    | MemoryWordReference a _ => a ∈ heap.initialized_words
    | StorageReference _ owner _ _ _ _ => owner = self
    | CalldataReference _ length ty =>
        (case ty of ArrayT _ (SOME declared) => length = declared ∧ length < 2 ** 256
                  | _ => length < 2 ** 64)
    | _ => T
End

Definition core_ready_value_def:
  (core_ready_value env heap self (ReferenceValue ref) ⇔ core_ready_reference env heap self ref) ∧
  (core_ready_value env heap self (ScalarValue (InternalFunctionValue choice)) ⇔
     case choice of INL f => IS_SOME (ALOOKUP env.function_ids f) | INR _ => T) ∧
  (core_ready_value env heap self (TupleValue vs) ⇔ core_ready_values env heap self vs) ∧
  (core_ready_value env heap self _ ⇔ T) ∧
  (core_ready_values env heap self [] ⇔ T) ∧
  (core_ready_values env heap self (v::vs) ⇔
     core_ready_value env heap self v ∧ core_ready_values env heap self vs)
Termination
  WF_REL_TAC ‘measure (λx. case x of
    INL (_, _, _, v) => runtime_value_size v
  | INR (_, _, _, vs) => list_size runtime_value_size vs)’ >>
  rw[solidityCoreTheory.runtime_value_size_def, listTheory.list_size_def]
End

Datatype:
  core_flow_witness = <|
    shell_locations : ast_id -> num # sol_type;
    call_success : ast_id -> bool
  |>
End

Definition core_flow_access_ok_def:
  (core_flow_access_ok CoreReadOnly ref ⇔ T) ∧
  (core_flow_access_ok CoreImmutable (ImmutableReference _) ⇔ T) ∧
  (core_flow_access_ok CoreWritable ref ⇔
     case ref of CalldataReference _ _ _ => F | ImmutableReference _ => F | _ => T) ∧
  (core_flow_access_ok _ _ ⇔ F)
End

Definition core_shell_slot_value_def:
  core_shell_slot_value env heap shell p ty slot v ⇔
    ∃n i item. FLOOKUP heap.allocations (p,ty) = SOME n ∧
      core_heap_slot_type env ty n i = SOME item ∧
      v = ReferenceValue (MemoryWordReference (core_heap_slot_address p ty i) item) ∧
      (∀s. slot = SOME s ⇒ core_shell_slot_at shell.shell_slots i = SOME s)
End

Definition core_flow_value_typed_def:
  (core_flow_value_typed env heap self flow ghost CoreReady v ⇔ core_ready_value env heap self v) ∧
  (core_flow_value_typed env heap self flow ghost CoreUnassigned v ⇔ T) ∧
  (core_flow_value_typed env heap self flow ghost (CoreSuccessFlag x) v ⇔
      v = ScalarValue (BoolValue (ghost.call_success x))) ∧
  (core_flow_value_typed env heap self flow ghost (CoreOnSuccess x) v ⇔
      ghost.call_success x ⇒ core_ready_value env heap self v) ∧
  (core_flow_value_typed env heap self flow ghost (CoreProduct facts) v ⇔
      ∃vs. v = TupleValue vs ∧ core_flow_values_typed env heap self flow ghost facts vs) ∧
  (core_flow_value_typed env heap self flow ghost (CoreShell x) v ⇔
      ∃p ty shell. ghost.shell_locations x = (p,ty) ∧ ALOOKUP flow.shells x = SOME shell ∧
        v = ReferenceValue (MemoryReference p ty)) ∧
  (core_flow_value_typed env heap self flow ghost (CoreShellSlot x slot) v ⇔
      ∃p ty shell. ghost.shell_locations x = (p,ty) ∧ ALOOKUP flow.shells x = SOME shell ∧
        core_shell_slot_value env heap shell p ty slot v) ∧
  (core_flow_value_typed env heap self flow ghost (CoreReference access) v ⇔
      ∃ref. v = ReferenceValue ref ∧ core_flow_access_ok access ref ∧ core_ready_reference env heap self ref) ∧
  (core_flow_values_typed env heap self flow ghost [] [] ⇔ T) ∧
  (core_flow_values_typed env heap self flow ghost (fact::facts) (v::vs) ⇔
      core_flow_value_typed env heap self flow ghost fact v ∧
      core_flow_values_typed env heap self flow ghost facts vs) ∧
  (core_flow_values_typed env heap self flow ghost _ _ ⇔ F)
Termination
  WF_REL_TAC ‘measure (λx. case x of
    INL (_, _, _, _, _, fact, _) => core_flow_value_size fact
  | INR (_, _, _, _, _, facts, _) => list_size core_flow_value_size facts)’ >>
  rw[solidityCoreFlowTheory.core_flow_value_size_def, listTheory.list_size_def]
End

Definition core_flow_witness_typed_def:
  core_flow_witness_typed env heap flow ghost ⇔
    EVERY ghost.call_success flow.succeeded ∧
    ∀x shell. ALOOKUP flow.shells x = SOME shell ⇒
      core_shell_state_typed env heap (FST (ghost.shell_locations x))
        (SND (ghost.shell_locations x)) shell
End

Definition core_flow_state_typed_def:
  core_flow_state_typed env heap ctx outer flow ghost st ⇔
    core_heap_typed env heap st ∧ core_flow_witness_typed env heap flow ghost ∧
    core_scope_frame_typed (core_runtime_value_type env heap) ctx outer st ∧
    (∀x. IS_SOME (ALOOKUP flow.values x) ⇒ IS_SOME (ALOOKUP ctx.bindings x)) ∧
    (∀x ty. ALOOKUP ctx.bindings x = SOME ty ⇒
      ∃fact b. ALOOKUP flow.values x = SOME fact ∧ lookup_binding x st.scopes = SOME b ∧
        core_flow_value_typed env heap st.frame.self_address flow ghost fact b.binding_value) ∧
    ∀t ty. ALOOKUP ctx.targets t = SOME ty ⇒
      case ALOOKUP flow.captured t of
        SOME (CoreBindingTarget x) => FLOOKUP st.targets (ast_key t) = SOME (BindTarget x) ∧
          ALOOKUP ctx.bindings x = SOME (SingleType ty)
      | SOME (CoreValueTarget fact) =>
          ∃ref. FLOOKUP st.targets (ast_key t) = SOME (ValueTarget ref) ∧
            core_reference_type env heap ty ref ∧
            core_flow_value_typed env heap st.frame.self_address flow ghost fact (ReferenceValue ref)
      | NONE => F
End

Triviality core_shell_allocation_type:
  core_shell_layout env ty n slots ⇒ memory_allocation_type ty = ty ∧ ty ≠ FixedBytesT 1 ∧
    ¬byte_sequence_type ty ∧ (∀e. ty ≠ ArrayT e NONE)
Proof
  Cases_on ‘ty’ >> simp[core_shell_layout_def, memory_allocation_type_def, byte_sequence_type_def] >>
  rename1 ‘ArrayT _ len’ >> Cases_on ‘len’ >>
  simp[core_shell_layout_def, memory_allocation_type_def, byte_sequence_type_def]
QED

Triviality core_shell_ready_reference:
  core_shell_state_typed env heap p ty shell ∧ core_shell_ready shell ⇒
  core_ready_reference env heap self (MemoryReference p ty)
Proof
  strip_tac >> drule_all core_shell_state_ready >> strip_tac >>
  ‘ty ≠ FixedBytesT 1’ by
    (fs[core_shell_state_typed_def] >> drule core_shell_allocation_type >> simp[]) >>
  simp[core_ready_reference_def]
QED

Triviality core_shell_ready_word:
  core_shell_state_typed env heap p ty shell ∧ core_shell_slot_value env heap shell p ty slot v ∧
  (core_shell_ready shell ∨ (∃s. slot = SOME s ∧ MEM s shell.initialized)) ⇒
  core_ready_value env heap self v
Proof
  strip_tac
  >- (drule_all core_shell_state_ready >> strip_tac >>
      fs[core_shell_state_typed_def, core_shell_slot_value_def] >>
      drule core_shell_allocation_type >> strip_tac >>
      gvs[core_heap_reference_ready_def, core_ready_value_def, core_ready_reference_def])
  >- gvs[core_shell_state_typed_def, core_shell_slot_value_def,
         core_ready_value_def, core_ready_reference_def]
QED

Theorem core_flow_ready_sound:
  (∀flow fact env heap ghost self v.
     core_flow_witness_typed env heap flow ghost ∧ core_flow_ready flow fact ∧
     core_flow_value_typed env heap self flow ghost fact v ⇒ core_ready_value env heap self v) ∧
  (∀flow facts env heap ghost self vs.
     core_flow_witness_typed env heap flow ghost ∧ core_flow_values_ready flow facts ∧
     core_flow_values_typed env heap self flow ghost facts vs ⇒ core_ready_values env heap self vs)
Proof
  ho_match_mp_tac core_flow_ready_ind >> rpt conj_tac >>
  rw[core_flow_ready_def, core_flow_value_typed_def] >>
  gvs[core_flow_witness_typed_def, core_ready_value_def, listTheory.EVERY_MEM, AllCaseEqs()]
  >- (first_x_assum (qspecl_then [‘env’,‘heap’,‘ghost’,‘self’,‘vs’] mp_tac) >> simp[])
  >- (qpat_x_assum ‘∀x shell. ALOOKUP flow.shells x = SOME shell ⇒ _’
        (qspecl_then [‘x’,‘shell’] mp_tac) >> simp[] >> metis_tac[core_shell_ready_reference])
  >- (qpat_x_assum ‘∀x shell. ALOOKUP flow.shells x = SOME shell ⇒ _’
        (qspecl_then [‘x’,‘shell’] mp_tac) >> simp[] >> metis_tac[core_shell_ready_word])
  >- (qpat_x_assum ‘∀x shell. ALOOKUP flow.shells x = SOME shell ⇒ _’
        (qspecl_then [‘x’,‘shell’] mp_tac) >> Cases_on ‘slot’ >> gvs[] >>
      metis_tac[core_shell_ready_word])
  >- (Cases_on ‘vs’ >> fs[core_flow_value_typed_def, core_ready_value_def])
  >- (Cases_on ‘vs’ >> fs[core_flow_value_typed_def, core_ready_value_def] >>
      conj_tac >> first_x_assum irule >> qexists_tac ‘ghost’ >> simp[])
QED

Theorem core_flow_branch_success:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  branch_of st atom = SOME T ⇒
  core_flow_witness_typed env heap (core_flow_true flow atom) ghost
Proof
  strip_tac >> simp[core_flow_true_def] >>
  Cases_on ‘core_flow_atom flow atom’ >>
  gvs[core_flow_state_typed_def, core_flow_witness_typed_def] >>
  Cases_on ‘atom’ >> fs[core_flow_atom_def, AllCaseEqs()] >>
  rename1 ‘ALOOKUP flow.values x = SOME (CoreSuccessFlag orig)’ >>
  ‘∃ty. ALOOKUP ctx.bindings x = SOME ty’ suffices_by
    (strip_tac >> first_x_assum drule >>
     rw[core_flow_value_typed_def] >> gvs[branch_of_def, eval_atom_def]) >>
  metis_tac[optionTheory.IS_SOME_EXISTS]
QED

Theorem core_flow_atom_ready:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ wf_core_atom env ctx ty atom ∧
  core_flow_check_atoms env flow [atom] ⇒
  ∃v. eval_atom st.scopes atom = SOME v ∧ core_runtime_value_type env heap ty v ∧
    core_ready_value env heap st.frame.self_address v
Proof
  strip_tac >>
  ‘core_bindings_typed (core_runtime_value_type env heap) ctx st.scopes’ by
    metis_tac[core_flow_state_typed_def, core_scope_frame_bindings_typed] >>
  drule_all (SIMP_RULE (srw_ss()) [core_runtime_value_type_def, value_has_type_def]
    (Q.INST [‘has_core_type’ |-> ‘core_runtime_value_type env heap’] eval_core_atom_typed)) >>
  strip_tac >>
  qexists_tac ‘v’ >> simp[] >>
  Cases_on ‘atom’
  >- (rename1 ‘BoundAtom x’ >>
      fs[wf_core_atom_def, core_flow_state_typed_def, core_flow_check_atoms_def,
         core_flow_operands_ready_def, eval_atom_def] >>
      qpat_x_assum ‘∀x ty. ALOOKUP ctx.bindings x = SOME ty ⇒ _’
        (qspecl_then [‘x’,‘ty’] mp_tac) >> simp[] >> strip_tac >>
      gvs[core_flow_atom_def] >> metis_tac[CONJUNCT1 core_flow_ready_sound]) >>
  fs[eval_atom_def, core_flow_check_atoms_def] >>
  rename1 ‘core_atom_literal_ok env (ConstantAtom s)’ >>
  Cases_on ‘s’ >> gvs[core_ready_value_def, core_atom_literal_ok_def] >>
  rename1 ‘InternalFunctionValue choice’ >> Cases_on ‘choice’ >>
  gvs[core_ready_value_def, core_atom_literal_ok_def]
QED

Theorem core_flow_values_ready_eval:
  ∀tys atoms.
    core_flow_state_typed env heap ctx outer flow ghost st ∧ wf_core_atoms env ctx tys atoms ∧
    core_flow_check_atoms env flow atoms ⇒
    ∃vs. eval_atoms st.scopes atoms = SOME vs ∧ LIST_REL (core_runtime_value_type env heap) tys vs ∧
      core_ready_values env heap st.frame.self_address vs
Proof
  Induct >> Cases_on ‘atoms’ >>
  simp[wf_core_atoms_def, eval_atoms_def, core_ready_value_def, core_flow_check_atoms_def,
       core_flow_operands_ready_def] >>
  rw[] >> rename1 ‘wf_core_atom env ctx _ head’ >> rename1 ‘wf_core_atoms env ctx tys tail’ >>
  ‘core_flow_check_atoms env flow [head]’ by simp[core_flow_check_atoms_def, core_flow_operands_ready_def] >>
  ‘core_flow_check_atoms env flow tail’ by simp[core_flow_check_atoms_def, core_flow_operands_ready_def] >>
  drule_all core_flow_atom_ready >> strip_tac >>
  first_x_assum (qspec_then ‘tail’ mp_tac) >> simp[] >> strip_tac >>
  qexists_tac ‘v::vs’ >> simp[core_ready_value_def]
QED

Theorem core_flow_value_same_shells:
  (∀env heap self flow ghost fact v next.
     flow.shells = next.shells ⇒
     (core_flow_value_typed env heap self flow ghost fact v ⇔
      core_flow_value_typed env heap self next ghost fact v)) ∧
  (∀env heap self flow ghost facts vs next.
     flow.shells = next.shells ⇒
     (core_flow_values_typed env heap self flow ghost facts vs ⇔
      core_flow_values_typed env heap self next ghost facts vs))
Proof
  ho_match_mp_tac core_flow_value_typed_ind >>
  simp[core_flow_value_typed_def] >> metis_tac[]
QED

Triviality core_flow_loop_value_typed:
  core_flow_witness_typed env heap flow ghost ∧
  core_flow_value_typed env heap self flow ghost fact v ⇒
  core_flow_value_typed env heap self flow ghost (core_flow_loop_value flow fact) v
Proof
  Cases_on ‘fact’ >> simp[core_flow_loop_value_def] >>
  IF_CASES_TAC >> simp[core_flow_value_typed_def] >> strip_tac >>
  metis_tac[CONJUNCT1 core_flow_ready_sound, core_flow_value_typed_def]
QED

Theorem core_flow_loop_head_typed:
  core_flow_state_typed env heap ctx outer flow ghost st ⇒
  core_flow_state_typed env heap ctx outer (core_flow_loop_head flow) ghost st
Proof
  strip_tac >>
  ‘∀fact v. core_flow_value_typed env heap st.frame.self_address (core_flow_loop_head flow) ghost fact v ⇔
             core_flow_value_typed env heap st.frame.self_address flow ghost fact v’ by
    (rpt gen_tac >> irule (CONJUNCT1 core_flow_value_same_shells) >> simp[core_flow_loop_head_def]) >>
  ‘(core_flow_loop_head flow).captured = flow.captured ∧
   core_flow_witness_typed env heap (core_flow_loop_head flow) ghost’ by
    fs[core_flow_loop_head_def, core_flow_state_typed_def, core_flow_witness_typed_def] >>
  gvs[core_flow_state_typed_def, optionTheory.IS_SOME_MAP] >>
  rpt strip_tac >> first_x_assum drule >> strip_tac >> simp[] >>
  metis_tac[core_flow_loop_value_typed]
QED

Theorem core_flow_true_typed:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ branch_of st atom = SOME T ⇒
  core_flow_state_typed env heap ctx outer (core_flow_true flow atom) ghost st
Proof
  strip_tac >> drule_all core_flow_branch_success >> strip_tac >>
  ‘(core_flow_true flow atom).values = flow.values ∧
   (core_flow_true flow atom).captured = flow.captured ∧
   (core_flow_true flow atom).shells = flow.shells’ by
    (simp[core_flow_true_def] >> Cases_on ‘core_flow_atom flow atom’ >> simp[]) >>
  ‘∀fact v.
     core_flow_value_typed env heap st.frame.self_address (core_flow_true flow atom) ghost fact v ⇔
     core_flow_value_typed env heap st.frame.self_address flow ghost fact v’ by
    (rpt gen_tac >> irule (CONJUNCT1 core_flow_value_same_shells) >> simp[]) >>
  fs[core_flow_state_typed_def]
QED

Triviality core_reference_type_extends:
  core_heap_typing_extends heap more ∧ core_reference_type env heap ty ref ⇒
  core_reference_type env more ty ref
Proof
  Cases_on ‘ref’ >>
  rw[core_reference_type_def, core_memory_word_slot_def, core_memory_byte_slot_def,
     core_heap_typing_extends_def] >> metis_tac[]
QED

Theorem core_runtime_value_type_extends:
  (∀env heap ty v more. core_heap_typing_extends heap more ∧ core_runtime_value_type env heap ty v ⇒
     core_runtime_value_type env more ty v) ∧
  (∀env heap tys vs more. core_heap_typing_extends heap more ∧ core_runtime_values_type env heap tys vs ⇒
     core_runtime_values_type env more tys vs)
Proof
  ho_match_mp_tac core_runtime_value_type_ind >>
  simp[core_runtime_value_type_def] >> metis_tac[core_reference_type_extends]
QED

Triviality core_ready_reference_extends:
  core_heap_typing_extends heap more ∧ core_ready_reference env heap self ref ⇒
  core_ready_reference env more self ref
Proof
  Cases_on ‘ref’ >> rw[core_ready_reference_def]
  >- (fs[core_memory_byte_slot_def, core_heap_typing_extends_def] >> metis_tac[])
  >- metis_tac[core_heap_ready_extends]
  >- fs[core_heap_typing_extends_def, SUBSET_DEF]
QED

Theorem core_ready_value_extends:
  (∀env heap self v more. core_heap_typing_extends heap more ∧ core_ready_value env heap self v ⇒
     core_ready_value env more self v) ∧
  (∀env heap self vs more. core_heap_typing_extends heap more ∧ core_ready_values env heap self vs ⇒
     core_ready_values env more self vs)
Proof
  ho_match_mp_tac core_ready_value_ind >>
  simp[core_ready_value_def] >> metis_tac[core_ready_reference_extends]
QED

Triviality core_shell_slot_value_extends:
  core_heap_typing_extends heap more ∧ core_shell_slot_value env heap shell p ty slot v ⇒
  core_shell_slot_value env more shell p ty slot v
Proof
  rw[core_shell_slot_value_def, core_heap_typing_extends_def] >> metis_tac[]
QED

Theorem core_flow_value_extends:
  (∀env heap self flow ghost fact v more.
     core_heap_typing_extends heap more ∧ core_flow_value_typed env heap self flow ghost fact v ⇒
     core_flow_value_typed env more self flow ghost fact v) ∧
  (∀env heap self flow ghost facts vs more.
     core_heap_typing_extends heap more ∧ core_flow_values_typed env heap self flow ghost facts vs ⇒
     core_flow_values_typed env more self flow ghost facts vs)
Proof
  ho_match_mp_tac core_flow_value_typed_ind >> simp[core_flow_value_typed_def] >>
  metis_tac[CONJUNCT1 core_ready_value_extends, core_ready_reference_extends, core_shell_slot_value_extends]
QED

Triviality core_flow_witness_extends:
  core_heap_typing_extends heap more ∧ core_flow_witness_typed env heap flow ghost ⇒
  core_flow_witness_typed env more flow ghost
Proof
  rw[core_flow_witness_typed_def] >>
  first_x_assum drule >> rw[core_shell_state_typed_def] >>
  fs[core_heap_typing_extends_def, SUBSET_DEF] >> metis_tac[]
QED

Triviality core_scope_frame_heap_extends:
  core_heap_typing_extends heap more ∧
  core_scope_frame_typed (core_runtime_value_type env heap) ctx outer st ⇒
  core_scope_frame_typed (core_runtime_value_type env more) ctx outer st
Proof
  strip_tac >>
  ‘∀bindings scope. core_scope_typed (core_runtime_value_type env heap) bindings scope ⇒
    core_scope_typed (core_runtime_value_type env more) bindings scope’ by
    (rw[core_scope_typed_def] >>
     first_x_assum (qspec_then ‘x’ mp_tac) >> Cases_on ‘ALOOKUP bindings x’ >> simp[] >>
     metis_tac[CONJUNCT1 core_runtime_value_type_extends]) >>
  qpat_x_assum ‘core_scope_frame_typed _ _ _ _’
    (strip_assume_tac o REWRITE_RULE[core_scope_frame_typed_def]) >>
  pure_rewrite_tac[core_scope_frame_typed_def] >> qexists_tac ‘local_types’ >> conj_tac
  >- simp[] >>
  irule listTheory.LIST_REL_mono >>
  qexists_tac ‘core_scope_typed (core_runtime_value_type env heap)’ >>
  asm_simp_tac bool_ss []
QED

Theorem core_flow_state_heap_extends:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ core_heap_typing_extends heap more ∧
  core_heap_typed env more next ∧ next.scopes = st.scopes ∧ next.targets = st.targets ∧
  next.frame.self_address = st.frame.self_address ⇒
  core_flow_state_typed env more ctx outer flow ghost next
Proof
  strip_tac >> fs[core_flow_state_typed_def] >>
  ‘core_scope_frame_typed (core_runtime_value_type env more) ctx outer next’ by
    (drule_all core_scope_frame_heap_extends >> fs[core_scope_frame_typed_def]) >>
  drule_all core_flow_witness_extends >> strip_tac >> simp[] >> conj_tac
  >- (rpt strip_tac >> first_x_assum drule >> strip_tac >>
      qexistsl_tac [‘fact’,‘b’] >> simp[] >> metis_tac[CONJUNCT1 core_flow_value_extends]) >>
  rpt strip_tac >> first_x_assum drule >>
  Cases_on ‘ALOOKUP flow.captured t’ >> simp[] >>
  rename1 ‘ALOOKUP flow.captured t = SOME cap’ >> Cases_on ‘cap’ >> simp[] >>
  strip_tac >> qexists_tac ‘ref’ >> simp[] >>
  metis_tac[core_reference_type_extends, CONJUNCT1 core_flow_value_extends]
QED

Theorem core_flow_value_shell_layouts:
  (∀env heap self flow ghost fact v next prev owner witness old.
     (∀x shell other. ALOOKUP flow.shells x = SOME shell ∧
       ALOOKUP next.shells x = SOME other ⇒ other.shell_slots = shell.shell_slots) ∧
     core_flow_value_typed env heap self flow ghost fact v ∧
     core_flow_value_typed env prev owner next witness fact old ⇒
     core_flow_value_typed env heap self next ghost fact v) ∧
  (∀env heap self flow ghost facts vs next prev owner witness old.
     (∀x shell other. ALOOKUP flow.shells x = SOME shell ∧
       ALOOKUP next.shells x = SOME other ⇒ other.shell_slots = shell.shell_slots) ∧
     core_flow_values_typed env heap self flow ghost facts vs ∧
     core_flow_values_typed env prev owner next witness facts old ⇒
     core_flow_values_typed env heap self next ghost facts vs)
Proof
  ho_match_mp_tac core_flow_value_typed_ind >>
  simp[core_flow_value_typed_def, core_shell_slot_value_def] >>
  rw[] >> TRY (Cases_on ‘old’) >> fs[core_flow_value_typed_def] >> metis_tac[]
QED

Triviality core_shell_state_weaken:
  core_shell_state_typed env heap p ty shell ∧
  other.shell_slots = shell.shell_slots ∧
  EVERY (λslot. MEM slot shell.initialized) other.initialized ⇒
  core_shell_state_typed env heap p ty other
Proof
  rw[core_shell_state_typed_def, listTheory.EVERY_MEM] >> metis_tac[]
QED

Triviality core_flow_covers_shell:
  core_flow_covers expected actual ∧ ALOOKUP expected.shells x = SOME shell ⇒
  ∃other. ALOOKUP actual.shells x = SOME other ∧ other.shell_slots = shell.shell_slots ∧
    EVERY (λslot. MEM slot other.initialized) shell.initialized
Proof
  rw[core_flow_covers_def, listTheory.EVERY_MEM] >>
  drule alistTheory.ALOOKUP_MEM >> strip_tac >>
  first_x_assum (qspec_then ‘(x,shell)’ mp_tac) >>
  Cases_on ‘ALOOKUP actual.shells x’ >> simp[]
QED

Theorem core_flow_covers_witness:
  core_flow_covers expected actual ∧ core_flow_witness_typed env heap actual ghost ⇒
  core_flow_witness_typed env heap expected ghost
Proof
  strip_tac >>
  simp[core_flow_witness_typed_def] >> conj_tac
  >- gvs[core_flow_covers_def, core_flow_witness_typed_def, listTheory.EVERY_MEM] >>
  rpt strip_tac >> drule_all core_flow_covers_shell >> strip_tac >>
  fs[core_flow_witness_typed_def] >>
  first_x_assum drule >> strip_tac >>
  irule core_shell_state_weaken >> qexists_tac ‘other’ >> simp[]
QED

Theorem core_flow_covers_value:
  core_flow_covers expected actual ∧ core_flow_witness_typed env heap actual ghost ∧
  ALOOKUP expected.values x = SOME want ∧ ALOOKUP actual.values x = SOME have ∧
  core_flow_value_typed env heap self actual ghost have v ∧
  core_flow_value_typed env prev owner expected witness want old ⇒
  core_flow_value_typed env heap self expected ghost want v
Proof
  strip_tac >>
  ‘case want of CoreUnassigned => T
              | CoreReady => core_flow_ready actual have
              | _ => want = have’ by
    (‘MEM (x,want) expected.values’ by metis_tac[alistTheory.ALOOKUP_MEM] >>
     fs[core_flow_covers_def, listTheory.EVERY_MEM, core_flow_atom_def] >>
     qpat_x_assum ‘∀e. MEM e expected.values ⇒ _’
       (qspec_then ‘(x,want)’ mp_tac) >> simp[]) >>
  ‘∀id shell other. ALOOKUP actual.shells id = SOME shell ∧
     ALOOKUP expected.shells id = SOME other ⇒ other.shell_slots = shell.shell_slots’ by
    (rpt strip_tac >> drule_all core_flow_covers_shell >> simp[]) >>
  Cases_on ‘want’ >> gvs[]
  >- metis_tac[core_flow_value_typed_def, CONJUNCT1 core_flow_ready_sound]
  >- simp[core_flow_value_typed_def]
  >> (irule (CONJUNCT1 core_flow_value_shell_layouts) >> conj_tac
      >- (qexists_tac ‘actual’ >> conj_tac >> first_assum ACCEPT_TAC)
      >- (qexistsl_tac [‘old’,‘owner’,‘prev’,‘witness’] >> simp[]))
QED

Triviality core_flow_covers_capture:
  core_flow_covers expected actual ∧ ALL_DISTINCT (MAP FST actual.captured) ∧
  ALOOKUP expected.captured t = SOME cap ⇒ ALOOKUP actual.captured t = SOME cap
Proof
  strip_tac >> irule alistTheory.ALOOKUP_ALL_DISTINCT_MEM >> simp[] >>
  fs[core_flow_covers_def, listTheory.EVERY_MEM] >> metis_tac[alistTheory.ALOOKUP_MEM]
QED

Theorem core_flow_state_covers:
  core_flow_state_typed env prev ctx outer expected witness old ∧
  core_flow_state_typed env heap ctx outer actual ghost st ∧
  ALL_DISTINCT (MAP FST actual.captured) ∧ core_flow_covers expected actual ⇒
  core_flow_state_typed env heap ctx outer expected ghost st
Proof
  strip_tac >> fs[core_flow_state_typed_def] >>
  drule_all core_flow_covers_witness >> strip_tac >>
  simp[] >> conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum ‘∀x ty. ALOOKUP ctx.bindings x = SOME ty ⇒
        ∃fact b. ALOOKUP expected.values x = SOME fact ∧ _’ drule >> strip_tac >>
      qpat_x_assum ‘∀x ty. ALOOKUP ctx.bindings x = SOME ty ⇒
        ∃fact b. ALOOKUP actual.values x = SOME fact ∧ _’ drule >> strip_tac >>
      simp[] >> irule core_flow_covers_value >>
      first_assum (irule_at Any) >>
      first_assum (irule_at Any) >>
      first_assum (irule_at Any) >> simp[]) >>
  rpt strip_tac >>
  qpat_x_assum ‘∀t ty. ALOOKUP ctx.targets t = SOME ty ⇒
    case ALOOKUP expected.captured t of NONE => F | _ => _’ drule >>
  Cases_on ‘ALOOKUP expected.captured t’ >> simp[] >>
  rename1 ‘ALOOKUP expected.captured t = SOME cap’ >>
  drule_all core_flow_covers_capture >> strip_tac >>
  qpat_x_assum ‘∀t ty. ALOOKUP ctx.targets t = SOME ty ⇒
    case ALOOKUP actual.captured t of NONE => F | _ => _’ drule >>
  Cases_on ‘cap’ >> simp[] >> rpt strip_tac >>
  qexists_tac ‘ref’ >> simp[] >>
  irule (CONJUNCT1 core_flow_value_shell_layouts) >> conj_tac
  >- (qexists_tac ‘actual’ >> simp[] >>
      rpt strip_tac >> drule_all core_flow_covers_shell >> simp[])
  >- metis_tac[]
QED

Theorem core_flow_leave_value_typed:
  (∀ctx flow fact env heap self ghost v next out.
     core_flow_witness_typed env heap flow ghost ∧
     (∀x. core_flow_live ctx x ⇒ ALOOKUP next.shells x = ALOOKUP flow.shells x) ∧
     core_flow_value_typed env heap self flow ghost fact v ∧
     core_flow_leave_value ctx flow fact = SOME out ⇒
     core_flow_value_typed env heap self next ghost out v) ∧
  (∀ctx flow facts env heap self ghost vs next outs.
     core_flow_witness_typed env heap flow ghost ∧
     (∀x. core_flow_live ctx x ⇒ ALOOKUP next.shells x = ALOOKUP flow.shells x) ∧
     core_flow_values_typed env heap self flow ghost facts vs ∧
     core_flow_leave_values ctx flow facts = SOME outs ⇒
     core_flow_values_typed env heap self next ghost outs vs)
Proof
  ho_match_mp_tac core_flow_leave_value_ind >>
  rpt conj_tac >> rw[core_flow_leave_value_def, AllCaseEqs()] >>
  TRY (Cases_on ‘vs’) >>
  gvs[core_flow_value_typed_def]
  >- (irule (CONJUNCT1 core_flow_ready_sound) >>
      map_every qexists_tac [‘CoreShell x’, ‘flow’, ‘ghost’] >>
      simp[core_flow_value_typed_def, core_flow_ready_def] >> metis_tac[])
  >- (‘core_ready_value env heap self v’ by
       (irule (CONJUNCT1 core_flow_ready_sound) >>
        map_every qexists_tac [‘CoreShellSlot x slot’, ‘flow’, ‘ghost’] >>
        simp[core_flow_value_typed_def] >> metis_tac[]) >>
      fs[core_shell_slot_value_def] >> gvs[core_ready_value_def, core_flow_access_ok_def])
  >- simp[core_ready_value_def]
  >- fs[core_flow_witness_typed_def, listTheory.EVERY_MEM]
QED

Triviality core_flow_leave_binding_defined:
  ∀bindings out ctx flow x fact.
    core_flow_leave_bindings ctx flow bindings = SOME out ∧
    core_flow_live ctx x ∧ ALOOKUP bindings x = SOME fact ⇒
    ∃value. core_flow_leave_value ctx flow fact = SOME value
Proof
  Induct >> simp[core_flow_leave_bindings_def] >>
  Cases >> simp[core_flow_leave_bindings_def, AllCaseEqs()] >>
  rw[] >> gvs[] >> first_x_assum drule_all >> simp[]
QED

Triviality core_flow_leave_capture_defined:
  ∀captured out ctx flow t cap.
    core_flow_leave_captures ctx flow captured = SOME out ∧
    ALOOKUP ctx.targets t ≠ NONE ∧ ALOOKUP captured t = SOME cap ⇒
    ∃target. core_flow_leave_target ctx flow cap = SOME target
Proof
  Induct >> simp[core_flow_leave_captures_def] >>
  Cases >> simp[core_flow_leave_captures_def, AllCaseEqs(), optionTheory.IS_NONE_EQ_NONE] >>
  rw[] >> gvs[] >> first_x_assum drule_all >> simp[]
QED

Triviality core_flow_leave_scope_witness:
  core_flow_witness_typed env heap flow ghost ∧ core_flow_leave_scope ctx flow = SOME next ⇒
  core_flow_witness_typed env heap next ghost
Proof
  strip_tac >> drule scope_projection_lookups >> strip_tac >>
  gvs[core_flow_witness_typed_def, listTheory.EVERY_MEM, listTheory.MEM_FILTER] >>
  rpt strip_tac >> Cases_on ‘core_flow_live ctx x’ >> fs[] >>
  first_x_assum drule >> simp[]
QED

Theorem core_heap_typed_scope_update[simp]:
  core_heap_typed env heap (st with scopes := scopes) ⇔ core_heap_typed env heap st
Proof
  simp[core_heap_typed_def, core_heap_header_def, core_heap_allocation_typed_def,
       core_heap_word_typed_def, read_memory_word_def, memory_load_def, memory_read_def]
QED

Theorem core_flow_state_push_scope:
  core_flow_state_typed env heap ctx outer flow ghost st ⇒
  ∃local_types. ctx.bindings = local_types ++ FLAT outer ∧
    core_flow_state_typed env heap ctx (local_types :: outer) flow ghost (push_scope st)
Proof
  rw[core_flow_state_typed_def] >>
  ‘∃local_types. ctx.bindings = local_types ++ FLAT outer ∧
    LIST_REL (core_scope_typed (core_runtime_value_type env heap))
      (local_types :: outer) st.scopes’ by fs[core_scope_frame_typed_def] >>
  qexists_tac ‘local_types’ >>
  ‘core_scope_frame_typed (core_runtime_value_type env heap) ctx (local_types :: outer)
    (push_scope st)’ by (irule core_scope_frame_push >> simp[]) >>
  gvs[push_scope_def, lookup_binding_def]
QED

Theorem core_flow_state_project:
  core_flow_state_typed env heap inner inner_outer flow ghost st ∧
  core_flow_leave_scope ctx flow = SOME next ∧
  core_heap_typed env heap view ∧
  core_scope_frame_typed (core_runtime_value_type env heap) ctx outer view ∧
  view.targets = st.targets ∧ view.frame.self_address = st.frame.self_address ∧
  (∀x. core_flow_live ctx x ⇒ ALOOKUP inner.bindings x = ALOOKUP ctx.bindings x ∧
    lookup_binding x view.scopes = lookup_binding x st.scopes) ∧
  (∀t ty. ALOOKUP ctx.targets t = SOME ty ⇒ ALOOKUP inner.targets t = SOME ty) ⇒
  core_flow_state_typed env heap ctx outer next ghost view
Proof
  strip_tac >>
  drule scope_projection_lookups >> strip_tac >>
  fs[core_flow_state_typed_def] >>
  ‘core_flow_witness_typed env heap next ghost’ by
    (irule core_flow_leave_scope_witness >>
     map_every qexists_tac [‘ctx’, ‘flow’] >> simp[]) >>
  simp[] >> rpt conj_tac
  >- (gen_tac >> Cases_on ‘core_flow_live ctx x’ >> gvs[core_flow_live_def])
  >- (rpt strip_tac >>
      ‘core_flow_live ctx x’ by simp[core_flow_live_def] >>
      qpat_x_assum ‘∀x. core_flow_live ctx x ⇒ _’ drule >> strip_tac >>
      ‘ALOOKUP inner.bindings x = SOME ty’ by simp[] >>
      qpat_x_assum ‘∀x ty. ALOOKUP inner.bindings x = SOME ty ⇒ _’ drule >> strip_tac >>
      ‘∃out. core_flow_leave_value ctx flow fact = SOME out’ by
        (fs[core_flow_leave_scope_def, AllCaseEqs()] >>
         drule_all core_flow_leave_binding_defined >> simp[]) >>
      qexists_tac ‘out’ >> simp[] >>
      irule (CONJUNCT1 core_flow_leave_value_typed) >>
      map_every qexists_tac [‘ctx’, ‘fact’, ‘flow’] >> simp[]) >>
  rpt strip_tac >>
  ‘ALOOKUP inner.targets t = SOME ty’ by simp[] >>
  qpat_x_assum ‘∀t ty. ALOOKUP inner.targets t = SOME ty ⇒ _’ drule >>
  Cases_on ‘ALOOKUP flow.captured t’ >> simp[] >>
  rename1 ‘ALOOKUP flow.captured t = SOME cap’ >>
  ‘ALOOKUP ctx.targets t ≠ NONE’ by simp[] >>
  ‘∃dest. core_flow_leave_target ctx flow cap = SOME dest’ by
    (fs[core_flow_leave_scope_def, AllCaseEqs()] >>
     drule_all core_flow_leave_capture_defined >> simp[]) >>
  Cases_on ‘cap’ >> fs[core_flow_leave_target_def, AllCaseEqs()]
  >- (strip_tac >>
      qpat_x_assum ‘∀x. core_flow_live ctx x ⇒ _’ drule >> gvs[]) >>
  rpt strip_tac >> qexists_tac ‘ref’ >> simp[] >>
  irule (CONJUNCT1 core_flow_leave_value_typed) >>
  first_assum (irule_at Any) >> qexists_tac ‘ctx’ >> simp[] >>
  rpt strip_tac >>
  qpat_x_assum ‘∀x. core_flow_live ctx x ∧ _ ∨ ¬core_flow_live ctx x ∧ ALOOKUP next.shells x = NONE’
    (qspec_then ‘x’ mp_tac) >> simp[]
QED

Theorem core_flow_state_leave_scope:
  core_flow_state_typed env heap inner (local_types::outer) flow ghost st ∧
  core_flow_leave_scope ctx flow = SOME next ∧
  ctx.bindings = local_types ++ FLAT outer ∧
  (∀x. core_flow_live ctx x ⇒ ALOOKUP inner.bindings x = ALOOKUP ctx.bindings x ∧
    lookup_binding x (pop_scopes st.scopes) = lookup_binding x st.scopes) ∧
  (∀t ty. ALOOKUP ctx.targets t = SOME ty ⇒ ALOOKUP inner.targets t = SOME ty) ⇒
  core_flow_state_typed env heap ctx outer next ghost (st with scopes := pop_scopes st.scopes)
Proof
  strip_tac >> irule core_flow_state_project >>
  first_assum (irule_at Any) >> first_assum (irule_at Any) >> simp[] >>
  fs[core_flow_state_typed_def, core_scope_frame_typed_def] >>
  Cases_on ‘st.scopes’ >> gvs[pop_scopes_def] >>
  qexists_tac ‘local_types’ >> simp[]
QED

(* Break and continue can leave additional bindings in the current scope.
 * Their flow summaries see only the bindings present at the block's entry. *)
Definition core_flow_scope_view_def:
  (core_flow_scope_view ctx [] = []) ∧
  (core_flow_scope_view ctx (scope::rest) =
    DRESTRICT scope {key | ∃x. core_flow_live ctx x ∧ key = ast_key x} :: rest)
End

Theorem core_flow_scope_view_pop[simp]:
  pop_scopes (core_flow_scope_view ctx scopes) = pop_scopes scopes
Proof
  Cases_on ‘scopes’ >> simp[core_flow_scope_view_def, pop_scopes_def]
QED

Triviality core_flow_scope_view_lookup:
  core_flow_live ctx x ⇒
  lookup_binding x (core_flow_scope_view ctx scopes) = lookup_binding x scopes
Proof
  Cases_on ‘scopes’ >> simp[core_flow_scope_view_def, lookup_binding_def,
    FLOOKUP_DRESTRICT, ast_key_injective]
QED

Theorem core_flow_scope_view_compose:
  core_context_extends ctx mid ⇒
  core_flow_scope_view ctx (core_flow_scope_view mid scopes) = core_flow_scope_view ctx scopes
Proof
  Cases_on ‘scopes’ >> simp[core_flow_scope_view_def] >>
  rw[core_context_extends_def] >>
  AP_TERM_TAC >>
  simp[EXTENSION, core_flow_live_def, optionTheory.IS_SOME_EXISTS] >> metis_tac[]
QED

Theorem core_flow_scope_view_typed:
  core_scope_frame_typed has_core_type ctx outer st ⇒
  core_flow_scope_view ctx st.scopes = st.scopes
Proof
  rw[core_scope_frame_typed_def] >> Cases_on ‘st.scopes’ >> gvs[core_flow_scope_view_def] >>
  simp[fmap_eq_flookup, FLOOKUP_DRESTRICT] >> gen_tac >>
  rename1 ‘FLOOKUP scope key’ >>
  ‘key = ast_key (AstId key)’ by simp[ast_key_def] >>
  ‘case ALOOKUP local_types (AstId key) of
     NONE => FLOOKUP scope key = NONE
   | SOME ty => ∃b. FLOOKUP scope key = SOME b ∧ b.binding_type = ty ∧
       has_core_type ty b.binding_value’ by
    (fs[core_scope_typed_def] >> first_x_assum (qspec_then ‘AstId key’ mp_tac) >> simp[ast_key_def]) >>
  Cases_on ‘ALOOKUP local_types (AstId key)’ >> fs[] >>
  simp[core_flow_live_def, ALOOKUP_APPEND] >>
  qexists_tac ‘AstId key’ >> simp[ast_key_def]
QED

Triviality core_scope_typed_restrict:
  core_scope_typed has_core_type (added ++ types) scope ∧
  ctx.bindings = types ++ FLAT outer ∧
  ALL_DISTINCT (MAP FST (added ++ ctx.bindings)) ⇒
  core_scope_typed has_core_type types
    (DRESTRICT scope {key | ∃x. core_flow_live ctx x ∧ key = ast_key x})
Proof
  simp[core_scope_typed_def, FLOOKUP_DRESTRICT,
    ast_key_injective, core_flow_live_def, ALOOKUP_APPEND,
    listTheory.ALL_DISTINCT_APPEND, listTheory.EVERY_MEM, listTheory.MEM_MAP] >>
  strip_tac >> gen_tac >>
  qpat_x_assum ‘∀x. (case (case ALOOKUP added x of NONE => _ | SOME _ => _) of
      NONE => _ | SOME _ => _)’ (qspec_then ‘x’ mp_tac) >>
  Cases_on ‘ALOOKUP added x’ >> Cases_on ‘ALOOKUP types x’ >>
  Cases_on ‘ALOOKUP (FLAT outer) x’ >> gvs[listTheory.MEM_APPEND] >>
  metis_tac[ALOOKUP_MEM, pairTheory.FST]
QED

Theorem core_flow_state_project_current:
  core_flow_state_typed env heap inner outer flow ghost st ∧
  inner.bindings = added ++ ctx.bindings ∧ ctx.bindings = types ++ FLAT outer ∧
  ALL_DISTINCT (MAP FST inner.bindings) ∧
  core_context_extends ctx inner ∧
  core_flow_leave_scope ctx flow = SOME next ⇒
  core_flow_state_typed env heap ctx outer next ghost
    (st with scopes := core_flow_scope_view ctx st.scopes)
Proof
  strip_tac >>
  ‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
  irule core_flow_state_project >>
  first_assum (irule_at Any) >> first_assum (irule_at Any) >>
  fs[core_context_extends_def, core_flow_live_def, core_flow_scope_view_lookup] >>
  conj_tac
  >- (fs[core_flow_state_typed_def, core_scope_frame_typed_def] >>
      Cases_on ‘st.scopes’ >> gvs[core_flow_scope_view_def] >>
      irule core_scope_typed_restrict >> conj_tac
      >- (qexists_tac ‘outer’ >> simp[]) >> qexists_tac ‘added’ >> simp[]) >>
  rpt strip_tac >>
  Cases_on ‘ALOOKUP ctx.bindings x’ >> gvs[core_flow_live_def] >>
  irule core_flow_scope_view_lookup >> simp[core_flow_live_def]
QED

Theorem core_flow_state_leave_checked_scope:
  core_flow_state_typed env heap inner (types::outer) flow ghost st ∧
  inner.bindings = added ++ ctx.bindings ∧ ctx.bindings = types ++ FLAT outer ∧
  ALL_DISTINCT (MAP FST inner.bindings) ∧ core_context_extends ctx inner ∧
  core_flow_leave_scope ctx flow = SOME next ⇒
  core_flow_state_typed env heap ctx outer next ghost (st with scopes := pop_scopes st.scopes)
Proof
  strip_tac >> irule core_flow_state_leave_scope >>
  first_assum (irule_at Any) >> first_assum (irule_at Any) >>
  fs[core_context_extends_def] >>
  qexists_tac ‘inner’ >> simp[] >>
  gen_tac >> strip_tac >>
  ‘∃ty. ALOOKUP ctx.bindings x = SOME ty’ by
    fs[core_flow_live_def, optionTheory.IS_SOME_EXISTS] >>
  strip_tac >>
  ‘ALOOKUP inner.bindings x = SOME ty’ by fs[] >>
  simp[] >>
  ‘ALOOKUP added x = NONE’ by
    (simp[ALOOKUP_NONE] >>
     ‘MEM x (MAP FST ctx.bindings)’ by
       (qpat_assum ‘ALOOKUP ctx.bindings x = SOME ty’ (mp_tac o MATCH_MP ALOOKUP_MEM) >>
        simp[listTheory.MEM_MAP] >> disch_tac >> qexists_tac ‘(x,ty)’ >> simp[]) >>
     ‘ALL_DISTINCT (MAP FST (added ++ ctx.bindings))’ by gvs[] >>
     qpat_x_assum ‘ALL_DISTINCT (MAP FST (added ++ ctx.bindings))’
       (mp_tac o REWRITE_RULE [listTheory.MAP_APPEND, listTheory.ALL_DISTINCT_APPEND]) >>
     strip_tac >> qpat_x_assum ‘∀e. MEM e (MAP FST added) ⇒ _’
       (qspec_then ‘x’ mp_tac) >> simp[]) >>
  fs[core_flow_state_typed_def, core_scope_frame_typed_def] >>
  Cases_on ‘st.scopes’ >> gvs[pop_scopes_def, lookup_binding_def] >>
  fs[core_scope_typed_def] >>
  qpat_x_assum ‘∀x. (case ALOOKUP added x of NONE => _ | SOME _ => _)’
    (qspec_then ‘x’ mp_tac) >> simp[]
QED

Triviality core_flow_join_shell:
  ALOOKUP (core_flow_join left right).shells x = SOME shell ⇒
  ∃old. ALOOKUP left.shells x = SOME old ∧ old.shell_slots = shell.shell_slots ∧
    EVERY (λs. MEM s old.initialized) shell.initialized ∧
    ∀other. ALOOKUP right.shells x = SOME other ⇒
      EVERY (λs. MEM s other.initialized) shell.initialized
Proof
  Cases_on ‘ALOOKUP left.shells x’ >> simp[join_shells_lookup] >>
  Cases_on ‘ALOOKUP right.shells x’ >>
  rw[listTheory.EVERY_MEM, listTheory.MEM_FILTER] >> gvs[listTheory.MEM_FILTER]
QED

Theorem core_flow_join_witness_left:
  core_flow_witness_typed env heap left ghost ⇒
  core_flow_witness_typed env heap (core_flow_join left right) ghost
Proof
  strip_tac >> simp[core_flow_witness_typed_def] >> conj_tac
  >- fs[core_flow_join_def, core_flow_witness_typed_def,
        listTheory.EVERY_MEM, listTheory.MEM_FILTER] >>
  rpt strip_tac >> drule core_flow_join_shell >> strip_tac >>
  fs[core_flow_witness_typed_def] >> first_x_assum drule >> strip_tac >>
  irule core_shell_state_weaken >> qexists_tac ‘old’ >> simp[]
QED

Theorem core_flow_join_witness_right:
  core_flow_witness_typed env heap right ghost ∧
  (∀x old. ALOOKUP left.shells x = SOME old ⇒
    ∃other. ALOOKUP right.shells x = SOME other ∧ other.shell_slots = old.shell_slots) ⇒
  core_flow_witness_typed env heap (core_flow_join left right) ghost
Proof
  strip_tac >> simp[core_flow_witness_typed_def] >> conj_tac
  >- fs[core_flow_join_def, core_flow_witness_typed_def,
        listTheory.EVERY_MEM, listTheory.MEM_FILTER] >>
  rpt strip_tac >> drule core_flow_join_shell >> strip_tac >>
  qpat_x_assum ‘∀x old. ALOOKUP left.shells x = SOME old ⇒ _’ drule >> strip_tac >>
  fs[core_flow_witness_typed_def] >>
  ‘core_shell_state_typed env heap (FST (ghost.shell_locations x))
    (SND (ghost.shell_locations x)) other’ by
    (qpat_x_assum ‘∀x shell. ALOOKUP right.shells x = SOME shell ⇒ _’ drule >> simp[]) >>
  irule core_shell_state_weaken >> qexists_tac ‘other’ >> simp[]
QED

Theorem core_flow_join_fact_left:
  (∀env heap self flow ghost fact v other.
     core_flow_value_typed env heap self flow ghost fact v ⇒
     core_flow_value_typed env heap self (core_flow_join flow other) ghost fact v) ∧
  (∀env heap self flow ghost facts vs other.
     core_flow_values_typed env heap self flow ghost facts vs ⇒
     core_flow_values_typed env heap self (core_flow_join flow other) ghost facts vs)
Proof
  ho_match_mp_tac core_flow_value_typed_ind >>
  simp[core_flow_value_typed_def] >> rw[] >>
  gvs[join_shells_lookup, core_shell_slot_value_def] >> metis_tac[]
QED

Triviality core_flow_join_value_left:
  core_flow_witness_typed env heap left ghost ∧
  core_flow_value_typed env heap self left ghost fact v ⇒
  core_flow_value_typed env heap self (core_flow_join left right) ghost
    (core_flow_join_value left right fact other) v
Proof
  strip_tac >> simp[core_flow_join_value_def] >>
  IF_CASES_TAC >> simp[]
  >- metis_tac[CONJUNCT1 core_flow_join_fact_left] >>
  IF_CASES_TAC >> simp[core_flow_value_typed_def] >>
  ‘core_ready_value env heap self v’ by
    (irule (CONJUNCT1 core_flow_ready_sound) >>
     map_every qexists_tac [‘fact’, ‘left’, ‘ghost’] >> fs[]) >>
  Cases_on ‘fact’ >> Cases_on ‘other’ >>
  gvs[core_flow_value_typed_def, core_flow_access_ok_def]
QED

Triviality core_flow_join_value_right:
  core_flow_witness_typed env heap right ghost ∧
  core_flow_value_typed env prev owner left witness fact old ∧
  core_flow_value_typed env heap self right ghost other v ∧
  (∀x shell. ALOOKUP left.shells x = SOME shell ⇒
    ∃r. ALOOKUP right.shells x = SOME r ∧ r.shell_slots = shell.shell_slots) ⇒
  core_flow_value_typed env heap self (core_flow_join left right) ghost
    (core_flow_join_value left right fact other) v
Proof
  strip_tac >> simp[core_flow_join_value_def] >>
  IF_CASES_TAC >> simp[]
  >- (irule (CONJUNCT1 core_flow_value_shell_layouts) >> conj_tac
      >- (qexists_tac ‘right’ >> simp[] >> rpt strip_tac >>
          drule core_flow_join_shell >> strip_tac >>
          qpat_x_assum ‘∀x shell. ALOOKUP left.shells x = SOME shell ⇒ _’ drule >>
          simp[] >> metis_tac[])
      >- (map_every qexists_tac [‘old’, ‘owner’, ‘prev’, ‘witness’] >>
          gvs[CONJUNCT1 core_flow_join_fact_left])) >>
  IF_CASES_TAC >> simp[core_flow_value_typed_def] >>
  ‘core_ready_value env heap self v’ by
    (irule (CONJUNCT1 core_flow_ready_sound) >>
     map_every qexists_tac [‘other’, ‘right’, ‘ghost’] >> fs[]) >>
  Cases_on ‘fact’ >> Cases_on ‘other’ >>
  gvs[core_flow_value_typed_def, core_flow_access_ok_def]
QED

Theorem core_flow_state_join_left:
  core_flow_state_typed env heap ctx outer left ghost st ⇒
  core_flow_state_typed env heap ctx outer (core_flow_join left right) ghost st
Proof
  strip_tac >> fs[core_flow_state_typed_def] >>
  ‘core_flow_witness_typed env heap (core_flow_join left right) ghost’ by
    simp[core_flow_join_witness_left] >>
  ‘(core_flow_join left right).captured = left.captured’ by simp[core_flow_join_def] >>
  simp[join_values_lookup, optionTheory.IS_SOME_MAP] >> conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum ‘∀x ty. ALOOKUP ctx.bindings x = SOME ty ⇒ _’ drule >> strip_tac >>
      qexistsl_tac [‘core_flow_join_value left right fact (core_flow_atom right (BoundAtom x))’,
                    ‘b’] >>
      simp[] >> irule core_flow_join_value_left >> simp[]) >>
  rpt strip_tac >>
  qpat_x_assum ‘∀t ty. ALOOKUP ctx.targets t = SOME ty ⇒ _’ drule >>
  Cases_on ‘ALOOKUP left.captured t’ >> simp[] >>
  rename1 ‘ALOOKUP left.captured t = SOME cap’ >>
  Cases_on ‘cap’ >> simp[] >> rpt strip_tac >>
  qexists_tac ‘ref’ >> simp[CONJUNCT1 core_flow_join_fact_left]
QED

Theorem core_flow_state_join_right:
  core_flow_state_typed env prev ctx outer left witness old ∧
  core_flow_state_typed env heap ctx outer right ghost st ∧
  (∀x shell. ALOOKUP left.shells x = SOME shell ⇒
    ∃r. ALOOKUP right.shells x = SOME r ∧ r.shell_slots = shell.shell_slots) ∧
  (∀t ty. ALOOKUP ctx.targets t = SOME ty ⇒ ALOOKUP left.captured t = ALOOKUP right.captured t) ⇒
  core_flow_state_typed env heap ctx outer (core_flow_join left right) ghost st
Proof
  strip_tac >> fs[core_flow_state_typed_def] >>
  ‘core_flow_witness_typed env heap (core_flow_join left right) ghost’ by
    (irule core_flow_join_witness_right >> simp[]) >>
  ‘(core_flow_join left right).captured = left.captured’ by simp[core_flow_join_def] >>
  simp[join_values_lookup, optionTheory.IS_SOME_MAP] >> conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum ‘∀x ty. ALOOKUP ctx.bindings x = SOME ty ⇒
        ∃fact b. ALOOKUP left.values x = SOME fact ∧ _’ drule >> strip_tac >>
      qpat_x_assum ‘∀x ty. ALOOKUP ctx.bindings x = SOME ty ⇒
        ∃fact b. ALOOKUP right.values x = SOME fact ∧ _’ drule >> strip_tac >>
      rename1 ‘ALOOKUP right.values x = SOME rfact’ >>
      rename1 ‘lookup_binding x st.scopes = SOME current’ >>
      qexistsl_tac [‘core_flow_join_value left right fact rfact’, ‘current’] >>
      simp[core_flow_atom_def] >>
      irule core_flow_join_value_right >>
      first_assum (irule_at Any) >> first_assum (irule_at Any) >> simp[]) >>
  rpt strip_tac >>
  qpat_x_assum ‘∀t ty. ALOOKUP ctx.targets t = SOME ty ⇒
    case ALOOKUP right.captured t of NONE => F
      | SOME (CoreBindingTarget x) => FLOOKUP old.targets (ast_key t) = _ ∧ _
      | _ => _’ drule >>
  qpat_x_assum ‘∀t ty. ALOOKUP ctx.targets t = SOME ty ⇒
    case ALOOKUP right.captured t of NONE => F
      | SOME (CoreBindingTarget x) => FLOOKUP st.targets (ast_key t) = _ ∧ _
      | _ => _’ drule >>
  ‘ALOOKUP left.captured t = ALOOKUP right.captured t’ by simp[] >>
  Cases_on ‘ALOOKUP right.captured t’ >> simp[] >>
  rename1 ‘ALOOKUP right.captured t = SOME cap’ >>
  Cases_on ‘cap’ >> simp[] >> rpt strip_tac >>
  rename1 ‘FLOOKUP st.targets (ast_key t) = SOME (ValueTarget current)’ >>
  rename1 ‘FLOOKUP old.targets (ast_key t) = SOME (ValueTarget prior)’ >>
  qexists_tac ‘current’ >> simp[] >>
  irule (CONJUNCT1 core_flow_value_shell_layouts) >> conj_tac
  >- (qexists_tac ‘right’ >> simp[] >> rpt strip_tac >>
      drule core_flow_join_shell >> strip_tac >>
      qpat_x_assum ‘∀x shell. ALOOKUP left.shells x = SOME shell ⇒ _’ drule >>
      simp[] >> metis_tac[])
  >- (map_every qexists_tac [‘ReferenceValue prior’, ‘old.frame.self_address’, ‘prev’, ‘witness’] >>
      simp[CONJUNCT1 core_flow_join_fact_left])
QED

Theorem core_flow_value_preserved_by_shell_layouts:
  (∀env heap self flow ghost fact v next.
     core_flow_value_typed env heap self flow ghost fact v ∧
     (∀x shell. ALOOKUP flow.shells x = SOME shell ⇒
       ∃other. ALOOKUP next.shells x = SOME other ∧ other.shell_slots = shell.shell_slots) ⇒
     core_flow_value_typed env heap self next ghost fact v) ∧
  (∀env heap self flow ghost facts vs next.
     core_flow_values_typed env heap self flow ghost facts vs ∧
     (∀x shell. ALOOKUP flow.shells x = SOME shell ⇒
       ∃other. ALOOKUP next.shells x = SOME other ∧ other.shell_slots = shell.shell_slots) ⇒
     core_flow_values_typed env heap self next ghost facts vs)
Proof
  ho_match_mp_tac core_flow_value_typed_ind >>
  simp[core_flow_value_typed_def, core_shell_slot_value_def] >>
  rw[] >> metis_tac[]
QED

Triviality core_flow_join_value_right_from_layouts:
  core_flow_witness_typed env heap right ghost ∧
  core_flow_value_typed env heap self right ghost other v ∧
  (∀x. OPTION_MAP (λs. s.shell_slots) (ALOOKUP left.shells x) =
       OPTION_MAP (λs. s.shell_slots) (ALOOKUP right.shells x)) ⇒
  core_flow_value_typed env heap self (core_flow_join left right) ghost
    (core_flow_join_value left right fact other) v
Proof
  strip_tac >> simp[core_flow_join_value_def] >>
  IF_CASES_TAC >> simp[]
  >- (irule (cj 1 core_flow_value_preserved_by_shell_layouts) >>
      qexists_tac ‘right’ >> simp[] >>
      rpt strip_tac >>
      qpat_x_assum ‘∀x. OPTION_MAP _ _ = _’ (qspec_then ‘x’ mp_tac) >>
      Cases_on ‘ALOOKUP left.shells x’ >> simp[join_shells_lookup] >> rw[]) >>
  IF_CASES_TAC >> simp[core_flow_value_typed_def] >>
  ‘core_ready_value env heap self v’ by
    (irule (cj 1 core_flow_ready_sound) >>
     map_every qexists_tac [‘other’, ‘right’, ‘ghost’] >> fs[]) >>
  Cases_on ‘fact’ >> Cases_on ‘other’ >>
  gvs[core_flow_value_typed_def, core_flow_access_ok_def]
QED

Triviality core_shell_slot_at_unique:
  wf_core_environment env ∧ core_shell_layout env ty n layout ∧
  core_shell_slot_at layout i = SOME slot ∧ core_shell_slot_at layout j = SOME slot ⇒ i = j
Proof
  Cases_on ‘ty’ >> gvs[core_shell_layout_def]
  >- (qmatch_goalsub_rename_tac ‘ArrayT _ len’ >> Cases_on ‘len’ >>
      simp[core_shell_layout_def] >> rw[] >> gvs[core_shell_slot_at_def, AllCaseEqs()]) >>
  rw[core_shell_slot_at_def, listTheory.oEL_THM, AllCaseEqs()] >> gvs[] >>
  ‘ALL_DISTINCT (MAP FST fields)’ by
    (fs[wf_core_environment_def, lookup_struct_def, AllCaseEqs()] >>
     imp_res_tac ALOOKUP_MEM >> fs[listTheory.EVERY_MEM] >>
     first_x_assum drule >> simp[wf_type_declaration_def]) >>
  drule listTheory.ALL_DISTINCT_EL_IMP >>
  disch_then (qspecl_then [‘i’,‘j’] mp_tac) >>
  gvs[core_shell_slot_at_def, listTheory.oEL_THM, AllCaseEqs()]
QED

Theorem core_flow_state_initialize_shell:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  ALOOKUP flow.shells owner = SOME shell ∧ ghost.shell_locations owner = (p,ty) ∧
  core_shell_slot_at shell.shell_slots i = SOME slot ∧
  core_heap_slot_address p ty i ∈ heap.initialized_words ⇒
  core_flow_state_typed env heap ctx outer
    (flow with shells :=
      (owner, shell with initialized := slot :: shell.initialized) :: core_flow_forget owner flow.shells)
    ghost st
Proof
  strip_tac >>
  qabbrev_tac ‘out = flow with shells :=
    (owner, shell with initialized := slot :: shell.initialized) :: core_flow_forget owner flow.shells’ >>
  ‘∀x. ALOOKUP out.shells x = if x = owner then SOME (shell with initialized := slot :: shell.initialized)
                                             else ALOOKUP flow.shells x’ by
    simp[Abbr ‘out’, flow_forget_lookup, EQ_SYM_EQ] >>
  ‘core_flow_witness_typed env heap out ghost’ by
    (fs[core_flow_state_typed_def, core_flow_witness_typed_def, Abbr ‘out’, flow_forget_lookup] >>
     rpt gen_tac >> rename1 ‘ALOOKUP flow.shells x’ >> Cases_on ‘x = owner’ >> gvs[] >>
     qpat_x_assum ‘∀x shell. ALOOKUP flow.shells x = SOME shell ⇒ _’
       (qspecl_then [‘owner’,‘shell’] mp_tac) >>
     simp[core_shell_state_typed_def] >> rpt strip_tac >> gvs[] >>
     rpt strip_tac >> gvs[] >>
     metis_tac[core_shell_slot_at_unique]) >>
  ‘∀fact v. core_flow_value_typed env heap st.frame.self_address flow ghost fact v ⇒
     core_flow_value_typed env heap st.frame.self_address out ghost fact v’ by
    (rpt strip_tac >> irule (CONJUNCT1 core_flow_value_preserved_by_shell_layouts) >>
     qexists_tac ‘flow’ >> simp[] >> rw[]) >>
  fs[core_flow_state_typed_def] >>
  ‘out.values = flow.values ∧ out.captured = flow.captured’ by simp[Abbr ‘out’] >>
  simp[] >> conj_tac
  >- (rpt strip_tac >> first_x_assum drule >> strip_tac >> metis_tac[]) >>
  rpt strip_tac >> first_x_assum drule >>
  Cases_on ‘ALOOKUP flow.captured t’ >> simp[] >>
  rename1 ‘ALOOKUP flow.captured t = SOME cap’ >> Cases_on ‘cap’ >> simp[] >> metis_tac[]
QED

Theorem core_flow_state_join_right_same_layout:
  core_flow_state_typed env heap ctx outer right ghost st ∧
  (∀x. IS_SOME (ALOOKUP left.values x) ⇔ core_flow_live ctx x) ∧
  (∀x. OPTION_MAP (λs. s.shell_slots) (ALOOKUP left.shells x) =
       OPTION_MAP (λs. s.shell_slots) (ALOOKUP right.shells x)) ∧
  (∀t ty. ALOOKUP ctx.targets t = SOME ty ⇒ ALOOKUP left.captured t = ALOOKUP right.captured t) ⇒
  core_flow_state_typed env heap ctx outer (core_flow_join left right) ghost st
Proof
  strip_tac >> fs[core_flow_state_typed_def] >>
  ‘core_flow_witness_typed env heap (core_flow_join left right) ghost’ by
    (irule core_flow_join_witness_right >> simp[] >>
     rpt strip_tac >> qpat_x_assum ‘∀x. OPTION_MAP _ _ = _’ (qspec_then ‘x’ mp_tac) >>
     Cases_on ‘ALOOKUP right.shells x’ >> simp[]) >>
  ‘(core_flow_join left right).captured = left.captured’ by simp[core_flow_join_def] >>
  simp[join_values_lookup, optionTheory.IS_SOME_MAP, core_flow_live_def] >> conj_tac
  >- (rpt strip_tac >>
      ‘IS_SOME (ALOOKUP left.values x)’ by simp[core_flow_live_def] >>
      fs[optionTheory.IS_SOME_EXISTS] >>
      qpat_x_assum ‘∀x ty. ALOOKUP ctx.bindings x = SOME ty ⇒ _’ drule >> strip_tac >>
      qexists_tac ‘b’ >>
      simp[core_flow_atom_def] >> irule core_flow_join_value_right_from_layouts >> simp[]) >>
  rpt strip_tac >>
  ‘ALOOKUP left.captured t = ALOOKUP right.captured t’ by
    (qpat_x_assum ‘∀t ty. ALOOKUP ctx.targets t = SOME ty ⇒ _ = _’ (drule_then ACCEPT_TAC)) >>
  qpat_x_assum ‘∀t ty. ALOOKUP ctx.targets t = SOME ty ⇒
    case ALOOKUP right.captured t of NONE => F | SOME cap => _’ drule >>
  Cases_on ‘ALOOKUP right.captured t’ >> simp[] >>
  rename1 ‘ALOOKUP right.captured t = SOME cap’ >>
  Cases_on ‘cap’ >> simp[] >> strip_tac >>
  qexists_tac ‘ref’ >> simp[] >>
  irule (cj 1 core_flow_value_preserved_by_shell_layouts) >>
  qexists_tac ‘right’ >> simp[] >> rpt strip_tac >>
  qpat_x_assum ‘∀x. OPTION_MAP _ _ = _’ (qspec_then ‘x’ mp_tac) >>
  Cases_on ‘ALOOKUP left.shells x’ >> simp[join_shells_lookup] >> rw[]
QED
