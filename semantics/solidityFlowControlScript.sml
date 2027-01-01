Theory solidityFlowControl
Ancestors
  solidityABI solidityABIEncodeSafety solidityABISafety solidityCalldataSafety solidityCore solidityCoreExecutionContext solidityCoreFlow solidityCoreSafety solidityCoreWf
  solidityEntrySafety solidityEvaluator solidityEvaluatorProps solidityFlowSafety solidityFlowShape solidityFlowUpdate
  solidityImmutableSafety solidityMaterializationSafety solidityMemory solidityMemoryDefault
  solidityMemoryReadSafety solidityMemorySafety solidityMemoryUpdate solidityState
  solidityStorage solidityStorageCopySafety solidityStorageSafety solidityTypeSafety integer words
  solidityBandProps[qualified,ignore_grammar]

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

Triviality core_flow_result_normal_at:
  core_flow_state_typed env heap next outer flow ghost st ⇒
  core_flow_result_typed env boundary heap ctx next outer (core_flow_normal (SOME flow))
    (normal_result st gas)
Proof
  rw[core_flow_result_typed_def, core_flow_exit_state_def, normal_result_def, core_flow_normal_def] >>
  qexistsl_tac [‘heap’,‘ghost’] >> simp[]
QED

Theorem core_flow_result_normal:
  core_flow_state_typed env heap ctx outer flow ghost st ⇒
  core_flow_result_typed env boundary heap ctx ctx outer (core_flow_normal (SOME flow))
    (normal_result st gas)
Proof
  metis_tac[core_flow_result_normal_at]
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

Theorem core_flow_result_terminal:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [stmt] = SOME next ∧
  core_flow_check_leaf env creation ctx flow stmt = SOME exits ∧
  (stmt = BreakStmt ∨ stmt = ContinueStmt ∨ (∃code. stmt = PanicStmt code) ∨
   (∃a. stmt = RevertStmt a)) ⇒
  core_flow_result_typed env boundary heap ctx next outer exits (eval_stmt n env stmt st gas)
Proof
  strip_tac >> gvs[check_core_stmts_def, core_flow_check_leaf_def, AllCaseEqs()] >>
  simp[Once eval_block_def, simple_stmt_def]
  >- metis_tac[core_flow_result_loop_control]
  >- metis_tac[core_flow_result_loop_control]
  >- simp[core_flow_result_typed_def, abrupt_result_def]
  >- (Cases_on ‘a’ >> gvs[provisional_revert_payload_def] >>
      rename1 ‘ConstantAtom s’ >> Cases_on ‘s’ >>
      gvs[provisional_revert_payload_def, eval_atom_def, core_flow_result_typed_def, abrupt_result_def]) >>
  drule_all core_flow_atom_ready >> strip_tac >>
  Cases_on ‘v’ >> gvs[core_runtime_value_type_def, value_has_type_def] >>
  Cases_on ‘s’ >> gvs[core_runtime_value_type_def, value_has_type_def,
    core_flow_result_typed_def, abrupt_result_def]
QED

Theorem core_flow_result_pure_definitions:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty oper] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty oper) = SOME exits ∧
  (case oper of
     ScalarOperation _ _ _ _ => T
   | TupleOperation _ => T
   | TupleComponentOperation _ _ => T
   | _ => F) ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty oper) st gas)
Proof
  Cases_on ‘oper’ >> simp[] >> strip_tac
  >- (drule_all core_flow_scalar_progress >>
      disch_then (qspecl_then [‘n’,‘gas’] strip_assume_tac) >>
      gvs[]
      >- metis_tac[core_flow_result_normal_at] >>
      simp[core_flow_result_typed_def, abrupt_result_def])
  >- (drule_all core_flow_tuple_progress >>
      disch_then (qspecl_then [‘n’,‘gas’] strip_assume_tac) >>
      simp[] >> metis_tac[core_flow_result_normal_at]) >>
  drule_all core_flow_tuple_component_progress >>
  disch_then (qspecl_then [‘n’,‘gas’] strip_assume_tac) >>
  simp[] >> metis_tac[core_flow_result_normal_at]
QED

Theorem core_flow_result_capture_binding:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [CaptureBindingStmt t x] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (CaptureBindingStmt t x) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (CaptureBindingStmt t x) st gas)
Proof
  strip_tac >> drule_all core_capture_binding_progress >>
  disch_then (qspecl_then [‘n’,‘gas’,‘creation’] strip_assume_tac) >>
  simp[Once eval_block_def] >> fs[] >> metis_tac[core_flow_result_normal_at]
QED

Theorem core_flow_result_default_reference:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty (DefaultReferenceOperation loc item)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (DefaultReferenceOperation loc item)) =
    SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (DefaultReferenceOperation loc item)) st gas)
Proof
  simp[check_core_stmts_def, wf_core_operation_def, core_flow_check_leaf_def,
       core_flow_define_def, core_operation_atoms_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  ‘core_binding_type env (LocatedT loc item)’ by simp[core_binding_type_def] >>
  drule_all default_runtime_value_typed >> strip_tac >>
  simp[Once eval_block_def, simple_stmt_def, eval_operation_def] >>
  irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
  fs[fresh_core_id_def] >>
  conj_tac
  >- (Cases_on ‘v’ >> simp[core_runtime_value_type_def]) >>
  metis_tac[core_default_flow_typed]
QED

Theorem core_flow_result_default_memory:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  (st.band.violated ⇒ boundary "unsupported: reserved or out-of-range memory") ∧
  check_core_stmts env ctx [DefineStmt x ty (DefaultMemoryOperation item)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (DefaultMemoryOperation item)) =
    SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (DefaultMemoryOperation item)) st gas)
Proof
  simp[check_core_stmts_def, wf_core_operation_def, core_flow_check_leaf_def,
       core_flow_define_def, core_operation_atoms_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  ‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
  ‘memory_object_type item ∧ item ≠ FixedBytesT 1’ by
    (Cases_on ‘item’ >> gvs[located_type_ok_def, located_layout_ok_def,
       located_object_shape_def, memory_object_type_def, byte_sequence_type_def]) >>
  drule_all (cj 1 zero_value_progress) >>
  simp[Once eval_block_def, simple_stmt_def] >>
  Cases_on ‘zero_value env (LENGTH env.type_declarations) item st’ >> simp[]
  >- (rename1 ‘zero_value _ _ _ _ = INL result’ >> PairCases_on ‘result’ >>
      simp[] >> strip_tac >>
      drule (cj 1 zero_value_preserves_context) >> strip_tac >>
      ‘word_value env item result0 = INL (ReferenceValue (MemoryReference result0 item))’ by
        (Cases_on ‘item’ >> gvs[memory_object_type_def, word_value_def]) >>
      fs[core_heap_word_value_def] >>
      ‘core_flow_state_typed env heap1 ctx outer flow ghost result1’ by
        (irule core_flow_state_heap_extends >> simp[] >> qexistsl_tac [‘heap’,‘st’] >> simp[]) >>
      simp[core_flow_result_typed_def, normal_result_def, core_flow_normal_def,
           core_flow_exit_state_def] >> qexistsl_tac [‘heap1’,‘ghost’] >> simp[] >>
      irule core_flow_state_define >>
      fs[fresh_core_id_def, core_runtime_value_type_def, value_has_type_def,
         core_flow_value_typed_def, core_ready_value_def, core_ready_reference_def]) >>
  Cases_on ‘st.band.violated’ >>
  simp[core_flow_result_typed_def, abrupt_result_def, band_fail_def, DISJ_IMP_THM]
QED

Theorem core_flow_result_declared_reference:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty op] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty op) = SOME exits ∧
  (∃id. op = StateReferenceOperation id ∨ op = ImmutableReferenceOperation id) ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty op) st gas)
Proof
  simp[check_core_stmts_def, wf_core_operation_def, core_flow_check_leaf_def,
       core_flow_define_def, core_operation_atoms_def, AllCaseEqs()] >>
  strip_tac >> gvs[wf_core_operation_def, core_operation_atoms_def] >>
  simp[Once eval_block_def, simple_stmt_def, eval_operation_def]
  >- (Cases_on ‘lookup_state_variable env id’ >> gvs[] >>
      drule_all state_reference_typed >>
      disch_then (qspec_then ‘st.frame.self_address’ strip_assume_tac) >> simp[] >>
      irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
      Cases_on ‘id’ >>
      gvs[state_reference_def, fresh_core_id_def, core_runtime_value_type_def, core_reference_type_def,
         core_flow_value_typed_def, core_ready_reference_def, core_flow_access_ok_def]) >>
  Cases_on ‘ALOOKUP env.immutables id’ >> gvs[] >>
  irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
  simp[core_runtime_value_type_def, core_reference_type_def, core_flow_value_typed_def,
       core_ready_reference_def, core_flow_access_ok_def] >> fs[fresh_core_id_def]
QED

Theorem core_flow_result_storage_slot:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty (StorageSlotOperation item a)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (StorageSlotOperation item a)) =
    SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (StorageSlotOperation item a)) st gas)
Proof
  simp[check_core_stmts_def, wf_core_operation_def, core_flow_check_leaf_def,
       core_flow_define_def, core_operation_atoms_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  ‘core_flow_check_atoms env flow [a]’ by simp[core_flow_check_atoms_def] >>
  drule_all core_flow_atom_ready >> strip_tac >>
  Cases_on ‘v’ >> gvs[core_runtime_value_type_def, value_has_type_def, scalar_has_type_def,
     elementary_scalar_has_type_def] >>
  rename1 ‘eval_atom _ _ = SOME (ReferenceValue ref)’ >>
  simp[Once eval_block_def, simple_stmt_def, eval_operation_def, storage_slot_value_def] >>
  Cases_on ‘ref’ >> gvs[value_has_type_def, core_ready_value_def, core_ready_reference_def,
     scalar_has_type_def, elementary_scalar_has_type_def] >>
  rename1 ‘StorageReference backend owner slot offset rty layout’ >>
  Cases_on ‘backend’ >> Cases_on ‘offset’ >> gvs[value_has_type_def, storage_slot_value_def] >>
  irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
  fs[fresh_core_id_def, core_runtime_value_type_def, value_has_type_def, core_flow_value_typed_def,
     core_ready_value_def, scalar_has_type_def, elementary_scalar_has_type_def, integer_in_range_def] >>
  qspec_then ‘slot : 256 word’ mp_tac w2n_lt >>
  simp[dimword_def, fcpTheory.index_bit0, fcpTheory.finite_bit0,
       fcpTheory.index_one, fcpTheory.finite_one]
QED

Triviality core_flow_bind_read_storage:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ fresh_core_id ctx x ∧
  addr = st.frame.self_address ∧
  (ty = SingleType item ∧ IS_SOME (storage_bytes item) ∨
   ty = SingleType (LocatedT StorageLoc item) ∧ backend = PersistentStorage ∧ offset = 0 ∧
     located_type_ok env StorageLoc item) ∧ boundary "bad storage read" ⇒
  core_flow_result_typed env boundary heap ctx (bind_core_id x ty ctx) outer
    (core_flow_normal (SOME (core_flow_set_value x CoreReady flow)))
    (case outcome_result st (read_storage_reference env st.world item
            (StorageReference backend addr slot offset item layout)) of
       INL (v,next) => normal_result (define_binding x ty v next) gas
     | INR c => abrupt_result c initial gas)
Proof
  strip_tac >> simp[outcome_result_def, read_storage_reference_def]
  >- (‘¬located_object_shape StorageLoc item’ by
        (Cases_on ‘item’ >> gvs[storage_bytes_def, located_object_shape_def, byte_sequence_type_def]) >>
      simp[] >> Cases_on ‘read_storage_word env (lookup_storage slot
        (case backend of PersistentStorage => (lookup_account st.frame.self_address st.world.accounts).storage
                       | TransientStorage => lookup_transient_storage st.frame.self_address st.world.transient))
        offset item’ >> simp[]
      >- simp[core_flow_result_typed_def, abrupt_result_def] >>
      rename1 ‘read_storage_word _ _ _ _ = SOME scalar’ >>
      drule read_storage_word_encodable >> strip_tac >>
      ‘core_ready_value env heap st.frame.self_address (ScalarValue scalar)’ by
        (Cases_on ‘scalar’ >> simp[core_ready_value_def] >>
         rename1 ‘InternalFunctionValue choice’ >> Cases_on ‘choice’ >> gvs[]) >>
      irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
      fs[fresh_core_id_def, core_runtime_value_type_def, value_has_type_def, core_flow_value_typed_def]) >>
  fs[located_type_ok_def, located_layout_ok_def] >>
  irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
  fs[fresh_core_id_def, core_runtime_value_type_def, value_has_type_def, core_flow_value_typed_def,
     core_ready_value_def, core_ready_reference_def, located_type_ok_def, located_layout_ok_def]
QED

Triviality core_flow_result_read_storage_at:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ fresh_core_id ctx x ∧
  eval_atom st.scopes a = SOME (ReferenceValue (StorageReference backend addr slot offset item layout)) ∧
  addr = st.frame.self_address ∧
  (ty = SingleType item ∧ IS_SOME (storage_bytes item) ∨
   ty = SingleType (LocatedT StorageLoc item) ∧ backend = PersistentStorage ∧ offset = 0 ∧
     located_type_ok env StorageLoc item) ∧ boundary "bad storage read" ⇒
  core_flow_result_typed env boundary heap ctx (bind_core_id x ty ctx) outer
    (core_flow_normal (SOME (core_flow_set_value x CoreReady flow)))
    (eval_stmt n env (DefineStmt x ty (ReadOperation item a)) st gas)
Proof
  strip_tac >> simp[Once eval_block_def, simple_stmt_def, eval_operation_def] >>
  irule core_flow_bind_read_storage >> metis_tac[]
QED

Theorem core_flow_result_read_storage:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty (ReadOperation item a)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (ReadOperation item a)) = SOME exits ∧
  eval_atom st.scopes a = SOME (ReferenceValue (StorageReference backend addr slot offset held layout)) ∧
  boundary "bad storage read" ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (ReadOperation item a)) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def,
       AllCaseEqs()] >> strip_tac >> gvs[] >>
  ‘core_flow_check_atoms env flow [a]’ by simp[core_flow_check_atoms_def] >>
  Cases_on ‘∃loc obj. item = LocatedT loc obj’
  >- (gvs[wf_core_operation_def] >> drule_all core_flow_atom_ready >> strip_tac >>
      gvs[core_runtime_value_type_def, core_reference_type_def, value_has_type_def, storage_type_ok_def,
          elementary_storage_type_ok_def]) >>
  ‘wf_core_operation env ctx ty (ReadOperation item a) ⇔
    (if located_type_ok env StorageLoc item then ty = SingleType (LocatedT StorageLoc item) ∧
       (case a of BoundAtom id => storage_base (ALOOKUP ctx.bindings id) = SOME item | _ => F)
     else ty = SingleType item ∧ reference_scalar_type env item ∧ wf_core_atom env ctx (ReferenceType item) a)’ by
    (Cases_on ‘item’ >> gvs[wf_core_operation_def]) >>
  Cases_on ‘located_type_ok env StorageLoc item’ >> fs[]
  >- (Cases_on ‘a’ >> gvs[] >>
      rename1 ‘eval_atom st.scopes (BoundAtom id) = SOME _’ >>
      ‘ALOOKUP ctx.bindings id = SOME (ReferenceType item) ∨
       ALOOKUP ctx.bindings id = SOME (SingleType (LocatedT StorageLoc item))’ by
        fs[storage_base_def, AllCaseEqs()]
      >- (‘wf_core_atom env ctx (ReferenceType item) (BoundAtom id)’ by simp[wf_core_atom_def] >>
          drule_all core_flow_atom_ready >> strip_tac >>
          ‘storage_bytes item = NONE’ by
            (Cases_on ‘item’ >> gvs[storage_bytes_def, located_type_ok_def, located_layout_ok_def,
               located_object_shape_def, byte_sequence_type_def]) >>
          gvs[core_runtime_value_type_def, core_reference_type_def, value_has_type_def,
              core_ready_value_def, core_ready_reference_def] >>
          Cases_on ‘backend’ >> gvs[] >> irule core_flow_result_read_storage_at >> simp[] >> metis_tac[]) >>
      ‘wf_core_atom env ctx (SingleType (LocatedT StorageLoc item)) (BoundAtom id)’ by simp[wf_core_atom_def] >>
      drule_all core_flow_atom_ready >> strip_tac >>
      Cases_on ‘backend’ >> Cases_on ‘offset’ >>
      gvs[core_runtime_value_type_def, value_has_type_def, core_ready_value_def, core_ready_reference_def] >>
      irule core_flow_result_read_storage_at >> simp[] >> metis_tac[]) >>
  drule_all core_flow_atom_ready >> strip_tac >>
  gvs[core_runtime_value_type_def, core_reference_type_def, value_has_type_def,
      core_ready_value_def, core_ready_reference_def, reference_scalar_type_def] >>
  irule core_flow_result_read_storage_at >> simp[] >> metis_tac[]
QED

Theorem core_flow_result_read_immutable:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ fresh_core_id ctx x ∧
  eval_atom st.scopes a = SOME (ReferenceValue (ImmutableReference id)) ∧
  ALOOKUP env.immutables id = SOME ty ∧
  (case st.immutables of NONE => creation_immutables_typed env st
                        | SOME imm => deployed_immutables_typed env imm) ⇒
  core_flow_result_typed env boundary heap ctx (bind_core_id x (SingleType ty) ctx) outer
    (core_flow_normal (SOME (core_flow_set_value x CoreReady flow)))
    (eval_stmt n env (DefineStmt x (SingleType ty) (ReadOperation ty a)) st gas)
Proof
  strip_tac >> simp[Once eval_block_def, simple_stmt_def] >>
  ‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
  Cases_on ‘st.immutables’ >> fs[]
  >- (drule_all eval_read_creation_immutable >> strip_tac >> simp[] >>
      ‘core_flow_state_typed env heap ctx outer flow ghost next’ by
        (irule core_flow_state_heap_extends >> simp[] >> qexistsl_tac [‘heap’,‘st’] >> simp[]) >>
      irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
      fs[fresh_core_id_def, core_runtime_value_type_def, value_has_type_def, core_flow_value_typed_def] >>
      metis_tac[core_immutable_value_ready]) >>
  drule_all eval_read_deployed_immutable >> strip_tac >> simp[] >>
  irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
  fs[fresh_core_id_def, core_runtime_value_type_def, value_has_type_def, core_flow_value_typed_def] >>
  metis_tac[core_immutable_value_ready]
QED

Triviality word_value_function_id:
  word_value env ty w = INL (ScalarValue (InternalFunctionValue (INL id))) ⇒
  IS_SOME (ALOOKUP env.function_ids id)
Proof
  ‘∀u w. stored_value u w ≠ SOME (InternalFunctionValue (INL id))’ by
    (Cases >> simp[stored_value_def]) >>
  Cases_on ‘ty’ >>
  PURE_ONCE_REWRITE_TAC [word_value_def] >>
  REWRITE_TAC [memory_object_type_def, word_type_def, TypeBase.case_def_of “:sol_type”, optionTheory.option_CLAUSES] >> simp[] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  metis_tac[scalar_of_number_function_id]
QED

Triviality non_object_word_value:
  ¬memory_object_type item ∧ word_value env item word = INL v ⇒ ∃s. v = ScalarValue s
Proof
  Cases_on ‘item’ >>
  PURE_ONCE_REWRITE_TAC [word_value_def] >>
  REWRITE_TAC [memory_object_type_def, word_type_def, TypeBase.case_def_of “:sol_type”, optionTheory.option_CLAUSES] >>
  simp[] >>
  rpt (BasicProvers.TOP_CASE_TAC >> fs[]) >>
  metis_tac[]
QED

Triviality core_flow_state_memory_touch:
  core_flow_state_typed env heap ctx outer flow ghost st ⇒
  core_flow_state_typed env heap ctx outer flow ghost (memory_touch addr len st)
Proof
  strip_tac >> irule core_flow_state_heap_extends >>
  ‘core_heap_typed env heap (memory_touch addr len st)’ by
    metis_tac[memory_touch_heap_typed, core_flow_state_typed_def] >>
  simp[memory_touch_def] >> qexistsl_tac [‘heap’,‘st’] >> simp[]
QED

Triviality core_flow_bind_read_memory_word:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ fresh_core_id ctx x ∧
  core_memory_word_slot env heap addr item ∧ addr ∈ heap.initialized_words ∧
  (ty = item ∧ reference_scalar_type env item ∨
   ty = LocatedT MemoryLoc item ∧ located_type_ok env MemoryLoc item) ⇒
  core_flow_result_typed env boundary heap ctx (bind_core_id x (SingleType ty) ctx) outer
    (core_flow_normal (SOME (core_flow_set_value x CoreReady flow)))
    (case read_result (read_memory_word env item addr st) of
       INL (v,next) => normal_result (define_binding x (SingleType ty) v next) gas
     | INR c => abrupt_result c initial gas)
Proof
  rpt (disch_then (CONJUNCTS_THEN2 ASSUME_TAC mp_tac)) >> disch_tac >>
  ‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
  qpat_x_assum ‘core_memory_word_slot _ _ _ _’
    (strip_assume_tac o REWRITE_RULE[core_memory_word_slot_def]) >>
  ‘core_heap_slot_address p object i ∈ heap.initialized_words’ by metis_tac[] >>
  drule_all core_heap_slot_read >> strip_tac >>
  ‘read_memory_word env item addr st = (INL v,next)’ by metis_tac[] >>
  ‘word_value env item (FST (memory_load addr st)) = INL v’ by
    fs[read_memory_word_def, pairTheory.ELIM_UNCURRY] >>
  ‘core_flow_state_typed env heap ctx outer flow ghost next’ by
    (‘next = memory_touch addr 32 st’ by gvs[read_memory_word_def, memory_load_next, pairTheory.ELIM_UNCURRY] >>
     metis_tac[core_flow_state_memory_touch]) >>
  ‘core_runtime_value_type env heap (SingleType ty) v ∧
   core_flow_value_typed env heap next.frame.self_address flow ghost CoreReady v’ by
    (qpat_x_assum ‘ty = item ∧ _ ∨ _’ strip_assume_tac >> gvs[]
     >- (‘¬memory_object_type item ∧ ∀loc obj. item ≠ LocatedT loc obj’ by
           (Cases_on ‘item’ >> gvs[reference_scalar_type_def, storage_bytes_def, memory_object_type_def]) >>
         drule_all non_object_word_value >> strip_tac >>
         gvs[core_runtime_value_type_def, value_has_type_def, core_flow_value_typed_def] >>
         Cases_on ‘s’ >> gvs[core_ready_value_def] >>
         rename1 ‘InternalFunctionValue choice’ >> Cases_on ‘choice’ >> gvs[] >>
         metis_tac[word_value_function_id]) >>
     ‘memory_object_type item ∧ item ≠ FixedBytesT 1’ by
       (fs[located_type_ok_def, located_layout_ok_def] >> drule located_memory_has_shape >>
        Cases_on ‘item’ >> simp[memory_object_type_def]) >>
     ‘∃q. v = ReferenceValue (MemoryReference q item)’ by
       (fs[word_value_def] >> metis_tac[]) >> gvs[] >>
     fs[core_runtime_value_type_def, value_has_type_def, core_flow_value_typed_def,
        core_ready_value_def, core_ready_reference_def]) >>
  simp[read_result_def] >>
  irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
  fs[fresh_core_id_def]
QED

Theorem core_flow_result_read_memory_word:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ fresh_core_id ctx x ∧
  eval_atom st.scopes a = SOME (ReferenceValue (MemoryWordReference addr item)) ∧
  core_memory_word_slot env heap addr item ∧ addr ∈ heap.initialized_words ∧
  (ty = item ∧ reference_scalar_type env item ∨
   ty = LocatedT MemoryLoc item ∧ located_type_ok env MemoryLoc item) ⇒
  core_flow_result_typed env boundary heap ctx (bind_core_id x (SingleType ty) ctx) outer
    (core_flow_normal (SOME (core_flow_set_value x CoreReady flow)))
    (eval_stmt n env (DefineStmt x (SingleType ty) (ReadOperation ty a)) st gas)
Proof
  rpt (disch_then (CONJUNCTS_THEN2 ASSUME_TAC mp_tac)) >> disch_tac >>
  ‘(case ty of LocatedT MemoryLoc obj => obj | obj => obj) = item’ by
    (qpat_x_assum ‘ty = item ∧ _ ∨ _’ strip_assume_tac >> gvs[] >>
     Cases_on ‘item’ >> gvs[reference_scalar_type_def, core_scalar_type_def,
                           solidityASTTheory.is_value_type_def]) >>
  simp[Once eval_block_def, simple_stmt_def, eval_operation_def] >>
  irule core_flow_bind_read_memory_word >> metis_tac[]
QED

Triviality core_flow_bind_read_memory_byte:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ fresh_core_id ctx x ⇒
  core_flow_result_typed env boundary heap ctx (bind_core_id x (SingleType (FixedBytesT 1)) ctx) outer
    (core_flow_normal (SOME (core_flow_set_value x CoreReady flow)))
    (case read_result (read_memory_word env (FixedBytesT 1) addr st) of
       INL (v,next) => normal_result (define_binding x (SingleType (FixedBytesT 1)) v next) gas
     | INR c => abrupt_result c initial gas)
Proof
  strip_tac >>
  ‘∃bs. LENGTH bs = 1 ∧
        read_memory_word env (FixedBytesT 1) addr st =
          (INL (ScalarValue (BytesValue bs)),memory_touch addr 32 st)’ by
    (simp[read_memory_word_def, pairTheory.ELIM_UNCURRY, memory_load_next] >>
     Q.ABBREV_TAC ‘word = FST (memory_load addr st)’ >>
     qexists_tac ‘num_to_bytes 1 (word DIV 2 ** (8 * (32 - 1)))’ >>
     simp[word_value_def, memory_object_type_def, word_type_def, stored_value_def,
          solidityScalarTheory.num_to_bytes_length]) >>
  simp[read_result_def] >>
  irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
  fs[fresh_core_id_def, core_runtime_value_type_def, value_has_type_def, scalar_has_type_def,
     elementary_scalar_has_type_def, solidityScalarTheory.num_to_bytes_length,
     core_flow_value_typed_def, core_ready_value_def] >>
  metis_tac[core_flow_state_memory_touch]
QED

Theorem core_flow_result_read_memory_byte:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ fresh_core_id ctx x ∧
  eval_atom st.scopes a = SOME (ReferenceValue (MemoryReference addr (FixedBytesT 1))) ⇒
  core_flow_result_typed env boundary heap ctx (bind_core_id x (SingleType (FixedBytesT 1)) ctx) outer
    (core_flow_normal (SOME (core_flow_set_value x CoreReady flow)))
    (eval_stmt n env (DefineStmt x (SingleType (FixedBytesT 1)) (ReadOperation (FixedBytesT 1) a)) st gas)
Proof
  simp[Once eval_block_def, simple_stmt_def, eval_operation_def] >>
  metis_tac[core_flow_bind_read_memory_byte]
QED

Triviality core_flow_result_read_calldata:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ fresh_core_id ctx x ∧
  eval_atom st.scopes a = SOME (ReferenceValue (CalldataReference head len item)) ∧
  abi_object_leaves_ok env (LENGTH env.type_declarations) item ∧
  (ty = item ∧ is_stored_scalar_type item ∨
   ty = LocatedT CalldataLoc item ∧ located_type_ok env CalldataLoc item ∧
   ¬is_stored_scalar_type item ∧
   core_ready_reference env heap st.frame.self_address (CalldataReference head len item)) ⇒
  core_flow_result_typed env boundary heap ctx (bind_core_id x (SingleType ty) ctx) outer
    (core_flow_normal (SOME (core_flow_set_value x CoreReady flow)))
    (eval_stmt n env (DefineStmt x (SingleType ty) (ReadOperation ty a)) st gas)
Proof
  strip_tac >> gvs[]
  >- (‘(case item of LocatedT loc obj => obj | obj => obj) = item’ by
        (Cases_on ‘item’ >> fs[is_stored_scalar_type_def]) >>
      drule calldata_part_progress >>
      disch_then (qspecl_then [‘head’,‘head’,‘st.frame.call_data’] mp_tac) >>
      Cases_on ‘calldata_part env st.frame.call_data item head head’ >> simp[]
      >- (rw[calldata_part_typed_def] >>
          simp[Once eval_block_def, simple_stmt_def, eval_operation_def] >>
          irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
          fs[fresh_core_id_def, core_runtime_value_type_def, value_has_type_def,
             core_flow_value_typed_def] >>
          Cases_on ‘s’ >> gvs[core_ready_value_def, scalar_has_type_def] >>
          Cases_on ‘item’ >>
          gvs[is_stored_scalar_type_def, scalar_has_type_def, elementary_scalar_has_type_def,
              Once abi_object_leaves_ok_def, abi_scalar_type_def, byte_sequence_type_def, AllCaseEqs()]) >>
      rw[] >> simp[Once eval_block_def, simple_stmt_def, eval_operation_def,
                   core_flow_result_typed_def, abrupt_result_def]) >>
  simp[Once eval_block_def, simple_stmt_def, eval_operation_def] >>
  irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
  fs[fresh_core_id_def, core_runtime_value_type_def, value_has_type_def,
     core_flow_value_typed_def, core_ready_value_def]
QED

Triviality reference_scalar_shape:
  reference_scalar_type env ty ⇒
  is_stored_scalar_type ty ∧ ∀loc item. ty ≠ LocatedT loc item
Proof
  Cases_on ‘ty’ >> simp[reference_scalar_type_def, storage_bytes_def]
QED

Triviality read_element_type:
  ty = element_type loc item ∧ loc ≠ StorageLoc ∧
  (reference_scalar_type env ty ∨ ∃other obj. ty = LocatedT other obj ∧
     other ≠ StorageLoc ∧ located_type_ok env other obj) ⇒
  ty = item ∧ reference_scalar_type env item ∧ is_stored_scalar_type item ∨
  ty = LocatedT loc item ∧ located_type_ok env loc item ∧ ¬is_stored_scalar_type item
Proof
  strip_tac >> Cases_on ‘is_stored_scalar_type item’ >> gvs[element_type_def] >>
  metis_tac[reference_scalar_shape, is_stored_scalar_type_def, is_elementary_type_def]
QED

Triviality core_flow_result_read_reference:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ fresh_core_id ctx x ∧
  eval_atom st.scopes a = SOME (ReferenceValue ref) ∧ core_reference_type env heap ty ref ∧
  core_ready_reference env heap st.frame.self_address ref ∧
  (reference_scalar_type env ty ∨ ∃loc item. ty = LocatedT loc item ∧
     loc ≠ StorageLoc ∧ located_type_ok env loc item) ∧
  (case st.immutables of NONE => creation_immutables_typed env st
                        | SOME imm => deployed_immutables_typed env imm) ∧
  boundary "bad storage read" ⇒
  core_flow_result_typed env boundary heap ctx (bind_core_id x (SingleType ty) ctx) outer
    (core_flow_normal (SOME (core_flow_set_value x CoreReady flow)))
    (eval_stmt n env (DefineStmt x (SingleType ty) (ReadOperation ty a)) st gas)
Proof
  rpt (disch_then (CONJUNCTS_THEN2 ASSUME_TAC mp_tac)) >> disch_tac >>
  Cases_on ‘ref’
  >- (gvs[core_reference_type_def, value_has_type_def, core_ready_reference_def,
          storage_type_ok_def, elementary_storage_type_ok_def] >>
      irule core_flow_result_read_storage_at >>
      fs[reference_scalar_type_def] >> metis_tac[])
  >- (gvs[core_reference_type_def] >> irule core_flow_result_read_memory_byte >> metis_tac[])
  >- (fs[core_reference_type_def, core_ready_reference_def] >>
      irule core_flow_result_read_memory_word >> metis_tac[read_element_type, solidityASTTheory.data_location_distinct])
  >- (fs[core_reference_type_def] >> irule core_flow_result_read_calldata >>
      metis_tac[read_element_type, solidityASTTheory.data_location_distinct]) >>
  fs[core_reference_type_def] >> irule core_flow_result_read_immutable >> metis_tac[]
QED

Triviality storage_object_read_shape:
  located_object_shape StorageLoc item ⇒
  ¬is_stored_scalar_type item ∧ ¬IS_SOME (storage_bytes item) ∧
  (∀loc obj. item ≠ LocatedT loc obj) ∧ item ≠ FixedBytesT 1
Proof
  Cases_on ‘item’ >>
  simp[located_object_shape_def, byte_sequence_type_def, storage_bytes_def]
QED

Triviality core_flow_storage_base_ready:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  core_flow_check_atoms env flow [BoundAtom id] ∧ located_object_shape StorageLoc item ∧
  storage_base (ALOOKUP ctx.bindings id) = SOME item ⇒
  ∃slot layout. eval_atom st.scopes (BoundAtom id) = SOME
    (ReferenceValue (StorageReference PersistentStorage st.frame.self_address slot 0 item layout)) ∧
    storage_type_ok env item
Proof
  strip_tac >> drule storage_object_read_shape >> strip_tac >>
  ‘ALOOKUP ctx.bindings id = SOME (ReferenceType item) ∨
   ALOOKUP ctx.bindings id = SOME (SingleType (LocatedT StorageLoc item))’ by
    fs[storage_base_def, AllCaseEqs()]
  >- (‘wf_core_atom env ctx (ReferenceType item) (BoundAtom id)’ by simp[wf_core_atom_def] >>
      drule_all core_flow_atom_ready >> strip_tac >>
      Cases_on ‘v’ >> gvs[core_runtime_value_type_def, value_has_type_def] >>
      rename1 ‘core_reference_type _ _ _ ref’ >> Cases_on ‘ref’ >>
      gvs[core_reference_type_def, core_ready_value_def, core_ready_reference_def,
          value_has_type_def, element_type_def, AllCaseEqs()]
      >- (rename1 ‘StorageReference backend _ _ _ _ _’ >> Cases_on ‘backend’ >> gvs[]) >>
      fs[wf_core_environment_def, listTheory.EVERY_MEM] >>
      imp_res_tac alistTheory.ALOOKUP_MEM >>
      qpat_x_assum ‘∀e. MEM e env.immutables ⇒ _’ (drule_then mp_tac) >>
      simp[reference_scalar_type_def]) >>
  ‘wf_core_atom env ctx (SingleType (LocatedT StorageLoc item)) (BoundAtom id)’ by simp[wf_core_atom_def] >>
  drule_all core_flow_atom_ready >> strip_tac >> Cases_on ‘v’ >>
  gvs[core_runtime_value_type_def, value_has_type_def, scalar_has_type_def,
      elementary_scalar_has_type_def] >>
  rename1 ‘ReferenceValue ref’ >> Cases_on ‘ref’ >>
  gvs[core_runtime_value_type_def, value_has_type_def, core_ready_value_def,
      core_ready_reference_def] >>
  rename1 ‘StorageReference backend _ _ offset _ _’ >>
  Cases_on ‘backend’ >> Cases_on ‘offset’ >> gvs[value_has_type_def, located_type_ok_def, located_layout_ok_def]
QED

Theorem core_flow_result_read:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty (ReadOperation item a)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (ReadOperation item a)) = SOME exits ∧
  (case st.immutables of NONE => creation_immutables_typed env st
                        | SOME imm => deployed_immutables_typed env imm) ∧
  boundary "bad storage read" ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (ReadOperation item a)) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def,
       AllCaseEqs()] >> strip_tac >> gvs[] >>
  ‘core_flow_check_atoms env flow [a]’ by simp[core_flow_check_atoms_def] >>
  ‘(ty = SingleType item ∧ wf_core_atom env ctx (ReferenceType item) a ∧
    (reference_scalar_type env item ∨ ∃loc obj. item = LocatedT loc obj ∧
       loc ≠ StorageLoc ∧ located_type_ok env loc obj)) ∨
   (ty = SingleType (LocatedT StorageLoc item) ∧ located_type_ok env StorageLoc item ∧
    ∃id. a = BoundAtom id ∧ storage_base (ALOOKUP ctx.bindings id) = SOME item)’ suffices_by
    (disch_then (DISJ_CASES_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))
     >- (drule_all core_flow_atom_ready >> strip_tac >> Cases_on ‘v’ >>
         gs[core_runtime_value_type_def, value_has_type_def, core_ready_value_def] >>
         irule core_flow_result_read_reference >> metis_tac[]) >>
     qpat_x_assum ‘∃id. a = BoundAtom id ∧ _’ strip_assume_tac >> gvs[] >>
     ‘located_object_shape StorageLoc item’ by fs[located_type_ok_def, located_layout_ok_def] >>
     drule_all core_flow_storage_base_ready >> strip_tac >>
     irule core_flow_result_read_storage_at >> simp[] >> metis_tac[]) >>
  Cases_on ‘item’ >> gvs[wf_core_operation_def] >> Cases_on ‘a’ >> gvs[] >>
  rpt (qpat_x_assum ‘if _ then _ else _’ mp_tac >> IF_CASES_TAC >> gvs[])
QED

Triviality core_flow_result_allocate_shell_at:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ fresh_core_id ctx x ∧
  ALOOKUP flow.shells x = NONE ∧ located_type_ok env MemoryLoc item ∧
  core_shell_layout env item len slots ∧ 32 * len + 31 + 2 ** 64 ≤ 2 ** 256 ⇒
  core_flow_result_typed env boundary heap ctx (bind_core_id x (SingleType (LocatedT MemoryLoc item)) ctx) outer
    (core_flow_normal (SOME (core_flow_set_value x (CoreShell x)
      (flow with shells := (x,<|shell_slots := slots; initialized := []|>)::core_flow_forget x flow.shells))))
    (eval_stmt n env (DefineStmt x (SingleType (LocatedT MemoryLoc item))
      (AllocateMemoryOperation item (ConstantAtom (IntegerValue (&len))))) st gas)
Proof
  strip_tac >>
  ‘(case item of
       ArrayT _ (SOME k) => if len ≠ k then INR (InvalidCompletion "bad array allocation")
                            else allocate_memory (32 * k) st
     | StructT s => (case lookup_struct env s of
           SOME fields => if len ≠ LENGTH fields then INR (InvalidCompletion "bad struct allocation")
                          else allocate_memory (32 * LENGTH fields) st
         | NONE => INR (InvalidCompletion "unknown struct"))
     | _ => new_memory_array env item len st) = allocate_memory (32 * len) st’ by
    (Cases_on ‘item’ >> gvs[core_shell_layout_def] >>
     rename1 ‘ArrayT _ lengths’ >> Cases_on ‘lengths’ >> gvs[core_shell_layout_def]) >>
  ‘(∃element. item = ArrayT element (SOME len)) ∨
   (∃id fields. item = StructT id ∧ lookup_struct env id = SOME fields ∧ len = LENGTH fields)’
    suffices_by
    (disch_tac >> ‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
     drule_all allocate_memory_shell_typed >>
     Cases_on ‘allocate_memory (32 * len) st’ >> simp[]
     >- (rename1 ‘allocate_memory _ _ = INL pair’ >> PairCases_on ‘pair’ >> simp[] >> strip_tac >>
         simp[Once eval_block_def, simple_stmt_def, eval_atom_def, core_flow_result_typed_def,
              normal_result_def, core_flow_normal_def, core_flow_exit_state_def] >>
         qabbrev_tac ‘more = heap with allocations := heap.allocations |+ ((pair0,item),len)’ >>
         qabbrev_tac ‘shell = <|shell_slots := slots; initialized := []|>’ >>
         ‘core_heap_typing_extends heap more’ by
           (simp[Abbr ‘more’] >> irule core_heap_allocate_extends >> simp[] >> metis_tac[]) >>
         qexistsl_tac [‘more’,‘ghost with shell_locations := (x =+ (pair0,item)) ghost.shell_locations’] >>
         simp[Once eval_block_def, simple_stmt_def, eval_atom_def, normal_result_def] >>
         irule core_flow_state_define >>
         ‘core_flow_state_typed env more ctx outer flow ghost pair1’ by
           (drule allocate_memory_preserves_context >> strip_tac >>
            irule core_flow_state_heap_extends >> simp[] >> qexistsl_tac [‘heap’,‘st’] >> simp[]) >>
         fs[fresh_core_id_def, core_runtime_value_type_def, value_has_type_def,
            core_flow_value_typed_def, combinTheory.APPLY_UPDATE_THM] >>
         irule core_flow_state_add_shell >>
         simp[Abbr ‘shell’, Abbr ‘more’, core_shell_state_typed_def, finite_mapTheory.FLOOKUP_UPDATE] >>
         metis_tac[]) >>
     strip_tac >> simp[Once eval_block_def, simple_stmt_def, eval_atom_def,
                       core_flow_result_typed_def, abrupt_result_def]) >>
  Cases_on ‘item’ >> gvs[core_shell_layout_def] >>
  rename1 ‘ArrayT _ lengths’ >> Cases_on ‘lengths’ >> gvs[core_shell_layout_def] >> metis_tac[]
QED

Theorem core_flow_result_allocate_shell:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ core_flow_shape ctx flow ∧
  check_core_stmts env ctx [DefineStmt x ty (AllocateMemoryOperation item length)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (AllocateMemoryOperation item length)) = SOME exits ∧
  ((∃elem k. item = ArrayT elem (SOME k)) ∨ ∃id. item = StructT id) ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (AllocateMemoryOperation item length)) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def,
       AllCaseEqs()] >> strip_tac >> gvs[wf_core_operation_def, AllCaseEqs()] >>
  ‘ALOOKUP flow.shells x = NONE’ by
    (fs[core_flow_shape_def, core_flow_live_def, fresh_core_id_def] >> metis_tac[optionTheory.NOT_IS_SOME_EQ_NONE]) >>
  irule core_flow_result_allocate_shell_at >> fs[core_shell_layout_def] >> metis_tac[]
QED

Triviality core_flow_define_ready_memory:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ fresh_core_id ctx x ∧
  core_heap_typing_extends heap more ∧ core_heap_typed env more next ∧
  next.scopes = st.scopes ∧ next.targets = st.targets ∧ next.frame = st.frame ∧
  core_heap_reference_ready env more p item ∧ located_type_ok env MemoryLoc item ∧ item ≠ FixedBytesT 1 ⇒
  core_flow_result_typed env boundary heap ctx (bind_core_id x (SingleType (LocatedT MemoryLoc item)) ctx) outer
    (core_flow_normal (SOME (core_flow_set_value x CoreReady flow)))
    (normal_result (define_binding x (SingleType (LocatedT MemoryLoc item))
      (ReferenceValue (MemoryReference p item)) next) gas)
Proof
  strip_tac >> simp[core_flow_result_typed_def, core_flow_exit_state_def, core_flow_normal_def, normal_result_def] >>
  qexistsl_tac [‘more’,‘ghost’] >> simp[] >> irule core_flow_state_define >>
  fs[fresh_core_id_def, core_runtime_value_type_def, value_has_type_def, core_flow_value_typed_def,
     core_ready_value_def, core_ready_reference_def] >>
  irule core_flow_state_heap_extends >> simp[] >> qexistsl_tac [‘heap’,‘st’] >> simp[]
QED

Theorem core_flow_result_allocate_dynamic_array:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  (st.band.violated ⇒ boundary "unsupported: reserved or out-of-range memory") ∧
  check_core_stmts env ctx [DefineStmt x ty (AllocateMemoryOperation (ArrayT item NONE) length)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (AllocateMemoryOperation (ArrayT item NONE) length)) =
    SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (AllocateMemoryOperation (ArrayT item NONE) length)) st gas)
Proof
  simp[check_core_stmts_def, wf_core_operation_def, core_flow_check_leaf_def, core_flow_define_def,
       core_operation_atoms_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  ‘core_flow_check_atoms env flow [length]’ by simp[core_flow_check_atoms_def] >>
  drule_all core_flow_atom_ready >> strip_tac >>
  Cases_on ‘v’ >> gvs[core_runtime_value_type_def, value_has_type_def] >>
  rename1 ‘ScalarValue scalar’ >> Cases_on ‘scalar’ >>
  gvs[scalar_has_type_def, elementary_scalar_has_type_def, integer_in_range_def] >>
  rename1 ‘IntegerValue len’ >>
  ‘¬(len < 0)’ by simp[integerTheory.INT_NOT_LT] >>
  ‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
  drule_all new_dynamic_array_progress >> disch_then (qspec_then ‘Num len’ mp_tac) >>
  Cases_on ‘new_memory_array env (ArrayT item NONE) (Num len) st’ >> simp[]
  >- (rename1 ‘new_memory_array _ _ _ _ = INL result’ >> PairCases_on ‘result’ >> simp[] >>
      strip_tac >> simp[Once eval_block_def, simple_stmt_def] >>
      irule core_flow_define_ready_memory >> simp[] >> metis_tac[]) >>
  Cases_on ‘st.band.violated’ >>
  fs[band_fail_def] >> strip_tac >>
  gvs[Once eval_block_def, simple_stmt_def, core_flow_result_typed_def, abrupt_result_def]
QED

Triviality core_flow_result_allocate_bytes_at:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ fresh_core_id ctx x ∧
  len ≤ LENGTH bs ∧ byte_sequence_type item ⇒
  core_flow_result_typed env boundary heap ctx (bind_core_id x (SingleType (LocatedT MemoryLoc item)) ctx) outer
    (core_flow_normal (SOME (core_flow_set_value x CoreReady flow)))
    (case allocate_byte_array len st of
       INL (p,headed) => normal_result (define_binding x (SingleType (LocatedT MemoryLoc item))
         (ReferenceValue (MemoryReference p item)) (memory_write (p + 32) bs headed)) gas
     | INR c => abrupt_result c st gas)
Proof
  strip_tac >> ‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
  drule_all allocate_written_byte_array_typed >> Cases_on ‘allocate_byte_array len st’ >> simp[]
  >- (rename1 ‘allocate_byte_array _ _ = INL result’ >> PairCases_on ‘result’ >> simp[] >> strip_tac >>
      drule allocate_byte_array_preserves_context >> strip_tac >>
      qabbrev_tac ‘more = heap with allocations := heap.allocations |+ ((result0,BytesT),len)’ >>
      ‘core_heap_typing_extends heap more’ by
        (simp[Abbr ‘more’] >> irule core_heap_allocate_extends >> simp[] >> metis_tac[]) >>
      ‘core_heap_reference_ready env more result0 item’ by
        (Cases_on ‘item’ >> gvs[byte_sequence_type_def, core_heap_reference_ready_def,
           memory_allocation_type_def, core_heap_slot_type_def, Abbr ‘more’, finite_mapTheory.FLOOKUP_UPDATE]) >>
      ‘located_type_ok env MemoryLoc item ∧ item ≠ FixedBytesT 1’ by
        (Cases_on ‘item’ >> gvs[byte_sequence_type_def, located_type_ok_def, located_layout_ok_def,
           located_object_shape_def, declared_type_ok_def, memory_type_ok_def, mapping_reachable_def,
           solidityASTTheory.valid_type_shape_def]) >>
      qabbrev_tac ‘next = memory_write (result0 + 32) bs result1’ >>
      ‘next.frame = st.frame ∧ next.scopes = st.scopes ∧ next.targets = st.targets’ by
        simp[Abbr ‘next’, memory_write_def, memory_touch_def] >>
      irule core_flow_define_ready_memory >> simp[] >> metis_tac[]) >>
  simp[core_flow_result_typed_def, abrupt_result_def]
QED

Theorem core_flow_result_literal_bytes:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  (op = BytesLiteralOperation item bs ∨ op = CodeCopyOperation bs) ∧
  check_core_stmts env ctx [DefineStmt x ty op] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty op) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits (eval_stmt n env (DefineStmt x ty op) st gas)
Proof
  strip_tac >> gvs[check_core_stmts_def, wf_core_operation_def, core_flow_check_leaf_def,
    core_flow_define_def, core_operation_atoms_def, core_flow_operands_ready_def] >>
  simp[Once eval_block_def, simple_stmt_def] >> irule core_flow_result_allocate_bytes_at >>
  simp[listTheory.LENGTH_APPEND, byte_sequence_type_def] >> metis_tac[]
QED

Triviality eval_stmt_allocate_dynamic_bytes:
  byte_sequence_type item ∧ eval_atom st.scopes length = SOME (ScalarValue (IntegerValue len)) ∧ 0 ≤ len ⇒
  eval_stmt n env (DefineStmt x (SingleType (LocatedT MemoryLoc item)) (AllocateMemoryOperation item length)) st gas =
    case allocate_byte_array (Num len) st of
      INL (p,headed) => normal_result (define_binding x (SingleType (LocatedT MemoryLoc item))
        (ReferenceValue (MemoryReference p item))
        (memory_write (p + 32) (REPLICATE ((Num len + 31) DIV 32 * 32) 0w) headed)) gas
    | INR c => abrupt_result c st gas
Proof
  Cases_on ‘item’ >> simp[byte_sequence_type_def] >> strip_tac >>
  ‘¬(len < 0)’ by simp[integerTheory.INT_NOT_LT] >>
  simp[Once eval_block_def, simple_stmt_def, new_memory_array_def, allocate_byte_array_def] >>
  IF_CASES_TAC >> simp[] >>
  Cases_on ‘allocate_memory (32 * ((Num len + 31) DIV 32) + 32) st’ >>
  simp[] >> rename1 ‘allocate_memory _ _ = INL result’ >> PairCases_on ‘result’ >> simp[]
QED

Theorem core_flow_result_allocate_dynamic_bytes:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ byte_sequence_type item ∧
  check_core_stmts env ctx [DefineStmt x ty (AllocateMemoryOperation item length)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (AllocateMemoryOperation item length)) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (AllocateMemoryOperation item length)) st gas)
Proof
  Cases_on ‘item’ >> simp[byte_sequence_type_def, check_core_stmts_def, wf_core_operation_def,
    core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  ‘core_flow_check_atoms env flow [length]’ by simp[core_flow_check_atoms_def] >>
  drule_all core_flow_atom_ready >> strip_tac >>
  Cases_on ‘v’ >> gvs[core_runtime_value_type_def, value_has_type_def] >>
  rename1 ‘ScalarValue scalar’ >> Cases_on ‘scalar’ >>
  gvs[scalar_has_type_def, elementary_scalar_has_type_def, integer_in_range_def] >>
  rename1 ‘IntegerValue len’ >>
  ‘Num len ≤ 32 * ((Num len + 31) DIV 32)’ by
    (mp_tac (Q.SPEC ‘32’ arithmeticTheory.DIVISION) >> simp[] >>
     disch_then (qspec_then ‘Num len + 31’ assume_tac) >>
     ‘(Num len + 31) MOD 32 < 32’ by simp[] >> decide_tac) >>
  drule_all (SIMP_RULE (srw_ss()) [byte_sequence_type_def] (Q.INST [‘item’ |-> ‘BytesT’]
    eval_stmt_allocate_dynamic_bytes)) >> strip_tac >>
  drule_all (SIMP_RULE (srw_ss()) [byte_sequence_type_def] (Q.INST [‘item’ |-> ‘StringT’]
    eval_stmt_allocate_dynamic_bytes)) >> strip_tac >>
  simp[] >> irule core_flow_result_allocate_bytes_at >> simp[byte_sequence_type_def] >> metis_tac[]
QED

Theorem core_flow_result_allocate_memory:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧ core_flow_shape ctx flow ∧
  (st.band.violated ⇒ boundary "unsupported: reserved or out-of-range memory") ∧
  check_core_stmts env ctx [DefineStmt x ty (AllocateMemoryOperation item length)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (AllocateMemoryOperation item length)) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (AllocateMemoryOperation item length)) st gas)
Proof
  strip_tac >>
  ‘(∃element k. item = ArrayT element (SOME k)) ∨ (∃id. item = StructT id) ∨
   (∃element. item = ArrayT element NONE) ∨ byte_sequence_type item’ by
    (fs[check_core_stmts_def, AllCaseEqs()] >> Cases_on ‘item’ >>
     gvs[wf_core_operation_def, byte_sequence_type_def] >>
     rename1 ‘ArrayT _ len’ >> Cases_on ‘len’ >> simp[]) >>
  metis_tac[core_flow_result_allocate_shell, core_flow_result_allocate_dynamic_array,
    core_flow_result_allocate_dynamic_bytes]
QED

Theorem core_flow_result_gasleft:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty (EnvironmentOperation GasLeft)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (EnvironmentOperation GasLeft)) = SOME exits ∧
  boundary "missing gasleft observation" ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (EnvironmentOperation GasLeft)) st gas)
Proof
  simp[check_core_stmts_def, wf_core_operation_def, core_flow_check_leaf_def, core_flow_define_def,
       core_operation_atoms_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  Cases_on ‘gas’ >>
  simp[Once eval_block_def, simple_stmt_def, core_flow_result_typed_def, abrupt_result_def] >>
  rename1 ‘(observation : gas_observation)::rest’ >> Cases_on ‘observation’ >> simp[] >>
  IF_CASES_TAC >> simp[Once eval_block_def, simple_stmt_def, abrupt_result_def, normal_result_def,
    core_flow_normal_def, core_flow_exit_state_def] >>
  qexistsl_tac [‘heap’,‘ghost’] >> simp[] >> irule core_flow_state_define >>
  fs[fresh_core_id_def, environment_type_def, core_runtime_value_type_def, value_has_type_def, scalar_has_type_def,
     elementary_scalar_has_type_def, integer_in_range_def, core_flow_value_typed_def, core_ready_value_def]
QED

Theorem core_flow_result_environment:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty (EnvironmentOperation observation)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (EnvironmentOperation observation)) = SOME exits ∧
  (observation = GasLeft ⇒ boundary "missing gasleft observation") ∧
  (observation = MsgData ⇒ LENGTH st.frame.call_data < 2 ** 64) ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (EnvironmentOperation observation)) st gas)
Proof
  strip_tac >> Cases_on ‘observation = GasLeft’
  >- metis_tac[core_flow_result_gasleft] >>
  fs[check_core_stmts_def, wf_core_operation_def, core_flow_check_leaf_def, core_flow_define_def,
     core_operation_atoms_def, AllCaseEqs()] >> gvs[] >>
  ‘w2n st.frame.tx_params.prevRandao < 2 ** 256’ by
    (qspec_then ‘st.frame.tx_params.prevRandao’ mp_tac w2n_lt >>
     simp_tac (srw_ss() ++ wordsLib.SIZES_ss) [dimword_def]) >>
  Cases_on ‘observation’ >>
  gvs[Once eval_block_def, simple_stmt_def, eval_operation_def, environment_type_def,
      environment_value_def, outcome_result_def] >>
  irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
  fs[fresh_core_id_def, core_runtime_value_type_def, value_has_type_def, scalar_has_type_def,
     elementary_scalar_has_type_def, core_flow_value_typed_def, core_ready_value_def,
     core_ready_reference_def, located_type_ok_def, located_layout_ok_def, located_object_shape_def,
     solidityScalarTheory.wrap_integer_in_range,
     listTheory.LENGTH_TAKE_EQ, byte_sequence_type_def] >>
  fs[integer_in_range_def, Once memory_type_ok_def, Once abi_object_leaves_ok_def,
     declared_type_ok_def, byte_sequence_type_def, Once mapping_reachable_def] >> decide_tac
QED

Theorem core_flow_result_copy_to_memory:
  wf_core_environment env ∧ core_safety_environment env ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty (CopyToMemoryOperation a)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (CopyToMemoryOperation a)) = SOME exits ∧
  boundary "unsupported: reserved or out-of-range memory" ∧
  (∀reason. storage_abi_boundary reason ⇒ boundary reason) ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (CopyToMemoryOperation a)) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def,
       AllCaseEqs()] >> strip_tac >> gvs[] >>
  ‘∃id loc src obj. a = BoundAtom id ∧ ty = SingleType (LocatedT MemoryLoc obj) ∧
    located_type_ok env MemoryLoc obj ∧ wf_core_atom env ctx (SingleType (LocatedT loc src)) a ∧
    copy_convertible (loc,src) (MemoryLoc,obj)’ by
    (Cases_on ‘a’ >> Cases_on ‘ty’ >> gvs[wf_core_operation_def] >>
     rename1 ‘wf_core_value_type env (SingleType sol)’ >> Cases_on ‘sol’ >> gvs[] >>
     rename1 ‘wf_core_value_type env (SingleType (LocatedT location _))’ >>
     Cases_on ‘location’ >> gvs[] >>
     rename1 ‘ALOOKUP ctx.bindings key’ >>
     Cases_on ‘ALOOKUP ctx.bindings key’ >> gvs[] >>
     rename1 ‘ALOOKUP ctx.bindings key = SOME source_type’ >> Cases_on ‘source_type’ >> gvs[] >>
     rename1 ‘ALOOKUP ctx.bindings key = SOME (SingleType source)’ >> Cases_on ‘source’ >>
     gvs[wf_core_atom_def]) >> gvs[] >>
  ‘core_flow_check_atoms env flow [BoundAtom id]’ by simp[core_flow_check_atoms_def] >>
  ‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
  ‘wf_core_function_ids env’ by fs[core_safety_environment_def] >>
  ‘memory_object_type obj ∧ ¬solidityAST$is_value_type obj ∧ obj ≠ FixedBytesT 1’ by
    (Cases_on ‘obj’ >> gvs[located_type_ok_def, located_layout_ok_def, located_object_shape_def,
        memory_object_type_def, byte_sequence_type_def, solidityASTTheory.is_value_type_def]) >>
  drule_all core_flow_atom_ready >> strip_tac >>
  Cases_on ‘v’ >> gvs[core_runtime_value_type_def, value_has_type_def, scalar_has_type_def,
                       elementary_scalar_has_type_def, Once copy_convertible_def] >>
  rename1 ‘eval_atom st.scopes (BoundAtom id) = SOME (ReferenceValue ref)’ >>
  Cases_on ‘loc’ >> Cases_on ‘ref’ >>
  gvs[value_has_type_def, core_ready_value_def, core_ready_reference_def]
  >- suspend "storage"
  >- suspend "calldata"
QED

Resume core_flow_result_copy_to_memory[storage]:
  rename1 ‘eval_atom st.scopes (BoundAtom id) = SOME
    (ReferenceValue (StorageReference backend addr slot offset item layout))’ >>
  Cases_on ‘backend’ >> Cases_on ‘offset’ >> gvs[value_has_type_def] >>
  ‘∀id fields. lookup_struct env id = SOME fields ⇒ 32 * LENGTH fields + 31 + 2 ** 64 ≤ 2 ** 256’ by
    metis_tac[core_safety_environment_struct_bound] >>
  drule_all (Q.INST [‘fuel’ |-> ‘n + LENGTH env.type_declarations’,‘slot’ |-> ‘slot’,
    ‘accounts’ |-> ‘st.world.accounts’,‘addr’ |-> ‘addr’] materialize_storage_progress) >>
  disch_then (qspecl_then [‘slot’,‘n’,‘addr’] mp_tac) >>
  Cases_on ‘materialize_storage env (n + LENGTH env.type_declarations) st.world.accounts addr slot item st’ >> simp[]
  >- (rename1 ‘materialize_storage _ _ _ _ _ _ _ = INL result’ >> PairCases_on ‘result’ >> strip_tac >>
      gvs[core_heap_slot_value_def] >> simp[Once eval_block_def, simple_stmt_def, copy_to_memory_def] >>
      irule core_flow_define_ready_memory >> simp[] >> metis_tac[]) >>
  rename1 ‘materialize_storage _ _ _ _ _ _ _ = INR result’ >> PairCases_on ‘result’ >>
  Cases_on ‘result0’ >> simp[Once eval_block_def, simple_stmt_def, copy_to_memory_def,
    core_flow_result_typed_def, core_flow_normal_def, abrupt_result_def, core_flow_exit_state_def] >>
  metis_tac[]
QED

Resume core_flow_result_copy_to_memory[calldata]:
  rename1 ‘eval_atom st.scopes (BoundAtom id) = SOME
    (ReferenceValue (CalldataReference data length item))’ >>
  ‘∀elem k. item = ArrayT elem (SOME k) ⇒ length = k’ by
    (rpt strip_tac >> gvs[]) >>
  drule_all (Q.INST [‘fuel’ |-> ‘n + LENGTH env.type_declarations’] copy_calldata_to_memory_progress) >>
  disch_then (qspecl_then [‘n’,‘data’] mp_tac) >>
  Cases_on ‘copy_to_memory env (n + LENGTH env.type_declarations)
    (ReferenceValue (CalldataReference data length item)) st’ >> simp[]
  >- (rename1 ‘copy_to_memory _ _ _ _ = INL result’ >> PairCases_on ‘result’ >> strip_tac >>
      gvs[core_heap_slot_value_def] >> simp[Once eval_block_def, simple_stmt_def] >>
      irule core_flow_define_ready_memory >> simp[] >> metis_tac[]) >>
  rename1 ‘copy_to_memory _ _ _ _ = INR result’ >> PairCases_on ‘result’ >> rw[] >>
  gvs[Once eval_block_def, simple_stmt_def, core_flow_result_typed_def, abrupt_result_def, band_fail_def] >>
  IF_CASES_TAC >> gvs[]
QED

Finalise core_flow_result_copy_to_memory

Triviality core_array_length_step:
  wf_core_environment env ∧ eval_atom st.scopes a = SOME v ∧ core_runtime_value_type env heap ty v ∧
  core_ready_value env heap st.frame.self_address v ∧
  ((∃loc item. ty = SingleType (LocatedT loc item) ∧
      (byte_sequence_type item ∨
       case item of ArrayT _ NONE => T | ArrayT _ (SOME _) => loc ≠ StorageLoc | _ => F)) ∨
   ∃elem. ty = ReferenceType (ArrayT elem NONE)) ⇒
  (∃s next. eval_operation env st (ArrayLengthOperation a) = INL (ScalarValue s,next) ∧
    (next = st ∨ ∃p. next = memory_touch p 32 st)) ∨
  eval_operation env st (ArrayLengthOperation a) = INR (PanicCompletion 34)
Proof
  ‘∀loc item elem. element_type loc item ≠ ArrayT elem NONE’ by
    (ntac 2 gen_tac >> Cases_on ‘item’ >> simp[element_type_def, is_stored_scalar_type_def]) >>
  strip_tac >>
  ‘∀id elem. ALOOKUP env.immutables id ≠ SOME (ArrayT elem NONE)’ by
    (fs[wf_core_environment_def, listTheory.EVERY_MEM] >> rpt gen_tac >> strip_tac >>
     imp_res_tac alistTheory.ALOOKUP_MEM >>
     qpat_x_assum ‘∀e. MEM e env.immutables ⇒ _’ (drule_then mp_tac) >>
     simp[reference_scalar_type_def, storage_bytes_def]) >>
  ‘∀p. FST (memory_load p st) < 2 ** 256’ by (gen_tac >> irule memory_load_uint256_bound) >>
  gvs[] >> TRY (Cases_on ‘loc’) >> Cases_on ‘v’ >>
  gvs[core_runtime_value_type_def, value_has_type_def, scalar_has_type_def,
      elementary_scalar_has_type_def] >>
  rename1 ‘ReferenceValue ref’ >> Cases_on ‘ref’ >>
  TRY (rename1 ‘eval_atom _ _ = SOME (ReferenceValue (StorageReference backend _ _ offset _ _))’ >>
       Cases_on ‘backend’ >> Cases_on ‘offset’) >>
  gvs[core_reference_type_def, core_runtime_value_type_def, value_has_type_def,
      core_ready_value_def, core_ready_reference_def, eval_operation_def, storage_bytes_def, AllCaseEqs()] >>
  TRY (Cases_on ‘item’) >>
  gvs[byte_sequence_type_def, storage_array_length_def, storage_bytes_def, outcome_result_def,
      storage_byte_length_def, LET_THM, AllCaseEqs()] >>
  TRY (rename1 ‘memory_length (ArrayT _ len) _ _’ >> Cases_on ‘len’) >>
  gvs[byte_sequence_type_def, memory_length_def,
    pairTheory.ELIM_UNCURRY, memory_load_next, memory_load_uint256_bound,
    located_type_ok_def, located_layout_ok_def, located_object_shape_def, solidityASTTheory.valid_array_length_def] >>
  rpt (IF_CASES_TAC >> gvs[]) >>
  TRY (qmatch_goalsub_rename_tac ‘memory_touch addr 32 st = st’ >>
       disj2_tac >> qexists_tac ‘addr’ >> simp[]) >>
  TRY (rename1 ‘eval_atom _ _ = SOME (ReferenceValue (StorageReference _ _ _ _ (ArrayT _ len) _))’ >>
       Cases_on ‘len’ >> gvs[]) >>
  TRY (rename1 ‘eval_atom _ _ = SOME (ReferenceValue (CalldataReference _ _ (ArrayT _ len)))’ >>
       Cases_on ‘len’ >> gvs[]) >>
  decide_tac
QED

Theorem core_flow_result_array_length:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty (ArrayLengthOperation a)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (ArrayLengthOperation a)) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (ArrayLengthOperation a)) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def,
       AllCaseEqs()] >> strip_tac >> gvs[] >>
  ‘∃operand. ty = SingleType (UintT 256) ∧ wf_core_atom env ctx operand a ∧
    ((∃loc item. operand = SingleType (LocatedT loc item) ∧
       (byte_sequence_type item ∨
        case item of ArrayT _ NONE => T | ArrayT _ (SOME _) => loc ≠ StorageLoc | _ => F)) ∨
     ∃elem. operand = ReferenceType (ArrayT elem NONE))’ by
    (Cases_on ‘a’ >> gvs[wf_core_operation_def, wf_core_atom_def] >>
     rename1 ‘ALOOKUP ctx.bindings key’ >> Cases_on ‘ALOOKUP ctx.bindings key’ >> gvs[] >>
     rename1 ‘ALOOKUP ctx.bindings key = SOME operand’ >> Cases_on ‘operand’ >> gvs[] >>
     rename1 ‘ALOOKUP ctx.bindings key = SOME (_ item)’ >> Cases_on ‘item’ >>
     gvs[byte_sequence_type_def, core_array_length_operand_ok_def, core_flow_binding_type_def] >>
     rpt (BasicProvers.FULL_CASE_TAC >> gvs[byte_sequence_type_def])) >> gvs[] >>
  ‘core_flow_check_atoms env flow [a]’ by simp[core_flow_check_atoms_def] >>
  drule_all core_flow_atom_ready >> strip_tac >>
  ‘(∃s next. eval_operation env st (ArrayLengthOperation a) = INL (ScalarValue s,next) ∧
     (next = st ∨ ∃p. next = memory_touch p 32 st)) ∨
   eval_operation env st (ArrayLengthOperation a) = INR (PanicCompletion 34)’ by
    (irule core_array_length_step >> simp[] >> metis_tac[]) >>
  gvs[] >> simp[Once eval_block_def, simple_stmt_def] >>
  TRY (qmatch_goalsub_rename_tac ‘abrupt_result (PanicCompletion 34) st gas’ >>
       simp[core_flow_result_typed_def, abrupt_result_def]) >>
  drule eval_array_length_uint256 >> strip_tac >>
  ‘∃i. s = IntegerValue i’ by (Cases_on ‘s’ >> gvs[scalar_has_type_def, elementary_scalar_has_type_def]) >>
  gvs[] >>
  irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
  fs[fresh_core_id_def, core_runtime_value_type_def, value_has_type_def,
     core_flow_value_typed_def, core_ready_value_def] >> metis_tac[core_flow_state_memory_touch]
QED

Triviality core_flow_uint256_atom:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  wf_core_atom env ctx (SingleType (UintT 256)) a ∧ core_flow_check_atoms env flow [a] ⇒
  ∃i. eval_atom st.scopes a = SOME (ScalarValue (IntegerValue i)) ∧ 0 ≤ i
Proof
  strip_tac >> drule_all core_flow_atom_ready >> strip_tac >>
  Cases_on ‘v’ >> gvs[core_runtime_value_type_def, value_has_type_def] >>
  rename1 ‘ScalarValue scalar’ >> Cases_on ‘scalar’ >>
  gvs[scalar_has_type_def, elementary_scalar_has_type_def, integer_in_range_def]
QED

Triviality core_flow_ready_memory_operand:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  wf_core_atom env ctx (SingleType (LocatedT MemoryLoc ty)) a ∧
  core_flow_check_atoms env flow [a] ∧ ty ≠ FixedBytesT 1 ⇒
  ∃p. eval_atom st.scopes a = SOME (ReferenceValue (MemoryReference p ty)) ∧
      core_heap_reference_ready env heap p ty
Proof
  strip_tac >> drule_all core_flow_atom_ready >> strip_tac >>
  Cases_on ‘v’ >> gvs[core_runtime_value_type_def, value_has_type_def,
                      scalar_has_type_def, elementary_scalar_has_type_def] >>
  rename1 ‘ReferenceValue ref’ >> Cases_on ‘ref’ >>
  gvs[value_has_type_def, core_ready_value_def, core_ready_reference_def]
QED

Triviality core_element_read_type:
  core_binding_type env (element_type loc item) ⇒
  is_stored_scalar_type item ∧ element_type loc item = item ∧ reference_scalar_type env item ∨
  ¬is_stored_scalar_type item ∧ element_type loc item = LocatedT loc item ∧ located_type_ok env loc item
Proof
  Cases_on ‘item’ >>
  gvs[element_type_def, core_binding_type_def, reference_scalar_type_def, core_scalar_type_def,
      is_stored_scalar_type_def, is_elementary_type_def, solidityASTTheory.is_value_type_def,
      storage_bytes_def] >>
  rename1 ‘FunctionT kind _ _ _’ >> Cases_on ‘kind’ >> simp[storage_bytes_def]
QED

Theorem core_flow_result_index_memory_array:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  (st.band.violated ⇒ boundary "unsupported: reserved or out-of-range memory") ∧
  ALOOKUP ctx.bindings root = SOME (SingleType (LocatedT MemoryLoc (ArrayT item len))) ∧
  check_core_stmts env ctx [DefineStmt x ty (ArrayIndexOperation (BoundAtom root) index)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (ArrayIndexOperation (BoundAtom root) index)) =
    SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (ArrayIndexOperation (BoundAtom root) index)) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def, wf_core_operation_def,
       indexed_element_type_def, core_operation_atoms_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  Cases_on ‘located_value_type (LocatedT MemoryLoc (ArrayT item len))’ >> gvs[] >>
  ‘wf_core_atom env ctx (SingleType (LocatedT MemoryLoc (ArrayT item len))) (BoundAtom root)’ by
    simp[wf_core_atom_def] >>
  ‘core_flow_check_atoms env flow [BoundAtom root] ∧ core_flow_check_atoms env flow [index]’ by
    fs[core_flow_check_atoms_def, core_flow_operands_ready_def] >>
  ‘ArrayT item len ≠ FixedBytesT 1’ by simp[] >>
  drule_all core_flow_ready_memory_operand >> strip_tac >>
  drule_all core_flow_uint256_atom >> strip_tac >>
  ‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
  drule_all core_heap_ready_array_element >> disch_then (qspec_then ‘i’ mp_tac) >>
  Cases_on ‘memory_array_element (ArrayT item len) p i st’ >> simp[]
  >- (rename1 ‘memory_array_element _ _ _ _ = INL result’ >> PairCases_on ‘result’ >> simp[] >>
      strip_tac >> gvs[] >>
      ‘∃length. FLOOKUP heap.allocations (p,ArrayT item len) = SOME length’ by
        (fs[core_heap_reference_ready_def, memory_allocation_type_def, byte_sequence_type_def] >>
         ‘core_heap_header st’ by fs[core_heap_typed_def] >>
         metis_tac[memory_zero_slot_array_element, sumTheory.sum_distinct]) >>
      ‘core_memory_word_slot env heap result0 item’ by
        (qpat_x_assum ‘core_heap_typed env heap result2’ kall_tac >>
         drule_all core_heap_allocated_array_element >> disch_then (qspec_then ‘i’ mp_tac) >>
         simp[core_memory_word_slot_def] >> metis_tac[]) >>
      ‘core_flow_state_typed env heap ctx outer flow ghost result2’ by
        (irule core_flow_state_heap_extends >> simp[] >> qexistsl_tac [‘heap’,‘st’] >> simp[]) >>
      ‘core_binding_type env (element_type MemoryLoc item)’ by fs[wf_core_value_type_def] >>
      drule core_element_read_type >> strip_tac >>
      simp[Once eval_block_def, simple_stmt_def, eval_operation_def, read_result_def] >>
      irule (REWRITE_RULE [read_result_def] core_flow_bind_read_memory_word) >> metis_tac[]) >>
  strip_tac >> Cases_on ‘st.band.violated’ >>
  gvs[Once eval_block_def, simple_stmt_def, eval_operation_def, band_fail_def,
      core_flow_result_typed_def, abrupt_result_def]
QED

Theorem core_flow_result_index_memory_bytes:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  (st.band.violated ⇒ boundary "unsupported: reserved or out-of-range memory") ∧
  ALOOKUP ctx.bindings root = SOME (SingleType (LocatedT MemoryLoc BytesT)) ∧
  check_core_stmts env ctx [DefineStmt x ty (ArrayIndexOperation (BoundAtom root) index)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (ArrayIndexOperation (BoundAtom root) index)) =
    SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (ArrayIndexOperation (BoundAtom root) index)) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def, wf_core_operation_def,
       indexed_element_type_def, core_operation_atoms_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  ‘located_value_type (LocatedT MemoryLoc BytesT)’ by
    simp[located_value_type_def, located_object_shape_def, byte_sequence_type_def] >> gvs[] >>
  ‘wf_core_atom env ctx (SingleType (LocatedT MemoryLoc BytesT)) (BoundAtom root)’ by simp[wf_core_atom_def] >>
  ‘core_flow_check_atoms env flow [BoundAtom root] ∧ core_flow_check_atoms env flow [index]’ by
    fs[core_flow_check_atoms_def, core_flow_operands_ready_def] >>
  ‘BytesT ≠ FixedBytesT 1’ by simp[] >>
  drule_all core_flow_ready_memory_operand >> strip_tac >>
  drule_all core_flow_uint256_atom >> strip_tac >>
  ‘core_heap_typed env heap st ∧ byte_sequence_type BytesT’ by
    fs[core_flow_state_typed_def, byte_sequence_type_def] >>
  drule_all (Q.INST [‘ty’ |-> ‘BytesT’] core_heap_byte_element) >> disch_then (qspec_then ‘i’ mp_tac) >>
  Cases_on ‘memory_byte_element p i st’ >> simp[]
  >- (rename1 ‘memory_byte_element _ _ _ = INL result’ >> PairCases_on ‘result’ >> simp[] >>
      strip_tac >>
      ‘core_flow_state_typed env heap ctx outer flow ghost result1’ by
        (irule core_flow_state_heap_extends >> simp[] >> qexistsl_tac [‘heap’,‘st’] >> simp[]) >>
      simp[Once eval_block_def, simple_stmt_def, eval_operation_def, byte_sequence_type_def, read_result_def] >>
      irule (REWRITE_RULE [read_result_def] core_flow_bind_read_memory_byte) >> simp[] >>
      qexists_tac ‘ghost’ >> simp[]) >>
  strip_tac >> Cases_on ‘st.band.violated’ >>
  gvs[Once eval_block_def, simple_stmt_def, eval_operation_def, byte_sequence_type_def, band_fail_def,
      core_flow_result_typed_def, abrupt_result_def]
QED

Triviality core_flow_bind_indexed_byte:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ fresh_core_id ctx x ⇒
  core_flow_result_typed env boundary heap ctx (bind_core_id x (SingleType (FixedBytesT 1)) ctx) outer
    (core_flow_normal (SOME (core_flow_set_value x CoreReady flow)))
    (case outcome_result st (indexed_byte bs i) of
       INL (v,next) => normal_result (define_binding x (SingleType (FixedBytesT 1)) v next) gas
     | INR c => abrupt_result c st gas)
Proof
  strip_tac >> simp[indexed_byte_def] >> IF_CASES_TAC
  >- simp[outcome_result_def, core_flow_result_typed_def, abrupt_result_def] >>
  ‘Num i < LENGTH bs’ by (Cases_on ‘i’ >> gvs[] >> Cases_on ‘bs’ >> gvs[]) >>
  simp[listTheory.oEL_THM, outcome_result_def] >>
  irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
  fs[fresh_core_id_def, core_runtime_value_type_def, value_has_type_def,
     scalar_has_type_def, elementary_scalar_has_type_def, core_flow_value_typed_def, core_ready_value_def]
QED

Theorem core_flow_result_index_fixed_bytes:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  wf_core_atom env ctx (SingleType (FixedBytesT k)) a ∧
  check_core_stmts env ctx [DefineStmt x (SingleType (FixedBytesT 1)) (ArrayIndexOperation a index)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow
    (DefineStmt x (SingleType (FixedBytesT 1)) (ArrayIndexOperation a index)) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x (SingleType (FixedBytesT 1)) (ArrayIndexOperation a index)) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def,
       AllCaseEqs()] >> strip_tac >> gvs[] >>
  ‘wf_core_atom env ctx (SingleType (UintT 256)) index’ by fs[wf_core_operation_def] >>
  ‘core_flow_check_atoms env flow [a] ∧ core_flow_check_atoms env flow [index]’ by
    fs[core_flow_check_atoms_def, core_flow_operands_ready_def] >>
  drule_all core_flow_uint256_atom >> strip_tac >>
  ‘∃v. eval_atom st.scopes a = SOME v ∧ core_runtime_value_type env heap (SingleType (FixedBytesT k)) v’ by
    metis_tac[core_flow_atom_ready] >>
  Cases_on ‘v’ >> gvs[core_runtime_value_type_def, value_has_type_def]
  >- (rename1 ‘ScalarValue s’ >> Cases_on ‘s’ >>
      gvs[scalar_has_type_def, elementary_scalar_has_type_def] >>
      simp[Once eval_block_def, simple_stmt_def, eval_operation_def] >>
      irule core_flow_bind_indexed_byte >> metis_tac[]) >>
  rename1 ‘ReferenceValue ref’ >> Cases_on ‘ref’ >> gvs[value_has_type_def]
QED

Theorem core_flow_result_index_calldata_bytes:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  ALOOKUP ctx.bindings root = SOME (SingleType (LocatedT CalldataLoc BytesT)) ∧
  check_core_stmts env ctx [DefineStmt x ty (ArrayIndexOperation (BoundAtom root) index)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (ArrayIndexOperation (BoundAtom root) index)) =
    SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (ArrayIndexOperation (BoundAtom root) index)) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def, wf_core_operation_def,
       indexed_element_type_def, core_operation_atoms_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  ‘located_value_type (LocatedT CalldataLoc BytesT)’ by
    simp[located_value_type_def, located_object_shape_def, byte_sequence_type_def] >> gvs[] >>
  ‘wf_core_atom env ctx (SingleType (LocatedT CalldataLoc BytesT)) (BoundAtom root)’ by simp[wf_core_atom_def] >>
  ‘core_flow_check_atoms env flow [BoundAtom root] ∧ core_flow_check_atoms env flow [index]’ by
    fs[core_flow_check_atoms_def, core_flow_operands_ready_def] >>
  drule_all core_flow_uint256_atom >> strip_tac >>
  ‘∃v. eval_atom st.scopes (BoundAtom root) = SOME v ∧
       core_runtime_value_type env heap (SingleType (LocatedT CalldataLoc BytesT)) v’ by
    metis_tac[core_flow_atom_ready] >>
  Cases_on ‘v’ >> gvs[core_runtime_value_type_def, value_has_type_def,
                      scalar_has_type_def, elementary_scalar_has_type_def] >>
  rename1 ‘ReferenceValue ref’ >> Cases_on ‘ref’ >> gvs[value_has_type_def] >>
  simp[Once eval_block_def, simple_stmt_def, eval_operation_def, solidityMemoryTheory.byte_contents_def,
       byte_sequence_type_def] >>
  irule core_flow_bind_indexed_byte >> metis_tac[]
QED

Triviality core_flow_bind_calldata_part:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ fresh_core_id ctx x ∧
  abi_object_leaves_ok env (LENGTH env.type_declarations) item ∧
  core_binding_type env (element_type CalldataLoc item) ⇒
  core_flow_result_typed env boundary heap ctx
    (bind_core_id x (SingleType (element_type CalldataLoc item)) ctx) outer
    (core_flow_normal (SOME (core_flow_set_value x CoreReady flow)))
    (case (case calldata_part env st.frame.call_data item origin head of
             INL v => INL (v,st) | INR c => INR c) of
       INL (v,next) => normal_result (define_binding x (SingleType (element_type CalldataLoc item)) v next) gas
     | INR c => abrupt_result c st gas)
Proof
  strip_tac >> drule calldata_part_progress >>
  disch_then (qspecl_then [‘origin’,‘head’,‘st.frame.call_data’] mp_tac) >>
  Cases_on ‘calldata_part env st.frame.call_data item origin head’ >> simp[]
  >- (drule core_element_read_type >> strip_tac >> strip_tac >>
      gvs[calldata_part_typed_def] >>
      irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
      fs[fresh_core_id_def, core_runtime_value_type_def, value_has_type_def, core_flow_value_typed_def,
         core_ready_value_def, core_ready_reference_def]
      >- (Cases_on ‘s’ >> gvs[core_ready_value_def] >> Cases_on ‘item’ >>
          gvs[scalar_has_type_def, elementary_scalar_has_type_def, Once abi_object_leaves_ok_def,
              abi_scalar_type_def, byte_sequence_type_def, AllCaseEqs()]) >>
      Cases_on ‘item’ >> gvs[solidityABITheory.calldata_length_def, byte_sequence_type_def] >>
      rename1 ‘ArrayT element len’ >> Cases_on ‘len’ >>
      gvs[solidityABITheory.calldata_length_def, located_type_ok_def, located_layout_ok_def,
          located_object_shape_def, solidityASTTheory.valid_array_length_def]) >>
  rw[core_flow_result_typed_def, abrupt_result_def]
QED

Theorem core_flow_result_index_calldata_array:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  ALOOKUP ctx.bindings root = SOME (SingleType (LocatedT CalldataLoc (ArrayT item len))) ∧
  check_core_stmts env ctx [DefineStmt x ty (ArrayIndexOperation (BoundAtom root) index)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (ArrayIndexOperation (BoundAtom root) index)) =
    SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (ArrayIndexOperation (BoundAtom root) index)) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def, wf_core_operation_def,
       indexed_element_type_def, core_operation_atoms_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  Cases_on ‘located_value_type (LocatedT CalldataLoc (ArrayT item len))’ >> gvs[] >>
  ‘wf_core_atom env ctx (SingleType (LocatedT CalldataLoc (ArrayT item len))) (BoundAtom root)’ by
    simp[wf_core_atom_def] >>
  ‘core_flow_check_atoms env flow [BoundAtom root] ∧ core_flow_check_atoms env flow [index]’ by
    fs[core_flow_check_atoms_def, core_flow_operands_ready_def] >>
  drule_all core_flow_uint256_atom >> strip_tac >>
  ‘∃v. eval_atom st.scopes (BoundAtom root) = SOME v ∧
    core_runtime_value_type env heap (SingleType (LocatedT CalldataLoc (ArrayT item len))) v’ by
    metis_tac[core_flow_atom_ready] >>
  Cases_on ‘v’ >> gvs[core_runtime_value_type_def, value_has_type_def,
                      scalar_has_type_def, elementary_scalar_has_type_def] >>
  rename1 ‘ReferenceValue ref’ >> Cases_on ‘ref’ >> gvs[value_has_type_def] >>
  ‘abi_object_leaves_ok env (LENGTH env.type_declarations) item’ by
    fs[located_type_ok_def, located_layout_ok_def, Once abi_object_leaves_ok_def] >>
  simp[Once eval_block_def, simple_stmt_def, eval_operation_def] >>
  IF_CASES_TAC >- simp[core_flow_result_typed_def, abrupt_result_def] >>
  irule core_flow_bind_calldata_part >> fs[wf_core_value_type_def] >> metis_tac[]
QED

Theorem core_flow_result_calldata_slice:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty (CalldataSliceOperation a start stop)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (CalldataSliceOperation a start stop)) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (CalldataSliceOperation a start stop)) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def,
       wf_core_operation_def, core_operation_atoms_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  Cases_on ‘ty’ >> gvs[] >>
  rename1 ‘wf_core_value_type env (SingleType source)’ >> Cases_on ‘source’ >> gvs[] >>
  rename1 ‘wf_core_value_type env (SingleType (LocatedT loc _))’ >> Cases_on ‘loc’ >> gvs[] >>
  ‘core_flow_check_atoms env flow [a] ∧ core_flow_check_atoms env flow [start]’ by
    fs[core_flow_check_atoms_def, core_flow_operands_ready_def] >>
  rename1 ‘wf_core_value_type env (SingleType (LocatedT CalldataLoc item))’ >>
  ‘∃v. eval_atom st.scopes a = SOME v ∧
    core_runtime_value_type env heap (SingleType (LocatedT CalldataLoc item)) v ∧
    core_ready_value env heap st.frame.self_address v’ by metis_tac[core_flow_atom_ready] >>
  ‘∃lo. eval_atom st.scopes start = SOME (ScalarValue (IntegerValue lo)) ∧ 0 ≤ lo’ by
    metis_tac[core_flow_uint256_atom] >>
  Cases_on ‘v’ >>
  gvs[core_runtime_value_type_def, value_has_type_def, scalar_has_type_def, elementary_scalar_has_type_def] >>
  rename1 ‘eval_atom st.scopes a = SOME (ReferenceValue ref)’ >> Cases_on ‘ref’ >>
  gvs[core_runtime_value_type_def, value_has_type_def, core_ready_value_def, core_ready_reference_def] >>
  rename1 ‘eval_atom st.scopes a = SOME (ReferenceValue (CalldataReference data length item))’ >>
  rename1 ‘eval_atom st.scopes start = SOME (ScalarValue (IntegerValue lo))’ >>
  ‘length < 2 ** 64’ by
    (Cases_on ‘item’ >> gvs[byte_sequence_type_def] >>
     rename1 ‘ArrayT _ declared’ >> Cases_on ‘declared’ >> gvs[]) >>
  ‘∃hi. (case stop of NONE => SOME (ScalarValue (IntegerValue (&length)))
                       | SOME b => eval_atom st.scopes b) = SOME (ScalarValue (IntegerValue hi))’ by
     (Cases_on ‘stop’ >> simp[] >>
      qmatch_goalsub_rename_tac ‘eval_atom st.scopes last’ >>
      ‘core_flow_check_atoms env flow [last]’ by
        fs[option_atoms_def, core_flow_check_atoms_def, core_flow_operands_ready_def] >>
      fs[option_atoms_def] >> metis_tac[core_flow_uint256_atom]) >>
  simp[Once eval_block_def, simple_stmt_def, eval_operation_def, LET_THM] >>
  (IF_CASES_TAC >- simp[core_flow_result_typed_def, abrupt_result_def]) >> simp[] >>
  ‘&(Num (hi - lo)) = hi - lo’ by (simp[INT_OF_NUM] >> intLib.ARITH_TAC) >>
  ‘Num (hi - lo) < 2 ** 64’ by
    (‘hi - lo ≤ &length’ by intLib.ARITH_TAC >>
     ‘Num (hi - lo) ≤ length’ by metis_tac[INT_LE] >> metis_tac[arithmeticTheory.LESS_EQ_LESS_TRANS]) >>
  irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
  fs[fresh_core_id_def, core_runtime_value_type_def, value_has_type_def,
     core_flow_value_typed_def, core_ready_value_def, core_ready_reference_def] >>
  Cases_on ‘item’ >> gvs[byte_sequence_type_def] >>
  rename1 ‘ArrayT _ declared’ >> Cases_on ‘declared’ >> gvs[]
QED

Triviality core_flow_memory_navigation_operand:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  ALOOKUP ctx.bindings x = SOME (SingleType (LocatedT MemoryLoc ty)) ∧
  ty ≠ FixedBytesT 1 ∧ core_flow_navigate ctx flow (BoundAtom x) nav = SOME fact ⇒
  ∃p. eval_atom st.scopes (BoundAtom x) = SOME (ReferenceValue (MemoryReference p ty)) ∧
    ((fact = CoreReference CoreWritable ∧ core_heap_reference_ready env heap p ty) ∨
     ∃owner shell. fact = CoreShellSlot owner (core_navigation_slot nav) ∧
       ALOOKUP flow.shells owner = SOME shell ∧ ghost.shell_locations owner = (p,ty) ∧
       core_shell_state_typed env heap p ty shell)
Proof
  strip_tac >> drule_all core_flow_bound_value >> strip_tac >>
  Cases_on ‘v’ >> gvs[core_runtime_value_type_def, value_has_type_def, scalar_has_type_def,
                      elementary_scalar_has_type_def] >>
  rename1 ‘ReferenceValue ref’ >> Cases_on ‘ref’ >> gvs[value_has_type_def] >>
  ‘core_flow_witness_typed env heap flow ghost’ by fs[core_flow_state_typed_def] >>
  ‘(fact = CoreReference CoreWritable ∧ core_flow_ready flow (core_flow_atom flow (BoundAtom x))) ∨
    ∃owner. fact = CoreShellSlot owner (core_navigation_slot nav) ∧
      core_flow_atom flow (BoundAtom x) = CoreShell owner’ by
    (Cases_on ‘core_flow_atom flow (BoundAtom x)’ >>
     gvs[core_flow_navigate_def, core_flow_binding_type_def, AllCaseEqs()]) >>
  pop_assum strip_assume_tac
  >- (drule_all (CONJUNCT1 core_flow_ready_sound) >>
      simp[core_ready_value_def, core_ready_reference_def]) >>
  fs[core_flow_value_typed_def, core_flow_witness_typed_def] >>
  metis_tac[pairTheory.FST, pairTheory.SND]
QED

Triviality core_flow_memory_struct_field:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  ALOOKUP ctx.bindings x = SOME (SingleType (LocatedT MemoryLoc (StructT id))) ∧
  core_flow_navigate ctx flow (BoundAtom x) (FieldNavigation f) = SOME fact ∧
  lookup_struct env id = SOME fields ∧ ALOOKUP fields f = SOME item ⇒
  ∃p q. eval_atom st.scopes (BoundAtom x) =
          SOME (ReferenceValue (MemoryReference p (StructT id))) ∧
    memory_struct_field env id p f = INL (q,item) ∧
    core_reference_type env heap (element_type MemoryLoc item) (MemoryWordReference q item) ∧
    core_flow_value_typed env heap st.frame.self_address flow ghost fact
      (ReferenceValue (MemoryWordReference q item))
Proof
  strip_tac >>
  ‘StructT id ≠ FixedBytesT 1’ by simp[] >> drule_all core_flow_memory_navigation_operand >>
  disch_then (qx_choose_then ‘p’ (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) >>
  ‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
  ‘∃n. FLOOKUP heap.allocations (p,StructT id) = SOME n’ by
    (qpat_x_assum ‘_ ∨ ∃owner shell. _’ strip_assume_tac >>
     gvs[core_heap_reference_ready_def, memory_allocation_type_def, byte_sequence_type_def,
         core_shell_state_typed_def] >> metis_tac[]) >>
  drule_all core_heap_struct_field >> strip_tac >>
  qexistsl_tac [‘p’,‘core_heap_slot_address p (StructT id) i’] >>
  simp[core_reference_type_def] >> conj_tac
  >- (simp[core_memory_word_slot_def] >> metis_tac[]) >>
  qpat_x_assum ‘_ ∨ ∃owner shell. _’ strip_assume_tac >>
  gvs[core_flow_value_typed_def, core_flow_access_ok_def, core_ready_reference_def,
      core_heap_reference_ready_def, memory_allocation_type_def, byte_sequence_type_def,
      core_navigation_slot_def] >>
  simp[core_shell_slot_value_def] >>
  qexists_tac ‘i’ >> simp[] >>
  gvs[core_shell_state_typed_def, core_shell_layout_def, core_shell_slot_at_def,
     listTheory.oEL_THM, listTheory.EL_MAP]
QED

Theorem core_flow_result_capture_memory_field:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [CaptureReferenceFieldStmt t a (FieldNavigation f)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (CaptureReferenceFieldStmt t a (FieldNavigation f)) =
    SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (CaptureReferenceFieldStmt t a (FieldNavigation f)) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule_all core_flow_memory_struct_field >> strip_tac >>
  simp[Once eval_block_def, simple_stmt_def] >>
  irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >>
  irule core_flow_state_capture >> simp[] >> metis_tac[]
QED

Theorem core_flow_result_navigate_memory_field:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  ALOOKUP ctx.bindings root = SOME (SingleType (LocatedT MemoryLoc (StructT id))) ∧
  check_core_stmts env ctx [DefineStmt x ty (NavigateOperation t (BoundAtom root) (FieldNavigation f))] =
    SOME next ∧
  core_flow_check_leaf env creation ctx flow
    (DefineStmt x ty (NavigateOperation t (BoundAtom root) (FieldNavigation f))) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (NavigateOperation t (BoundAtom root) (FieldNavigation f))) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def, wf_core_operation_def,
       core_operation_atoms_def, navigation_atoms_def, core_atom_literal_ok_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  Cases_on ‘lookup_struct env id’ >> gvs[] >>
  rename1 ‘lookup_struct env id = SOME fields’ >> Cases_on ‘ALOOKUP fields f’ >> gvs[] >>
  drule_all core_flow_memory_struct_field >> strip_tac >>
  simp[Once eval_block_def, simple_stmt_def, eval_operation_def] >>
  irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
  fs[core_runtime_value_type_def, fresh_core_id_def] >> metis_tac[]
QED

Triviality core_flow_navigation_index:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  wf_core_atom env ctx (SingleType (UintT 256)) index ∧
  core_flow_navigate ctx flow a (IndexNavigation index) = SOME fact ⇒
  ∃i. eval_atom st.scopes index = SOME (ScalarValue (IntegerValue i)) ∧ 0 ≤ i
Proof
  strip_tac >>
  ‘core_flow_operands_ready flow [index]’ by
    (fs[core_flow_navigate_def, navigation_atoms_def] >> BasicProvers.EVERY_CASE_TAC >> gvs[]) >>
  ‘core_flow_check_atoms env flow [index]’ by
    (simp[core_flow_check_atoms_def] >>
     Cases_on ‘index’ >> gvs[core_atom_literal_ok_def, wf_core_atom_def] >>
     rename1 ‘ConstantAtom s’ >> Cases_on ‘s’ >>
     gvs[scalar_has_type_def, elementary_scalar_has_type_def, core_atom_literal_ok_def]) >>
  drule_all core_flow_uint256_atom >> simp[]
QED

Triviality core_flow_memory_byte_navigation:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  ALOOKUP ctx.bindings root = SOME (SingleType (LocatedT MemoryLoc BytesT)) ∧
  core_flow_navigate ctx flow (BoundAtom root) (IndexNavigation index) = SOME fact ∧
  wf_core_atom env ctx (SingleType (UintT 256)) index ⇒
  ∃p i. eval_atom st.scopes (BoundAtom root) = SOME (ReferenceValue (MemoryReference p BytesT)) ∧
    eval_atom st.scopes index = SOME (ScalarValue (IntegerValue i)) ∧
    fact = CoreReference CoreWritable ∧
    (case memory_byte_element p i st of
       INR c => c = band_fail st (PanicCompletion 50)
     | INL (q,next) =>
         core_memory_byte_slot heap q ∧ core_flow_state_typed env heap ctx outer flow ghost next)
Proof
  strip_tac >> drule_all core_flow_navigation_index >> strip_tac >>
  ‘BytesT ≠ FixedBytesT 1’ by simp[] >>
  drule_all core_flow_memory_navigation_operand >> strip_tac
  >- (‘core_heap_typed env heap st ∧ byte_sequence_type BytesT’ by
        fs[core_flow_state_typed_def, byte_sequence_type_def] >>
      drule_all (Q.INST [‘ty’ |-> ‘BytesT’] core_heap_byte_element) >>
      disch_then (qspec_then ‘i’ mp_tac) >>
      Cases_on ‘memory_byte_element p i st’ >> simp[] >>
      rename1 ‘memory_byte_element _ _ _ = INL result’ >> PairCases_on ‘result’ >> simp[] >>
      strip_tac >> conj_tac
      >- (simp[core_memory_byte_slot_def] >> metis_tac[]) >>
      irule core_flow_state_heap_extends >> simp[] >> qexistsl_tac [‘heap’,‘st’] >> simp[]) >>
  fs[core_shell_state_typed_def, core_shell_layout_def]
QED

Theorem core_flow_result_capture_memory_byte:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  (st.band.violated ⇒ boundary "unsupported: reserved or out-of-range memory") ∧
  ALOOKUP ctx.bindings root = SOME (SingleType (LocatedT MemoryLoc BytesT)) ∧
  check_core_stmts env ctx [CaptureReferenceFieldStmt t (BoundAtom root) (IndexNavigation i)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (CaptureReferenceFieldStmt t (BoundAtom root)
    (IndexNavigation i)) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (CaptureReferenceFieldStmt t (BoundAtom root) (IndexNavigation i)) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule_all core_flow_memory_byte_navigation >> strip_tac >>
  rename1 ‘eval_atom st.scopes i = SOME (ScalarValue (IntegerValue offset))’ >>
  Cases_on ‘memory_byte_element p offset st’ >> gvs[]
  >- (rename1 ‘memory_byte_element _ _ _ = INL result’ >> PairCases_on ‘result’ >> gvs[] >>
      simp[Once eval_block_def, simple_stmt_def, byte_sequence_type_def] >>
      irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >>
      irule core_flow_state_capture >>
      simp[core_reference_type_def, core_flow_value_typed_def, core_flow_access_ok_def,
           core_ready_reference_def]) >>
  Cases_on ‘st.band.violated’ >>
  gvs[Once eval_block_def, simple_stmt_def, byte_sequence_type_def, band_fail_def,
      core_flow_result_typed_def, abrupt_result_def]
QED

Theorem core_flow_result_navigate_memory_byte:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  (st.band.violated ⇒ boundary "unsupported: reserved or out-of-range memory") ∧
  ALOOKUP ctx.bindings root = SOME (SingleType (LocatedT MemoryLoc BytesT)) ∧
  check_core_stmts env ctx [DefineStmt x ty (NavigateOperation t (BoundAtom root) (IndexNavigation i))] =
    SOME next ∧
  core_flow_check_leaf env creation ctx flow
    (DefineStmt x ty (NavigateOperation t (BoundAtom root) (IndexNavigation i))) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (NavigateOperation t (BoundAtom root) (IndexNavigation i))) st gas)
Proof
  simp[check_core_stmts_def, wf_core_operation_def, core_flow_check_leaf_def, core_flow_define_def,
       core_operation_atoms_def, navigation_atoms_def, core_atom_literal_ok_def,
       AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule_all core_flow_memory_byte_navigation >> strip_tac >>
  rename1 ‘eval_atom st.scopes i = SOME (ScalarValue (IntegerValue offset))’ >>
  Cases_on ‘memory_byte_element p offset st’ >> gvs[]
  >- (rename1 ‘memory_byte_element _ _ _ = INL result’ >> PairCases_on ‘result’ >> gvs[] >>
      simp[Once eval_block_def, simple_stmt_def, eval_operation_def] >>
      irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
      fs[fresh_core_id_def, core_runtime_value_type_def, core_reference_type_def,
           core_flow_value_typed_def, core_flow_access_ok_def, core_ready_reference_def]) >>
  Cases_on ‘st.band.violated’ >>
  gvs[Once eval_block_def, simple_stmt_def, eval_operation_def, band_fail_def,
      core_flow_result_typed_def, abrupt_result_def]
QED

Triviality core_flow_memory_array_navigation:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  ALOOKUP ctx.bindings root = SOME (SingleType (LocatedT MemoryLoc (ArrayT item len))) ∧
  core_flow_navigate ctx flow (BoundAtom root) (IndexNavigation index) = SOME fact ∧
  wf_core_atom env ctx (SingleType (UintT 256)) index ⇒
  ∃p i. eval_atom st.scopes (BoundAtom root) =
          SOME (ReferenceValue (MemoryReference p (ArrayT item len))) ∧
    eval_atom st.scopes index = SOME (ScalarValue (IntegerValue i)) ∧
    (case memory_array_element (ArrayT item len) p i st of
       INR c => c = PanicCompletion 50 ∨ c = band_fail st (PanicCompletion 50)
     | INL (q,ty,next) =>
         ty = item ∧ core_reference_type env heap (element_type MemoryLoc item)
           (MemoryWordReference q item) ∧
         core_flow_state_typed env heap ctx outer flow ghost next ∧
         core_flow_value_typed env heap next.frame.self_address flow ghost fact
           (ReferenceValue (MemoryWordReference q item)))
Proof
  strip_tac >> drule_all core_flow_navigation_index >> strip_tac >>
  ‘ArrayT item len ≠ FixedBytesT 1’ by simp[] >>
  drule_all core_flow_memory_navigation_operand >>
  disch_then (qx_choose_then ‘p’ (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) >>
  qexistsl_tac [‘p’,‘i’] >> simp[] >>
  ‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
  ‘(p = 96 ∧ len = NONE) ∨ ∃n. FLOOKUP heap.allocations (p,ArrayT item len) = SOME n’ by
    (qpat_x_assum ‘_ ∨ ∃owner shell. _’ strip_assume_tac >>
     fs[core_heap_reference_ready_def, core_shell_state_typed_def, memory_allocation_type_def,
        byte_sequence_type_def] >> metis_tac[]) >>
  pop_assum strip_assume_tac
  >- fs[core_heap_typed_def, memory_zero_slot_array_element] >>
  drule_all core_heap_allocated_array_element >> disch_then (qspec_then ‘i’ mp_tac) >>
  Cases_on ‘memory_array_element (ArrayT item len) p i st’ >> simp[] >>
  rename1 ‘memory_array_element _ _ _ _ = INL result’ >> PairCases_on ‘result’ >> simp[] >>
  strip_tac >> gvs[core_reference_type_def] >>
  (conj_tac >- (simp[core_memory_word_slot_def] >> metis_tac[])) >>
  (conj_tac >-
    (irule core_flow_state_heap_extends >> simp[] >> qexistsl_tac [‘heap’,‘st’] >> simp[])) >>
  ‘core_heap_header st’ by fs[core_heap_typed_def] >>
  gvs[core_flow_value_typed_def, core_flow_access_ok_def, core_ready_reference_def,
      core_heap_reference_ready_def, memory_allocation_type_def, byte_sequence_type_def,
      memory_zero_slot_array_element] >>
  fs[core_shell_state_typed_def] >>
  ‘∃k. len = SOME k ∧ n = k ∧ shell.shell_slots = CoreArraySlots k’ by
    (Cases_on ‘len’ >> gvs[core_shell_layout_def]) >>
  gvs[core_shell_slot_value_def] >>
  qexists_tac ‘Num i’ >> simp[] >>
  Cases_on ‘index’ >> gvs[core_navigation_slot_def, core_heap_slot_type_def, AllCaseEqs()] >>
  rename1 ‘ConstantAtom s’ >> Cases_on ‘s’ >>
  gvs[eval_atom_def, core_navigation_slot_def, core_shell_slot_at_def, integerTheory.INT_NOT_LT]
QED

Theorem core_flow_result_capture_memory_array:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  (st.band.violated ⇒ boundary "unsupported: reserved or out-of-range memory") ∧
  ALOOKUP ctx.bindings root = SOME (SingleType (LocatedT MemoryLoc (ArrayT item len))) ∧
  check_core_stmts env ctx [CaptureReferenceFieldStmt t (BoundAtom root) (IndexNavigation i)] =
    SOME next ∧
  core_flow_check_leaf env creation ctx flow (CaptureReferenceFieldStmt t (BoundAtom root)
    (IndexNavigation i)) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (CaptureReferenceFieldStmt t (BoundAtom root) (IndexNavigation i)) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule_all core_flow_memory_array_navigation >> strip_tac >>
  rename1 ‘ALOOKUP ctx.bindings root = SOME (SingleType (LocatedT MemoryLoc (ArrayT element len)))’ >>
  rename1 ‘eval_atom st.scopes i = SOME (ScalarValue (IntegerValue offset))’ >>
  Cases_on ‘memory_array_element (ArrayT element len) p offset st’ >> gvs[]
  >- (rename1 ‘memory_array_element _ _ _ _ = INL result’ >> PairCases_on ‘result’ >> gvs[] >>
      simp[Once eval_block_def, simple_stmt_def, byte_sequence_type_def] >>
      irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >>
      irule core_flow_state_capture >> simp[] >> metis_tac[]) >>
  fs[band_fail_def] >> Cases_on ‘st.band.violated’ >>
  gvs[Once eval_block_def, simple_stmt_def, byte_sequence_type_def, core_flow_result_typed_def,
      abrupt_result_def, DISJ_IMP_THM]
QED

Triviality core_flow_storage_navigation_operand:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  core_atom_literal_ok env (BoundAtom root) ∧ located_object_shape StorageLoc item ∧
  storage_base (ALOOKUP ctx.bindings root) = SOME item ∧
  core_flow_navigate ctx flow (BoundAtom root) nav = SOME fact ⇒
  ∃slot layout. eval_atom st.scopes (BoundAtom root) = SOME
    (ReferenceValue (StorageReference PersistentStorage st.frame.self_address slot 0 item layout)) ∧
    storage_type_ok env item ∧ fact = CoreReference CoreWritable
Proof
  strip_tac >> drule storage_object_read_shape >> strip_tac >>
  ‘ALOOKUP ctx.bindings root = SOME (ReferenceType item) ∨
   ALOOKUP ctx.bindings root = SOME (SingleType (LocatedT StorageLoc item))’ by
    fs[storage_base_def, AllCaseEqs()] >>
  ‘∀owner. core_flow_atom flow (BoundAtom root) ≠ CoreShell owner’ by
    (rpt strip_tac >> drule_all core_flow_bound_value >> strip_tac >>
     gvs[core_flow_value_typed_def, core_runtime_value_type_def, value_has_type_def,
         core_reference_type_def]) >>
  ‘fact = CoreReference CoreWritable ∧ core_flow_ready flow (core_flow_atom flow (BoundAtom root))’ by
    (Cases_on ‘core_flow_atom flow (BoundAtom root)’ >>
     gvs[core_flow_navigate_def, core_flow_binding_type_def, AllCaseEqs()]) >>
  ‘core_flow_check_atoms env flow [BoundAtom root]’ by
    simp[core_flow_check_atoms_def, core_flow_operands_ready_def] >>
  drule_all core_flow_storage_base_ready >> gvs[]
QED

Theorem core_flow_result_navigate_storage_field:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  storage_base (ALOOKUP ctx.bindings root) = SOME (StructT id) ∧
  check_core_stmts env ctx [DefineStmt x ty (NavigateOperation t (BoundAtom root) (FieldNavigation f))] = SOME next ∧
  core_flow_check_leaf env creation ctx flow
    (DefineStmt x ty (NavigateOperation t (BoundAtom root) (FieldNavigation f))) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (NavigateOperation t (BoundAtom root) (FieldNavigation f))) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def,
       navigation_atoms_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  ‘core_atom_literal_ok env (BoundAtom root) ∧ located_object_shape StorageLoc (StructT id)’ by
    simp[core_atom_literal_ok_def, located_object_shape_def] >>
  drule_all core_flow_storage_navigation_operand >> strip_tac >> gvs[] >>
  ‘ty = ReferenceType t ∧ ∃fields. lookup_struct env id = SOME fields ∧ ALOOKUP fields f = SOME t’ by
    (gvs[wf_core_operation_def, storage_base_def, AllCaseEqs()] >>
     Cases_on ‘lookup_struct env id’ >> gvs[] >>
     rename1 ‘lookup_struct env id = SOME fields’ >> Cases_on ‘ALOOKUP fields f’ >> gvs[]) >>
  gvs[] >> drule_all navigate_storage_field_typed >>
  disch_then (qspecl_then [‘slot’,‘layout’,‘st.frame.self_address’] strip_assume_tac) >>
  drule navigate_storage_field_owner >> strip_tac >> gvs[] >>
  simp[Once eval_block_def, simple_stmt_def, eval_operation_def, outcome_result_def] >>
  irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
  fs[fresh_core_id_def, core_runtime_value_type_def, core_reference_type_def,
     core_flow_value_typed_def, core_flow_access_ok_def, core_ready_reference_def]
QED

Triviality core_flow_scratch_write:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ LENGTH bs ≤ 64 ⇒
  core_flow_state_typed env heap ctx outer flow ghost (memory_write 0 bs st)
Proof
  strip_tac >> ‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
  drule_all core_heap_write_scratch >> strip_tac >> irule core_flow_state_heap_extends >>
  simp[memory_write_def, memory_touch_def] >> qexistsl_tac [‘heap’,‘st’] >> simp[]
QED

Triviality core_flow_write_above_free:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  FST (memory_load 64 st) ≤ addr ∧ addr < 2 ** 256 ⇒
  core_flow_state_typed env heap ctx outer flow ghost (memory_write addr bs st)
Proof
  strip_tac >> ‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
  drule_all core_heap_write_above_free >> disch_then (qspec_then ‘bs’ strip_assume_tac) >>
  irule core_flow_state_heap_extends >>
  simp[memory_write_def, memory_touch_def] >> qexistsl_tac [‘heap’,‘st’] >> simp[]
QED

Triviality core_flow_write_at_free:
  core_flow_state_typed env heap ctx outer flow ghost st ⇒
  core_flow_state_typed env heap ctx outer flow ghost
    (memory_write (FST (memory_load 64 st)) bs (SND (memory_load 64 st)))
Proof
  strip_tac >>
  ‘FST (memory_load 64 st) < 2 ** 256’ by
    (fs[core_flow_state_typed_def, core_heap_typed_def, core_heap_header_def] >> decide_tac) >>
  irule core_flow_write_above_free >>
  simp[memory_load_next, memory_load_touch, core_flow_state_memory_touch]
QED

Triviality core_flow_write_key_preimage:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ LENGTH bs < 2 ** 64 ⇒
  core_flow_state_typed env heap ctx outer flow ghost (key_preimage_write bs (slot : bytes32) st) ∧
  (key_preimage_write bs slot st).frame = st.frame
Proof
  strip_tac >>
  qabbrev_tac ‘free = FST (memory_load 64 st)’ >>
  qabbrev_tac ‘initial = memory_touch 64 32 st’ >>
  qabbrev_tac ‘written = memory_write free bs initial’ >>
  ‘core_flow_state_typed env heap ctx outer flow ghost initial’ by
    simp[Abbr ‘initial’, core_flow_state_memory_touch] >>
  ‘core_heap_typed env heap initial ∧ core_heap_header st’ by fs[core_flow_state_typed_def, core_heap_typed_def] >>
  ‘free < 2 ** 64’ by fs[Abbr ‘free’, core_heap_header_def] >>
  ‘FST (memory_load 64 initial) = free’ by simp[Abbr ‘initial’, Abbr ‘free’, memory_load_touch] >>
  ‘free + LENGTH bs < 2 ** 256’ by
    (irule arithmeticTheory.LESS_TRANS >> qexists_tac ‘2 ** 65’ >> fs[] >> decide_tac) >>
  ‘core_heap_typed env heap written ∧ FST (memory_load 64 written) = free’ by
    (mp_tac (Q.INST [‘st’ |-> ‘initial’, ‘a’ |-> ‘free’] core_heap_write_above_free) >>
     impl_tac >- (simp[] >> fs[] >> decide_tac) >> simp[Abbr ‘written’]) >>
  ‘core_heap_typed env heap (memory_store (free + LENGTH bs) (w2n slot) written)’ by
    (mp_tac (Q.INST [‘st’ |-> ‘written’, ‘a’ |-> ‘free + LENGTH bs’,
                    ‘bs’ |-> ‘num_to_bytes 32 (w2n (slot : bytes32))’] core_heap_write_above_free) >>
     simp[memory_store_def]) >>
  ‘key_preimage_write bs slot st = memory_store (free + LENGTH bs) (w2n slot) written’ by
    simp[key_preimage_write_def, Abbr ‘written’, Abbr ‘initial’, Abbr ‘free’, memory_load_next,
         pairTheory.ELIM_UNCURRY] >>
  ‘(key_preimage_write bs slot st).frame = st.frame ∧
   (key_preimage_write bs slot st).scopes = st.scopes ∧
   (key_preimage_write bs slot st).targets = st.targets’ by
    (qpat_assum ‘key_preimage_write _ _ _ = _’ SUBST1_TAC >>
     simp_tac bool_ss [Abbr ‘written’, Abbr ‘initial’, memory_store_def, memory_write_def,
                       memory_touch_def, LET_THM, source_state_accfupds]) >>
  conj_tac >- (irule core_flow_state_heap_extends >> simp[] >> qexistsl_tac [‘heap’,‘st’] >> simp[]) >>
  first_assum ACCEPT_TAC
QED

Triviality scratch_write_frame[simp]:
  (scratch_write word st).frame = st.frame
Proof
  Cases_on ‘word’ >> simp[scratch_write_def, memory_write_def, memory_touch_def]
QED

Triviality core_flow_write_scratch_word:
  core_flow_state_typed env heap ctx outer flow ghost st ⇒
  core_flow_state_typed env heap ctx outer flow ghost (scratch_write word st)
Proof
  Cases_on ‘word’ >> simp[scratch_write_def] >> strip_tac >>
  irule core_flow_scratch_write >> simp[solidityScalarTheory.num_to_bytes_length]
QED

Triviality core_flow_byte_contents:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ byte_sequence_type ty ∧
  value_has_type env (SingleType (LocatedT loc ty)) (ReferenceValue ref) ∧
  core_ready_reference env heap st.frame.self_address ref ⇒
  case byte_contents st ref of
    INL (bs,next) => LENGTH bs < 2 ** 64 ∧ core_flow_state_typed env heap ctx outer flow ghost next ∧
                     next.frame = st.frame
  | INR c => c = PanicCompletion 34 ∨
      c = InvalidCompletion "unsupported: a stored sequence of 2^64 or more elements encoded to memory"
Proof
  strip_tac >> Cases_on ‘ref’ >>
  gvs[value_has_type_def, core_ready_reference_def, byte_contents_def, AllCaseEqs()]
  >~ [‘storage_byte_contents _ (StorageReference backend _ _ offset _ _)’] >-
   (Cases_on ‘backend’ >> Cases_on ‘offset’ >> Cases_on ‘loc’ >> gvs[value_has_type_def] >>
    rename1 ‘StorageReference PersistentStorage st.frame.self_address slot 0 ty layout’ >>
    qmatch_goalsub_abbrev_tac ‘storage_byte_contents st.world.accounts ref’ >>
    ‘case storage_byte_contents st.world.accounts ref of
       INL bs => LENGTH bs < 2 ** 64
     | INR c => c = PanicCompletion 34 ∨
         c = InvalidCompletion "unsupported: a stored sequence of 2^64 or more elements encoded to memory"’ by
      (mp_tac (Q.INST [‘accounts’ |-> ‘st.world.accounts’, ‘addr’ |-> ‘st.frame.self_address’,
                      ‘slot’ |-> ‘slot’, ‘ty’ |-> ‘ty’, ‘layout’ |-> ‘layout’]
               storage_byte_contents_progress) >> simp[Abbr ‘ref’]) >>
    Cases_on ‘storage_byte_contents st.world.accounts ref’ >>
    gvs[core_flow_write_scratch_word])
  >~ [‘memory_bytes _ st’] >-
   (Cases_on ‘loc’ >> gvs[value_has_type_def] >>
      rename1 ‘byte_sequence_type ty’ >>
      ‘ty ≠ FixedBytesT 1’ by (strip_tac >> gvs[byte_sequence_type_def]) >>
      gvs[] >>
      ‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
      drule_all core_heap_memory_bytes >> strip_tac >> gvs[] >>
      conj_tac
      >- (qpat_x_assum ‘core_heap_typed env heap next’ kall_tac >>
          drule_all core_heap_bytes_span >> fs[core_heap_typed_def, core_heap_header_def] >> decide_tac) >>
      ‘next.scopes = st.scopes ∧ next.targets = st.targets ∧ next.frame = st.frame’ by
        gvs[memory_bytes_def, memory_load_def, memory_read_def, pairTheory.ELIM_UNCURRY, memory_touch_def] >>
      simp[] >> irule core_flow_state_heap_extends >> simp[] >> qexistsl_tac [‘heap’,‘st’] >> simp[])
  >> Cases_on ‘loc’ >> gvs[value_has_type_def, byte_sequence_type_def, listTheory.LENGTH_TAKE_EQ]
QED

Triviality core_flow_low_level_data:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  ((∃bs. d = ScalarValue (BytesValue bs)) ∨
   (∃loc ref. d = ReferenceValue ref ∧
      value_has_type env (SingleType (LocatedT loc BytesT)) (ReferenceValue ref) ∧
      core_ready_reference env heap st.frame.self_address ref)) ⇒
  case low_level_call_data kind value d st of
    INL (_,next) => core_flow_state_typed env heap ctx outer flow ghost next
  | INR c => c = PanicCompletion 34 ∨
      c = InvalidCompletion "unsupported: a stored sequence of 2^64 or more elements encoded to memory"
Proof
  strip_tac >> gvs[low_level_call_data_def, packed_call_data_def, LET_THM, pairTheory.ELIM_UNCURRY]
  >- simp[core_flow_write_at_free] >>
  ‘byte_sequence_type BytesT’ by simp[byte_sequence_type_def] >>
  drule_all core_flow_byte_contents >>
  Cases_on ‘byte_contents st ref’ >> simp[]
  >- (rename1 ‘byte_contents st _ = INL data’ >> PairCases_on ‘data’ >> simp[] >>
      Cases_on ‘ref’ >> simp[core_flow_write_at_free] >>
      IF_CASES_TAC >> simp[core_flow_state_memory_touch]) >>
  Cases_on ‘ref’ >> simp[] >> IF_CASES_TAC >> simp[core_flow_state_memory_touch]
QED

Triviality core_flow_bytes_to_fixed_step:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ valid_fixed_bytes_width k ∧
  eval_atom st.scopes a = SOME (ReferenceValue ref) ∧
  value_has_type env (SingleType (LocatedT loc BytesT)) (ReferenceValue ref) ⇒
  case eval_operation env st (BytesToFixedOperation k a) of
    INL (v,next) => (∃bs. v = ScalarValue (BytesValue (take_pad_0 k bs))) ∧
                     core_flow_state_typed env heap ctx outer flow ghost next
  | INR c => c = PanicCompletion 34
Proof
  strip_tac >> Cases_on ‘loc’ >> Cases_on ‘ref’ >> gvs[value_has_type_def]
  >~ [‘StorageReference backend _ _ offset _ _’] >-
   (Cases_on ‘backend’ >> Cases_on ‘offset’ >> gvs[value_has_type_def] >>
    simp[eval_operation_def, byte_sequence_type_def] >>
    rename1 ‘storage_byte_length st.world.accounts addr slot’ >>
    Cases_on ‘storage_byte_length st.world.accounts addr slot’ >> gvs[core_flow_write_scratch_word]
    >- metis_tac[] >> gvs[storage_byte_length_def, LET_THM, AllCaseEqs()])
  >~ [‘MemoryReference p _’] >-
   (simp[eval_operation_def, byte_sequence_type_def, pairTheory.ELIM_UNCURRY, memory_load_next,
         core_flow_state_memory_touch] >> metis_tac[]) >>
  simp[eval_operation_def, byte_contents_def, byte_sequence_type_def] >> metis_tac[]
QED

Theorem core_flow_result_bytes_to_fixed:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty (BytesToFixedOperation k a)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (BytesToFixedOperation k a)) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (BytesToFixedOperation k a)) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def,
       AllCaseEqs()] >> strip_tac >> gvs[] >>
  ‘valid_fixed_bytes_width k ∧ ty = SingleType (FixedBytesT k) ∧
   ∃loc. wf_core_atom env ctx (SingleType (LocatedT loc BytesT)) a’ by
    (fs[wf_core_operation_def] >> metis_tac[]) >> gvs[] >>
  ‘core_flow_check_atoms env flow [a]’ by simp[core_flow_check_atoms_def] >>
  drule_all core_flow_atom_ready >> strip_tac >> Cases_on ‘v’ >>
  gvs[core_runtime_value_type_def, value_has_type_def, scalar_has_type_def, elementary_scalar_has_type_def] >>
  drule_all (Q.INST [‘k’ |-> ‘k’] core_flow_bytes_to_fixed_step) >>
  Cases_on ‘eval_operation env st (BytesToFixedOperation k a)’ >>
  simp[Once eval_block_def, simple_stmt_def]
  >- (rename1 ‘eval_operation env st (BytesToFixedOperation k a) = INL data’ >> PairCases_on ‘data’ >>
      gvs[] >> strip_tac >> gvs[] >>
      irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
      fs[fresh_core_id_def, core_runtime_value_type_def, value_has_type_def, core_flow_value_typed_def,
         scalar_has_type_def, elementary_scalar_has_type_def, core_ready_value_def, vfmTypesTheory.take_pad_0_def,
         listTheory.LENGTH_TAKE_EQ, arithmeticTheory.MIN_DEF] >> decide_tac) >>
  simp[core_flow_result_typed_def, abrupt_result_def]
QED

Triviality core_flow_decode_source:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ loc ≠ StorageLoc ∧
  value_has_type env (SingleType (LocatedT loc BytesT)) (ReferenceValue ref) ∧
  core_ready_reference env heap st.frame.self_address ref ⇒
  ∃bs len next. decode_source st ref = INL (bs,len,next) ∧ LENGTH bs = len ∧
    len ≤ decode_bound ref (FST (memory_load 64 next)) len ∧
    (∀reach. ¬decode_reads_free_pointer ref reach) ∧
    core_flow_state_typed env heap ctx outer flow ghost next ∧ next.band = st.band ∧
    (∀reach. reach ≤ len ⇒
      ¬decode_reads_band next.band ref reach ∧
      (decode_reads ref reach next).band = st.band ∧
      core_flow_state_typed env heap ctx outer flow ghost (decode_reads ref reach next))
Proof
  strip_tac >> Cases_on ‘loc’ >> Cases_on ‘ref’ >>
  gvs[value_has_type_def, core_ready_reference_def, decode_source_def, byte_contents_def,
      byte_sequence_type_def, listTheory.LENGTH_TAKE_EQ, decode_bound_def, decode_reads_free_pointer_def,
      decode_reads_def, decode_reads_band_def, yulEvaluatorTheory.yul_memory_in_bounds_def] >>
  rename1 ‘memory_load p st’ >>
  ‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
  ‘core_heap_reference_ready env heap p BytesT’ by fs[] >>
  ‘p + 32 + FST (memory_load p st) ≤ FST (memory_load 64 st)’ by
    (drule_all (SIMP_RULE (srw_ss()) [byte_sequence_type_def, memory_bytes_length]
      (Q.INST [‘ty’ |-> ‘BytesT’] core_heap_bytes_span)) >> simp[]) >>
  ‘(p = 96 ∧ FST (memory_load p st) = 0 ∧ 128 ≤ st.band.base ∨
    st.band.base + st.band.reserve ≤ p) ∧
    96 ≤ p ∧ 128 ≤ st.band.base ∧
    (FST (memory_load p st) ≠ 0 ⇒ p + 32 + FST (memory_load p st) ≤ st.memory_size)’ by
    (‘p = 96 ∨ ∃n. FLOOKUP heap.allocations (p,BytesT) = SOME n’ by
       (fs[core_heap_reference_ready_def, byte_sequence_type_def, memory_allocation_type_def] >> metis_tac[]) >>
     gvs[]
     >- fs[core_heap_typed_def, core_heap_header_def] >>
     drule_all core_heap_lookup_allocation >>
     fs[core_heap_allocation_typed_def, core_heap_typed_def, core_heap_header_def] >> decide_tac) >>
  ‘st.memory_size ≤ (memory_touch p 32 st).memory_size’ by
    (simp[memory_touch_def, yulEvaluatorTheory.touched_size_def] >> decide_tac) >>
  ‘p < 2 ** 256 ∧ p + 32 < 2 ** 256 ∧
   p + 32 + FST (memory_load p st) < 2 ** 64’ by
    (fs[core_heap_typed_def, core_heap_header_def] >> decide_tac) >>
  ‘p + 32 < 2 ** 64’ by (fs[] >> decide_tac) >>
  ‘(memory_touch p 32 st).band = st.band’ by
    (simp[memory_touch_def, yulEvaluatorTheory.band_overlaps_def, yulEvaluatorTheory.yul_memory_in_bounds_def] >> decide_tac) >>
  simp[pairTheory.ELIM_UNCURRY, memory_load_next, memory_load_touch, core_flow_state_memory_touch,
       yul_mem_read_exact_length] >>
  qexists_tac ‘memory_touch p 32 st’ >>
  simp[pairTheory.PAIR_FST_SND_EQ, memory_load_next, memory_load_touch, arithmeticTheory.MIN_DEF,
       core_flow_state_memory_touch] >>
  ‘FST (memory_load p st) ≤ MIN (FST (memory_load p st))
      ((memory_touch p 32 st).memory_size - (p + 32))’ by
    (simp[arithmeticTheory.MIN_DEF] >> decide_tac) >>
  ‘∀reach. reach ≤ FST (memory_load p st) ⇒ p + 32 + reach < 2 ** 64’ by
    (rpt strip_tac >> fs[] >> decide_tac) >>
  rw[] >>
  gvs[memory_touch_def, yulEvaluatorTheory.band_overlaps_def,
      yulEvaluatorTheory.yul_memory_in_bounds_def] >> decide_tac
QED

Triviality core_flow_storage_index_step:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ storage_type_ok env item ∧
  ((∃len. item = ArrayT t len) ∨ item = BytesT ∧ t = FixedBytesT 1) ⇒
  (∃a offset mid. navigate_result env
         (StorageReference PersistentStorage st.frame.self_address slot 0 item layout) (IntegerValue i) st =
       INL (ReferenceValue (StorageReference PersistentStorage st.frame.self_address a offset t layout),mid) ∧
     value_has_type env (ReferenceType t)
       (ReferenceValue (StorageReference PersistentStorage st.frame.self_address a offset t layout)) ∧
     core_flow_state_typed env heap ctx outer flow ghost mid ∧ mid.frame = st.frame) ∨
  ∃code. navigate_result env
    (StorageReference PersistentStorage st.frame.self_address slot 0 item layout) (IntegerValue i) st =
      INR (PanicCompletion code)
Proof
  rpt (disch_then (CONJUNCTS_THEN2 ASSUME_TAC mp_tac)) >> disch_tac >>
  ‘(∃ref. navigate_storage env st.world.accounts
       (StorageReference PersistentStorage st.frame.self_address slot 0 item layout) (IntegerValue i) =
         ValueOk (ReferenceValue ref) ∧ value_has_type env (ReferenceType t) (ReferenceValue ref)) ∨
    ∃code. navigate_storage env st.world.accounts
      (StorageReference PersistentStorage st.frame.self_address slot 0 item layout) (IntegerValue i) =
        ValueAbrupt (PanicCompletion code)’ by
    (qpat_x_assum ‘(∃len. item = ArrayT t len) ∨ _’ strip_assume_tac >> gvs[]
     >- (‘storage_type_ok env t’ by (Cases_on ‘len’ >> gvs[storage_type_ok_def]) >>
         drule navigate_storage_array_typed >> metis_tac[]) >>
     metis_tac[navigate_storage_bytes_typed]) >>
  pop_assum strip_assume_tac >> simp[navigate_result_def] >>
  drule navigate_storage_index_owner >> strip_tac >> gvs[value_has_type_def] >>
  (conj_tac >- (irule core_flow_scratch_write >> simp[navigation_scratch_size])) >>
  simp[memory_write_def, memory_touch_def]
QED

Triviality core_flow_mapping_key_ready:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ storage_type_ok env (MappingT key item) ∧
  wf_abi_atom env ctx (mapping_key_type key) index ∧ core_flow_check_atoms env flow [index] ⇒
  (∃s bs. eval_atom st.scopes index = SOME (ScalarValue s) ∧ mapping_key_bytes env key s = SOME bs ∧
    (byte_sequence_type key ⇒ s = BytesValue bs ∧ LENGTH bs < 2 ** 64)) ∨
  ∃loc ref. eval_atom st.scopes index = SOME (ReferenceValue ref) ∧ byte_sequence_type key ∧
    value_has_type env (SingleType (LocatedT loc key)) (ReferenceValue ref) ∧
    core_ready_reference env heap st.frame.self_address ref
Proof
  strip_tac >> Cases_on ‘byte_sequence_type key’
  >- (fs[mapping_key_type_def, wf_abi_atom_def] >> Cases_on ‘index’ >> gvs[]
      >- (rename1 ‘ALOOKUP ctx.bindings x’ >>
          ‘∃loc. ALOOKUP ctx.bindings x = SOME (SingleType (LocatedT loc key))’ by
            (Cases_on ‘ALOOKUP ctx.bindings x’ >> gvs[] >>
             rename1 ‘ALOOKUP ctx.bindings x = SOME ty’ >> Cases_on ‘ty’ >> gvs[] >>
             rename1 ‘ALOOKUP ctx.bindings x = SOME (SingleType ty)’ >> Cases_on ‘ty’ >> gvs[]) >>
          ‘wf_core_atom env ctx (SingleType (LocatedT loc key)) (BoundAtom x)’ by
            fs[wf_core_atom_def] >>
          drule_all core_flow_atom_ready >> strip_tac >> Cases_on ‘v’ >>
          gvs[core_runtime_value_type_def, core_ready_value_def, value_has_type_def,
              scalar_has_type_def, elementary_scalar_has_type_def] >> qexists_tac ‘loc’ >> simp[]) >>
      rename1 ‘ConstantAtom s’ >> Cases_on ‘s’ >>
      gvs[core_flow_check_atoms_def, core_atom_literal_ok_def, eval_atom_def, mapping_key_bytes_def]) >>
  ‘is_stored_scalar_type key ∧ ¬is_function_type key ∧ storage_type_ok env key’ by
    fs[storage_type_ok_def] >>
  ‘wf_core_atom env ctx (SingleType key) index’ by
    (Cases_on ‘key’ >> gvs[mapping_key_type_def, wf_abi_atom_def, is_elementary_type_def]) >>
  drule_all core_flow_atom_ready >> strip_tac >> Cases_on ‘v’ >>
  gvs[core_runtime_value_type_def, value_has_type_def]
  >- (drule_all mapping_key_bytes_scalar >> simp[]) >>
  Cases_on ‘key’ >> gvs[is_elementary_type_def, value_has_type_def] >>
  Cases_on ‘r’ >> gvs[value_has_type_def]
QED

Triviality core_flow_bind_mapping:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ fresh_core_id ctx x ∧
  addr = st.frame.self_address ∧ storage_type_ok env item ∧ mapping_key_bytes env key s = SOME bs ⇒
  core_flow_result_typed env boundary heap ctx (bind_core_id x (ReferenceType item) ctx) outer
    (core_flow_normal (SOME (core_flow_set_value x (CoreReference CoreWritable) flow)))
    (case navigate_result env (StorageReference PersistentStorage addr slot 0 (MappingT key item) layout) s st of
       INL (v,next) => normal_result (define_binding x (ReferenceType item) v next) gas
     | INR c => abrupt_result c initial gas)
Proof
  strip_tac >> gvs[] >>
  ‘value_has_type env (ReferenceType item)
     (ReferenceValue (StorageReference PersistentStorage st.frame.self_address (mapping_slot bs slot) 0 item layout))’ by
    (drule_all navigate_storage_mapping_typed >>
     simp[navigate_storage_def] >> metis_tac[]) >>
  simp[navigate_result_def, navigate_storage_def] >>
  irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
  qmatch_goalsub_abbrev_tac ‘memory_write 0 scratch st’ >>
  ‘(memory_write 0 scratch st).frame = st.frame’ by simp[memory_write_def, memory_touch_def] >>
  fs[fresh_core_id_def, core_runtime_value_type_def, core_reference_type_def, core_flow_value_typed_def,
     core_flow_access_ok_def, core_ready_reference_def] >>
  irule core_flow_scratch_write >> simp[Abbr ‘scratch’, navigation_scratch_size]
QED

Theorem core_flow_result_navigate_mapping:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  boundary "unsupported: a stored sequence of 2^64 or more elements encoded to memory" ∧
  storage_base (ALOOKUP ctx.bindings root) = SOME (MappingT key item) ∧
  check_core_stmts env ctx [DefineStmt x ty (NavigateOperation t (BoundAtom root) (IndexNavigation index))] =
    SOME next ∧
  core_flow_check_leaf env creation ctx flow
    (DefineStmt x ty (NavigateOperation t (BoundAtom root) (IndexNavigation index))) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (NavigateOperation t (BoundAtom root) (IndexNavigation index))) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def,
       navigation_atoms_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  ‘located_object_shape StorageLoc (MappingT key item)’ by simp[located_object_shape_def] >>
  drule_all core_flow_storage_navigation_operand >> strip_tac >> gvs[] >>
  ‘ty = ReferenceType item ∧ t = item ∧ wf_abi_atom env ctx (mapping_key_type key) index’ by
    gvs[wf_core_operation_def, storage_base_def, AllCaseEqs()] >> gvs[] >>
  ‘core_flow_check_atoms env flow [index]’ by
    (fs[core_flow_check_atoms_def, core_flow_navigate_def, navigation_atoms_def] >>
     BasicProvers.EVERY_CASE_TAC >> gvs[]) >>
  drule_all core_flow_mapping_key_ready >> strip_tac
  >- (Cases_on ‘byte_sequence_type key’
      >- (gvs[] >> mp_tac (Q.INST [‘bs’ |-> ‘bs’, ‘slot’ |-> ‘slot’] core_flow_write_key_preimage) >>
          simp[] >> strip_tac >>
          simp[Once eval_block_def, simple_stmt_def, eval_operation_def] >>
          irule core_flow_bind_mapping >> fs[storage_type_ok_def] >> qexists_tac ‘ghost’ >> simp[]) >>
      simp[Once eval_block_def, simple_stmt_def, eval_operation_def] >>
      Cases_on ‘s’ >> simp[] >> irule core_flow_bind_mapping >> fs[storage_type_ok_def] >>
      qexists_tac ‘ghost’ >> simp[]) >>
  drule_all core_flow_byte_contents >>
  Cases_on ‘byte_contents st ref’ >> gvs[Once eval_block_def, simple_stmt_def, eval_operation_def]
  >- (rename1 ‘byte_contents st ref = INL data’ >> PairCases_on ‘data’ >> gvs[] >> strip_tac >>
      rename1 ‘byte_contents st ref = INL (bs,mid)’ >>
      mp_tac (Q.INST [‘st’ |-> ‘mid’, ‘bs’ |-> ‘bs’, ‘slot’ |-> ‘slot’] core_flow_write_key_preimage) >>
      simp[] >> strip_tac >>
      irule core_flow_bind_mapping >> fs[storage_type_ok_def, mapping_key_bytes_def] >>
      qexists_tac ‘ghost’ >> simp[]) >>
  gvs[core_flow_result_typed_def, abrupt_result_def, DISJ_IMP_THM]
QED

Theorem core_flow_result_navigate_storage_index:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  storage_base (ALOOKUP ctx.bindings root) = SOME item ∧
  check_core_stmts env ctx [DefineStmt x ty (NavigateOperation t (BoundAtom root) (IndexNavigation index))] =
    SOME next ∧
  core_flow_check_leaf env creation ctx flow
    (DefineStmt x ty (NavigateOperation t (BoundAtom root) (IndexNavigation index))) = SOME exits ∧
  (case item of ArrayT _ _ => T | BytesT => T | _ => F) ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (NavigateOperation t (BoundAtom root) (IndexNavigation index))) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def,
       navigation_atoms_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  ‘core_atom_literal_ok env (BoundAtom root) ∧ located_object_shape StorageLoc item’ by
    (Cases_on ‘item’ >> gvs[core_atom_literal_ok_def, located_object_shape_def, byte_sequence_type_def]) >>
  drule_all core_flow_storage_navigation_operand >> strip_tac >> gvs[] >>
  ‘ty = ReferenceType t ∧ wf_core_atom env ctx (SingleType (UintT 256)) index ∧
   ((∃len. item = ArrayT t len) ∨ item = BytesT ∧ t = FixedBytesT 1)’ by
    (Cases_on ‘item’ >> gvs[wf_core_operation_def, storage_base_def, AllCaseEqs()]) >>
  drule_all core_flow_navigation_index >> strip_tac >> gvs[] >>
  qmatch_asmsub_abbrev_tac ‘storage_type_ok env object’ >>
  qmatch_goalsub_abbrev_tac ‘NavigateOperation element (BoundAtom root) (IndexNavigation index)’ >>
  mp_tac (Q.INST [‘item’ |-> ‘object’, ‘t’ |-> ‘element’] core_flow_storage_index_step) >>
  impl_tac >- simp[Abbr ‘object’, Abbr ‘element’, storage_type_ok_def] >>
  strip_tac >> gvs[Abbr ‘object’, Abbr ‘element’] >>
  simp[Once eval_block_def, simple_stmt_def, eval_operation_def] >>
  TRY (irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
       fs[fresh_core_id_def, core_runtime_value_type_def, core_reference_type_def,
          core_flow_value_typed_def, core_flow_access_ok_def, core_ready_reference_def]) >>
  simp[core_flow_result_typed_def, abrupt_result_def]
QED

Theorem core_flow_result_index_storage:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  boundary "bad storage read" ∧
  ALOOKUP ctx.bindings root = SOME (SingleType (LocatedT StorageLoc item)) ∧
  check_core_stmts env ctx [DefineStmt x ty (ArrayIndexOperation (BoundAtom root) index)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (ArrayIndexOperation (BoundAtom root) index)) =
    SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (ArrayIndexOperation (BoundAtom root) index)) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def, wf_core_operation_def,
       core_operation_atoms_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  ‘∃element. ty = SingleType (element_type StorageLoc element) ∧
     indexed_element_type (LocatedT StorageLoc item) = SOME (element_type StorageLoc element) ∧
     (case item of ArrayT elem _ => elem = element | BytesT => element = FixedBytesT 1 | _ => F)’ by
    (Cases_on ‘item’ >>
     gvs[indexed_element_type_def, located_value_type_def, located_object_shape_def, byte_sequence_type_def] >>
     simp[element_type_def]) >>
  ‘storage_base (ALOOKUP ctx.bindings root) = SOME item’ by simp[storage_base_def] >>
  ‘located_object_shape StorageLoc item’ by
    (Cases_on ‘item’ >> gvs[located_object_shape_def, byte_sequence_type_def]) >>
  ‘core_flow_check_atoms env flow [BoundAtom root] ∧ core_flow_check_atoms env flow [index]’ by
    fs[core_flow_check_atoms_def, core_flow_operands_ready_def] >>
  drule_all core_flow_storage_base_ready >> strip_tac >>
  drule_all core_flow_uint256_atom >> strip_tac >>
  mp_tac (Q.INST [‘t’ |-> ‘element’] core_flow_storage_index_step) >>
  impl_tac >- (Cases_on ‘item’ >> gvs[]) >>
  strip_tac >> gvs[] >> simp[Once eval_block_def, simple_stmt_def, eval_operation_def]
  >- (‘core_binding_type env (element_type StorageLoc element)’ by fs[wf_core_value_type_def] >>
      drule core_element_read_type >> strip_tac >> gvs[]
      >- (qmatch_goalsub_abbrev_tac ‘read_storage_reference env mid.world unlocated ref’ >>
          ‘unlocated = element’ by (Cases_on ‘element’ >> gvs[Abbr ‘unlocated’, is_stored_scalar_type_def]) >>
          simp[Abbr ‘ref’] >> irule core_flow_bind_read_storage >> metis_tac[reference_scalar_type_def]) >>
      ‘storage_bytes element = NONE’ by
        (fs[located_type_ok_def, located_layout_ok_def] >> drule storage_object_read_shape >> simp[]) >>
      gvs[value_has_type_def] >> irule core_flow_bind_read_storage >> metis_tac[]) >>
  simp[core_flow_result_typed_def, abrupt_result_def]
QED

Theorem core_flow_result_navigate_calldata_field:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  ALOOKUP ctx.bindings root = SOME (SingleType (LocatedT CalldataLoc (StructT id))) ∧
  check_core_stmts env ctx [DefineStmt x ty (NavigateOperation t (BoundAtom root) (FieldNavigation f))] = SOME next ∧
  core_flow_check_leaf env creation ctx flow
    (DefineStmt x ty (NavigateOperation t (BoundAtom root) (FieldNavigation f))) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (NavigateOperation t (BoundAtom root) (FieldNavigation f))) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def, wf_core_operation_def,
       core_operation_atoms_def, navigation_atoms_def, core_atom_literal_ok_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  Cases_on ‘lookup_struct env id’ >> gvs[] >>
  rename1 ‘lookup_struct env id = SOME fields’ >> Cases_on ‘ALOOKUP fields f’ >> gvs[] >>
  rename1 ‘ALOOKUP fields f = SOME item’ >>
  rename1 ‘core_flow_navigate ctx flow (BoundAtom root) (FieldNavigation f) = SOME fact’ >>
  drule_all core_flow_bound_value >> strip_tac >>
  rename1 ‘eval_atom st.scopes (BoundAtom root) = SOME value’ >> Cases_on ‘value’ >>
  gvs[core_runtime_value_type_def, value_has_type_def, scalar_has_type_def, elementary_scalar_has_type_def] >>
  rename1 ‘ReferenceValue ref’ >> Cases_on ‘ref’ >> gvs[value_has_type_def] >>
  rename1 ‘CalldataReference pos length (StructT id)’ >>
  ‘fact = CoreReference CoreReadOnly’ by
    (Cases_on ‘core_flow_atom flow (BoundAtom root)’ >>
     gvs[core_flow_navigate_def, core_flow_binding_type_def, core_flow_value_typed_def, AllCaseEqs()]) >>
  gvs[] >>
  ‘abi_object_fields_ok env (LENGTH env.type_declarations - 1) (MAP SND fields)’ by
    gvs[located_type_ok_def, located_layout_ok_def, Once abi_object_leaves_ok_def, AllCaseEqs()] >>
  drule_all abi_fields_lookup >> strip_tac >>
  ‘abi_object_leaves_ok env (LENGTH env.type_declarations) item’ by
    (drule (cj 1 abi_object_leaves_mono) >> simp[]) >>
  drule_all calldata_struct_field_progress >>
  disch_then (qspecl_then [‘pos’,‘st.frame.call_data’] mp_tac) >>
  Cases_on ‘calldata_struct_field env st.frame.call_data id pos f’ >> simp[]
  >- (Cases_on ‘is_stored_scalar_type item’ >> simp[] >> strip_tac >>
      gvs[calldata_part_typed_def] >>
      simp[Once eval_block_def, simple_stmt_def, eval_operation_def] >>
      irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
      fs[fresh_core_id_def, core_runtime_value_type_def, core_reference_type_def, core_flow_value_typed_def,
         core_flow_access_ok_def, core_ready_reference_def] >>
      Cases_on ‘item’ >> gvs[solidityABITheory.calldata_length_def, byte_sequence_type_def, is_stored_scalar_type_def] >>
      rename1 ‘ArrayT element len’ >> Cases_on ‘len’ >>
      gvs[solidityABITheory.calldata_length_def, wf_core_value_type_def, element_type_def, core_binding_type_def,
          core_scalar_type_def, solidityASTTheory.is_value_type_def, located_type_ok_def, located_layout_ok_def,
          located_object_shape_def, solidityASTTheory.valid_array_length_def]) >>
  rw[] >> simp[Once eval_block_def, simple_stmt_def, eval_operation_def, core_flow_result_typed_def, abrupt_result_def]
QED

Theorem core_flow_result_capture_value:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [CaptureValueStmt t a] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (CaptureValueStmt t a) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (CaptureValueStmt t a) st gas)
Proof
  strip_tac >> drule_all core_capture_value_progress >>
  disch_then (qspecl_then [‘n’,‘gas’] strip_assume_tac) >>
  simp[Once eval_block_def] >> metis_tac[core_flow_result_normal_at]
QED

Theorem core_flow_result_write_binding:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [stmt] = SOME next ∧
  core_flow_check_leaf env creation ctx flow stmt = SOME exits ∧
  ALOOKUP flow.captured t = SOME (CoreBindingTarget x) ∧
  (stmt = BindReferenceStmt t ty a ∨ stmt = WriteScalarStmt t ty a) ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env stmt st gas)
Proof
  strip_tac >> gvs[check_core_stmts_def, core_flow_check_leaf_def, AllCaseEqs()] >>
  ‘ALOOKUP ctx.bindings x = SOME (SingleType ty) ∧
    FLOOKUP st.targets (ast_key t) = SOME (BindTarget x)’ by
    (fs[core_flow_state_typed_def] >>
     qpat_x_assum ‘∀t ty. ALOOKUP ctx.targets t = SOME ty ⇒ _’ (drule_then mp_tac) >> simp[]) >>
  drule_all core_flow_atom_value >> strip_tac >>
  drule_all core_flow_state_update_binding >> strip_tac >>
  rename1 ‘core_flow_write creation t (core_flow_atom flow a) flow = SOME out’ >>
  ‘out = core_flow_set_value x (core_flow_atom flow a) flow’ by
    (Cases_on ‘core_flow_atom flow a’ >> gvs[core_flow_write_def, AllCaseEqs()]) >> gvs[] >>
  Cases_on ‘v’ >>
  simp[Once eval_block_def, simple_stmt_def, write_target_def, write_target_value_def,
       static_storage_write_def] >> irule core_flow_result_normal_at >> metis_tac[]
QED

Triviality core_heap_typed_world_update[simp]:
  core_heap_typed env heap (st with world := world) ⇔ core_heap_typed env heap st
Proof
  simp[core_heap_typed_def, core_heap_header_def, core_heap_allocation_typed_def,
       core_heap_word_typed_def, read_memory_word_def, memory_load_def, memory_read_def]
QED

Triviality core_flow_state_world_update[simp]:
  core_flow_state_typed env heap ctx outer flow ghost (st with world := world) ⇔
  core_flow_state_typed env heap ctx outer flow ghost st
Proof
  simp[core_flow_state_typed_def, core_scope_frame_typed_def]
QED

Triviality core_flow_copy_bytes_into_storage:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  ((∃bs. v = ScalarValue (BytesValue bs)) ∨
   ∃p ty. v = ReferenceValue (MemoryReference p ty) ∧ byte_sequence_type ty) ⇒
  case copy_bytes_to_storage addr slot v from_calldata static st of
    (INL _,next) => core_flow_state_typed env heap ctx outer flow ghost next
  | (INR c,_) => c = PanicCompletion 34 ∨ c = PanicCompletion 65 ∨ c = AbortCompletion
Proof
  strip_tac >> gvs[copy_bytes_to_storage_def, LET_THM, pairTheory.ELIM_UNCURRY, memory_load_def,
                   memory_read_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[AllCaseEqs(), core_flow_state_memory_touch, core_flow_write_scratch_word]) >>
  FIRST [drule storage_byte_length_panic, drule replace_storage_bytes_progress] >> simp[]
QED

Triviality core_flow_copy_byte_contents:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ byte_sequence_type dst ∧
  ((∃bs. v = ScalarValue (BytesValue bs)) ∨
   ∃loc src ref. byte_sequence_type src ∧ v = ReferenceValue ref ∧
     value_has_type env (SingleType (LocatedT loc src)) (ReferenceValue ref)) ⇒
  case copy_byte_contents_mode static v (StorageReference PersistentStorage addr slot 0 dst layout) st of
    (INL _,next) => core_flow_state_typed env heap ctx outer flow ghost next
  | (INR c,_) => c = PanicCompletion 34 ∨ c = PanicCompletion 65 ∨ c = AbortCompletion
Proof
  strip_tac >> gvs[]
  >- (simp[copy_byte_contents_mode_def] >> irule core_flow_copy_bytes_into_storage >> simp[]) >>
  Cases_on ‘loc’ >> Cases_on ‘ref’ >> gvs[value_has_type_def]
  >~ [‘StorageReference backend _ _ offset _ _’] >-
   (rename1 ‘StorageReference backend _ _ offset _ _’ >>
    Cases_on ‘backend’ >> Cases_on ‘offset’ >> gvs[value_has_type_def] >>
    simp[copy_byte_contents_mode_def, LET_THM] >> IF_CASES_TAC >> simp[] >>
    qmatch_goalsub_abbrev_tac ‘copy_storage_bytes st.world.accounts src_ref dst_ref static’ >>
    Cases_on ‘copy_storage_bytes st.world.accounts src_ref dst_ref static’ >>
    gvs[Abbr ‘src_ref’, Abbr ‘dst_ref’, core_flow_write_scratch_word] >>
    drule_all copy_storage_bytes_progress >> simp[])
  >~ [‘MemoryReference _ _’] >-
   (simp[copy_byte_contents_mode_def] >> irule core_flow_copy_bytes_into_storage >> simp[] >> metis_tac[]) >>
  simp[copy_byte_contents_mode_def, byte_contents_def] >> irule core_flow_copy_bytes_into_storage >> simp[]
QED

Theorem core_flow_result_copy_storage_bytes:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ byte_sequence_type src ∧
  check_core_stmts env ctx [CopyContentsStmt guard (LocatedT loc src) dst a b] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (CopyContentsStmt guard (LocatedT loc src) dst a b) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (CopyContentsStmt guard (LocatedT loc src) dst a b) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_check_atoms_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  ‘dst = LocatedT StorageLoc src’ by
    (Cases_on ‘dst’ >> gvs[] >> rename1 ‘LocatedT dest item’ >> Cases_on ‘dest’ >> gvs[] >>
     Cases_on ‘src’ >> gvs[byte_sequence_type_def, Once copy_convertible_def] >> Cases_on ‘item’ >> gvs[]) >>
  gvs[] >>
  ‘core_flow_check_atoms env flow [b]’ by fs[core_flow_check_atoms_def, core_flow_operands_ready_def] >>
  drule_all core_flow_atom_ready >> strip_tac >> Cases_on ‘v’ >>
  gvs[core_runtime_value_type_def, value_has_type_def, scalar_has_type_def, elementary_scalar_has_type_def] >>
  rename1 ‘eval_atom st.scopes b = SOME (ReferenceValue dst)’ >> Cases_on ‘dst’ >> gvs[value_has_type_def] >>
  rename1 ‘StorageReference backend addr slot offset item layout’ >>
  Cases_on ‘backend’ >> Cases_on ‘offset’ >> gvs[value_has_type_def] >>
  rename1 ‘byte_sequence_type src’ >>
  ‘∃value. eval_atom st.scopes a = SOME value ∧
      ((∃bs. value = ScalarValue (BytesValue bs)) ∨
       ∃ref. value = ReferenceValue ref ∧ value_has_type env (SingleType (LocatedT loc src)) (ReferenceValue ref))’ by
    (Cases_on ‘a’ >> gvs[]
     >- (rename1 ‘wf_core_atom env ctx (SingleType (LocatedT loc src)) (BoundAtom id)’ >>
         ‘core_flow_check_atoms env flow [BoundAtom id]’ by
           fs[core_flow_check_atoms_def, core_flow_operands_ready_def] >>
         qpat_x_assum ‘wf_core_atom env ctx _ b’ kall_tac >>
         drule_all core_flow_atom_ready >> strip_tac >> Cases_on ‘v’ >>
         gvs[core_runtime_value_type_def, value_has_type_def, scalar_has_type_def, elementary_scalar_has_type_def]) >>
     rename1 ‘ConstantAtom scalar’ >> Cases_on ‘scalar’ >>
     gvs[eval_atom_def, wf_core_atom_def, scalar_has_type_def, elementary_scalar_has_type_def]) >>
  simp[Once eval_block_def, simple_stmt_def, copy_byte_contents_def] >>
  ‘(case src of ArrayT e len => SOME (ArrayT e len) | StructT s => SOME (StructT s) | _ => NONE) = NONE’ by
    (Cases_on ‘src’ >> gvs[byte_sequence_type_def]) >>
  gvs[] >>
  qmatch_goalsub_abbrev_tac ‘copy_byte_contents_mode st.frame.static_context input _ st’ >>
  qabbrev_tac ‘copied = copy_byte_contents_mode st.frame.static_context input
    (StorageReference PersistentStorage addr slot 0 src layout) st’ >>
  ‘case copied of
     (INL _,next) => core_flow_state_typed env heap ctx outer flow ghost next
   | (INR c,_) => c = PanicCompletion 34 ∨ c = PanicCompletion 65 ∨ c = AbortCompletion’ by
    (mp_tac (Q.INST [‘v’ |-> ‘input’, ‘dst’ |-> ‘src’, ‘static’ |-> ‘st.frame.static_context’]
       core_flow_copy_byte_contents) >> simp[Abbr ‘copied’, Abbr ‘input’] >> metis_tac[]) >>
  PairCases_on ‘copied’ >>
  Cases_on ‘copied0’ >> gvs[core_flow_result_typed_def, abrupt_result_def, normal_result_def, core_flow_normal_def] >>
  rw[core_flow_exit_state_def] >> qexistsl_tac [‘heap’,‘ghost’] >> simp[]
QED

Theorem core_flow_result_copy_storage_objects:
  wf_core_environment env ∧ core_safety_environment env ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧ ¬byte_sequence_type src ∧
  (∀reason. storage_abi_boundary reason ⇒ boundary reason) ∧
  check_core_stmts env ctx
    [CopyContentsStmt guard (LocatedT loc src) (LocatedT StorageLoc dst) a b] = SOME next ∧
  core_flow_check_leaf env creation ctx flow
    (CopyContentsStmt guard (LocatedT loc src) (LocatedT StorageLoc dst) a b) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (CopyContentsStmt guard (LocatedT loc src) (LocatedT StorageLoc dst) a b) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_check_atoms_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  ‘∃x. a = BoundAtom x’ by
    (Cases_on ‘a’ >> gvs[wf_core_atom_def, scalar_has_type_def] >>
     rename1 ‘ConstantAtom scalar’ >> Cases_on ‘scalar’ >>
     gvs[wf_core_atom_def, scalar_has_type_def, elementary_scalar_has_type_def]) >>
  gvs[] >>
  ‘(case LocatedT loc src of LocatedT _ (ArrayT e len) => SOME (ArrayT e len)
     | LocatedT _ (StructT id) => SOME (StructT id) | _ => NONE) = SOME src’ by
    (drule copy_convertible_source_shape >> Cases_on ‘src’ >>
     gvs[located_object_shape_def, byte_sequence_type_def]) >>
  ‘∃ref. eval_atom st.scopes (BoundAtom x) = SOME (ReferenceValue ref) ∧
     value_has_type env (SingleType (LocatedT loc src)) (ReferenceValue ref) ∧
     core_ready_reference env heap st.frame.self_address ref’ by
    (‘core_flow_check_atoms env flow [BoundAtom x]’ by
       fs[core_flow_check_atoms_def, core_flow_operands_ready_def] >>
     qpat_x_assum ‘wf_core_atom env ctx _ b’ kall_tac >>
     drule_all core_flow_atom_ready >> strip_tac >> Cases_on ‘v’ >>
     gvs[core_runtime_value_type_def, value_has_type_def, scalar_has_type_def,
         elementary_scalar_has_type_def, core_ready_value_def]) >>
  ‘∃addr slot layout. storage_type_ok env dst ∧ eval_atom st.scopes b =
    SOME (ReferenceValue (StorageReference PersistentStorage addr slot 0 dst layout))’ by
    (‘core_flow_check_atoms env flow [b]’ by
       fs[core_flow_check_atoms_def, core_flow_operands_ready_def] >>
     qpat_x_assum ‘wf_core_atom env ctx _ (BoundAtom x)’ kall_tac >>
     drule_all core_flow_atom_ready >> strip_tac >> Cases_on ‘v’ >>
     gvs[core_runtime_value_type_def, value_has_type_def, scalar_has_type_def,
         elementary_scalar_has_type_def] >>
     rename1 ‘eval_atom st.scopes b = SOME (ReferenceValue target)’ >>
     Cases_on ‘target’ >> gvs[value_has_type_def] >>
     rename1 ‘StorageReference backend addr slot offset element layout’ >>
     Cases_on ‘backend’ >> Cases_on ‘offset’ >>
     gvs[value_has_type_def, located_type_ok_def, located_layout_ok_def]) >>
  ‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
  ‘wf_core_function_ids env’ by fs[core_safety_environment_def] >>
  ‘∀id fields. lookup_struct env id = SOME fields ⇒ 32 * LENGTH fields + 31 + 2 ** 64 ≤ 2 ** 256’ by
    metis_tac[core_safety_environment_struct_bound] >>
  simp[Once eval_block_def, simple_stmt_def] >>
  mp_tac (Q.INST [‘fuel’ |-> ‘n + LENGTH env.type_declarations’,
     ‘static’ |-> ‘st.frame.static_context’, ‘guarded’ |-> ‘guard’] copy_to_storage_progress) >>
  impl_tac >- (simp[] >> rpt strip_tac >>
    qpat_assum ‘∀id fields. lookup_struct env id = SOME fields ⇒ _’
      (qspecl_then [‘id’,‘fields’] mp_tac) >> simp[] >> decide_tac) >>
  Cases_on ‘copy_to_storage env (n + LENGTH env.type_declarations) guard src (ReferenceValue ref)
    (StorageReference PersistentStorage addr slot 0 dst layout) st.frame.static_context st’ >>
  rename1 ‘copy_to_storage _ _ _ _ _ _ _ _ = (res,written)’ >> Cases_on ‘res’
  >- (simp[] >> strip_tac >> irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >>
      irule core_flow_state_heap_extends >> fs[copy_state_ok_def] >> qexistsl_tac [‘heap’,‘st’] >> simp[]) >>
  rename1 ‘INR c’ >> Cases_on ‘c’ >> simp[core_flow_result_typed_def, abrupt_result_def] >> metis_tac[]
QED

Triviality core_flow_dynamic_storage_base:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  core_flow_check_atoms env flow [BoundAtom root] ∧
  storage_base (ALOOKUP ctx.bindings root) = SOME object ∧ pushed_element object = SOME element ⇒
  ∃slot layout. eval_atom st.scopes (BoundAtom root) = SOME
    (ReferenceValue (StorageReference PersistentStorage st.frame.self_address slot 0 object layout)) ∧
    (object = BytesT ∧ element = FixedBytesT 1 ∨ object = ArrayT element NONE)
Proof
  strip_tac >>
  ‘object = BytesT ∧ element = FixedBytesT 1 ∨ object = ArrayT element NONE’ by
    (Cases_on ‘object’ >> gvs[pushed_element_def] >>
     rename1 ‘ArrayT item len’ >> Cases_on ‘len’ >> gvs[]) >>
  ‘located_object_shape StorageLoc object’ by simp[located_object_shape_def, byte_sequence_type_def] >>
  drule_all core_flow_storage_base_ready >> strip_tac >> gvs[]
QED

Triviality core_flow_bind_storage_push:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ fresh_core_id ctx x ∧
  value_has_type env (ReferenceType item)
    (ReferenceValue (StorageReference PersistentStorage st.frame.self_address slot offset item layout)) ⇒
  core_flow_result_typed env boundary heap ctx (bind_core_id x (ReferenceType item) ctx) outer
    (core_flow_normal (SOME (core_flow_set_value x (CoreReference CoreWritable) flow)))
    (normal_result (define_binding x (ReferenceType item)
      (ReferenceValue (StorageReference PersistentStorage st.frame.self_address slot offset item layout))
      (scratch_write scratch (st with world := world))) gas)
Proof
  strip_tac >> irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
  fs[fresh_core_id_def, core_runtime_value_type_def, core_reference_type_def,
     core_flow_value_typed_def, core_ready_reference_def, core_flow_access_ok_def, core_flow_write_scratch_word]
QED

Theorem core_flow_result_array_push:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty (ArrayPushOperation clear_tail a)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (ArrayPushOperation clear_tail a)) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (ArrayPushOperation clear_tail a)) st gas)
Proof
  Cases_on ‘a’ >>
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def,
       wf_core_operation_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  rename1 ‘storage_base (ALOOKUP ctx.bindings root)’ >>
  Cases_on ‘storage_base (ALOOKUP ctx.bindings root)’ >> gvs[] >>
  rename1 ‘pushed_element object’ >> Cases_on ‘pushed_element object’ >> gvs[] >>
  ‘core_flow_check_atoms env flow [BoundAtom root]’ by simp[core_flow_check_atoms_def] >>
  drule_all core_flow_dynamic_storage_base >> strip_tac >> gvs[] >>
  simp[Once eval_block_def, simple_stmt_def, push_storage_array_def, LET_THM]
  >~ [‘push_storage_bytes clear_tail _ _ _’] >-
   (mp_tac (Q.INST [‘accounts’ |-> ‘st.world.accounts’, ‘addr’ |-> ‘st.frame.self_address’,
                    ‘slot’ |-> ‘slot’, ‘layout’ |-> ‘layout’] push_storage_bytes_typed) >>
    Cases_on ‘push_storage_bytes clear_tail st.world.accounts st.frame.self_address slot’ >> simp[]
    >- (rename1 ‘push_storage_bytes _ _ _ _ = INL data’ >> PairCases_on ‘data’ >> simp[] >>
        strip_tac >> Cases_on ‘st.frame.static_context’ >> simp[]
        >- simp[core_flow_result_typed_def, abrupt_result_def] >>
        irule core_flow_bind_storage_push >> simp[] >> qexists_tac ‘ghost’ >> simp[]) >>
    rpt strip_tac >> gvs[core_flow_result_typed_def, abrupt_result_def]) >>
  rename1 ‘storage_type_ok env element’ >>
  qabbrev_tac ‘length = w2n (lookup_storage slot (lookup_account st.frame.self_address st.world.accounts).storage)’ >>
  IF_CASES_TAC
  >- simp[core_flow_result_typed_def, abrupt_result_def] >>
  ‘∃data offset. fixed_array_element env st.frame.self_address (mapping_slot [] slot) element
       (length + 1) layout (&length) = ValueOk (ReferenceValue
         (StorageReference PersistentStorage st.frame.self_address data offset element layout)) ∧
     value_has_type env (ReferenceType element)
       (ReferenceValue (StorageReference PersistentStorage st.frame.self_address data offset element layout))’ by
    (irule fixed_array_element_in_bounds >> simp[]) >>
  simp[] >> IF_CASES_TAC >- simp[core_flow_result_typed_def, abrupt_result_def] >>
  ‘∃accounts. write_storage env st.world.accounts st.frame.self_address slot 0 (UintT 256)
      (IntegerValue (&(length + 1))) = SOME accounts’ by
    (irule write_storage_array_length >> fs[] >> decide_tac) >>
  simp[] >> irule core_flow_bind_storage_push >> simp[] >> qexists_tac ‘ghost’ >> simp[]
QED

Triviality core_flow_bind_storage_pop:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ fresh_core_id ctx x ⇒
  core_flow_result_typed env boundary heap ctx (bind_core_id x (ProductType []) ctx) outer
    (core_flow_normal (SOME (core_flow_set_value x CoreReady flow)))
    (normal_result (define_binding x (ProductType []) (TupleValue []) st) gas)
Proof
  strip_tac >> irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
  fs[fresh_core_id_def, core_runtime_value_type_def, core_flow_value_typed_def, core_ready_value_def]
QED

Theorem core_flow_result_array_pop:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty (ArrayPopOperation a)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (ArrayPopOperation a)) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (ArrayPopOperation a)) st gas)
Proof
  Cases_on ‘a’ >>
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def,
       wf_core_operation_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  rename1 ‘storage_base (ALOOKUP ctx.bindings root)’ >>
  Cases_on ‘storage_base (ALOOKUP ctx.bindings root)’ >> gvs[] >>
  rename1 ‘pushed_element object’ >> Cases_on ‘pushed_element object’ >> gvs[] >>
  ‘core_flow_check_atoms env flow [BoundAtom root]’ by simp[core_flow_check_atoms_def] >>
  drule_all core_flow_dynamic_storage_base >> strip_tac >> gvs[] >>
  simp[Once eval_block_def, simple_stmt_def, pop_storage_array_def, LET_THM]
  >~ [‘pop_storage_bytes _ _ _’] >-
   (mp_tac (Q.INST [‘accounts’ |-> ‘st.world.accounts’, ‘addr’ |-> ‘st.frame.self_address’,
                    ‘slot’ |-> ‘slot’] pop_storage_bytes_progress) >>
    Cases_on ‘pop_storage_bytes st.world.accounts st.frame.self_address slot’ >> simp[]
    >- (IF_CASES_TAC >- simp[core_flow_result_typed_def, abrupt_result_def] >>
        irule core_flow_bind_storage_pop >> simp[] >> qexists_tac ‘ghost’ >>
        simp[core_flow_write_scratch_word]) >>
    rpt strip_tac >> gvs[core_flow_result_typed_def, abrupt_result_def]) >>
  rename1 ‘storage_type_ok env element’ >>
  qabbrev_tac ‘length = w2n (lookup_storage slot (lookup_account st.frame.self_address st.world.accounts).storage)’ >>
  IF_CASES_TAC >- simp[core_flow_result_typed_def, abrupt_result_def] >>
  ‘∃data offset. fixed_array_element env st.frame.self_address (mapping_slot [] slot) element
       length layout (&(length - 1)) = ValueOk (ReferenceValue
         (StorageReference PersistentStorage st.frame.self_address data offset element layout)) ∧
     value_has_type env (ReferenceType element)
       (ReferenceValue (StorageReference PersistentStorage st.frame.self_address data offset element layout))’ by
    (irule fixed_array_element_in_bounds >> simp[Abbr ‘length’, GSYM arithmeticTheory.NOT_ZERO_LT_ZERO]) >>
  ‘storage_clear_result_ok (clear_storage_value_checked st.frame.static_context env
    (n + LENGTH env.type_declarations) st.world.accounts st.frame.self_address data offset element)’ by
    (irule (cj 1 storage_clear_progress) >> simp[] >>
     Cases_on ‘storage_bytes element’ >> gvs[value_has_type_def, storage_scalar_bytes]) >>
  simp[] >> qmatch_asmsub_abbrev_tac ‘storage_clear_result_ok cleared’ >>
  Cases_on ‘cleared’ >> gvs[storage_clear_result_ok_def]
  >- (rename1 ‘cleared = INL out’ >> PairCases_on ‘out’ >> simp[] >> IF_CASES_TAC
      >- simp[core_flow_result_typed_def, abrupt_result_def] >>
      ‘∃accounts. write_storage env out0 st.frame.self_address slot 0 (UintT 256)
          (IntegerValue (&(length - 1))) = SOME accounts’ by
        (irule write_storage_array_length >>
         ‘length < 2 ** 256’ by
           (mp_tac (INST_TYPE [alpha |-> “:256”] w2n_lt) >> simp[Abbr ‘length’, dimword_def]) >>
         decide_tac) >>
      simp[] >> irule core_flow_bind_storage_pop >> simp[] >> qexists_tac ‘ghost’ >>
      simp[core_flow_write_scratch_word]) >>
  rename1 ‘cleared = INR out’ >> PairCases_on ‘out’ >>
  gvs[storage_clear_result_ok_def, core_flow_result_typed_def, abrupt_result_def, DISJ_IMP_THM]
QED

Triviality core_flow_store_heap_word:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  FLOOKUP heap.allocations (p,object) = SOME length ∧
  core_heap_slot_type env object length i = SOME item ∧
  core_heap_slot_value env heap item v ⇒
  ∃next. write_memory_word env item (core_heap_slot_address p object i) v st = INL next ∧
    core_flow_state_typed env
      (heap with initialized_words := core_heap_slot_address p object i INSERT heap.initialized_words)
      ctx outer flow ghost next
Proof
  strip_tac >> ‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
  drule_all core_heap_write_slot >> strip_tac >> qexists_tac ‘next’ >> simp[] >>
  ‘next.scopes = st.scopes ∧ next.targets = st.targets ∧ next.frame = st.frame’ by
    gvs[write_memory_word_def, memory_store_def, memory_write_def, memory_touch_def, AllCaseEqs()] >>
  irule core_flow_state_heap_extends >> simp[] >> qexistsl_tac [‘heap’,‘st’] >> simp[]
QED

Triviality core_flow_write_memory_word:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧ ALOOKUP ctx.targets t = SOME ty ∧
  FLOOKUP st.targets (ast_key t) = SOME (ValueTarget (MemoryWordReference a item)) ∧
  core_heap_slot_value env heap item v ∧ core_flow_write creation t input flow = SOME out ⇒
  ∃more next. core_heap_typing_extends heap more ∧ write_target_value env t v st = SOME next ∧
    core_flow_state_typed env more ctx outer out ghost next
Proof
  strip_tac >>
  ‘∃fact. ALOOKUP flow.captured t = SOME (CoreValueTarget fact) ∧
    core_memory_word_slot env heap a item ∧
    core_flow_value_typed env heap st.frame.self_address flow ghost fact
      (ReferenceValue (MemoryWordReference a item))’ by
    (fs[core_flow_state_typed_def] >>
     qpat_x_assum ‘∀t ty. ALOOKUP ctx.targets t = SOME ty ⇒ _’ drule >> simp[] >>
     Cases_on ‘ALOOKUP flow.captured t’ >> simp[] >>
     rename1 ‘ALOOKUP flow.captured t = SOME cap’ >> Cases_on ‘cap’ >>
     simp[core_reference_type_def]) >>
  pop_assum strip_assume_tac >> fs[core_flow_write_def] >>
  Cases_on ‘fact’ >> gvs[core_flow_value_typed_def] >>
  TRY (rename1 ‘CoreReference access’ >> Cases_on ‘access’ >> gvs[core_flow_access_ok_def])
  >~ [‘ALOOKUP flow.captured t = SOME (CoreValueTarget (CoreShellSlot owner slot))’]
  >- (fs[core_shell_slot_value_def] >> gvs[] >>
      rename1 ‘ghost.shell_locations owner = (p,object)’ >>
      drule_all core_flow_store_heap_word >> strip_tac >>
      qexistsl_tac [‘heap with initialized_words :=
                      core_heap_slot_address p object i INSERT heap.initialized_words’,‘next’] >>
      simp[write_target_value_def, pairTheory.ELIM_UNCURRY] >>
      Cases_on ‘slot’ >> gvs[] >>
      rename1 ‘core_shell_slot_at shell.shell_slots i = SOME label’ >>
      drule core_shell_slot_at_valid >> strip_tac >> gvs[] >>
      irule core_flow_state_initialize_shell >> simp[] >> metis_tac[]) >>
  qpat_x_assum ‘core_memory_word_slot _ _ _ _’
    (strip_assume_tac o REWRITE_RULE[core_memory_word_slot_def]) >>
  drule_all core_flow_store_heap_word >> strip_tac >>
  qexistsl_tac [‘heap with initialized_words :=
                  core_heap_slot_address p object i INSERT heap.initialized_words’,‘next’] >>
  gvs[write_target_value_def, pairTheory.ELIM_UNCURRY]
QED

Triviality core_flow_memory_word_target_type:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ ALOOKUP ctx.targets t = SOME ty ∧
  FLOOKUP st.targets (ast_key t) = SOME (ValueTarget (MemoryWordReference addr item)) ⇒
  ty = element_type MemoryLoc item ∧
  ∃fact. ALOOKUP flow.captured t = SOME (CoreValueTarget fact)
Proof
  strip_tac >> fs[core_flow_state_typed_def] >>
  qpat_x_assum ‘∀t ty. ALOOKUP ctx.targets t = SOME ty ⇒ _’ drule >>
  Cases_on ‘ALOOKUP flow.captured t’ >> simp[] >>
  rename1 ‘ALOOKUP _ _ = SOME cap’ >> Cases_on ‘cap’ >> simp[core_reference_type_def]
QED

Triviality core_flow_value_target_atom:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  ALOOKUP flow.captured t = SOME (CoreValueTarget fact) ∧
  core_flow_write creation t (core_flow_atom flow a) flow = SOME out ∧
  core_atom_literal_ok env a ∧ wf_core_atom env ctx ty a ⇒
  ∃v. eval_atom st.scopes a = SOME v ∧ core_runtime_value_type env heap ty v ∧
    core_ready_value env heap st.frame.self_address v
Proof
  strip_tac >> ‘core_flow_check_atoms env flow [a]’ by
    (Cases_on ‘core_flow_ready flow (core_flow_atom flow a)’ >>
     gvs[core_flow_write_def, core_flow_check_atoms_def, core_flow_operands_ready_def]) >>
  drule_all core_flow_atom_ready >> simp[]
QED

Theorem core_flow_result_write_memory_word:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [stmt] = SOME next ∧
  core_flow_check_leaf env creation ctx flow stmt = SOME exits ∧
  FLOOKUP st.targets (ast_key t) = SOME (ValueTarget (MemoryWordReference addr item)) ∧
  (stmt = WriteScalarStmt t ty a ∨ stmt = BindReferenceStmt t ty a) ⇒
  core_flow_result_typed env boundary heap ctx next outer exits (eval_stmt n env stmt st gas)
Proof
  rpt (disch_then (CONJUNCTS_THEN2 ASSUME_TAC mp_tac)) >>
  strip_tac >> gvs[check_core_stmts_def, core_flow_check_leaf_def, AllCaseEqs()] >>
  drule_all core_flow_memory_word_target_type >> strip_tac >>
  drule_all core_flow_value_target_atom >> strip_tac
  >- (‘ty = item’ by
        (Cases_on ‘is_stored_scalar_type item’ >>
         gvs[element_type_def, core_scalar_type_def, solidityASTTheory.is_value_type_def]) >>
      ‘∃s. v = ScalarValue s ∧ scalar_has_type env item s’ by
        (Cases_on ‘v’ >> gvs[core_runtime_value_type_def, value_has_type_def] >>
         rename1 ‘ReferenceValue ref’ >> Cases_on ‘ref’ >> Cases_on ‘item’ >>
         gvs[core_scalar_type_def, value_has_type_def, solidityASTTheory.is_value_type_def]) >>
      ‘core_heap_slot_value env heap item v’ by
        (gvs[core_heap_slot_value_def, core_scalar_type_def] >>
         rpt strip_tac >> gvs[core_ready_value_def]) >>
      drule_all core_flow_write_memory_word >> strip_tac >>
      gvs[] >> simp[Once eval_block_def, simple_stmt_def, static_storage_write_def] >>
      simp[core_flow_result_typed_def, normal_result_def, core_flow_exit_state_def,
           core_flow_normal_def] >> qexistsl_tac [‘more’,‘ghost’] >> simp[]) >>
  ‘core_heap_slot_value env heap item v’ by
    (Cases_on ‘is_stored_scalar_type item’ >> gvs[element_type_def] >>
     (Cases_on ‘item’ >>
      gvs[is_stored_scalar_type_def, is_elementary_type_def, located_value_type_def,
          located_object_shape_def, byte_sequence_type_def]) >>
     Cases_on ‘v’ >> gvs[core_runtime_value_type_def, value_has_type_def, scalar_has_type_def,
                         elementary_scalar_has_type_def] >>
     rename1 ‘ReferenceValue ref’ >> Cases_on ‘ref’ >> gvs[value_has_type_def] >>
     gvs[core_heap_slot_value_def, core_ready_value_def, core_ready_reference_def, memory_object_type_def]) >>
  drule_all core_flow_write_memory_word >> strip_tac >>
  simp[Once eval_block_def, simple_stmt_def, write_target_def] >>
  simp[core_flow_result_typed_def, normal_result_def, core_flow_exit_state_def,
       core_flow_normal_def] >> qexistsl_tac [‘more’,‘ghost’] >> simp[]
QED

Theorem core_flow_result_reset_memory_word:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [ResetTargetStmt t ty] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (ResetTargetStmt t ty) = SOME exits ∧
  FLOOKUP st.targets (ast_key t) = SOME (ValueTarget (MemoryWordReference addr item)) ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (ResetTargetStmt t ty) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule_all core_flow_memory_word_target_type >> strip_tac >>
  ‘ty = item ∧ core_scalar_type env item’ by
    (Cases_on ‘is_stored_scalar_type item’ >> gvs[element_type_def, core_scalar_type_def,
                                                  solidityASTTheory.is_value_type_def] >>
     Cases_on ‘item’ >> gvs[is_stored_scalar_type_def, is_elementary_type_def, located_type_ok_def,
                             located_layout_ok_def, located_object_shape_def, byte_sequence_type_def]) >>
  drule_all default_runtime_scalar_typed >> strip_tac >>
  ‘default_scalar env item = SOME s’ by
    (Cases_on ‘item’ >> gvs[default_runtime_value_def, optionTheory.OPTION_MAP_EQ_SOME,
                             core_scalar_type_def, solidityASTTheory.is_value_type_def]) >>
  ‘core_heap_slot_value env heap item (ScalarValue s)’ by
    (simp[core_heap_slot_value_def] >> fs[core_scalar_type_def] >>
     rpt strip_tac >> gvs[] >> drule default_scalar_ready >> simp[core_ready_value_def]) >>
  drule_all core_flow_write_memory_word >> strip_tac >> gvs[] >>
  simp[Once eval_block_def, simple_stmt_def, reset_target_def] >>
  simp[core_flow_result_typed_def, core_flow_exit_state_def, core_flow_normal_def,
       normal_result_def] >> qexistsl_tac [‘more’,‘ghost’] >> simp[]
QED

Triviality core_flow_memory_byte_target_type:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ ALOOKUP ctx.targets t = SOME ty ∧
  FLOOKUP st.targets (ast_key t) = SOME (ValueTarget (MemoryReference addr item)) ∧
  core_flow_write creation t input flow = SOME out ⇒
  ty = FixedBytesT 1 ∧ item = ty ∧ core_memory_byte_slot heap addr ∧
  out = flow ∧ core_flow_ready flow input
Proof
  strip_tac >> fs[core_flow_state_typed_def] >>
  qpat_x_assum ‘∀t ty. ALOOKUP ctx.targets t = SOME ty ⇒ _’ drule >>
  Cases_on ‘ALOOKUP flow.captured t’ >> simp[] >>
  rename1 ‘ALOOKUP _ _ = SOME cap’ >> Cases_on ‘cap’ >> simp[core_reference_type_def] >>
  rpt strip_tac >> gvs[] >> rename1 ‘CoreValueTarget fact’ >>
  Cases_on ‘fact’ >> gvs[core_flow_value_typed_def, core_shell_slot_value_def, core_flow_write_def,
                         AllCaseEqs()] >>
  rename1 ‘CoreReference access’ >> Cases_on ‘access’ >> gvs[core_flow_access_ok_def, AllCaseEqs()]
QED

Triviality core_flow_memory_write_byte:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ core_memory_byte_slot heap addr ⇒
  core_flow_state_typed env heap ctx outer flow ghost (memory_write addr [b] st)
Proof
  strip_tac >> irule core_flow_state_heap_extends >>
  ‘core_heap_typed env heap (memory_write addr [b] st)’ by
    (‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
     fs[core_memory_byte_slot_def] >>
     ‘addr < p + 32 + n’ by decide_tac >>
     drule_all core_heap_write_byte >>
     disch_then (qspec_then ‘b’ mp_tac) >> simp[]) >>
  simp[memory_write_def, memory_touch_def] >> qexistsl_tac [‘heap’,‘st’] >> simp[]
QED

Theorem core_flow_result_write_memory_byte:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [stmt] = SOME next ∧
  core_flow_check_leaf env creation ctx flow stmt = SOME exits ∧
  FLOOKUP st.targets (ast_key t) = SOME (ValueTarget (MemoryReference addr item)) ∧
  (stmt = WriteScalarStmt t ty a ∨ stmt = ResetTargetStmt t ty) ⇒
  core_flow_result_typed env boundary heap ctx next outer exits (eval_stmt n env stmt st gas)
Proof
  rpt (disch_then (CONJUNCTS_THEN2 ASSUME_TAC mp_tac)) >> strip_tac >>
  gvs[check_core_stmts_def, core_flow_check_leaf_def, AllCaseEqs()] >>
  drule_all core_flow_memory_byte_target_type >> strip_tac >>
  gvs[]
  >- (‘core_flow_check_atoms env flow [a]’ by
        simp[core_flow_check_atoms_def, core_flow_operands_ready_def] >>
      drule_all core_flow_atom_ready >> strip_tac >>
      ‘∃b. v = ScalarValue (BytesValue [b])’ by
        (Cases_on ‘v’ >> gvs[core_runtime_value_type_def, value_has_type_def] >>
         TRY (rename1 ‘ReferenceValue ref’ >> Cases_on ‘ref’ >> gvs[value_has_type_def]) >>
         rename1 ‘ScalarValue s’ >> Cases_on ‘s’ >>
         gvs[scalar_has_type_def, elementary_scalar_has_type_def] >>
         rename1 ‘LENGTH bs = 1’ >> Cases_on ‘bs’ >> gvs[]) >>
      gvs[] >> simp[Once eval_block_def, simple_stmt_def, write_target_value_def, static_storage_write_def] >>
      irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> simp[core_flow_memory_write_byte]) >>
  ‘REPLICATE 1 (0w:word8) = [0w]’ by EVAL_TAC >>
  simp[Once eval_block_def, simple_stmt_def, reset_target_def, write_target_value_def,
       default_scalar_def, default_elementary_def, solidityScalarTheory.num_to_bytes_def] >>
  irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> simp[core_flow_memory_write_byte]
QED

Theorem core_flow_result_write_storage:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [WriteScalarStmt t ty a] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (WriteScalarStmt t ty a) = SOME exits ∧
  FLOOKUP st.targets (ast_key t) = SOME
    (ValueTarget (StorageReference backend addr slot offset stored_ty layout)) ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (WriteScalarStmt t ty a) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  ‘∃fact. ALOOKUP flow.captured t = SOME (CoreValueTarget fact) ∧
    core_reference_type env heap ty (StorageReference backend addr slot offset stored_ty layout) ∧
    core_flow_value_typed env heap st.frame.self_address flow ghost fact
      (ReferenceValue (StorageReference backend addr slot offset stored_ty layout))’ by
    (fs[core_flow_state_typed_def] >> first_x_assum drule >>
     Cases_on ‘ALOOKUP flow.captured t’ >> gvs[] >>
     rename1 ‘ALOOKUP _ _ = SOME target’ >> Cases_on ‘target’ >> gvs[]) >>
  rename1 ‘core_flow_write creation t (core_flow_atom flow a) flow = SOME out’ >>
  ‘core_flow_operands_ready flow [a] ∧ out = flow’ by
    (Cases_on ‘fact’ >> gvs[core_flow_write_def, core_flow_operands_ready_def,
       core_flow_value_typed_def, core_shell_slot_value_def, AllCaseEqs()] >>
     rename1 ‘core_flow_access_ok access _’ >> Cases_on ‘access’ >> gvs[core_flow_access_ok_def]) >> gvs[] >>
  ‘core_flow_check_atoms env flow [a]’ by simp[core_flow_check_atoms_def] >>
  drule_all core_flow_atom_ready >> strip_tac >>
  ‘stored_ty = ty ∧ storage_type_ok env ty’ by
    fs[core_reference_type_def, value_has_type_def] >>
  ‘∃b. storage_bytes ty = SOME b’ by
    (Cases_on ‘ty’ >> gvs[core_scalar_type_def, solidityASTTheory.is_value_type_def,
       storage_bytes_def, storage_type_ok_def, elementary_storage_type_ok_def] >>
     rename1 ‘FunctionT kind _ _ _’ >> Cases_on ‘kind’ >> simp[]) >>
  ‘∃s. v = ScalarValue s ∧ scalar_has_type env ty s’ by
    (Cases_on ‘v’ >> gvs[core_runtime_value_type_def, value_has_type_def] >>
     rename1 ‘ReferenceValue ref’ >> Cases_on ‘ref’ >> Cases_on ‘stored_ty’ >>
     gvs[core_scalar_type_def, value_has_type_def, solidityASTTheory.is_value_type_def]) >> gvs[] >>
  ‘∀f. s = InternalFunctionValue (INL f) ⇒ IS_SOME (ALOOKUP env.function_ids f)’ by
    (rpt strip_tac >> gvs[core_ready_value_def]) >>
  ‘∀word. ∃new_word. write_storage_word env word offset stored_ty s = SOME new_word’ by
    (gen_tac >> irule write_storage_word_scalar >> metis_tac[]) >>
  simp[Once eval_block_def, simple_stmt_def, write_target_value_def, static_storage_write_def] >>
  Cases_on ‘st.frame.static_context’ >> simp[optionTheory.IS_SOME_EXISTS]
  >- (first_x_assum (qspec_then ‘0w’ strip_assume_tac) >>
      simp[core_flow_result_typed_def, abrupt_result_def]) >>
  Cases_on ‘backend’ >> simp[write_storage_def, LET_THM] >>
  qpat_assum ‘∀word. ∃new_word. _’ (qspec_then ‘lookup_storage slot (lookup_account addr st.world.accounts).storage’
    strip_assume_tac) >>
  qpat_assum ‘∀word. ∃new_word. _’ (qspec_then ‘lookup_storage slot (lookup_transient_storage addr st.world.transient)’
    strip_assume_tac) >> simp[] >> irule core_flow_result_normal_at >> simp[] >> metis_tac[]
QED

Theorem core_flow_result_write_immutable:
  wf_core_environment env ∧ wf_core_function_ids env ∧ creation_immutables_typed env st ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [WriteScalarStmt t ty a] = SOME next ∧
  core_flow_check_leaf env T ctx flow (WriteScalarStmt t ty a) = SOME exits ∧
  FLOOKUP st.targets (ast_key t) = SOME (ValueTarget (ImmutableReference id)) ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (WriteScalarStmt t ty a) st gas) ∧
  creation_immutables_typed env (eval_stmt n env (WriteScalarStmt t ty a) st gas).state
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  ‘core_heap_typed env heap st ∧ ∃fact. ALOOKUP flow.captured t = SOME (CoreValueTarget fact) ∧
    ALOOKUP env.immutables id = SOME ty ∧
    core_flow_value_typed env heap st.frame.self_address flow ghost fact (ReferenceValue (ImmutableReference id))’ by
    (fs[core_flow_state_typed_def] >> first_x_assum drule >>
     Cases_on ‘ALOOKUP flow.captured t’ >> gvs[] >>
     rename1 ‘ALOOKUP _ _ = SOME target’ >> Cases_on ‘target’ >> gvs[core_reference_type_def]) >>
  rename1 ‘core_flow_write T t (core_flow_atom flow a) flow = SOME out’ >>
  ‘core_flow_operands_ready flow [a] ∧ out = flow’ by
    (Cases_on ‘fact’ >> gvs[core_flow_write_def, core_flow_operands_ready_def,
       core_flow_value_typed_def, core_shell_slot_value_def, AllCaseEqs()] >>
     rename1 ‘core_flow_access_ok access _’ >> Cases_on ‘access’ >> gvs[core_flow_access_ok_def]) >> gvs[] >>
  ‘core_flow_check_atoms env flow [a]’ by simp[core_flow_check_atoms_def] >>
  drule_all core_flow_atom_ready >> strip_tac >>
  ‘∃s. v = ScalarValue s ∧ scalar_has_type env ty s’ by
    (Cases_on ‘v’ >> gvs[core_runtime_value_type_def, value_has_type_def] >>
     rename1 ‘ReferenceValue ref’ >> Cases_on ‘ref’ >> Cases_on ‘ty’ >>
     gvs[core_scalar_type_def, value_has_type_def, solidityASTTheory.is_value_type_def]) >> gvs[] >>
  ‘core_immutable_value_typed env ty s’ by metis_tac[core_immutable_value_ready] >>
  drule_all write_creation_immutable >> strip_tac >>
  simp[Once eval_block_def, simple_stmt_def, static_storage_write_def] >> conj_tac
  >- (irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >>
      irule core_flow_state_heap_extends >> simp[] >> qexistsl_tac [‘heap’,‘st’] >> simp[]) >>
  simp[Once eval_block_def, simple_stmt_def, static_storage_write_def, normal_result_def]
QED

Theorem core_flow_result_reset_storage:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [ResetTargetStmt t ty] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (ResetTargetStmt t ty) = SOME exits ∧
  FLOOKUP st.targets (ast_key t) = SOME
    (ValueTarget (StorageReference PersistentStorage addr slot offset stored_ty layout)) ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (ResetTargetStmt t ty) st gas)
Proof
  strip_tac >> gvs[check_core_stmts_def, AllCaseEqs()] >>
  ‘core_heap_typed env heap st ∧
   ∃fact. ALOOKUP flow.captured t = SOME (CoreValueTarget fact) ∧
     core_reference_type env heap ty (StorageReference PersistentStorage addr slot offset stored_ty layout) ∧
     core_flow_value_typed env heap st.frame.self_address flow ghost fact
       (ReferenceValue (StorageReference PersistentStorage addr slot offset stored_ty layout))’ by
    (fs[core_flow_state_typed_def] >> first_x_assum drule >>
     Cases_on ‘ALOOKUP flow.captured t’ >> gvs[] >>
     rename1 ‘ALOOKUP _ _ = SOME target’ >> Cases_on ‘target’ >> fs[]) >>
  ‘exits = core_flow_normal (SOME flow)’ by
    (Cases_on ‘fact’ >> gvs[core_flow_check_leaf_def, core_flow_write_def,
       core_flow_ready_def, core_flow_value_typed_def, core_shell_slot_value_def] >>
     rename1 ‘core_flow_access_ok access _’ >> Cases_on ‘access’ >>
     gvs[core_flow_access_ok_def]) >>
  ‘storage_type_ok env stored_ty ∧ (offset = 0 ∨ is_stored_scalar_type stored_ty)’ by
    (gvs[core_reference_type_def, value_has_type_def, storage_scalar_bytes] >>
     Cases_on ‘storage_bytes stored_ty’ >> gvs[]) >>
  ‘storage_clear_result_ok (clear_storage_value_checked st.frame.static_context env
    (n + LENGTH env.type_declarations) st.world.accounts addr slot offset stored_ty)’ by
    (irule (cj 1 storage_clear_progress) >> simp[]) >>
  ‘∀scratch accounts. core_flow_state_typed env heap ctx outer flow ghost
      (scratch_write scratch (st with world := st.world with accounts := accounts))’ by
    (rpt gen_tac >> irule core_flow_state_heap_extends >>
     qpat_assum ‘core_flow_state_typed _ _ _ _ _ _ st’ (irule_at Any) >> simp[] >>
     ‘core_heap_typed env heap (st with world := st.world with accounts := accounts)’ by simp[] >>
     drule scratch_write_preserves_heap >> simp[] >>
     Cases_on ‘scratch’ >> simp[scratch_write_def, memory_write_def, memory_touch_def]) >>
  simp[Once eval_block_def, simple_stmt_def, reset_target_def] >>
  gvs[] >>
  qmatch_asmsub_abbrev_tac ‘storage_clear_result_ok result’ >>
  Cases_on ‘result’ >>
  gvs[storage_clear_result_ok_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  simp[core_flow_result_typed_def, abrupt_result_def, normal_result_def, core_flow_normal_def] >>
  rw[core_flow_exit_state_def] >> qexistsl_tac [‘heap’,‘ghost’] >> simp[]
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

Theorem core_flow_result_if_at:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  core_flow_shape ctx flow ∧ ALL_DISTINCT (MAP FST ctx.bindings) ∧
  check_core_stmts env ctx [IfStmt atom yes no] = SOME next ∧
  check_core_flow_stmt env creation ctx flow (IfStmt atom yes no) = SOME exits ∧
  (∀arm arm_flow inner out types.
     (arm = yes ∧ branch_of st atom = SOME T ∧ arm_flow = core_flow_true flow atom ∨
      arm = no ∧ branch_of st atom = SOME F ∧ arm_flow = flow) ∧
     check_core_stmts env ctx arm = SOME inner ∧ check_core_flow env creation ctx arm_flow arm = SOME out ∧
     core_flow_state_typed env heap ctx (types::outer) arm_flow ghost (push_scope st) ⇒
     core_flow_result_typed env boundary heap ctx inner (types::outer) out
       (eval_block n env arm (push_scope st) gas) ∧
     core_execution_context_preserved env creation reserve st (eval_block n env arm (push_scope st) gas)) ⇒
  core_flow_result_typed env boundary heap ctx next outer exits (eval_stmt n env (IfStmt atom yes no) st gas) ∧
  core_execution_context_preserved env creation reserve st (eval_stmt n env (IfStmt atom yes no) st gas)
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
      qpat_x_assum ‘∀types. core_flow_state_typed _ _ _ _ _ _ _ ⇒ _ ∧ _’
        (qspec_then ‘local_types’ mp_tac) >>
      simp[] >> strip_tac >> simp[] >>
      irule core_flow_result_merge_left >>
      irule core_flow_result_pop_checked >>
      qpat_assum ‘core_flow_result_typed _ _ _ _ _ _ _ _’ (irule_at Any) >>
      simp[] >> metis_tac[]) >>
  drule core_flow_state_push_scope >> strip_tac >>
  qpat_x_assum ‘∀types. core_flow_state_typed _ _ _ _ _ _ _ ⇒ _ ∧ _’
        (qspec_then ‘local_types’ mp_tac) >>
  simp[] >> strip_tac >> simp[] >>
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

Theorem core_flow_result_sequence_at:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ core_flow_shape ctx flow ∧
  ALL_DISTINCT (MAP FST ctx.bindings) ∧
  check_core_stmts env ctx (stmt::rest) = SOME next ∧
  check_core_flow env creation ctx flow (stmt::rest) = SOME exits ∧
  (∀mid head_exit.
     check_core_stmts env ctx [stmt] = SOME mid ∧
     check_core_flow_stmt env creation ctx flow stmt = SOME head_exit ⇒
     core_flow_result_typed env boundary heap ctx mid outer head_exit (eval_stmt n env stmt st gas) ∧
     core_execution_context_preserved env creation reserve st (eval_stmt n env stmt st gas)) ∧
  (∀mid out later more witness st' gas'.
     (eval_stmt n env stmt st gas).completion = NormalCompletion ∧
     st' = (eval_stmt n env stmt st gas).state ∧
     gas' = (eval_stmt n env stmt st gas).unused_gas_evidence ∧
     check_core_stmts env ctx [stmt] = SOME mid ∧
     (∃head_exit. check_core_flow_stmt env creation ctx flow stmt = SOME head_exit ∧
                  head_exit.flow_normal = SOME out) ∧
     check_core_stmts env mid rest = SOME next ∧
     check_core_flow env creation mid out rest = SOME later ∧
     core_flow_state_typed env more mid outer out witness st' ∧
     core_execution_context_typed env creation reserve st' ⇒
     core_flow_result_typed env boundary more mid next outer later (eval_block n env rest st' gas') ∧
     core_execution_context_preserved env creation reserve st' (eval_block n env rest st' gas')) ⇒
  core_flow_result_typed env boundary heap ctx next outer exits (eval_block n env (stmt::rest) st gas) ∧
  core_execution_context_preserved env creation reserve st (eval_block n env (stmt::rest) st gas)
Proof
  simp[Once check_core_stmts_cons, Once check_core_flow_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  qabbrev_tac ‘r = eval_stmt n env stmt st gas’ >>
  simp[eval_block_cons, block_next_def] >>
  rename1 ‘check_core_flow_stmt env creation ctx flow stmt = SOME head_exit’ >>
  rename1 ‘check_core_stmts env ctx [stmt] = SOME mid’ >>
  ‘core_flow_result_typed env boundary heap ctx mid outer head_exit r ∧
    core_execution_context_preserved env creation reserve st r’ by simp[]
  >- (‘r.completion ≠ NormalCompletion’ by
        (strip_tac >> gvs[core_flow_result_typed_def, core_flow_exit_state_def]) >>
      simp[] >> Cases_on ‘r.completion’ >> fs[core_flow_result_typed_def] >>
      qexists_tac ‘more’ >> simp[]) >>
  Cases_on ‘r.completion = NormalCompletion’ >> simp[]
  >- (‘core_flow_exit_state env heap mid outer head_exit.flow_normal r.state’ by
        fs[core_flow_result_typed_def] >>
      qpat_x_assum ‘core_flow_exit_state _ _ _ _ _ _’
        (strip_assume_tac o PURE_REWRITE_RULE [core_flow_exit_state_def]) >> gvs[] >>
      rename1 ‘core_flow_state_typed env more mid outer out witness r.state’ >>
      ‘core_execution_context_typed env creation reserve r.state’ by
        metis_tac[core_execution_context_normal] >>
      qpat_x_assum ‘∀more witness. _ ⇒ core_flow_result_typed _ _ _ _ _ _ _ _ ∧ _’
        (qspecl_then [‘more’,‘witness’] mp_tac) >>
      simp[] >> strip_tac >> reverse conj_tac
      >- metis_tac[core_execution_context_follow] >>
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

Theorem core_flow_state_loop[simp]:
  core_flow_state_typed env heap (ctx with in_loop := b) outer flow ghost st ⇔
  core_flow_state_typed env heap ctx outer flow ghost st
Proof
  simp[core_flow_state_typed_def, core_scope_frame_typed_def]
QED

Triviality core_flow_exit_state_loop[simp]:
  core_flow_exit_state env heap (ctx with in_loop := b) outer out st ⇔
  core_flow_exit_state env heap ctx outer out st
Proof
  simp[core_flow_exit_state_def]
QED

Triviality core_flow_scope_view_loop[simp]:
  core_flow_scope_view (ctx with in_loop := b) scopes = core_flow_scope_view ctx scopes
Proof
  Cases_on ‘scopes’ >> simp[core_flow_scope_view_def]
QED

Triviality core_flow_exit_state_pop_frame:
  core_flow_exit_state env heap inner (types::outer) exit st ∧
  core_flow_project ctx exit = SOME out ∧
  inner.bindings = added ++ ctx.bindings ∧ ctx.bindings = types ++ FLAT outer ∧
  ALL_DISTINCT (MAP FST inner.bindings) ∧
  core_context_extends (ctx with in_loop := inner.in_loop) inner ⇒
  core_flow_exit_state env heap ctx outer out (st with scopes := pop_scopes st.scopes)
Proof
  strip_tac >> irule core_flow_exit_state_pop >>
  map_every qexists_tac [‘added’,‘exit’,‘inner with in_loop := ctx.in_loop’,‘types’] >>
  gvs[core_context_extends_def, listTheory.MAP_APPEND]
QED

Triviality core_flow_exit_state_pop_frame_jump:
  core_flow_exit_state env heap inner (types::outer) exit
    (st with scopes := core_flow_scope_view inner st.scopes) ∧
  core_flow_project ctx exit = SOME out ∧
  inner.bindings = added ++ ctx.bindings ∧ ctx.bindings = types ++ FLAT outer ∧
  ALL_DISTINCT (MAP FST inner.bindings) ∧
  core_context_extends (ctx with in_loop := inner.in_loop) inner ⇒
  core_flow_exit_state env heap ctx outer out (st with scopes := pop_scopes st.scopes)
Proof
  strip_tac >> drule_all core_flow_exit_state_pop_frame >> simp[]
QED

Triviality core_flow_result_loop_pop:
  core_flow_result_typed env boundary heap start inner (types::outer) exits r ∧
  start.bindings = start_added ++ ctx.bindings ∧
  inner.bindings = end_added ++ ctx.bindings ∧ ctx.bindings = types ++ FLAT outer ∧
  ALL_DISTINCT (MAP FST inner.bindings) ∧ ALL_DISTINCT (MAP FST start.bindings) ∧
  core_context_extends (ctx with in_loop := start.in_loop) start ∧
  core_context_extends (ctx with in_loop := inner.in_loop) inner ∧
  core_flow_project_exits ctx exits = SOME out ⇒
  case r.completion of
    BreakCompletion => core_flow_exit_state env heap ctx outer out.flow_break (pop_result r).state
  | ContinueCompletion => core_flow_exit_state env heap ctx outer out.flow_continue (pop_result r).state
  | _ => core_flow_result_typed env boundary heap ctx ctx outer out (pop_result r)
Proof
  Cases_on ‘r.completion’ >> strip_tac >>
  gvs[core_flow_result_typed_def, pop_result_def, core_flow_project_exits_def, AllCaseEqs()]
  >- (irule core_flow_exit_state_pop_frame >>
      qpat_assum ‘core_flow_exit_state _ _ _ _ _ _’ (irule_at Any) >>
      qexists_tac ‘end_added’ >> simp[])
  >- (qexists_tac ‘more’ >> fs[core_context_extends_def]) >>
  irule core_flow_exit_state_pop_frame_jump >>
  qpat_assum ‘core_flow_exit_state _ _ _ _ _ _’ (irule_at Any) >>
  qexists_tac ‘start_added’ >> simp[]
QED

Triviality core_flow_loop_back_edge:
  core_flow_state_typed env heap ctx outer before ghost st ∧
  core_flow_exit_state env heap ctx outer back r.state ∧
  core_execution_context_preserved env creation reserve st r ∧
  (∀flow. back = SOME flow ⇒ core_flow_shape ctx flow ∧ core_flow_covers before flow) ∧
  (∀more witness.
    n ≠ 0 ∧ core_heap_typing_extends heap more ∧ core_flow_state_typed env more ctx outer before witness r.state ⇒
    core_flow_result_typed env boundary more ctx ctx outer exits
      (eval_loop (n - 1) env prelude c loop_stmts r.state r.unused_gas_evidence) ∧
    core_execution_context_preserved env creation reserve r.state
      (eval_loop (n - 1) env prelude c loop_stmts r.state r.unused_gas_evidence)) ⇒
  core_flow_result_typed env boundary heap ctx ctx outer exits
    (if n = 0 then r with completion := FuelExhausted
     else eval_loop (n - 1) env prelude c loop_stmts r.state r.unused_gas_evidence) ∧
  core_execution_context_preserved env creation reserve st
    (if n = 0 then r with completion := FuelExhausted
     else eval_loop (n - 1) env prelude c loop_stmts r.state r.unused_gas_evidence)
Proof
  Cases_on ‘n = 0’ >- simp[core_flow_result_typed_def, core_execution_context_stop] >>
  simp[] >> strip_tac >> fs[core_flow_exit_state_def] >>
  rename1 ‘core_flow_state_typed env more ctx outer flow witness r.state’ >>
  ‘core_flow_state_typed env more ctx outer before witness r.state’ by
    (irule core_flow_state_covers >>
     qpat_assum ‘core_flow_state_typed env more ctx outer flow witness r.state’ (irule_at Any) >>
     qpat_assum ‘core_flow_state_typed env heap ctx outer before ghost st’ (irule_at Any) >>
     fs[core_flow_shape_def]) >>
  qpat_x_assum ‘∀more witness. _ ⇒ core_flow_result_typed _ _ _ _ _ _ _ _ ∧ _’
    (qspecl_then [‘more’,‘witness’] mp_tac) >> simp[] >> strip_tac >>
  reverse conj_tac
  >- metis_tac[core_execution_context_follow] >>
  irule core_flow_result_weaken_heap >> qexists_tac ‘more’ >> simp[]

QED

Triviality core_flow_loop_merge_back:
  core_flow_exit_shape ctx ctx before projected ∧
  (if is_continue then core_flow_exit_state env heap ctx outer projected.flow_continue st
   else core_flow_exit_state env heap ctx outer projected.flow_normal st) ⇒
  core_flow_exit_state env heap ctx outer
    (core_flow_merge projected.flow_normal projected.flow_continue) st
Proof
  Cases_on ‘is_continue’ >> simp[] >> strip_tac
  >- (irule core_flow_exit_state_merge_right >> simp[] >>
      qexists_tac ‘before’ >> fs[core_flow_exit_shape_def]) >>
  irule core_flow_exit_state_merge_left >> simp[]
QED

Triviality core_flow_loop_exit:
  core_flow_exit_shape ctx ctx before projected ∧
  core_flow_shape ctx condition_exit ∧ core_flow_retains_shape ctx before condition_exit ∧
  (if from_break then core_flow_exit_state env heap ctx outer projected.flow_break st
   else core_flow_exit_state env heap ctx outer (SOME condition_exit) st) ⇒
  core_flow_exit_state env heap ctx outer
    (core_flow_merge (SOME condition_exit) projected.flow_break) st
Proof
  Cases_on ‘from_break’ >> simp[] >> strip_tac
  >- (irule core_flow_exit_state_merge_right >> simp[] >>
      qexists_tac ‘before’ >> fs[core_flow_exit_shape_def]) >>
  irule core_flow_exit_state_merge_left >> simp[]
QED

Triviality core_flow_result_loop_tail:
  core_flow_state_typed env heap ctx outer before ghost st ∧
  core_flow_exit_shape ctx ctx before projected ∧
  core_flow_shape ctx condition_exit ∧ core_flow_retains_shape ctx before condition_exit ∧
  exits = core_flow_normal (core_flow_merge (SOME condition_exit) projected.flow_break) ∧
  (∀flow. core_flow_merge projected.flow_normal projected.flow_continue = SOME flow ⇒
      core_flow_covers before flow) ∧
  core_execution_context_preserved env creation reserve st r ∧
  (case r.completion of
     BreakCompletion => core_flow_exit_state env heap ctx outer projected.flow_break r.state
   | ContinueCompletion => core_flow_exit_state env heap ctx outer projected.flow_continue r.state
   | _ => core_flow_result_typed env boundary heap ctx ctx outer projected r) ∧
  (∀more witness.
     loop_after_body r.completion = LoopNext ∧ n ≠ 0 ∧ core_heap_typing_extends heap more ∧ core_flow_state_typed env more ctx outer before witness r.state ⇒
     core_flow_result_typed env boundary more ctx ctx outer exits
       (eval_loop (n - 1) env prelude c loop_stmts r.state r.unused_gas_evidence) ∧
     core_execution_context_preserved env creation reserve r.state
       (eval_loop (n - 1) env prelude c loop_stmts r.state r.unused_gas_evidence)) ⇒
  core_flow_result_typed env boundary heap ctx ctx outer exits (loop_body n env prelude c loop_stmts r) ∧
  core_execution_context_preserved env creation reserve st (loop_body n env prelude c loop_stmts r)
Proof
  strip_tac >> Cases_on ‘r.completion’ >> gvs[loop_body_def, loop_after_body_def]
  >- (irule core_flow_loop_back_edge >>
      qpat_assum ‘core_flow_state_typed env heap ctx outer before ghost st’ (irule_at Any) >>
      qexists_tac ‘core_flow_merge projected.flow_normal projected.flow_continue’ >>
      simp[] >> conj_tac
      >- (fs[core_flow_exit_shape_def] >> metis_tac[merge_flow_shape]) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      irule (SIMP_RULE (srw_ss()) [] (Q.INST [‘is_continue’ |-> ‘F’] core_flow_loop_merge_back)) >>
      fs[core_flow_result_typed_def] >> qexists_tac ‘before’ >> simp[])
  >- (fs[core_flow_result_typed_def] >> qexists_tac ‘more’ >> simp[])
  >- (simp[core_flow_result_typed_def, core_flow_normal_def, core_execution_context_loop_exit] >>
      irule (SIMP_RULE (srw_ss()) [] (Q.INST [‘from_break’ |-> ‘T’] core_flow_loop_exit)) >> simp[] >>
      qexists_tac ‘before’ >> simp[])
  >- (irule core_flow_loop_back_edge >>
      qpat_assum ‘core_flow_state_typed env heap ctx outer before ghost st’ (irule_at Any) >>
      qexists_tac ‘core_flow_merge projected.flow_normal projected.flow_continue’ >>
      simp[] >> conj_tac
      >- (fs[core_flow_exit_shape_def] >> metis_tac[merge_flow_shape]) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      irule (SIMP_RULE (srw_ss()) [] (Q.INST [‘is_continue’ |-> ‘T’] core_flow_loop_merge_back)) >>
      simp[] >> qexists_tac ‘before’ >> simp[]) >>
  fs[core_flow_result_typed_def]
QED

Triviality core_context_loop_extends:
  core_context_extends (ctx with in_loop := F) pre_ctx ∧
  core_context_extends (pre_ctx with in_loop := T) inner ⇒
  core_context_extends (ctx with in_loop := T) (pre_ctx with in_loop := T) ∧
  core_context_extends (ctx with in_loop := inner.in_loop) inner
Proof
  simp[core_context_extends_def] >> metis_tac[]
QED

Triviality core_flow_loop_project_shape:
  core_flow_shape ctx before ∧ core_flow_retains_shape ctx before pre ∧
  core_context_extends (ctx with in_loop := start.in_loop) start ∧
  core_context_extends start inner ∧ core_flow_exit_shape start inner pre exits ∧
  core_flow_project_exits ctx exits = SOME out ⇒
  core_flow_exit_shape ctx ctx before out
Proof
  strip_tac >>
  ‘∀x. core_flow_live ctx x ⇒ core_flow_live start x’ by
    (gen_tac >> strip_tac >> irule flow_live_extends >>
     qexists_tac ‘ctx with in_loop := start.in_loop’ >> simp[]) >>
  ‘∀flow. core_flow_retains_shape start pre flow ⇒ core_flow_retains_shape ctx before flow’ by
    (gen_tac >> strip_tac >> irule flow_retains_trans >> qexists_tac ‘pre’ >> simp[] >>
     ‘core_flow_retains_shape (ctx with in_loop := start.in_loop) pre flow’ suffices_by simp[] >>
     irule flow_retains_weaken >> qexists_tac ‘start’ >> simp[]) >>
  ‘∀x. core_flow_live ctx x ⇒ core_flow_live inner x’ by metis_tac[flow_live_extends] >>
  gvs[core_flow_project_exits_def, AllCaseEqs(), core_flow_exit_shape_def] >>
  rpt conj_tac >> rpt strip_tac >> metis_tac[project_flow_shape]
QED

Theorem core_flow_result_while_at:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ core_flow_shape ctx flow ∧
  ALL_DISTINCT (MAP FST ctx.bindings) ∧
  check_core_stmts env ctx [WhileStmt prelude c loop_stmts] = SOME next ∧
  check_core_flow_stmt env creation ctx flow (WhileStmt prelude c loop_stmts) = SOME exits ∧
  (∀pre_ctx pre_exit types.
     check_core_stmts env (ctx with in_loop := F) prelude = SOME pre_ctx ∧
     check_core_flow env creation (ctx with in_loop := F) (core_flow_loop_head flow) prelude = SOME pre_exit ∧
     core_flow_state_typed env heap (ctx with in_loop := F) (types::outer) (core_flow_loop_head flow) ghost (push_scope st) ⇒
     core_flow_result_typed env boundary heap (ctx with in_loop := F) pre_ctx (types::outer) pre_exit
       (eval_block n env prelude (push_scope st) gas) ∧
     core_execution_context_preserved env creation reserve st (eval_block n env prelude (push_scope st) gas)) ∧
  (∀pre_ctx inner pre body_exit more types witness st' gas'.
     (eval_block n env prelude (push_scope st) gas).completion = NormalCompletion ∧
     branch_of (eval_block n env prelude (push_scope st) gas).state c = SOME T ∧
     st' = (eval_block n env prelude (push_scope st) gas).state ∧
     gas' = (eval_block n env prelude (push_scope st) gas).unused_gas_evidence ∧
     check_core_stmts env (pre_ctx with in_loop := T) loop_stmts = SOME inner ∧
     check_core_flow env creation (pre_ctx with in_loop := T) (core_flow_true pre c) loop_stmts = SOME body_exit ∧
     check_core_stmts env (ctx with in_loop := F) prelude = SOME pre_ctx ∧
     (∃pre_exit. check_core_flow env creation (ctx with in_loop := F) (core_flow_loop_head flow) prelude = SOME pre_exit ∧
                 pre_exit.flow_normal = SOME pre) ∧
     core_flow_state_typed env more (pre_ctx with in_loop := T) (types::outer) (core_flow_true pre c) witness st' ∧
     core_execution_context_typed env creation reserve st' ⇒
     core_flow_result_typed env boundary more (pre_ctx with in_loop := T) inner (types::outer) body_exit
       (eval_block n env loop_stmts st' gas') ∧
     core_execution_context_preserved env creation reserve st' (eval_block n env loop_stmts st' gas')) ∧
  (∀more witness st' gas'.
     (∃pre_ctx pre_exit pre inner body_exit more_pre types pre_witness.
        check_core_stmts env (ctx with in_loop := F) prelude = SOME pre_ctx ∧
        check_core_flow env creation (ctx with in_loop := F) (core_flow_loop_head flow) prelude = SOME pre_exit ∧
        pre_exit.flow_normal = SOME pre ∧
        check_core_stmts env (pre_ctx with in_loop := T) loop_stmts = SOME inner ∧
        check_core_flow env creation (pre_ctx with in_loop := T) (core_flow_true pre c) loop_stmts = SOME body_exit ∧
        core_flow_state_typed env more_pre (pre_ctx with in_loop := T) (types::outer)
           (core_flow_true pre c) pre_witness (eval_block n env prelude (push_scope st) gas).state) ∧
     (eval_block n env prelude (push_scope st) gas).completion = NormalCompletion ∧
     branch_of (eval_block n env prelude (push_scope st) gas).state c = SOME T ∧
     loop_after_body (eval_block n env loop_stmts
       (eval_block n env prelude (push_scope st) gas).state
       (eval_block n env prelude (push_scope st) gas).unused_gas_evidence).completion = LoopNext ∧
     st' = (pop_result (eval_block n env loop_stmts
       (eval_block n env prelude (push_scope st) gas).state
       (eval_block n env prelude (push_scope st) gas).unused_gas_evidence)).state ∧
     gas' = (eval_block n env loop_stmts
       (eval_block n env prelude (push_scope st) gas).state
       (eval_block n env prelude (push_scope st) gas).unused_gas_evidence).unused_gas_evidence ∧
     n ≠ 0 ∧ core_heap_typing_extends heap more ∧ core_flow_state_typed env more ctx outer (core_flow_loop_head flow) witness st' ∧
     core_execution_context_typed env creation reserve st' ⇒
     core_flow_result_typed env boundary more ctx ctx outer exits
       (eval_loop (n - 1) env prelude c loop_stmts st' gas') ∧
     core_execution_context_preserved env creation reserve st' (eval_loop (n - 1) env prelude c loop_stmts st' gas')) ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_loop n env prelude c loop_stmts st gas) ∧
  core_execution_context_preserved env creation reserve st (eval_loop n env prelude c loop_stmts st gas)
Proof
  simp[check_core_stmts_def, Once check_core_flow_def, AllCaseEqs(), optionTheory.IS_SOME_EXISTS] >>
  strip_tac >> gvs[] >>
  ‘core_flow_shape ctx (core_flow_loop_head flow) ∧
    core_flow_state_typed env heap ctx outer (core_flow_loop_head flow) ghost st’ by
    simp[flow_shape_loop_head, core_flow_loop_head_typed] >>
  qabbrev_tac ‘head = core_flow_loop_head flow’ >>
  rename1 ‘check_core_stmts env (ctx with in_loop := F) prelude = SOME pre_ctx’ >>
  rename1 ‘check_core_flow env creation (ctx with in_loop := F) head prelude = SOME pre_exit’ >>
  ‘core_context_extends (ctx with in_loop := F) pre_ctx’ by
    (drule check_core_stmts_extends >> simp[]) >>
  ‘∃pre_added. pre_ctx.bindings = pre_added ++ ctx.bindings ∧ ALL_DISTINCT (MAP FST pre_ctx.bindings)’ by
    (drule (Q.INST [‘ctx’ |-> ‘ctx with in_loop := F’] check_core_stmts_binding_prefix) >> simp[]) >>
  qpat_assum ‘core_flow_state_typed env heap ctx outer head ghost st’
    (strip_assume_tac o MATCH_MP core_flow_state_push_scope) >>
  rename1 ‘ctx.bindings = types ++ FLAT outer’ >>
  qabbrev_tac ‘r = eval_block n env prelude (push_scope st) gas’ >>
  ‘core_flow_result_typed env boundary heap (ctx with in_loop := F) pre_ctx (types::outer) pre_exit r ∧
    core_execution_context_preserved env creation reserve st r’ by
    (qpat_x_assum ‘∀types. _ ⇒ core_flow_result_typed _ _ _ _ _ _ _ _ ∧ _’ (qspec_then ‘types’ mp_tac) >> simp[]) >>
  simp[eval_loop_unfold, loop_prelude_def] >>
  ‘∀out. r.completion = NormalCompletion ∧ pre_exit.flow_normal = SOME out ⇒
     ∃more witness. core_heap_typing_extends heap more ∧
       core_flow_state_typed env more pre_ctx (types::outer) out witness r.state’ by
    (rpt strip_tac >> gvs[core_flow_result_typed_def, core_flow_exit_state_def] >>
     rename1 ‘core_flow_state_typed env more pre_ctx (types::outer) _ witness r.state’ >>
     qexistsl_tac [‘more’,‘witness’] >> simp[])
  >- (Cases_on ‘r.completion’ >>
      simp[] >> gvs[core_flow_result_typed_def, core_flow_exit_state_def, pop_result_def] >>
      qexists_tac ‘more’ >> fs[core_context_extends_def]) >>
  rename1 ‘core_flow_close_loop ctx head pre body_exit = SOME exits’ >>
  ‘∃condition_exit projected.
     core_flow_leave_scope ctx pre = SOME condition_exit ∧
     core_flow_project_exits ctx body_exit = SOME projected ∧
     (∀flow'. core_flow_merge projected.flow_normal projected.flow_continue = SOME flow' ⇒
        core_flow_covers head flow') ∧
     exits = core_flow_normal (core_flow_merge (SOME condition_exit) projected.flow_break)’ by
    (fs[core_flow_close_loop_def, AllCaseEqs()] >> gvs[] >> rw[] >> fs[]) >>
  Cases_on ‘r.completion = NormalCompletion’ >> simp[]
  >- (‘core_execution_context_typed env creation reserve r.state’ by
        metis_tac[core_execution_context_normal] >>
      qpat_x_assum ‘∀out. r.completion = NormalCompletion ∧ _ ⇒ _’ (qspec_then ‘pre’ mp_tac) >>
      simp[] >> strip_tac >>
      rename1 ‘core_flow_state_typed env more pre_ctx (types::outer) pre witness r.state’ >>
      drule_all core_flow_branch_progress >> strip_tac >> simp[] >>
      ‘core_flow_exit_shape (ctx with in_loop := F) pre_ctx head pre_exit’ by
        (irule (cj 1 check_core_flow_shape) >> simp[] >> qexistsl_tac [‘creation’,‘env’,‘prelude’] >> simp[]) >>
      ‘core_flow_shape pre_ctx pre ∧ core_flow_retains_shape ctx head pre’ by
        fs[core_flow_exit_shape_def] >>
      ‘core_flow_shape ctx condition_exit ∧ core_flow_retains_shape ctx head condition_exit’ by
        (irule scope_projection_shape >> simp[] >> qexistsl_tac [‘pre’,‘pre_ctx’] >> simp[] >>
         gen_tac >> strip_tac >> irule flow_live_extends >>
         qexists_tac ‘ctx with in_loop := F’ >> simp[]) >>
      Cases_on ‘b’ >> gvs[]
      >- (rename1 ‘check_core_stmts env (pre_ctx with in_loop := T) loop_stmts = SOME inner’ >>
          qabbrev_tac ‘r2 = eval_block n env loop_stmts r.state r.unused_gas_evidence’ >>
          ‘core_context_extends (pre_ctx with in_loop := T) inner’ by
            (qpat_assum ‘check_core_stmts env (pre_ctx with in_loop := T) loop_stmts = SOME inner’
               (mp_tac o MATCH_MP check_core_stmts_extends) >> simp[]) >>
          ‘∃added. inner.bindings = added ++ pre_ctx.bindings ∧ ALL_DISTINCT (MAP FST inner.bindings)’ by
            (mp_tac (Q.SPECL [‘loop_stmts’,‘pre_ctx with in_loop := T’,‘inner’] check_core_stmts_binding_prefix) >> simp[]) >>
          ‘core_context_extends (ctx with in_loop := T) (pre_ctx with in_loop := T) ∧
             core_context_extends (ctx with in_loop := inner.in_loop) inner’ by
            (drule_all core_context_loop_extends >> simp[]) >>
          ‘core_flow_exit_shape ctx ctx head projected’ by
            (irule core_flow_loop_project_shape >> simp[] >>
             qexistsl_tac [‘body_exit’,‘inner’,‘pre’,‘pre_ctx with in_loop := T’] >> simp[] >>
             ‘core_flow_exit_shape (pre_ctx with in_loop := T) inner (core_flow_true pre c) body_exit’
               suffices_by simp[] >>
             irule (cj 1 check_core_flow_shape) >> simp[] >> qexistsl_tac [‘creation’,‘env’,‘loop_stmts’] >> simp[]) >>
          ‘core_flow_result_typed env boundary more (pre_ctx with in_loop := T) inner (types::outer) body_exit r2 ∧
            core_execution_context_preserved env creation reserve r.state r2’ by
            (qpat_x_assum ‘∀more types witness. _ ⇒ core_flow_result_typed _ _ _ _ _ _ _ _ ∧ _’
               (qspecl_then [‘more’,‘types’,‘witness’] mp_tac) >> simp[]) >>
          ‘(case r2.completion of
              BreakCompletion => core_flow_exit_state env heap ctx outer projected.flow_break (pop_result r2).state
            | ContinueCompletion => core_flow_exit_state env heap ctx outer projected.flow_continue (pop_result r2).state
            | _ => core_flow_result_typed env boundary heap ctx ctx outer projected (pop_result r2))’ by
            (irule core_flow_result_loop_pop >>
             drule_all core_flow_result_weaken_heap >> strip_tac >>
             qpat_assum ‘core_flow_result_typed env boundary heap (pre_ctx with in_loop := T) inner _ _ _’
               (irule_at Any) >>
             qexistsl_tac [‘pre_added’,‘added ++ pre_added’] >> simp[listTheory.APPEND_ASSOC]) >>
          ‘core_execution_context_preserved env creation reserve st (pop_result r2)’ by
            (simp[] >> metis_tac[core_execution_context_follow]) >>
          irule core_flow_result_loop_tail >>
          qpat_assum ‘core_flow_state_typed env heap ctx outer head ghost st’ (irule_at Any) >>
          qexists_tac ‘projected’ >> simp[] >> qexists_tac ‘condition_exit’ >>
          fs[pop_result_def] >> rpt strip_tac >>
          ‘core_execution_context_typed env creation reserve r2.state’ by
            metis_tac[core_execution_context_loop_next] >>
          qpat_x_assum ‘∀more witness. _ ⇒ core_flow_result_typed _ _ _ _ _ _ _ _ ∧ _’
            (qspecl_then [‘more'’,‘witness'’] mp_tac) >>
          simp[pop_result_def] >> metis_tac[]) >>
      simp[] >> simp[core_flow_result_typed_def, core_flow_normal_def, pop_result_def] >>
      irule core_flow_exit_state_merge_left >>
      irule core_flow_exit_state_pop_frame >>
      qexistsl_tac [‘pre_added’,‘pre_exit.flow_normal’,‘pre_ctx’,‘types’] >> simp[core_flow_project_def] >>
      conj_tac
      >- gvs[core_context_extends_def] >>
      simp[core_flow_exit_state_def] >> qexistsl_tac [‘more’,‘witness’] >> simp[]) >>
  simp[] >> Cases_on ‘r.completion’ >>
  gvs[core_flow_result_typed_def, pop_result_def] >>
  qexists_tac ‘more’ >> fs[core_context_extends_def]
QED

Definition core_flow_invocation_typed_def:
  core_flow_invocation_typed env boundary heap tys (st : source_state) (r : source_result) ⇔
    case r.completion of
      ReturnCompletion vs =>
        ∃more. core_heap_typing_extends heap more ∧ core_heap_typed env more r.state ∧
          LIST_REL (value_has_type env) (MAP SingleType tys) vs ∧
          core_ready_values env more r.state.frame.self_address vs ∧
          r.state.frame.self_address = st.frame.self_address ∧
          r.state.scopes = st.scopes ∧ r.state.targets = st.targets
    | NormalCompletion => F
    | BreakCompletion => F
    | ContinueCompletion => F
    | InvalidCompletion reason => boundary reason
    | _ => T
End

Theorem core_flow_bind_invocation:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ fresh_core_id ctx x ∧
  core_flow_invocation_typed env boundary heap tys st r ⇒
  core_flow_result_typed env boundary heap ctx (bind_core_id x (call_result_type tys) ctx) outer
    (core_flow_normal (SOME (core_flow_set_value x CoreReady flow)))
    (bind_call_result x (call_result_type tys) r)
Proof
  Cases_on ‘r.completion’ >>
  simp[core_flow_invocation_typed_def, core_flow_result_typed_def, bind_call_result_def] >>
  strip_tac >>
  drule_all core_flow_bind_return >>
  simp[bind_call_result_def, normal_result_def, core_flow_exit_state_def, core_flow_normal_def] >>
  strip_tac >> qexistsl_tac [‘more’,‘ghost’] >> simp[]
QED

Triviality core_flow_allocate_encoding:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  core_heap_typed env heap encoded ∧ encoded.scopes = st.scopes ∧
  encoded.targets = st.targets ∧ encoded.frame = st.frame ∧
  fresh_core_id ctx x ∧ byte_sequence_type item ∧
  boundary "unsupported: reserved or out-of-range memory" ∧
  boundary "unsupported: ABI encoding of 2^64 or more bytes" ⇒
  core_flow_result_typed env boundary heap ctx (bind_core_id x (SingleType (LocatedT MemoryLoc item)) ctx) outer
    (core_flow_normal (SOME (core_flow_set_value x CoreReady flow)))
    (allocate_encoding x (SingleType (LocatedT MemoryLoc item)) prefix bs spill entry encoded gas)
Proof
  strip_tac >>
  mp_tac (Q.INST [‘st’ |-> ‘encoded’, ‘result’ |->
    ‘allocate_encoding x (SingleType (LocatedT MemoryLoc item)) prefix bs spill entry encoded gas’]
    allocate_encoding_progress) >>
  simp[] >> strip_tac
  >- (simp[] >>
      qabbrev_tac ‘more = heap with allocations := heap.allocations |+
        ((FST (memory_load 64 encoded),BytesT),LENGTH prefix + LENGTH bs)’ >>
      ‘core_heap_typing_extends heap more’ by
        (simp[Abbr ‘more’] >> irule core_heap_allocate_extends >> simp[] >> metis_tac[]) >>
      mp_tac (Q.INST [‘more’ |-> ‘more’, ‘p’ |-> ‘FST (memory_load 64 encoded)’]
        core_flow_define_ready_memory) >>
      Cases_on ‘item’ >> gvs[byte_sequence_type_def, core_heap_reference_ready_def,
        memory_allocation_type_def, core_heap_slot_type_def, Abbr ‘more’, finite_mapTheory.FLOOKUP_UPDATE,
        located_type_ok_def, located_layout_ok_def, located_object_shape_def,
        declared_type_ok_def, memory_type_ok_def, mapping_reachable_def,
        solidityASTTheory.valid_type_shape_def]) >>
  fs[core_flow_result_typed_def, band_fail_def] >> IF_CASES_TAC >> simp[]
QED

Triviality core_flow_abi_encode_selected:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  fresh_core_id ctx x ∧
  boundary "unsupported: reserved or out-of-range memory" ∧
  boundary "unsupported: ABI encoding of 2^64 or more bytes" ∧
  (∀reason. storage_abi_boundary reason ⇒ boundary reason) ∧
  eval_atoms st.scopes args = SOME vs ∧ LIST_REL (abi_encoder_input_typed env heap) tys vs ∧
  encoding_selector env selector st = INL (prefix,selected) ∧
  core_heap_typed env heap selected ∧ selected.band.base = st.band.base ∧ selected.band.reserve = st.band.reserve ∧
  selected.scopes = st.scopes ∧ selected.targets = st.targets ∧ selected.frame = st.frame ⇒
  core_flow_result_typed env boundary heap ctx (bind_core_id x (SingleType (LocatedT MemoryLoc BytesT)) ctx) outer
    (core_flow_normal (SOME (core_flow_set_value x CoreReady flow)))
    (abi_encode env x (SingleType (LocatedT MemoryLoc BytesT)) selector tys args st gas)
Proof
  strip_tac >> simp[abi_encode_def] >>
  Cases_on ‘encoded_runtime_values env selected tys vs’ >>
  rename1 ‘encoded_runtime_values _ _ _ _ = (encoded, next)’ >>
  drule_all encoded_runtime_values_progress >> strip_tac >>
  drule encoded_runtime_values_preserves_context >> strip_tac >>
  Cases_on ‘encoded’ >> gvs[]
  >- (rename1 ‘encoded_runtime_values _ _ _ _ = (INL output,next)’ >> PairCases_on ‘output’ >>
      simp[] >> irule core_flow_allocate_encoding >>
      simp[byte_sequence_type_def] >> metis_tac[]) >>
  rename1 ‘encoded_runtime_values _ _ _ _ = (INR failure,next)’ >> PairCases_on ‘failure’ >>
  drule solidityBandPropsTheory.encoded_runtime_values_abi_outcome >> strip_tac >>
  Cases_on ‘failure0’ >> gvs[core_flow_result_typed_def, abrupt_result_def,
    solidityBandPropsTheory.abi_completion_def, solidityABITheory.abi_read_failure_def,
    solidityBandPropsTheory.supported_completion_def] >>
  metis_tac[]
QED

Triviality string_selector_reference:
  core_ready_value env heap self v ∧
  (value_has_type env (SingleType (LocatedT MemoryLoc StringT)) v ∨
   value_has_type env (SingleType (LocatedT CalldataLoc StringT)) v ∨
   value_has_type env (SingleType (LocatedT StorageLoc StringT)) v) ⇒
  ∃r. v = ReferenceValue r ∧
    ((∃p. r = MemoryReference p StringT ∧ core_heap_reference_ready env heap p StringT) ∨
     (∃p n. r = CalldataReference p n StringT) ∨
     (∃owner slot span. r = StorageReference PersistentStorage owner slot 0 StringT span))
Proof
  Cases_on ‘v’ >> simp[value_has_type_def, scalar_has_type_def, elementary_scalar_has_type_def] >>
  rename1 ‘ReferenceValue ref’ >> Cases_on ‘ref’ >>
  simp[value_has_type_def, core_ready_value_def, core_ready_reference_def]
  >- (rename1 ‘StorageReference backend owner slot offset ty span’ >>
     Cases_on ‘backend’ >> Cases_on ‘offset’ >> simp[value_has_type_def]) >>
  rw[] >> fs[]
QED

Triviality core_flow_encoding_selector:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  core_flow_check_atoms env flow (option_atoms selector) ∧
  (case selector of
     NONE => T
   | SOME atom => wf_core_atom env ctx (SingleType (FixedBytesT 4)) atom ∨
       wf_core_atom env ctx (SingleType (LocatedT MemoryLoc StringT)) atom ∨
       wf_core_atom env ctx (SingleType (LocatedT CalldataLoc StringT)) atom ∨
       wf_core_atom env ctx (SingleType (LocatedT StorageLoc StringT)) atom) ⇒
  case encoding_selector env selector st of
    INL (prefix,next) => core_heap_typed env heap next ∧ next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧
      next.scopes = st.scopes ∧ next.targets = st.targets ∧ next.frame = st.frame
  | INR (InvalidCompletion reason, _) => storage_abi_boundary reason ∨
      reason = "unsupported: reserved or out-of-range memory"
  | INR (PanicCompletion _, _) => T
  | INR (RevertCompletion _, _) => T
  | INR (FuelExhausted, _) => T
  | INR _ => F
Proof
  Cases_on ‘selector’ >> simp[option_atoms_def]
  >- simp[encoding_selector_def, core_flow_state_typed_def] >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  ‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
  Cases_on ‘wf_core_atom env ctx (SingleType (FixedBytesT 4)) x’
  >- (drule_all core_flow_atom_ready >> strip_tac >>
      Cases_on ‘v’ >> fs[core_runtime_value_type_def, value_has_type_def] >>
      rename1 ‘scalar_has_type env (FixedBytesT 4) scalar’ >> Cases_on ‘scalar’ >>
      gvs[scalar_has_type_def, elementary_scalar_has_type_def, encoding_selector_def]) >>
  ‘∃v. eval_atom st.scopes x = SOME v ∧ core_ready_value env heap st.frame.self_address v ∧
    (value_has_type env (SingleType (LocatedT MemoryLoc StringT)) v ∨
     value_has_type env (SingleType (LocatedT CalldataLoc StringT)) v ∨
     value_has_type env (SingleType (LocatedT StorageLoc StringT)) v)’ by
    (qpat_x_assum ‘wf_core_atom env ctx _ x ∨ _’ strip_assume_tac >> gvs[] >>
     drule_all core_flow_atom_ready >> strip_tac >> qexists_tac ‘v’ >>
     Cases_on ‘v’ >> fs[core_runtime_value_type_def]) >>
  mp_tac (Q.INST [‘env’ |-> ‘env’, ‘heap’ |-> ‘heap’, ‘v’ |-> ‘v’,
    ‘self’ |-> ‘(st : source_state).frame.self_address’] string_selector_reference) >>
  (impl_tac >- metis_tac[]) >>
  disch_then (qx_choose_then ‘r’ (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  ‘eval_atom st.scopes x = SOME (ReferenceValue r)’ by metis_tac[] >>
  simp[encoding_selector_def] >>
  mp_tac (Q.INST [‘r’ |-> ‘r’, ‘env’ |-> ‘env’, ‘heap’ |-> ‘heap’, ‘st’ |-> ‘st’]
    signature_selector_progress) >> (impl_tac >- metis_tac[]) >>
  Cases_on ‘signature_selector env r st’ >> simp[] >>
  rename1 ‘signature_selector _ _ _ = _ result’ >> PairCases_on ‘result’ >> simp[] >>
  Cases_on ‘result0’ >> simp[]
QED

Theorem core_flow_result_abi_encode:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  boundary "unsupported: reserved or out-of-range memory" ∧
  boundary "unsupported: ABI encoding of 2^64 or more bytes" ∧
  (∀reason. storage_abi_boundary reason ⇒ boundary reason) ∧
  check_core_stmts env ctx [DefineStmt x ty (AbiEncodeOperation selector tys args)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (AbiEncodeOperation selector tys args)) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (AbiEncodeOperation selector tys args)) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def,
       wf_core_operation_def, core_operation_atoms_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  ‘core_flow_check_atoms env flow args ∧ core_flow_check_atoms env flow (option_atoms selector)’ by
    fs[core_flow_check_atoms_def, core_flow_operands_ready_def, listTheory.EVERY_MEM] >>
  drule_all core_flow_abi_atoms_ready >> strip_tac >>
  drule_all core_flow_encoding_selector >>
  Cases_on ‘encoding_selector env selector st’ >> simp[]
  >- (rename1 ‘encoding_selector _ _ _ = INL selected’ >> PairCases_on ‘selected’ >> simp[] >> strip_tac >>
      simp[Once eval_block_def, simple_stmt_def] >>
      irule core_flow_abi_encode_selected >> metis_tac[]) >>
  rename1 ‘encoding_selector _ _ _ = INR failure’ >> PairCases_on ‘failure’ >> Cases_on ‘failure0’ >>
  simp[Once eval_block_def, simple_stmt_def, abi_encode_def,
       core_flow_result_typed_def, abrupt_result_def] >> metis_tac[]
QED

Theorem core_flow_result_abi_encode_unprefixed:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  boundary "unsupported: reserved or out-of-range memory" ∧
  boundary "unsupported: ABI encoding of 2^64 or more bytes" ∧
  (∀reason. storage_abi_boundary reason ⇒ boundary reason) ∧
  check_core_stmts env ctx [DefineStmt x ty (AbiEncodeOperation NONE tys args)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (AbiEncodeOperation NONE tys args)) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (AbiEncodeOperation NONE tys args)) st gas)
Proof
  metis_tac[core_flow_result_abi_encode]
QED

Theorem core_flow_result_abi_encode_packed:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  boundary "unsupported: reserved or out-of-range memory" ∧
  boundary "unsupported: ABI encoding of 2^64 or more bytes" ∧
  boundary "unsupported: a partial in-place encoding of a packed array" ∧
  (∀reason. storage_abi_boundary reason ⇒ boundary reason) ∧
  check_core_stmts env ctx [DefineStmt x ty (AbiEncodePackedOperation tys args)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (AbiEncodePackedOperation tys args)) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (AbiEncodePackedOperation tys args)) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def,
       wf_core_operation_def, core_operation_atoms_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  ‘core_flow_check_atoms env flow args’ by fs[core_flow_check_atoms_def, listTheory.EVERY_MEM] >>
  drule_all checked_packed_encoding_progress >> strip_tac >>
  simp[Once eval_block_def, simple_stmt_def, abi_encode_packed_def] >>
  (Cases_on ‘res’ >> gvs[]
   >- (rename1 ‘packed_encoding _ _ _ _ = (INL parts,encoded)’ >> PairCases_on ‘parts’ >> simp[] >>
       irule core_flow_allocate_encoding >> simp[byte_sequence_type_def] >> metis_tac[]) >>
   rename1 ‘packed_encoding _ _ _ _ = (INR failure,encoded)’ >> PairCases_on ‘failure’ >> simp[] >>
   drule solidityBandPropsTheory.packed_encoding_abi_outcome >>
   Cases_on ‘failure0’ >> gvs[core_flow_result_typed_def, abrupt_result_def,
     solidityBandPropsTheory.abi_completion_def, solidityBandPropsTheory.supported_completion_def,
     solidityABITheory.abi_read_failure_def] >> metis_tac[])
QED

Theorem core_flow_result_revert_error:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  boundary "unsupported: reserved or out-of-range memory" ∧
  boundary "unsupported: ABI encoding of 2^64 or more bytes" ∧
  (∀reason. storage_abi_boundary reason ⇒ boundary reason) ∧
  check_core_stmts env ctx [RevertErrorStmt selector tys args] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (RevertErrorStmt selector tys args) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (RevertErrorStmt selector tys args) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  drule_all core_flow_abi_atoms_ready >> strip_tac >>
  ‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
  Cases_on ‘encoded_runtime_values env st tys vs’ >>
  rename1 ‘encoded_runtime_values _ _ _ _ = (encoded, next)’ >>
  drule_all encoded_runtime_values_progress >> strip_tac >>
  simp[Once eval_block_def, simple_stmt_def] >>
  Cases_on ‘encoded’ >> gvs[]
  >- (rename1 ‘encoded_runtime_values _ _ _ _ = (INL output,next)’ >>
      PairCases_on ‘output’ >> simp[core_flow_result_typed_def, abrupt_result_def] >>
      Cases_on ‘error_payload_at_scratch tys’ >>
      simp[core_flow_result_typed_def, abrupt_result_def, pairTheory.UNCURRY]) >>
  rename1 ‘encoded_runtime_values _ _ _ _ = (INR failure,next)’ >>
  PairCases_on ‘failure’ >> simp[] >>
  drule solidityBandPropsTheory.encoded_runtime_values_abi_outcome >>
  Cases_on ‘failure0’ >>
  Cases_on ‘error_payload_at_scratch tys’ >>
  gvs[core_flow_result_typed_def, abrupt_result_def, pairTheory.UNCURRY,
    solidityBandPropsTheory.abi_completion_def, solidityBandPropsTheory.supported_completion_def,
    solidityABITheory.abi_read_failure_def] >> metis_tac[]
QED

Triviality core_flow_address_atom:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  wf_core_atom env ctx (SingleType (AddressT payable)) a ∧ core_flow_check_atoms env flow [a] ⇒
  ∃callee. eval_atom st.scopes a = SOME (ScalarValue (AddressValue callee))
Proof
  strip_tac >> drule_all core_flow_atom_ready >> strip_tac >>
  Cases_on ‘v’ >> gvs[core_runtime_value_type_def, value_has_type_def] >>
  rename1 ‘ScalarValue scalar’ >> Cases_on ‘scalar’ >>
  gvs[scalar_has_type_def, elementary_scalar_has_type_def]
QED

Triviality select_source_call_invalid:
  select_source_call kind target data value limit fr world tape sites = INR reason ⇒
  reason = "call outside the model" ∨ reason = "missing call outcome" ∨
  reason = "inconsistent static call outcome"
Proof
  Cases_on ‘tape’ >> simp[select_source_call_def, AllCaseEqs()] >>
  Cases_on ‘x’ >> simp[select_source_call_def, AllCaseEqs()]
QED

Triviality core_flow_state_call_fields[simp]:
  (core_flow_state_typed env heap ctx outer flow ghost (st with call_outcomes := tape) ⇔
   core_flow_state_typed env heap ctx outer flow ghost st) ∧
  (core_flow_state_typed env heap ctx outer flow ghost (st with call_trace := sites) ⇔
   core_flow_state_typed env heap ctx outer flow ghost st) ∧
  (core_flow_state_typed env heap ctx outer flow ghost (st with return_data := data) ⇔
   core_flow_state_typed env heap ctx outer flow ghost st)
Proof
  simp[core_flow_state_typed_def, core_scope_frame_typed_def, core_heap_typed_def,
       core_heap_allocation_typed_def, core_heap_word_typed_def, read_memory_word_def, core_heap_header_def, memory_load_def, memory_read_def]
QED

Theorem core_flow_result_transfer:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  boundary "call outside the model" ∧ boundary "missing call outcome" ∧
  boundary "inconsistent static call outcome" ∧
  check_core_stmts env ctx [DefineStmt x ty (TransferOperation revert_on_failure target value)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow
    (DefineStmt x ty (TransferOperation revert_on_failure target value)) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (TransferOperation revert_on_failure target value)) st gas)
Proof
  simp[check_core_stmts_def, wf_core_operation_def, core_flow_check_leaf_def,
       core_flow_define_def, core_operation_atoms_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  ‘core_flow_check_atoms env flow [value] ∧ core_flow_check_atoms env flow [target]’ by
    fs[core_flow_check_atoms_def, core_flow_operands_ready_def] >>
  drule_all core_flow_uint256_atom >> strip_tac >>
  drule_all core_flow_address_atom >> strip_tac >>
  simp[Once eval_block_def, simple_stmt_def, call_transfer_def] >>
  qmatch_goalsub_abbrev_tac ‘if barred then _ else _’ >>
  Cases_on ‘barred’ >> simp[core_flow_result_typed_def, abrupt_result_def] >>
  (qmatch_goalsub_rename_tac ‘select_source_call _ _ _ _ stipend _ _ _ _’ >>
   qmatch_goalsub_abbrev_tac ‘select_source_call _ _ _ payment _ _ _ _ _’ >>
   Cases_on ‘select_source_call ExternalCall callee [] payment stipend st.frame st.world
               st.call_outcomes st.call_trace’
   >- (rename1 ‘select_source_call _ _ _ _ _ _ _ _ _ = INL received’ >>
       PairCases_on ‘received’ >> Cases_on ‘received0.call_success’ >>
       simp[LET_THM, core_flow_result_typed_def, abrupt_result_def, core_flow_exit_state_def,
         core_flow_normal_def, normal_result_def] >>
       qexistsl_tac [‘heap’,‘ghost’] >> simp[] >> irule core_flow_state_define >>
       fs[fresh_core_id_def, core_runtime_value_type_def, value_has_type_def, scalar_has_type_def,
          elementary_scalar_has_type_def, core_flow_value_typed_def, core_ready_value_def]) >>
   simp[core_flow_result_typed_def, abrupt_result_def] >>
   drule select_source_call_invalid >> metis_tac[])
QED

Triviality select_source_create_invalid:
  select_source_create salt initcode value limit fr world tape sites = INR reason ⇒
  reason = "creation outside the model" ∨ reason = "missing call outcome"
Proof
  Cases_on ‘tape’ >> simp[select_source_create_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[]
QED

Triviality core_flow_encoded_arguments:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  LIST_REL (abi_encoder_input_sized env heap st.frame.self_address) tys vs ∧
  encoded_runtime_values env (SND (memory_load 64 st)) tys vs = (res,encoded) ⇒
  core_flow_state_typed env heap ctx outer flow ghost encoded ∧ encoded.frame = st.frame ∧
  encoded.band = st.band ∧ FST (memory_load 64 encoded) = FST (memory_load 64 st) ∧
  (∀data spill. res = INL (data,spill) ⇒
     LENGTH data ≤ abi_encoded_tuple_bound env (LENGTH env.type_declarations) tys ∧ LENGTH spill ≤ 32) ∧
  (∀reason writes. res = INR (InvalidCompletion reason,writes) ⇒ storage_abi_boundary reason)
Proof
  strip_tac >>
  qabbrev_tac ‘initial = SND (memory_load 64 st)’ >>
  ‘core_flow_state_typed env heap ctx outer flow ghost initial’ by
    simp[Abbr ‘initial’, memory_load_next, core_flow_state_memory_touch] >>
  ‘core_heap_typed env heap initial’ by fs[core_flow_state_typed_def] >>
  ‘LIST_REL (abi_encoder_input_typed env heap) tys vs’ by
    (irule listTheory.LIST_REL_mono >>
     qpat_assum ‘LIST_REL (abi_encoder_input_sized _ _ _) _ _’ (irule_at Any) >>
     simp[abi_encoder_input_sized_def]) >>
  drule_all encoded_runtime_values_progress >> strip_tac >>
  drule encoded_runtime_values_preserves_context >> strip_tac >>
  ‘initial.frame = st.frame ∧ initial.band = st.band ∧
   FST (memory_load 64 initial) = FST (memory_load 64 st)’ by
    (‘128 ≤ st.band.base’ by
       fs[core_flow_state_typed_def, core_heap_typed_def, core_heap_header_def] >>
     simp[Abbr ‘initial’, memory_load_next, memory_load_touch] >>
     simp[memory_touch_def, yulEvaluatorTheory.band_overlaps_def, yulEvaluatorTheory.yul_memory_in_bounds_def] >> decide_tac) >>
  simp[] >> conj_tac
  >- (irule core_flow_state_heap_extends >> simp[] >> qexistsl_tac [‘heap’,‘initial’] >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  ‘FST (encoded_runtime_values env initial tys vs) = INL (data,spill)’ by simp[] >>
  drule_all encoded_runtime_values_size >> simp[]
QED

Triviality core_flow_write_encoding:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  free = FST (memory_load 64 st) ∧ free + LENGTH data < 2 ** 256 ⇒
  core_flow_state_typed env heap ctx outer flow ghost
    (memory_write (free + LENGTH data) spill (memory_write free data st))
Proof
  strip_tac >>
  ‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
  ‘free < 2 ** 256’ by decide_tac >>
  drule core_heap_write_above_free >>
  disch_then (qspecl_then [‘data’,‘free’] mp_tac) >> simp[] >> strip_tac >>
  irule core_flow_write_above_free >> gvs[] >>
  irule core_flow_write_above_free >> simp[]
QED

Triviality core_flow_fixed_bytes_atom:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  wf_core_atom env ctx (SingleType (FixedBytesT k)) a ∧ core_flow_check_atoms env flow [a] ⇒
  ∃bs. eval_atom st.scopes a = SOME (ScalarValue (BytesValue bs)) ∧ LENGTH bs = k
Proof
  strip_tac >> drule_all core_flow_atom_ready >> strip_tac >>
  Cases_on ‘v’ >> gvs[core_runtime_value_type_def, value_has_type_def] >>
  rename1 ‘ScalarValue scalar’ >> Cases_on ‘scalar’ >>
  gvs[scalar_has_type_def, elementary_scalar_has_type_def]
QED

Triviality core_flow_call_create:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  ALOOKUP ctx.bindings x = NONE ∧
  ty = (if catching then ProductType [SingleType BoolT;
          SingleType (AddressT NonpayableAddress); RevertDataType]
        else SingleType (AddressT NonpayableAddress)) ∧
  boundary "creation outside the model" ∧ boundary "missing call outcome" ∧
  (∀reason. storage_abi_boundary reason ⇒ boundary reason) ∧
  abi_arguments_fit env 0 params ∧
  EVERY (abi_type_ok env) params ∧ LIST_REL (wf_abi_atom env ctx) params args ∧
  wf_core_atom env ctx (SingleType (UintT 256)) value ∧
  (case salt of NONE => T | SOME a => wf_core_atom env ctx (SingleType (FixedBytesT 32)) a) ∧
  core_flow_check_atoms env flow (value :: (option_atoms salt ++ args)) ⇒
  core_flow_result_typed env boundary heap ctx (bind_core_id x ty ctx) outer
    (core_flow_normal (SOME (core_flow_set_value x CoreReady flow)))
    (call_create catching env x ty code params value salt args st gas)
Proof
  strip_tac >>
  ‘core_flow_check_atoms env flow [value] ∧ core_flow_check_atoms env flow args ∧
   core_flow_check_atoms env flow (option_atoms salt)’ by
    fs[core_flow_check_atoms_def, core_flow_operands_ready_def, listTheory.EVERY_MEM] >>
  drule_all core_flow_uint256_atom >> strip_tac >>
  drule_all core_flow_abi_atoms_sized >> strip_tac >>
  ‘∃salt_word : bytes32 option. (case salt of NONE => SOME NONE | SOME a =>
      case eval_atom st.scopes a of SOME (ScalarValue (BytesValue bs)) =>
         if LENGTH bs = 32 then SOME (SOME (word_of_bytes_be bs)) else NONE
      | _ => NONE) = SOME salt_word’ by
    (Cases_on ‘salt’ >> gvs[option_atoms_def] >>
     drule_all core_flow_fixed_bytes_atom >> strip_tac >> simp[]) >>
  simp[call_create_def, pairTheory.ELIM_UNCURRY] >>
  qabbrev_tac ‘p = FST (memory_load 64 st)’ >>
  Cases_on ‘2 ** 64 ≤ p + LENGTH code’ >>
  gvs[core_flow_result_typed_def, abrupt_result_def] >>
  Cases_on ‘encoded_runtime_values env (SND (memory_load 64 st)) params vs’ >>
  rename1 ‘encoded_runtime_values _ _ _ _ = (encoded,mid)’ >>
  drule_all core_flow_encoded_arguments >> strip_tac >>
  Cases_on ‘encoded’
  >- suspend "encoded" >>
  rename1 ‘encoded_runtime_values _ _ _ _ = (INR err,mid)’ >> PairCases_on ‘err’ >>
  drule solidityBandPropsTheory.encoded_runtime_values_abi_outcome >>
  Cases_on ‘err0’ >>
  gvs[core_flow_result_typed_def, abrupt_result_def,
      solidityBandPropsTheory.abi_completion_def, solidityBandPropsTheory.supported_completion_def,
      solidityABITheory.abi_read_failure_def] >>
  metis_tac[]
QED

Resume core_flow_call_create[encoded]:
  rename1 ‘encoded_runtime_values _ _ _ _ = (INL encoded,mid)’ >> PairCases_on ‘encoded’ >>
  gvs[LET_THM] >>
  qabbrev_tac ‘p = FST (memory_load 64 mid)’ >>
  qabbrev_tac ‘initcode = code ++ encoded0’ >>
  qabbrev_tac ‘written = memory_write (p + (LENGTH code + LENGTH encoded0)) encoded1
                             (memory_write p initcode mid)’ >>
  ‘p + LENGTH initcode < 2 ** 256’ by
    (fs[abi_arguments_fit_def, Abbr ‘initcode’, Abbr ‘p’] >> decide_tac) >>
  ‘core_flow_state_typed env heap ctx outer flow ghost written’ by
    (mp_tac (Q.INST [‘data’ |-> ‘initcode’, ‘spill’ |-> ‘encoded1’,
                    ‘st’ |-> ‘mid’, ‘free’ |-> ‘p’] core_flow_write_encoding) >>
     fs[Abbr ‘written’, Abbr ‘initcode’, Abbr ‘p’]) >>
  Cases_on ‘st.frame.static_context’ >> simp[core_flow_result_typed_def, abrupt_result_def] >>
  Cases_on ‘select_source_create salt_word initcode (Num i) external_call_gas written.frame
               written.world written.call_outcomes written.call_trace’
  >- (rename1 ‘select_source_create _ _ _ _ _ _ _ _ = INL result’ >> PairCases_on ‘result’ >>
      simp[LET_THM] >> Cases_on ‘catching’ >> Cases_on ‘result0’ >>
      simp[core_flow_result_typed_def, core_flow_exit_state_def, core_flow_normal_def,
           normal_result_def, abrupt_result_def] >>
      qexistsl_tac [‘heap’,‘ghost’] >> simp[] >> irule core_flow_state_define >>
      fs[core_runtime_value_type_def, value_has_type_def, scalar_has_type_def,
         elementary_scalar_has_type_def, core_flow_value_typed_def, core_ready_value_def]) >>
  simp[core_flow_result_typed_def, abrupt_result_def] >>
  drule select_source_create_invalid >> metis_tac[]
QED

Finalise core_flow_call_create

Theorem core_flow_result_create:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  boundary "creation outside the model" ∧ boundary "missing call outcome" ∧
  (∀reason. storage_abi_boundary reason ⇒ boundary reason) ∧
  op = (if catching then TryCreateContractOperation code params value salt args
        else CreateContractOperation code params value salt args) ∧
  check_core_stmts env ctx [DefineStmt x ty op] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty op) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty op) st gas)
Proof
  Cases_on ‘catching’ >>
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def,
       core_operation_atoms_def, wf_core_operation_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  simp[Once eval_block_def, simple_stmt_def] >>
  irule core_flow_call_create >>
  fs[fresh_core_id_def, wf_core_operation_def, core_operation_atoms_def,
     core_flow_check_atoms_def, core_flow_operands_ready_def, combinTheory.o_DEF,
     listTheory.EVERY_MEM] >>
  qexists_tac ‘ghost’ >> simp[]
QED

Theorem core_flow_result_self_destruct:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty (SelfDestructOperation a)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (SelfDestructOperation a)) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (SelfDestructOperation a)) st gas)
Proof
  simp[check_core_stmts_def, wf_core_operation_def, core_flow_check_leaf_def,
       core_flow_define_def, core_operation_atoms_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  ‘core_flow_check_atoms env flow [a]’ by simp[core_flow_check_atoms_def] >>
  drule_all core_flow_address_atom >> strip_tac >>
  simp[Once eval_block_def, simple_stmt_def, self_destruct_stmt_def,
       core_flow_result_typed_def, abrupt_result_def, pairTheory.UNCURRY] >>
  Cases_on ‘st.frame.static_context’ >> simp[]
QED

Triviality core_flow_revert_data:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  wf_core_atom env ctx RevertDataType a ∧ core_flow_check_atoms env flow [a] ⇒
  ∃data. eval_atom st.scopes a = SOME (ScalarValue (BytesValue data))
Proof
  strip_tac >> drule_all core_flow_atom_ready >> strip_tac >>
  Cases_on ‘v’ >> gvs[core_runtime_value_type_def, value_has_type_def] >>
  rename1 ‘ScalarValue scalar’ >> Cases_on ‘scalar’ >> gvs[value_has_type_def]
QED

Triviality materialize_revert_data_typed:
  core_flow_state_typed env heap ctx outer flow ghost st ⇒
  case materialize_revert_data data st of
    INL (v,next) => ∃more.
      core_heap_typing_extends heap more ∧
      core_flow_state_typed env more ctx outer flow ghost next ∧
      core_runtime_value_type env more (SingleType (LocatedT MemoryLoc BytesT)) v ∧
      core_ready_value env more next.frame.self_address v
  | INR c => c = PanicCompletion 65
Proof
  strip_tac >>
  ‘located_type_ok env MemoryLoc BytesT’ by
    simp[located_type_ok_def, located_layout_ok_def, located_object_shape_def, memory_type_ok_def, byte_sequence_type_def,
         declared_type_ok_def, mapping_reachable_def, solidityASTTheory.valid_type_shape_def] >>
  simp[materialize_revert_data_def] >> Cases_on ‘data = []’ >> simp[]
  >- (qexists_tac ‘heap’ >>
      simp[core_runtime_value_type_def, value_has_type_def, core_ready_value_def,
           core_ready_reference_def, core_heap_reference_ready_def, byte_sequence_type_def]) >>
  ‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
  mp_tac (Q.INST [‘len’ |-> ‘LENGTH (data : word8 list)’, ‘bs’ |-> ‘data’] allocate_written_byte_array_typed) >>
  simp[] >> Cases_on ‘allocate_byte_array (LENGTH data) st’ >> gvs[]
  >- (rename1 ‘allocate_byte_array _ _ = INL allocated’ >> PairCases_on ‘allocated’ >>
      simp[] >> strip_tac >> drule allocate_byte_array_preserves_context >> strip_tac >>
      qabbrev_tac ‘more = heap with allocations := heap.allocations |+ ((allocated0,BytesT),LENGTH data)’ >>
      ‘core_heap_typing_extends heap more’ by
        (simp[Abbr ‘more’] >> irule core_heap_allocate_extends >> simp[] >> metis_tac[]) >>
      gvs[] >> qexists_tac ‘more’ >>
      simp[core_runtime_value_type_def, value_has_type_def, core_ready_value_def,
           core_ready_reference_def] >> conj_tac
      >- (irule core_flow_state_heap_extends >>
          conj_tac >- fs[] >>
          simp[memory_write_def, memory_touch_def] >> qexistsl_tac [‘heap’,‘st’] >> simp[]) >>
      simp[core_heap_reference_ready_def, byte_sequence_type_def, memory_allocation_type_def, core_heap_slot_type_def,
           Abbr ‘more’, finite_mapTheory.FLOOKUP_UPDATE])
QED

Theorem core_flow_result_materialize_revert_data:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty (MaterializeRevertDataOperation a)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (MaterializeRevertDataOperation a)) =
    SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (MaterializeRevertDataOperation a)) st gas)
Proof
  simp[check_core_stmts_def, wf_core_operation_def, core_flow_check_leaf_def,
       core_flow_define_def, core_operation_atoms_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  ‘core_flow_check_atoms env flow [a]’ by simp[core_flow_check_atoms_def] >>
  drule_all core_flow_revert_data >> strip_tac >>
  drule materialize_revert_data_typed >> disch_then (qspec_then ‘data’ mp_tac) >>
  simp[Once eval_block_def, simple_stmt_def] >>
  Cases_on ‘materialize_revert_data data st’ >> simp[]
  >- (rename1 ‘materialize_revert_data _ _ = INL result’ >> PairCases_on ‘result’ >>
      simp[core_flow_result_typed_def, normal_result_def, core_flow_exit_state_def, core_flow_normal_def] >>
      strip_tac >> qexistsl_tac [‘more’,‘ghost’] >> simp[] >> irule core_flow_state_define >>
      fs[fresh_core_id_def, core_flow_value_typed_def]) >>
  simp[core_flow_result_typed_def, abrupt_result_def]
QED

Triviality core_flow_low_level_result:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ fresh_core_id ctx x ⇒
  core_flow_result_typed env boundary heap ctx
    (bind_core_id x (call_result_type [BoolT; LocatedT MemoryLoc BytesT]) ctx) outer
    (core_flow_normal (SOME (core_flow_set_value x CoreReady flow)))
    (case materialize_revert_data data st of
       INL (v,next) => normal_result
         (define_binding x (call_result_type [BoolT; LocatedT MemoryLoc BytesT])
           (TupleValue [ScalarValue (BoolValue success); v]) next) gas
     | INR c => abrupt_result c st gas)
Proof
  strip_tac >> drule materialize_revert_data_typed >>
  disch_then (qspec_then ‘data’ mp_tac) >>
  Cases_on ‘materialize_revert_data data st’ >> simp[]
  >- (rename1 ‘materialize_revert_data _ _ = INL result’ >> PairCases_on ‘result’ >>
      simp[core_flow_result_typed_def, normal_result_def, core_flow_exit_state_def, core_flow_normal_def] >>
      strip_tac >> qexistsl_tac [‘more’,‘ghost’] >> simp[] >> irule core_flow_state_define >>
      fs[fresh_core_id_def, core_runtime_value_type_def, value_has_type_def, scalar_has_type_def,
         elementary_scalar_has_type_def, core_flow_value_typed_def, core_ready_value_def]) >>
  simp[core_flow_result_typed_def, abrupt_result_def]
QED

Triviality core_flow_callee_gas:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  wf_gas_atom env ctx g ∧ core_flow_check_atoms env flow (option_atoms g) ⇒
  ∃limit. callee_gas st.scopes g = SOME limit
Proof
  Cases_on ‘g’ >> simp[wf_gas_atom_def, option_atoms_def, callee_gas_def] >>
  strip_tac >> drule_all core_flow_uint256_atom >> strip_tac >> simp[]
QED

Triviality core_flow_low_level_operand:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ core_flow_check_atoms env flow [data] ∧
  (case data of ConstantAtom (BytesValue _) => T
    | _ => ∃loc. wf_core_atom env ctx (SingleType (LocatedT loc BytesT)) data) ⇒
  ∃d. eval_atom st.scopes data = SOME d ∧
    ((∃bs. d = ScalarValue (BytesValue bs)) ∨
     ∃loc ref. d = ReferenceValue ref ∧
      value_has_type env (SingleType (LocatedT loc BytesT)) (ReferenceValue ref) ∧
      core_ready_reference env heap st.frame.self_address ref)
Proof
  ‘∀a. (∃loc. wf_core_atom env ctx (SingleType (LocatedT loc BytesT)) a) ∨
       (∃bs. a = ConstantAtom (BytesValue bs)) ⇒
       core_flow_state_typed env heap ctx outer flow ghost st ∧
       core_flow_check_atoms env flow [a] ⇒
       ∃d. eval_atom st.scopes a = SOME d ∧
         ((∃bs. d = ScalarValue (BytesValue bs)) ∨
          ∃loc ref. d = ReferenceValue ref ∧
            value_has_type env (SingleType (LocatedT loc BytesT)) (ReferenceValue ref) ∧
            core_ready_reference env heap st.frame.self_address ref)’ by
    (rpt gen_tac >> strip_tac >> gvs[eval_atom_def] >> strip_tac >>
     drule_all core_flow_atom_ready >> strip_tac >>
     Cases_on ‘v’ >> gvs[core_runtime_value_type_def, value_has_type_def, core_ready_value_def]
     >- (Cases_on ‘s’ >> gvs[scalar_has_type_def, elementary_scalar_has_type_def]) >>
     metis_tac[]) >>
  strip_tac >> first_x_assum irule >> simp[] >>
  Cases_on ‘data’ >> gvs[]
  >- metis_tac[] >>
  rename1 ‘ConstantAtom scalar’ >> Cases_on ‘scalar’ >> gvs[] >> metis_tac[]
QED

Theorem core_flow_result_low_level_call:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  boundary "call outside the model" ∧ boundary "missing call outcome" ∧
  boundary "inconsistent static call outcome" ∧
  boundary "unsupported: a stored sequence of 2^64 or more elements encoded to memory" ∧
  check_core_stmts env ctx [DefineStmt x ty (LowLevelCallOperation kind target value g data)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow
    (DefineStmt x ty (LowLevelCallOperation kind target value g data)) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (LowLevelCallOperation kind target value g data)) st gas)
Proof
  ‘∀P. (∃loc. P loc) ⇔ P MemoryLoc ∨ P CalldataLoc ∨ P StorageLoc’ by
    (gen_tac >> eq_tac >> strip_tac
     >- (Cases_on ‘loc’ >> simp[])
     >- (qexists_tac ‘MemoryLoc’ >> simp[])
     >- (qexists_tac ‘CalldataLoc’ >> simp[]) >>
     qexists_tac ‘StorageLoc’ >> simp[]) >>
  ‘∀data. (case data of ConstantAtom (BytesValue _) => T
       | _ => wf_core_atom env ctx (SingleType (LocatedT MemoryLoc BytesT)) data ∨
              wf_core_atom env ctx (SingleType (LocatedT CalldataLoc BytesT)) data ∨
              wf_core_atom env ctx (SingleType (LocatedT StorageLoc BytesT)) data) ⇔
     (case data of ConstantAtom (BytesValue _) => T
       | _ => ∃loc. wf_core_atom env ctx (SingleType (LocatedT loc BytesT)) data)’ by
    (gen_tac >> first_x_assum (qspec_then
      ‘λloc. wf_core_atom env ctx (SingleType (LocatedT loc BytesT)) data’
      (assume_tac o BETA_RULE)) >> simp[]) >>
  qpat_x_assum ‘∀P. (∃loc. P loc) ⇔ _’ kall_tac >>
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def,
       core_operation_atoms_def, AllCaseEqs()] >>
  strip_tac >> gvs[wf_core_operation_def] >>
  ‘core_flow_check_atoms env flow [target] ∧ core_flow_check_atoms env flow [value] ∧
   core_flow_check_atoms env flow [data] ∧ core_flow_check_atoms env flow (option_atoms g)’ by
    fs[core_flow_check_atoms_def, core_flow_operands_ready_def, listTheory.EVERY_MEM] >>
  drule_all core_flow_uint256_atom >> strip_tac >>
  drule_all core_flow_address_atom >> strip_tac >>
  drule_all core_flow_callee_gas >> strip_tac >>
  drule_all core_flow_low_level_operand >>
  disch_then (qx_choose_then ‘d’ (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  ‘kind ≠ ExternalCall ⇒ i = 0’ by (strip_tac >> gvs[eval_atom_def]) >>
  simp[Once eval_block_def, simple_stmt_def, call_low_level_def] >>
  mp_tac (Q.INST [‘value’ |-> ‘i’] core_flow_low_level_data) >> simp[] >>
  Cases_on ‘low_level_call_data kind i d st’ >> simp[]
  >- (rename1 ‘low_level_call_data _ _ _ _ = INL payload’ >> PairCases_on ‘payload’ >>
      simp[LET_THM] >> strip_tac >>
      Cases_on ‘(kind = ExternalStaticCall ∨ st.frame.static_context) ∧ i ≠ 0’ >> simp[]
      >- (‘kind = ExternalCall’ by metis_tac[] >> simp[core_flow_result_typed_def, abrupt_result_def]) >>
      Cases_on ‘select_source_call kind callee payload0 (Num i) limit payload1.frame payload1.world
                 payload1.call_outcomes payload1.call_trace’
      >- (rename1 ‘select_source_call _ _ _ _ _ _ _ _ _ = INL received’ >>
          PairCases_on ‘received’ >> simp[LET_THM] >>
          irule (SIMP_RULE (srw_ss()) [] core_flow_low_level_result) >>
          simp[] >> qexists_tac ‘ghost’ >> simp[]) >>
      simp[core_flow_result_typed_def, abrupt_result_def] >>
      drule select_source_call_invalid >> metis_tac[]) >>
  Cases_on ‘y’ >> simp[core_flow_result_typed_def, abrupt_result_def]
QED

Triviality core_flow_decoded_values_ready:
  ∀tys values.
    EVERY (abi_type_ok env) tys ∧
    LIST_REL (materialized_abi_argument env limit heap) tys values ⇒
    LIST_REL (value_has_type env) (MAP SingleType tys) values ∧
    core_ready_values env heap self values
Proof
  Induct >> Cases_on ‘values’ >> simp[Once core_ready_value_def] >>
  rpt strip_tac >> fs[materialized_abi_argument_def] >>
  metis_tac[materialized_abi_argument_ready, materialized_abi_argument_def]
QED

Theorem core_flow_result_abi_decode:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  boundary "unsupported: reserved or out-of-range memory" ∧
  check_core_stmts env ctx [DefineStmt x ty (AbiDecodeOperation tys a)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (AbiDecodeOperation tys a)) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (AbiDecodeOperation tys a)) st gas)
Proof
  ‘∀ty. wf_core_operation env ctx ty (AbiDecodeOperation tys a) ⇔
     EVERY (decoded_type_ok env) tys ∧ ty = call_result_type tys ∧
     ∃loc. loc ≠ StorageLoc ∧ wf_core_atom env ctx (SingleType (LocatedT loc BytesT)) a’ by
    (simp[wf_core_operation_def] >> gen_tac >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >>
     eq_tac >> strip_tac
     >- (qexists_tac ‘MemoryLoc’ >> simp[])
     >- (qexists_tac ‘CalldataLoc’ >> simp[]) >>
     Cases_on ‘loc’ >> gvs[]) >>
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def,
       core_operation_atoms_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  ‘core_flow_check_atoms env flow [a]’ by simp[core_flow_check_atoms_def] >>
  drule_all core_flow_atom_ready >> strip_tac >>
  ‘∃ref. v = ReferenceValue ref’ by
    (Cases_on ‘v’ >>
     gvs[core_runtime_value_type_def, value_has_type_def, scalar_has_type_def, elementary_scalar_has_type_def]) >>
  pop_assum strip_assume_tac >> gvs[core_runtime_value_type_def, core_ready_value_def] >>
  rename1 ‘eval_atom st.scopes a = SOME (ReferenceValue ref)’ >>
  drule_all core_flow_decode_source >> strip_tac >>
  simp[Once eval_block_def, simple_stmt_def, LET_THM] >>
  IF_CASES_TAC >- simp[core_flow_result_typed_def, abrupt_result_def] >>
  rename1 ‘decode_source st ref = INL (bs,len,initial)’ >>
  qabbrev_tac ‘free = FST (memory_load 64 initial)’ >>
  qabbrev_tac ‘bound = decode_bound ref free len’ >>
  ‘96 ≤ free ∧ initial.band.base + initial.band.reserve ≤ free’ by
    (fs[Abbr ‘free’, core_flow_state_typed_def, core_heap_typed_def, core_heap_header_def] >>
     decide_tac) >>
  ‘EVERY (abi_type_ok env) tys’ by
    fs[listTheory.EVERY_MEM, decoded_type_ok_def] >>
  ‘case decode_input env tys bs len bound 0 free initial.band of
      INL (vs,_) => LIST_REL (decoded_argument_typed env len) tys vs
    | INR c => c = RevertCompletion [] ∨ c = PanicCompletion 65 ∨
      c = InvalidCompletion "unsupported: reserved or out-of-range memory"’ by
    (mp_tac (Q.INST [‘input_base’ |-> ‘0’, ‘input_size’ |-> ‘len’,
                     ‘reserved’ |-> ‘(initial : source_state).band’] decode_input_typed) >>
     simp[]) >>
  Cases_on ‘decode_input env tys bs len bound 0 free initial.band’ >>
  gvs[]
  >- (rename1 ‘decode_input _ _ _ _ _ _ _ _ = INL input’ >> PairCases_on ‘input’ >> gvs[] >>
      drule decode_input_reach >> strip_tac >>
      ‘¬(bound < input1)’ by decide_tac >> simp[] >>
      qabbrev_tac ‘read_st = decode_reads ref input1 initial’ >>
      ‘core_flow_state_typed env heap ctx outer flow ghost read_st ∧ read_st.band = st.band’ by
        (fs[Abbr ‘read_st’] >> metis_tac[]) >>
      ‘core_heap_typed env heap read_st’ by fs[core_flow_state_typed_def] >>
      drule_all materialize_abi_arguments_progress >>
      Cases_on ‘materialize_arguments env tys input0 read_st’ >> simp[]
      >- (rename1 ‘materialize_arguments _ _ _ _ = INL output’ >> PairCases_on ‘output’ >>
          simp[] >> strip_tac >>
          drule materialize_arguments_preserves_context >> strip_tac >>
          drule_all core_flow_decoded_values_ready >> strip_tac >>
          qabbrev_tac ‘returned = normal_result output1 gas with completion := ReturnCompletion output0’ >>
          ‘normal_result (define_binding x (call_result_type tys) (pack_results output0) output1) gas =
           bind_call_result x (call_result_type tys) returned’ by
            simp[Abbr ‘returned’, normal_result_def, bind_call_result_def] >>
          pop_assum SUBST1_TAC >> irule core_flow_bind_invocation >>
          simp[core_flow_invocation_typed_def, Abbr ‘returned’, normal_result_def] >>
          metis_tac[]) >>
      strip_tac >> gvs[band_fail_def, core_flow_result_typed_def, abrupt_result_def] >>
      IF_CASES_TAC >> simp[]) >>
  ‘¬decode_reads_band st.band ref (LENGTH bs)’ by metis_tac[arithmeticTheory.LESS_EQ_REFL] >>
  gvs[core_flow_result_typed_def, abrupt_result_def]
QED

Triviality core_flow_invocation_return:
  core_heap_typing_extends heap more ∧ core_heap_typed env more r.state ∧
  r.state.frame.self_address = st.frame.self_address ∧
  LIST_REL (value_has_type env) (MAP SingleType (MAP SND p.return_bindings)) vs ∧
  core_ready_values env more r.state.frame.self_address vs ∧ procedure_completion p r = ReturnCompletion vs ⇒
  core_flow_invocation_typed env boundary heap (MAP SND p.return_bindings) st (call_finish p st r)
Proof
  simp[core_flow_invocation_typed_def, call_finish_def, abrupt_result_def, completion_memory_def,
       restore_caller_def] >> strip_tac >> qexists_tac ‘more’ >>
  qpat_assum ‘r.state.frame.self_address = st.frame.self_address’ (SUBST1_TAC o GSYM) >> simp[]
QED

Theorem core_flow_invocation_finish:
  wf_core_procedure env p ∧ core_procedure_flow env creation p ∧
  check_core_stmts env (procedure_check_context p) p.body = SOME next ∧
  check_core_flow env creation (procedure_check_context p)
    (core_procedure_initial_flow p) p.body = SOME exits ∧
  core_flow_result_typed env boundary heap (procedure_check_context p) next [] exits r ∧
  r.state.frame.self_address = st.frame.self_address ⇒
  core_flow_invocation_typed env boundary heap (MAP SND p.return_bindings) st (call_finish p st r)
Proof
  strip_tac >> Cases_on ‘r.completion’ >>
  gvs[core_flow_result_typed_def, procedure_check_context_def]
  >- (qpat_x_assum ‘core_flow_exit_state _ _ _ _ _ _’
        (strip_assume_tac o PURE_REWRITE_RULE [core_flow_exit_state_def]) >>
      drule_all (SIMP_RULE (srw_ss()) [procedure_check_context_def] core_flow_procedure_fallthrough) >> strip_tac >>
      irule core_flow_invocation_return >> fs[core_flow_state_typed_def] >>
      qexists_tac ‘more’ >>
      qpat_assum ‘r.state.frame.self_address = st.frame.self_address’ (SUBST1_TAC o GSYM) >> simp[])
  >- (irule core_flow_invocation_return >> simp[procedure_completion_def] >>
      qexists_tac ‘more’ >>
      qpat_assum ‘r.state.frame.self_address = st.frame.self_address’ (SUBST1_TAC o GSYM) >> simp[]) >>
  simp[core_flow_invocation_typed_def, call_finish_def, procedure_completion_def, abrupt_result_def]
QED

Theorem core_flow_invoke:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  wf_core_procedure env p ∧ core_procedure_flow env creation p ∧ lookup_procedure env f = SOME p ∧
  core_heap_typed env heap st ∧ core_execution_context_typed env creation reserve st ∧
  LIST_REL (value_has_type env) (MAP SingleType (MAP SND p.parameters)) args ∧
  core_ready_values env heap st.frame.self_address args ∧
  (∀scope next exits.
     n ≠ 0 ∧ entry_scope env p args = SOME scope ∧
     check_core_stmts env (procedure_check_context p) p.body = SOME next ∧
     check_core_flow env creation (procedure_check_context p)
       (core_procedure_initial_flow p) p.body = SOME exits ∧
     core_flow_state_typed env heap (procedure_check_context p) []
       (core_procedure_initial_flow p) ghost (enter_procedure st scope) ⇒
     core_flow_result_typed env boundary heap (procedure_check_context p) next [] exits
       (eval_block (n - 1) env p.body (enter_procedure st scope) gas) ∧
     core_execution_context_preserved env creation reserve st
       (eval_block (n - 1) env p.body (enter_procedure st scope) gas)) ⇒
  core_flow_invocation_typed env boundary heap (MAP SND p.return_bindings) st
    (invoke_source n env f args st gas) ∧
  core_execution_context_preserved env creation reserve st (invoke_source n env f args st gas)
Proof
  strip_tac >> simp[invoke_source_unfold] >> Cases_on ‘n = 0’
  >- (simp[core_execution_context_abrupt] >> simp[core_flow_invocation_typed_def, abrupt_result_def]) >>
  simp[] >>
  drule_all core_flow_procedure_entry >> disch_then (qspec_then ‘ghost’ strip_assume_tac) >>
  ‘∃next. check_core_stmts env (procedure_check_context p) p.body = SOME next’ by
    fs[wf_core_procedure_def, wf_core_stmts_def, optionTheory.IS_SOME_EXISTS] >>
  ‘∃exits. check_core_flow env creation (procedure_check_context p)
     (core_procedure_initial_flow p) p.body = SOME exits’ by
    (Cases_on ‘check_core_flow env creation (procedure_check_context p)
       (core_procedure_initial_flow p) p.body’ >> fs[core_procedure_flow_def]) >>
  qpat_x_assum ‘∀scope next exits. _’ (qspecl_then [‘scope’,‘next’,‘exits’] mp_tac) >>
  simp[] >> strip_tac >> simp[core_execution_context_call_finish] >>
  irule core_flow_invocation_finish >> simp[] >> conj_tac
  >- (drule core_execution_context_frame >> simp[]) >>
  qexistsl_tac [‘creation’,‘exits’] >> simp[]
QED

Theorem core_flow_result_direct_call:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty (InternalCallOperation f atoms)] = SOME next ∧
  check_core_flow_stmt env creation ctx flow (DefineStmt x ty (InternalCallOperation f atoms)) = SOME exits ∧
  (∀p args.
    lookup_procedure env f = SOME p ∧ eval_atoms st.scopes atoms = SOME args ∧
    LIST_REL (value_has_type env) (MAP SingleType (MAP SND p.parameters)) args ∧
    core_ready_values env heap st.frame.self_address args ⇒
    core_flow_invocation_typed env boundary heap (MAP SND p.return_bindings) st
      (invoke_source n env f args st gas) ∧
    core_execution_context_preserved env creation reserve st (invoke_source n env f args st gas)) ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (InternalCallOperation f atoms)) st gas) ∧
  core_execution_context_preserved env creation reserve st
    (eval_stmt n env (DefineStmt x ty (InternalCallOperation f atoms)) st gas)
Proof
  simp[Once check_core_flow_def] >> strip_tac >>
  drule_all core_flow_internal_call_args >> strip_tac >>
  simp[cj 3 eval_block_def] >> reverse conj_tac
  >- metis_tac[core_execution_context_bind_call] >>
  irule core_flow_bind_invocation >> simp[] >> metis_tac[]
QED

Theorem core_flow_result_indirect_call:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ creation = IS_NONE st.immutables ∧
  core_execution_context_typed env creation reserve st ∧
  check_core_stmts env ctx [DefineStmt x ty (FunctionValueCallOperation a atoms)] = SOME next ∧
  check_core_flow_stmt env creation ctx flow (DefineStmt x ty (FunctionValueCallOperation a atoms)) = SOME exits ∧
  (∀f p args.
    MEM f (core_operation_callees env creation ctx (FunctionValueCallOperation a atoms)) ∧
    eval_atom st.scopes a = SOME (ScalarValue (InternalFunctionValue (INL f))) ∧
    eval_atoms st.scopes atoms = SOME args ∧ (creation ⇒ MEM f env.creation_function_ids) ∧
    lookup_procedure env f = SOME p ∧
    LIST_REL (value_has_type env) (MAP SingleType (MAP SND p.parameters)) args ∧
    core_ready_values env heap st.frame.self_address args ⇒
    core_flow_invocation_typed env boundary heap (MAP SND p.return_bindings) st
      (invoke_source n env f args st gas) ∧
    core_execution_context_preserved env creation reserve st (invoke_source n env f args st gas)) ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (FunctionValueCallOperation a atoms)) st gas) ∧
  core_execution_context_preserved env creation reserve st
    (eval_stmt n env (DefineStmt x ty (FunctionValueCallOperation a atoms)) st gas)
Proof
  simp[Once check_core_flow_def] >> strip_tac >>
  drule_all core_flow_function_call_args >> strip_tac >>
  Cases_on ‘choice’ >> simp[cj 4 eval_block_def, core_execution_context_abrupt]
  >- (rename1 ‘eval_atom _ _ = SOME (ScalarValue (InternalFunctionValue (INL f)))’ >>
      Cases_on ‘st.immutables = NONE ∧ ¬MEM f env.creation_function_ids’ >> simp[]
      >- (gvs[] >> simp[core_execution_context_abrupt] >> simp[core_flow_result_typed_def, abrupt_result_def]) >>
      qpat_x_assum ‘∀id. INL f = INL id ⇒ _’ (qspec_then ‘f’ mp_tac) >> simp[] >> strip_tac >>
      ‘MEM f (core_operation_callees env creation ctx (FunctionValueCallOperation a atoms))’ by
        (gvs[] >> irule core_operation_callees_indirect >> simp[] >> metis_tac[]) >>
      reverse conj_tac
      >- (gvs[] >> metis_tac[core_execution_context_bind_call]) >>
      irule core_flow_bind_invocation >> gvs[] >> metis_tac[]) >>
  gvs[] >> simp[core_execution_context_abrupt] >> simp[core_flow_result_typed_def, abrupt_result_def]
QED

Triviality core_flow_call_data:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  p = FST (memory_load 64 st) ∧ p + LENGTH selector + LENGTH data < 2 ** 256 ⇒
  core_flow_state_typed env heap ctx outer flow ghost
    (memory_write (p + LENGTH selector + LENGTH data) spill
      (write_call_data p selector data st)) ∧
  FST (memory_load 64 (memory_write (p + LENGTH selector + LENGTH data) spill
    (write_call_data p selector data st))) = p ∧
  (memory_write (p + LENGTH selector + LENGTH data) spill
    (write_call_data p selector data st)).band.base = st.band.base ∧
  (memory_write (p + LENGTH selector + LENGTH data) spill
    (write_call_data p selector data st)).band.reserve = st.band.reserve
Proof
  ‘∀old a bs. core_flow_state_typed env heap ctx outer flow ghost old ∧
     FST (memory_load 64 old) ≤ a ∧ a < 2 ** 256 ⇒
     core_flow_state_typed env heap ctx outer flow ghost (memory_write a bs old) ∧
     FST (memory_load 64 (memory_write a bs old)) = FST (memory_load 64 old) ∧
     (memory_write a bs old).band.base = old.band.base ∧
     (memory_write a bs old).band.reserve = old.band.reserve’ by
    (rpt strip_tac >> ‘core_heap_typed env heap old’ by fs[core_flow_state_typed_def] >>
     drule_all core_heap_write_above_free >> disch_then (qspec_then ‘bs’ strip_assume_tac) >>
     simp[memory_write_band_fields] >> irule core_flow_write_above_free >> simp[]) >>
  strip_tac >>
  ‘p < 2 ** 256 ∧ p + LENGTH selector < 2 ** 256’ by decide_tac >>
  qabbrev_tac ‘prefix = if selector = [] then st
       else memory_write p (selector ++ REPLICATE 28 0w) st’ >>
  ‘core_flow_state_typed env heap ctx outer flow ghost prefix ∧
   FST (memory_load 64 prefix) = p ∧ prefix.band.base = st.band.base ∧ prefix.band.reserve = st.band.reserve’ by
    (simp[Abbr ‘prefix’] >> IF_CASES_TAC >> simp[] >> metis_tac[arithmeticTheory.LESS_EQ_REFL]) >>
  ‘core_flow_state_typed env heap ctx outer flow ghost (write_call_data p selector data st) ∧
   FST (memory_load 64 (write_call_data p selector data st)) = p ∧
   (write_call_data p selector data st).band.base = st.band.base ∧
   (write_call_data p selector data st).band.reserve = st.band.reserve’ by
    (simp[write_call_data_def] >>
     qpat_x_assum ‘Abbrev (prefix = _)’ (SUBST1_TAC o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     first_x_assum (qspecl_then [‘prefix’,‘p + LENGTH selector’,‘data’] mp_tac) >> simp[]) >>
  first_x_assum (qspecl_then [‘write_call_data p selector data st’,
       ‘p + LENGTH selector + LENGTH data’,‘spill’] mp_tac) >> simp[]
QED

Triviality core_flow_call_output:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  p = FST (memory_load 64 st) ⇒
  core_flow_state_typed env heap ctx outer flow ghost (call_output p out data st) ∧
  FST (memory_load 64 (call_output p out data st)) = p ∧
  (call_output p out data st).band.base = st.band.base ∧
  (call_output p out data st).band.reserve = st.band.reserve
Proof
  strip_tac >>
  ‘core_heap_header st’ by fs[core_flow_state_typed_def, core_heap_typed_def] >>
  ‘p < 2 ** 256’ by (fs[core_heap_header_def] >> decide_tac) >>
  simp[call_output_def] >>
  qabbrev_tac ‘touched = memory_touch (FST (memory_load 64 st)) out st’ >>
  ‘core_flow_state_typed env heap ctx outer flow ghost touched ∧
   FST (memory_load 64 touched) = p ∧ touched.band.base = st.band.base ∧ touched.band.reserve = st.band.reserve’ by
    (simp[Abbr ‘touched’, core_flow_state_memory_touch, memory_load_touch] >>
     rw[memory_touch_def]) >>
  ‘core_heap_typed env heap touched’ by fs[core_flow_state_typed_def] >>
  mp_tac (Q.INST [‘a’ |-> ‘p’, ‘bs’ |-> ‘TAKE out data’, ‘st’ |-> ‘touched’]
    core_heap_write_above_free) >> simp[memory_write_band_fields] >> strip_tac >>
  irule core_flow_write_above_free >> fs[]
QED

Triviality core_flow_finalize_allocation:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  p = FST (memory_load 64 st) ⇒
  case finalize_allocation p bytes_needed st of
    INR c => c = PanicCompletion 65
  | INL next =>
      core_flow_state_typed env heap ctx outer flow ghost next ∧ next.band = st.band
Proof
  strip_tac >>
  ‘core_heap_typed env heap st ∧ core_heap_header st’ by
    fs[core_flow_state_typed_def, core_heap_typed_def] >>
  drule_all finalize_allocation_heap_header >>
  disch_then (qspec_then ‘bytes_needed’ strip_assume_tac) >> simp[] >>
  ‘∃q. st' = memory_store 64 q st’ by
    (qpat_x_assum ‘finalize_allocation _ _ _ = INL st'’ mp_tac >>
     simp[finalize_allocation_def, LET_THM] >> strip_tac >> metis_tac[]) >>
  ‘st'.band = st.band ∧ st.memory_size ≤ st'.memory_size’ by
    (simp[memory_store_def, memory_write_def, memory_touch_def,
          solidityScalarTheory.num_to_bytes_length, yulEvaluatorTheory.touched_size_def,
          yulEvaluatorTheory.band_overlaps_def, yulEvaluatorTheory.yul_memory_in_bounds_def] >>
     fs[core_heap_header_def] >> decide_tac) >>
  qpat_x_assum ‘st' = memory_store 64 q st’ SUBST_ALL_TAC >>
  simp[] >> irule core_flow_state_heap_extends >>
  conj_tac
  >- (irule core_heap_preserved_by_words >> fs[] >> qexists_tac ‘st’ >> fs[] >>
      rpt strip_tac >> fs[] >> irule memory_load_store_disjoint >>
      ‘a < 2 ** 256 ∧ 96 ≤ a’ by (fs[core_heap_header_def] >> decide_tac) >>
      simp[arithmeticTheory.LESS_MOD]) >>
  qexistsl_tac [‘heap’,‘st’] >> simp[memory_store_def, memory_write_def, memory_touch_def]
QED

Triviality external_return_abi_type:
  call_return_ok env kind ty ⇒ core_binding_type env ty ∧ abi_type_ok env (external_abi_type ty)
Proof
  Cases_on ‘ty’ >>
  simp[call_return_ok_def, decoded_type_ok_def, abi_type_ok_def, external_abi_type_def,
       core_binding_type_def, abi_scalar_type_def, core_scalar_type_def,
       is_stored_scalar_type_def] >>
  TRY (rename1 ‘LocatedT loc item’ >> Cases_on ‘loc’) >>
  simp[call_return_ok_def, decoded_type_ok_def, abi_type_ok_def, external_abi_type_def,
       abi_scalar_type_def, core_scalar_type_def, is_stored_scalar_type_def,
       solidityASTTheory.is_value_type_def, declared_type_ok_def, function_type_ok_def, solidityASTTheory.valid_type_shape_def,
       solidityASTTheory.valid_int_width_def]
QED

Triviality core_flow_call_return_values:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  EVERY (call_return_ok env kind) rets ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  p = FST (memory_load 64 st) ∧
  boundary "unsupported: reserved or out-of-range memory" ⇒
  case finalize_allocation p bytes_needed st of
    INR c => c = PanicCompletion 65
  | INL allocated =>
      case decode_arguments env (MAP external_abi_type rets)
          (FST (memory_read p bytes_needed allocated)) 0 (FST (memory_load 64 allocated)) allocated.band of
        INR c => c = RevertCompletion [] ∨ c = PanicCompletion 65 ∨
          (∃reason. c = InvalidCompletion reason ∧ boundary reason)
      | INL decoded =>
          case materialize_arguments env rets decoded allocated of
            INR c => c = PanicCompletion 65 ∨ (∃reason. c = InvalidCompletion reason ∧ boundary reason)
          | INL (values,next) =>
              ∃more. core_heap_typing_extends heap more ∧
                core_flow_state_typed env more ctx outer flow ghost next ∧
                LIST_REL (value_has_type env) (MAP SingleType rets) values ∧
                core_ready_values env more next.frame.self_address values
Proof
  strip_tac >> qpat_x_assum ‘p = _’ SUBST_ALL_TAC >>
  mp_tac (Q.INST [‘p’ |-> ‘FST (memory_load 64 st)’] core_flow_finalize_allocation) >>
  Cases_on ‘finalize_allocation (FST (memory_load 64 st)) bytes_needed st’ >> simp[] >> strip_tac >>
  rename1 ‘finalize_allocation _ _ _ = INL allocated’ >>
  ‘EVERY (core_binding_type env) rets ∧ EVERY (abi_type_ok env o external_abi_type) rets’ by
    (fs[listTheory.EVERY_MEM, combinTheory.o_DEF, external_return_abi_type] >> metis_tac[external_return_abi_type]) >>
  ‘core_heap_typed env heap allocated ∧ core_heap_header allocated’ by
    fs[core_flow_state_typed_def, core_heap_typed_def] >>
  ‘96 ≤ FST (memory_load 64 allocated) ∧
    allocated.band.base + allocated.band.reserve ≤ FST (memory_load 64 allocated)’ by
    (fs[core_heap_header_def] >> decide_tac) >>
  qabbrev_tac ‘data = FST (memory_read (FST (memory_load 64 st)) bytes_needed allocated)’ >>
  mp_tac (Q.INST [‘tys’ |-> ‘MAP external_abi_type rets’, ‘bs’ |-> ‘data’,
        ‘input_base’ |-> ‘0’, ‘free’ |-> ‘FST (memory_load 64 allocated)’,
        ‘reserved’ |-> ‘allocated.band’] decode_arguments_typed) >>
  simp[] >>
  Cases_on ‘decode_arguments env (MAP external_abi_type rets) data 0
              (FST (memory_load 64 allocated)) st.band’ >> simp[listTheory.EVERY_MAP, GSYM combinTheory.o_DEF]
  >| [ALL_TAC, strip_tac >> gvs[]] >>
  rename1 ‘decode_arguments _ _ _ _ _ _ = INL decoded’ >> strip_tac >>
  drule_all materialize_entry_arguments_progress >>
  Cases_on ‘materialize_arguments env rets decoded allocated’ >> simp[]
  >- (rename1 ‘materialize_arguments _ _ _ _ = INL result’ >>
      PairCases_on ‘result’ >> simp[] >> strip_tac >>
      drule materialize_arguments_preserves_context >> strip_tac >>
      qexists_tac ‘more’ >> simp[] >> irule core_flow_state_heap_extends >>
      simp[] >> qexistsl_tac [‘heap’,‘allocated’] >> simp[]) >>
  simp[band_fail_def] >> strip_tac >> gvs[]
QED

Triviality core_flow_call_external:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  boundary "call outside the model" ∧ boundary "missing call outcome" ∧
  boundary "inconsistent static call outcome" ∧
  boundary "unsupported: reserved or out-of-range memory" ∧
  (∀reason. storage_abi_boundary reason ⇒ boundary reason) ∧
  abi_arguments_fit env 32 params ∧ wf_external_call env ctx kind sel params rets target value g args ∧
  core_flow_check_atoms env flow (sel :: target :: value :: (option_atoms g ++ args)) ∧
  (∀more next values.
      core_heap_typing_extends heap more ∧
      core_flow_state_typed env more ctx outer flow ghost next ∧
      LIST_REL (value_has_type env) (MAP SingleType rets) values ∧
      core_ready_values env more next.frame.self_address values ⇒
      core_flow_result_typed env boundary heap ctx (bind_core_id x ty ctx) outer exits
        (normal_result (define_binding x ty
          (if catching then TupleValue (ScalarValue (BoolValue T) :: values ++
                                      [ScalarValue (BytesValue [])]) else pack_results values) next) gas)) ∧
  (∀next data. catching ∧ core_flow_state_typed env heap ctx outer flow ghost next ⇒
     case default_call_results env rets of
       NONE => F
     | SOME defaults =>
         core_flow_result_typed env boundary heap ctx (bind_core_id x ty ctx) outer exits
           (normal_result (define_binding x ty
             (TupleValue (ScalarValue (BoolValue F) :: defaults ++
                          [ScalarValue (BytesValue data)])) next) gas)) ⇒
  core_flow_result_typed env boundary heap ctx (bind_core_id x ty ctx) outer exits
    (call_external_mode catching env x ty kind sel params rets target value g args st gas)
Proof
  strip_tac >> fs[wf_external_call_def] >>
  ‘core_flow_check_atoms env flow [sel] ∧ core_flow_check_atoms env flow [target] ∧
   core_flow_check_atoms env flow [value] ∧ core_flow_check_atoms env flow (option_atoms g) ∧
   core_flow_check_atoms env flow args’ by
    fs[core_flow_check_atoms_def, core_flow_operands_ready_def, listTheory.EVERY_MEM] >>
  drule_all core_flow_fixed_bytes_atom >> strip_tac >>
  drule_all core_flow_uint256_atom >> strip_tac >>
  drule_all core_flow_address_atom >> strip_tac >>
  drule_all core_flow_callee_gas >> strip_tac >>
  drule_all core_flow_abi_atoms_sized >> strip_tac >>
  ‘kind ≠ ExternalCall ⇒ i = 0’ by (strip_tac >> gvs[eval_atom_def]) >>
  simp[call_external_mode_def, pairTheory.ELIM_UNCURRY] >>
  Cases_on ‘rets = [] ∧ (lookup_account callee st.world.accounts).code = []’ >>
  simp[core_flow_result_typed_def, abrupt_result_def] >>
  Cases_on ‘encoded_runtime_values env (SND (memory_load 64 st)) params vs’ >>
  rename1 ‘encoded_runtime_values _ _ _ _ = (encoded,mid)’ >>
  drule_all core_flow_encoded_arguments >> strip_tac >>
  Cases_on ‘encoded’
  >- suspend "encoded" >>
  rename1 ‘encoded_runtime_values _ _ _ _ = (INR err,mid)’ >> PairCases_on ‘err’ >>
  drule solidityBandPropsTheory.encoded_runtime_values_abi_outcome >>
  Cases_on ‘err0’ >>
  gvs[core_flow_result_typed_def, abrupt_result_def,
      solidityBandPropsTheory.abi_completion_def, solidityBandPropsTheory.supported_completion_def,
      solidityABITheory.abi_read_failure_def] >>
  metis_tac[]
QED

Resume core_flow_call_external[encoded]:
  rename1 ‘encoded_runtime_values _ _ _ _ = (INL encoded,mid)’ >> PairCases_on ‘encoded’ >>
  gvs[LET_THM] >>
  qabbrev_tac ‘p = FST (memory_load 64 st)’ >>
  qabbrev_tac ‘written = memory_write (p + (LENGTH encoded0 + 4)) encoded1
                 (write_call_data p bs encoded0 mid)’ >>
  ‘p < 2 ** 64 ∧ p + LENGTH bs + LENGTH encoded0 < 2 ** 256’ by
    (fs[Abbr ‘p’, abi_arguments_fit_def, core_flow_state_typed_def,
        core_heap_typed_def, core_heap_header_def] >> decide_tac) >>
  ‘core_flow_state_typed env heap ctx outer flow ghost written ∧
    FST (memory_load 64 written) = p ∧ written.band.base = st.band.base ∧ written.band.reserve = st.band.reserve’ by
    (mp_tac (Q.INST [‘st’ |-> ‘mid’, ‘selector’ |-> ‘bs’, ‘data’ |-> ‘encoded0’,
           ‘spill’ |-> ‘encoded1’] core_flow_call_data) >> fs[Abbr ‘written’, Abbr ‘p’]) >>
  Cases_on ‘(kind = ExternalStaticCall ∨ st.frame.static_context) ∧ i ≠ 0’ >> simp[]
  >- (‘kind = ExternalCall’ by metis_tac[] >> simp[core_flow_result_typed_def, abrupt_result_def]) >>
  Cases_on ‘select_source_call kind callee (bs ++ encoded0) (Num i) limit written.frame
               written.world written.call_outcomes written.call_trace’
  >- suspend "received" >>
  gvs[core_flow_result_typed_def, abrupt_result_def] >>
  drule select_source_call_invalid >> metis_tac[]
QED

Resume core_flow_call_external[received]:
  rename1 ‘select_source_call _ _ _ _ _ _ _ _ _ = INL received’ >>
  PairCases_on ‘received’ >> simp[LET_THM] >>
  qabbrev_tac ‘dynamic = EXISTS contractABI$is_dynamic
       (abi_types env (LENGTH env.type_declarations) (MAP external_abi_type rets))’ >>
  qabbrev_tac ‘out = if dynamic then 0 else contractABI$head_lengths
       (abi_types env (LENGTH env.type_declarations) (MAP external_abi_type rets)) 0’ >>
  qabbrev_tac ‘answered = written with <| return_data := SOME received0.call_return;
                     call_outcomes := received1; call_trace := received2 |>’ >>
  qabbrev_tac ‘output = call_output p out received0.call_return answered’ >>
  ‘core_flow_state_typed env heap ctx outer flow ghost answered ∧
   FST (memory_load 64 answered) = p’ by
    fs[Abbr ‘answered’, memory_load_def, memory_read_def] >>
  ‘core_flow_state_typed env heap ctx outer flow ghost output ∧
    FST (memory_load 64 output) = p ∧ output.band.base = st.band.base ∧ output.band.reserve = st.band.reserve’ by
    (mp_tac (Q.INST [‘st’ |-> ‘answered’, ‘out’ |-> ‘out’, ‘data’ |-> ‘received0.call_return’]
       core_flow_call_output) >> fs[Abbr ‘output’, Abbr ‘answered’]) >>
  Cases_on ‘received0.call_success’ >> simp[]
  >- suspend "successful" >>
  Cases_on ‘catching’ >> simp[core_flow_result_typed_def, abrupt_result_def] >>
  qpat_x_assum ‘∀next data. _ ⇒ _’ (qspecl_then [‘output’,‘received0.call_return’] mp_tac) >>
  Cases_on ‘default_call_results env rets’ >> simp[core_flow_result_typed_def]
QED

Resume core_flow_call_external[successful]:
  qabbrev_tac ‘updated = output with world := source_call_world output.world received0’ >>
  ‘core_flow_state_typed env heap ctx outer flow ghost updated ∧
    FST (memory_load 64 updated) = p ∧ updated.band.base = st.band.base ∧ updated.band.reserve = st.band.reserve’ by
    fs[Abbr ‘updated’, memory_load_def, memory_read_def] >>
  qabbrev_tac ‘copied = if dynamic then memory_write p received0.call_return updated else updated’ >>
  ‘core_flow_state_typed env heap ctx outer flow ghost copied ∧
    FST (memory_load 64 copied) = p ∧ copied.band.base = st.band.base ∧ copied.band.reserve = st.band.reserve’ by
    (simp[Abbr ‘copied’] >> IF_CASES_TAC >> simp[] >>
     ‘p < 2 ** 256 ∧ core_heap_typed env heap updated’ by (fs[core_flow_state_typed_def] >> decide_tac) >>
     mp_tac (Q.INST [‘st’ |-> ‘updated’, ‘a’ |-> ‘p’, ‘bs’ |-> ‘received0.call_return’]
        core_heap_write_above_free) >>
     simp[memory_write_band_fields] >> strip_tac >> irule core_flow_write_above_free >> simp[]) >>
  qabbrev_tac ‘byte_count = if dynamic then LENGTH received0.call_return else MIN out (LENGTH received0.call_return)’ >>
  ‘(if dynamic then memory_write p received0.call_return
       (call_output p 0 received0.call_return answered with
         world := source_call_world (call_output p 0 received0.call_return answered).world received0)
    else updated) = copied’ by
    (Cases_on ‘dynamic’ >> fs[Abbr ‘copied’, Abbr ‘updated’, Abbr ‘output’, Abbr ‘out’]) >>
  pop_assum SUBST1_TAC >>
  mp_tac (Q.INST [‘st’ |-> ‘copied’, ‘bytes_needed’ |-> ‘byte_count’] core_flow_call_return_values) >>
  impl_tac >- simp[] >>
  Cases_on ‘finalize_allocation p byte_count copied’ >> simp[] >>
  rename1 ‘finalize_allocation _ _ _ = INL allocated’ >>
  Cases_on ‘decode_arguments env (MAP external_abi_type rets) (FST (memory_read p byte_count allocated))
                      0 (FST (memory_load 64 allocated)) allocated.band’ >>
  simp[] >| [ALL_TAC, strip_tac >> gvs[core_flow_result_typed_def, abrupt_result_def]] >>
  rename1 ‘decode_arguments _ _ _ _ _ _ = INL decoded’ >>
  Cases_on ‘materialize_arguments env rets decoded allocated’ >>
  simp[core_flow_result_typed_def, abrupt_result_def]
  >- (rename1 ‘materialize_arguments _ _ _ _ = INL result’ >> PairCases_on ‘result’ >>
      simp[] >> strip_tac >>
      qpat_x_assum ‘∀more next values. _ ⇒ _’ (qspecl_then [‘more’,‘result1’,‘result0’] mp_tac) >>
      simp[core_flow_result_typed_def]) >>
  strip_tac >> gvs[]
QED

Finalise core_flow_call_external

Theorem core_flow_result_external_call_band:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  boundary "call outside the model" ∧ boundary "missing call outcome" ∧
  boundary "inconsistent static call outcome" ∧ boundary "unsupported: reserved or out-of-range memory" ∧
  (∀reason. storage_abi_boundary reason ⇒ boundary reason) ∧
  check_core_stmts env ctx [DefineStmt x ty (ExternalCallOperation kind sel params rets target value g args)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow
    (DefineStmt x ty (ExternalCallOperation kind sel params rets target value g args)) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (ExternalCallOperation kind sel params rets target value g args)) st gas)
Proof
  simp[check_core_stmts_def, wf_core_operation_def, core_flow_check_leaf_def, core_flow_define_def,
       core_operation_atoms_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  simp[Once eval_block_def, simple_stmt_def] >>
  irule core_flow_call_external >> simp[] >> qexistsl_tac [‘flow’,‘ghost’] >>
  fs[core_flow_check_atoms_def, core_flow_operands_ready_def, listTheory.EVERY_MEM, combinTheory.o_DEF] >>
  rpt strip_tac >>
  simp[core_flow_result_typed_def, core_flow_normal_def, core_flow_exit_state_def, normal_result_def] >>
  qexistsl_tac [‘more’,‘ghost’] >> simp[] >> irule core_flow_state_define >>
  fs[fresh_core_id_def, core_flow_value_typed_def] >>
  Cases_on ‘rets’ >> Cases_on ‘values’ >>
  fs[pack_results_def, core_runtime_value_type_def, core_ready_value_def] >>
  rename1 ‘LIST_REL _ (MAP SingleType types) values’ >>
  Cases_on ‘types’ >> Cases_on ‘values’ >>
  fs[pack_results_def, core_runtime_value_type_def, core_ready_value_def,
     core_runtime_values_type_list_rel, core_runtime_single_types]
QED

Triviality core_flow_default_call_results:
  ∀rets. wf_core_environment env ∧ wf_core_function_ids env ∧
    EVERY (core_binding_type env) rets ∧ ¬ghost.call_success x ⇒
    ∃vs. default_call_results env rets = SOME vs ∧
      LIST_REL (value_has_type env) (MAP SingleType rets) vs ∧
      LIST_REL (core_flow_value_typed env heap self flow ghost)
        (MAP (λty. if core_default_flow ty = CoreReady then CoreReady else CoreOnSuccess x) rets) vs
Proof
  Induct >> simp[default_call_results_def] >> rpt strip_tac >>
  drule_all default_runtime_value_typed >> strip_tac >>
  first_x_assum drule_all >> strip_tac >> simp[] >>
  IF_CASES_TAC >> simp[core_flow_value_typed_def] >>
  drule core_default_flow_typed >> simp[core_flow_value_typed_def]
QED

Triviality core_flow_ready_call_results:
  ∀rets vs. LIST_REL (value_has_type env) (MAP SingleType rets) vs ∧
    core_ready_values env heap self vs ⇒
    LIST_REL (core_flow_value_typed env heap self flow ghost)
      (MAP (λty. if core_default_flow ty = CoreReady then CoreReady else CoreOnSuccess x) rets) vs
Proof
  Induct >> Cases_on ‘vs’ >> simp[core_ready_value_def] >>
  rpt strip_tac >> IF_CASES_TAC >> simp[core_flow_value_typed_def]
QED

Triviality core_flow_bind_try_results:
  core_flow_shape ctx flow ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  fresh_core_id ctx x ∧
  LIST_REL (value_has_type env) (MAP SingleType rets) vs ∧
  LIST_REL (core_flow_value_typed env heap st.frame.self_address flow
     (ghost with call_success := (x =+ success) ghost.call_success))
    (MAP (λty. if core_default_flow ty = CoreReady then CoreReady else CoreOnSuccess x) rets) vs ∧
  ty = ProductType (MAP SingleType (BoolT :: rets) ++ [RevertDataType]) ⇒
  core_flow_result_typed env boundary heap ctx (bind_core_id x ty ctx) outer
    (core_flow_normal (SOME (core_flow_set_value x (core_try_flow x rets) flow)))
    (normal_result (define_binding x ty
       (TupleValue (ScalarValue (BoolValue success) :: vs ++ [ScalarValue (BytesValue data)])) st) gas)
Proof
  strip_tac >>
  qabbrev_tac ‘next = ghost with call_success := (x =+ success) ghost.call_success’ >>
  ‘core_flow_state_typed env heap ctx outer flow next st’ by
    (simp[Abbr ‘next’] >> irule core_flow_state_fresh_call_success >>
     fs[core_flow_live_def, fresh_core_id_def] >> qexists_tac ‘ghost’ >> simp[]) >>
  irule core_flow_result_normal_at >> qexists_tac ‘next’ >> irule core_flow_state_define >>
  fs[fresh_core_id_def, core_try_flow_def, core_flow_value_typed_def,
     core_runtime_value_type_def, value_has_type_def, scalar_has_type_def,
     elementary_scalar_has_type_def, core_ready_value_def, core_runtime_values_type_list_rel,
     core_runtime_single_types, core_flow_values_type_list_rel, Abbr ‘next’, combinTheory.APPLY_UPDATE_THM] >>
  conj_tac >> irule listTheory.LIST_REL_APPEND_suff >> simp[core_runtime_value_type_def, value_has_type_def,
     core_flow_value_typed_def, core_ready_value_def]
QED

Theorem core_flow_result_try_external_call_band:
  wf_core_environment env ∧ wf_core_function_ids env ∧ core_flow_shape ctx flow ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  boundary "call outside the model" ∧ boundary "missing call outcome" ∧
  boundary "inconsistent static call outcome" ∧ boundary "unsupported: reserved or out-of-range memory" ∧
  (∀reason. storage_abi_boundary reason ⇒ boundary reason) ∧
  check_core_stmts env ctx [DefineStmt x ty (TryExternalCallOperation kind sel params rets target value g args)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow
    (DefineStmt x ty (TryExternalCallOperation kind sel params rets target value g args)) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (TryExternalCallOperation kind sel params rets target value g args)) st gas)
Proof
  simp[check_core_stmts_def, wf_core_operation_def, core_flow_check_leaf_def, core_flow_define_def,
       core_operation_atoms_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  simp[Once eval_block_def, simple_stmt_def] >>
  irule core_flow_call_external >> simp[] >> qexistsl_tac [‘flow’,‘ghost’] >>
  fs[core_flow_check_atoms_def, core_flow_operands_ready_def, listTheory.EVERY_MEM, combinTheory.o_DEF] >>
  conj_tac
  >- (rpt strip_tac >> irule core_flow_result_weaken_heap >>
      qexists_tac ‘more’ >> simp[] >>
      irule (SIMP_RULE (srw_ss()) [] core_flow_bind_try_results) >> simp[] >> qexists_tac ‘ghost’ >> simp[] >>
      irule core_flow_ready_call_results >> simp[] >> metis_tac[]) >>
  rpt strip_tac >>
  ‘EVERY (core_binding_type env) rets’ by
    (fs[wf_external_call_def, listTheory.EVERY_MEM] >> metis_tac[external_return_abi_type]) >>
  mp_tac (Q.INST [‘ghost’ |-> ‘ghost with call_success := (x =+ F) ghost.call_success’,
      ‘self’ |-> ‘next.frame.self_address’] (Q.SPEC ‘rets’ core_flow_default_call_results)) >>
  simp[combinTheory.APPLY_UPDATE_THM] >> strip_tac >> simp[] >>
  irule (SIMP_RULE (srw_ss()) [] core_flow_bind_try_results) >> simp[] >> qexists_tac ‘ghost’ >> simp[]
QED

Theorem core_flow_result_external_function:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty (ExternalFunctionOperation a sel)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow
    (DefineStmt x ty (ExternalFunctionOperation a sel)) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (ExternalFunctionOperation a sel)) st gas)
Proof
  simp[check_core_stmts_def, wf_core_operation_def, core_flow_check_leaf_def, core_flow_define_def,
       core_operation_atoms_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  ‘core_flow_check_atoms env flow [a] ∧ core_flow_check_atoms env flow [sel]’ by
    fs[core_flow_check_atoms_def, core_flow_operands_ready_def] >>
  drule_all core_flow_address_atom >> strip_tac >>
  drule_all core_flow_fixed_bytes_atom >> strip_tac >>
  simp[Once eval_block_def, simple_stmt_def, eval_operation_def, eval_pure_operation_def, outcome_result_def] >>
  irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
  fs[fresh_core_id_def, core_flow_value_typed_def, core_ready_value_def, core_runtime_value_type_def,
     value_has_type_def, scalar_has_type_def, elementary_scalar_has_type_def] >>
  Cases_on ‘ty’ >> gvs[] >> rename1 ‘SingleType sig_ty’ >>
  Cases_on ‘sig_ty’ >> gvs[] >> rename1 ‘FunctionT fnkind _ _ _’ >>
  Cases_on ‘fnkind’ >> gvs[core_runtime_value_type_def, value_has_type_def, scalar_has_type_def]
QED

Theorem core_flow_result_function_member:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty (FunctionMemberOperation member a)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow
    (DefineStmt x ty (FunctionMemberOperation member a)) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (FunctionMemberOperation member a)) st gas)
Proof
  Cases_on ‘a’ >>
  simp[check_core_stmts_def, wf_core_operation_def, core_flow_check_leaf_def, core_flow_define_def,
       core_operation_atoms_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  rename1 ‘external_function_binding ctx f’ >>
  ‘∃m ps rs. ALOOKUP ctx.bindings f = SOME (SingleType (FunctionT ExternalFn m ps rs))’ by
    (Cases_on ‘ALOOKUP ctx.bindings f’ >> fs[external_function_binding_def] >>
     rename1 ‘ALOOKUP ctx.bindings f = SOME binding’ >>
     Cases_on ‘binding’ >> gvs[] >> rename1 ‘SingleType sig_ty’ >>
     Cases_on ‘sig_ty’ >> gvs[] >> rename1 ‘FunctionT fnkind _ _ _’ >>
     Cases_on ‘fnkind’ >> gvs[]) >>
  ‘wf_core_atom env ctx (SingleType (FunctionT ExternalFn m ps rs)) (BoundAtom f) ∧
   core_flow_check_atoms env flow [BoundAtom f]’ by
    simp[wf_core_atom_def, core_flow_check_atoms_def] >>
  drule_all core_flow_atom_ready >> strip_tac >>
  Cases_on ‘v’ >> gvs[core_runtime_value_type_def, value_has_type_def] >>
  rename1 ‘ScalarValue scalar’ >> Cases_on ‘scalar’ >>
  gvs[scalar_has_type_def, elementary_scalar_has_type_def] >>
  Cases_on ‘member’ >>
  simp[Once eval_block_def, simple_stmt_def, eval_operation_def, eval_pure_operation_def,
       outcome_result_def, function_member_type_def] >>
  irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
  fs[fresh_core_id_def, core_flow_value_typed_def, core_ready_value_def, core_runtime_value_type_def,
     value_has_type_def, scalar_has_type_def, elementary_scalar_has_type_def]
QED

Triviality core_flow_event_args:
  ∀args n.
    core_flow_state_typed env heap ctx outer flow ghost st ∧
    emit_indexed_count env ctx args = SOME n ∧
    core_flow_check_atoms env flow (MAP (λ(_,_,a). a) args) ⇒
    ∃vs. eval_event_args st.scopes args = SOME vs ∧
      EVERY (λ(ty,indexed,v). indexed ⇒ abi_encoder_input_typed env heap ty v) vs ∧
      LIST_REL (abi_encoder_input_sized env heap st.frame.self_address)
        (MAP FST (FILTER (λ(ty,indexed,v). ¬indexed) vs))
        (MAP (SND o SND) (FILTER (λ(ty,indexed,v). ¬indexed) vs)) ∧
      MAP FST (FILTER (λ(ty,indexed,v). ¬indexed) vs) =
        MAP FST (FILTER (λ(ty,indexed,a). ¬indexed) args)
Proof
  Induct >> simp[eval_event_args_def] >> gen_tac >> PairCases_on ‘h’ >>
  simp[emit_indexed_count_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  ‘core_flow_check_atoms env flow [h2] ∧
   core_flow_check_atoms env flow (MAP (λ(_,_,a). a) args)’ by
    fs[core_flow_check_atoms_def, core_flow_operands_ready_def] >>
  first_x_assum drule_all >> strip_tac >> drule_all core_flow_abi_atom_sized >> strip_tac >>
  fs[eval_event_args_def, abi_encoder_input_sized_def]
QED

Theorem core_flow_result_emit:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  (∀reason. indexed_event_boundary reason ⇒ boundary reason) ∧
  check_core_stmts env ctx [EmitStmt topic args] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (EmitStmt topic args) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (EmitStmt topic args) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule_all core_flow_event_args >> strip_tac >>
  ‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
  Cases_on ‘event_log env st st.frame.self_address topic vs’ >>
  rename1 ‘event_log _ _ _ _ _ = (logged,encoded_state)’ >>
  drule_all event_log_progress >> strip_tac >>
  simp[Once eval_block_def, simple_stmt_def, emit_event_def] >>
  Cases_on ‘logged’
  >- suspend "encoded"
  >- suspend "failed"
QED

Resume core_flow_result_emit[encoded]:
  rename1 ‘event_log _ _ _ _ _ = (INL payload,_)’ >> PairCases_on ‘payload’ >> gvs[] >>
  ‘core_flow_state_typed env heap ctx outer flow ghost encoded_state’ by
    (irule core_flow_state_heap_extends >> simp[] >> qexistsl_tac [‘heap’,‘st’] >> simp[]) >>
  ‘core_heap_header st’ by fs[core_heap_typed_def] >>
  qabbrev_tac ‘p = FST (memory_load 64 encoded_state)’ >>
  ‘p + LENGTH payload0.data < 2 ** 256’ by
    (fs[core_event_arguments_fit_def, abi_arguments_fit_def, Abbr ‘p’, core_heap_header_def] >>
     qpat_x_assum ‘∀e spill. _’ (qspecl_then [‘payload0’,‘payload1’] mp_tac) >> simp[] >> decide_tac) >>
  qabbrev_tac ‘touched = SND (memory_load 64 encoded_state)’ >>
  qabbrev_tac ‘data_written = memory_write p payload0.data touched’ >>
  ‘FST (memory_load 64 touched) = p ∧ core_heap_typed env heap touched’ by
    simp[Abbr ‘touched’, Abbr ‘p’, memory_load_next, memory_load_touch, memory_touch_heap_typed] >>
  ‘core_flow_state_typed env heap ctx outer flow ghost data_written ∧
   FST (memory_load 64 data_written) = p’ by
    (simp[Abbr ‘data_written’] >> conj_tac
     >- (irule core_flow_write_above_free >>
         simp[Abbr ‘touched’, memory_load_next, core_flow_state_memory_touch] >>
         fs[core_heap_header_def] >> decide_tac) >>
     mp_tac (Q.INST [‘st’ |-> ‘touched’, ‘a’ |-> ‘p’, ‘bs’ |-> ‘(payload0 : event).data’] core_heap_write_above_free) >>
     simp[] >> fs[core_heap_header_def] >> decide_tac) >>
  simp[LET_THM, pairTheory.ELIM_UNCURRY] >>
  Cases_on ‘st.frame.static_context’ >> simp[]
  >- simp[core_flow_result_typed_def, abrupt_result_def] >>
  irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >>
  simp[] >> irule core_flow_write_above_free >>
  qpat_x_assum ‘p = FST (memory_load 64 st)’ (SUBST1_TAC o SYM) >>
  qpat_assum ‘Abbrev (data_written = _)’ (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  simp[arithmeticTheory.LESS_EQ_ADD]
QED

Resume core_flow_result_emit[failed]:
  rename1 ‘event_log _ _ _ _ _ = (INR failure,_)’ >> PairCases_on ‘failure’ >>
  drule solidityBandPropsTheory.event_log_abi_outcome >>
  Cases_on ‘failure0’ >> simp[core_flow_result_typed_def, abrupt_result_def,
    solidityBandPropsTheory.abi_completion_def, solidityBandPropsTheory.supported_completion_def,
    abi_read_failure_def] >> rw[] >> metis_tac[]
QED

Finalise core_flow_result_emit

Triviality abi_word_uint256:
  abi_word data pos < 2 ** 256
Proof
  qabbrev_tac ‘bs = TAKE 32 (DROP pos data)’ >>
  ‘LENGTH bs ≤ 32’ by simp[Abbr ‘bs’, listTheory.LENGTH_TAKE_EQ] >>
  simp_tac bool_ss [abi_word_def] >>
  qpat_assum ‘Abbrev (bs = _)’ (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  irule arithmeticTheory.LESS_LESS_EQ_TRANS >>
  irule_at Any solidityScalarTheory.num_of_be_bytes_bound >>
  ‘(256 : num) ** LENGTH bs ≤ 256 ** 32’ by simp[arithmeticTheory.EXP_BASE_LE_MONO] >> fs[]
QED

Triviality catch_string_value_typed:
  core_heap_reference_ready env heap p StringT ⇒
  core_runtime_value_type env heap (ProductType [SingleType BoolT; SingleType (LocatedT MemoryLoc StringT)])
    (TupleValue [ScalarValue (BoolValue success); ReferenceValue (MemoryReference p StringT)]) ∧
  core_ready_value env heap self
    (TupleValue [ScalarValue (BoolValue success); ReferenceValue (MemoryReference p StringT)])
Proof
  simp[call_result_type_def, core_runtime_value_type_def, value_has_type_def,
       scalar_has_type_def, elementary_scalar_has_type_def, core_ready_value_def,
       core_ready_reference_def, located_type_ok_def, located_layout_ok_def,
       located_object_shape_def, memory_type_ok_def, byte_sequence_type_def,
       declared_type_ok_def, mapping_reachable_def, solidityASTTheory.valid_type_shape_def]
QED

Triviality core_flow_try_decode_error:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ kind ≠ GenericCatch ⇒
  case try_decode_error kind write_selector data st of
    INL (v,next) => ∃more.
      core_heap_typing_extends heap more ∧ core_flow_state_typed env more ctx outer flow ghost next ∧
      core_runtime_value_type env more (call_result_type [BoolT; catch_parameter_type kind]) v ∧
      core_ready_value env more next.frame.self_address v
  | INR c => c = PanicCompletion 65 ∨
      c = InvalidCompletion "unsupported: reserved or out-of-range memory"
Proof
  strip_tac >> simp_tac bool_ss [try_decode_error_def, LET_THM] >>
  qabbrev_tac ‘initial = if write_selector ∧ 3 < LENGTH data then memory_write 0 (TAKE 4 data) st else st’ >>
  ‘core_flow_state_typed env heap ctx outer flow ghost initial ∧ initial.band = st.band’ by
    (simp[Abbr ‘initial’] >> IF_CASES_TAC >> simp[] >>
     ‘LENGTH (TAKE 4 data) ≤ 64’ by simp[listTheory.LENGTH_TAKE_EQ] >>
     ‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
     simp[core_flow_scratch_write] >> metis_tac[core_heap_write_scratch]) >>
  Cases_on ‘kind’ >> asm_simp_tac bool_ss [catch_kind_distinct, catch_kind_case_def,
    catch_parameter_type_def, call_result_type_def, listTheory.MAP, LET_THM]
  >- suspend "error"
  >- suspend "panic"
  >- fs[]
QED

Resume core_flow_try_decode_error[panic]:
  IF_CASES_TAC >> simp[] >> qexists_tac ‘heap’ >>
  simp[core_runtime_value_type_def, call_result_type_def, value_has_type_def, scalar_has_type_def,
       elementary_scalar_has_type_def, integer_in_range_def, core_ready_value_def,
       abi_word_uint256] >>
  irule core_flow_scratch_write >> simp[listTheory.LENGTH_TAKE_EQ] >>
  Cases_on ‘write_selector’ >> simp[core_flow_scratch_write]
QED

Resume core_flow_try_decode_error[error]:
  ‘core_heap_reference_ready env heap 96 StringT’ by
    simp[core_heap_reference_ready_def, byte_sequence_type_def] >>
  IF_CASES_TAC >> simp_tac bool_ss [pairTheory.ELIM_UNCURRY, pairTheory.pair_case_thm, sumTheory.sum_case_def]
  >- (qexists_tac ‘heap’ >> simp[catch_string_value_typed]) >>
  qmatch_goalsub_abbrev_tac ‘memory_load 64 selected’ >>
  ‘selected = initial’ by (simp[Abbr ‘selected’, Abbr ‘initial’] >> fs[]) >>
  qpat_x_assum ‘Abbrev (selected = _)’ kall_tac >>
  pop_assum SUBST_ALL_TAC >>
  qabbrev_tac ‘written = memory_write (FST (memory_load 64 initial)) (DROP 4 data)
    (SND (memory_load 64 initial))’ >>
  qabbrev_tac ‘offset = abi_word data 4’ >>
  qabbrev_tac ‘length = abi_word data (offset + 4)’ >>
  ‘core_flow_state_typed env heap ctx outer flow ghost written’ by
    simp[Abbr ‘written’, core_flow_write_at_free] >>
  IF_CASES_TAC >> simp_tac bool_ss [pairTheory.pair_case_thm, sumTheory.sum_case_def]
  >- (qexists_tac ‘heap’ >> asm_simp_tac bool_ss [catch_string_value_typed, core_heap_typing_extends_refl]) >>
  IF_CASES_TAC >> simp_tac bool_ss [pairTheory.pair_case_thm, sumTheory.sum_case_def]
  >- (qexists_tac ‘heap’ >> asm_simp_tac bool_ss [catch_string_value_typed, core_heap_typing_extends_refl]) >>
  qabbrev_tac ‘p = FST (memory_load 64 initial)’ >>
  qabbrev_tac ‘touched = SND (memory_load 64 initial)’ >>
  ‘(memory_touch 64 32 initial).band = initial.band’ by
    (irule memory_touch_outside_band >>
     fs[core_flow_state_typed_def, core_heap_typed_def, core_heap_header_def,
        yulEvaluatorTheory.yul_memory_in_bounds_def]) >>
  ‘core_flow_state_typed env heap ctx outer flow ghost touched ∧
   touched.band = st.band ∧ FST (memory_load 64 touched) = p’ by
    simp[Abbr ‘touched’, Abbr ‘p’, memory_load_next, memory_load_touch, core_flow_state_memory_touch] >>
  ‘core_heap_typed env heap touched ∧ p ≠ 0’ by
    (fs[core_flow_state_typed_def, core_heap_typed_def, core_heap_header_def] >> decide_tac) >>
  ‘p + offset ≠ 0’ by decide_tac >>
  mp_tac (Q.INST [‘st’ |-> ‘touched’] finalize_copied_string) >>
  impl_tac >- (simp[arithmeticTheory.NOT_LESS, Abbr ‘written’, Abbr ‘length’] >> fs[] >> decide_tac) >>
  Cases_on ‘finalize_allocation p (offset + 32 + length) written’ >>
  simp[band_fail_def] >> strip_tac >> gvs[]
  >| [ALL_TAC, IF_CASES_TAC >> simp[]] >>
  qexists_tac ‘more’ >> simp[catch_string_value_typed] >> irule core_flow_state_heap_extends >>
  simp[] >> qexistsl_tac [‘heap’,‘touched’] >> simp[]
QED

Finalise core_flow_try_decode_error

Theorem core_flow_result_try_decode_error:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  boundary "unsupported: reserved or out-of-range memory" ∧
  check_core_stmts env ctx [DefineStmt x ty (TryDecodeErrorOperation kind write_selector a)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (TryDecodeErrorOperation kind write_selector a)) =
    SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (TryDecodeErrorOperation kind write_selector a)) st gas)
Proof
  simp[check_core_stmts_def, wf_core_operation_def, core_flow_check_leaf_def, core_flow_define_def,
       core_operation_atoms_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  ‘core_flow_check_atoms env flow [a]’ by simp[core_flow_check_atoms_def] >>
  drule_all core_flow_revert_data >> strip_tac >>
  mp_tac (Q.INST [‘write_selector’ |-> ‘write_selector’, ‘data’ |-> ‘data’] core_flow_try_decode_error) >>
  impl_tac >- simp[] >>
  simp[Once eval_block_def, simple_stmt_def] >>
  Cases_on ‘try_decode_error kind write_selector data st’ >> simp[]
  >- (rename1 ‘try_decode_error _ _ _ _ = INL decoded’ >> PairCases_on ‘decoded’ >>
      simp[core_flow_result_typed_def, normal_result_def, core_flow_exit_state_def, core_flow_normal_def] >>
      strip_tac >> qexistsl_tac [‘more’,‘ghost’] >> simp[] >> irule core_flow_state_define >>
      fs[fresh_core_id_def, core_flow_value_typed_def]) >>
  simp[core_flow_result_typed_def, abrupt_result_def] >> strip_tac >> gvs[]
QED

Triviality core_flow_define_ready:
  fresh_core_id ctx x ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  core_runtime_value_type env heap ty v ∧ core_ready_value env heap st.frame.self_address v ⇒
  core_flow_result_typed env boundary heap ctx (bind_core_id x ty ctx) outer
    (core_flow_normal (SOME (core_flow_set_value x CoreReady flow)))
    (normal_result (define_binding x ty v st) gas)
Proof
  strip_tac >> irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >>
  irule core_flow_state_define >> fs[core_flow_value_typed_def, fresh_core_id_def]
QED

Theorem core_flow_result_address_builtin:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  (b = CodeLengthBuiltin ∨ b = BalanceBuiltin ∨ b = CodeHashBuiltin ∨ b = CodeBuiltin) ∧
  check_core_stmts env ctx [DefineStmt x ty (BuiltinOperation b [a])] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (BuiltinOperation b [a])) =
    SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (BuiltinOperation b [a])) st gas)
Proof
  strip_tac >>
  ‘wf_core_atom env ctx (SingleType (AddressT NonpayableAddress)) a’ by
    gvs[check_core_stmts_def, wf_core_operation_def, builtin_signature_def, wf_builtin_operand_def] >>
  ‘core_flow_check_atoms env flow [a]’ by
    fs[core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def,
       core_flow_check_atoms_def, AllCaseEqs()] >>
  drule_all core_flow_address_atom >> strip_tac >>
  gvs[check_core_stmts_def, wf_core_operation_def, builtin_signature_def, wf_builtin_operand_def,
      core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def, AllCaseEqs()] >>
  simp[Once eval_block_def, simple_stmt_def, eval_atoms_def, eval_builtin_def]
  >~ [‘allocate_byte_array _ _’] >-
    (qmatch_goalsub_abbrev_tac ‘allocate_byte_array (LENGTH code) st’ >>
     mp_tac (Q.INST [‘bs’ |-> ‘code’, ‘item’ |-> ‘BytesT’,
                     ‘len’ |-> ‘LENGTH (code : word8 list)’] core_flow_result_allocate_bytes_at) >>
     simp[byte_sequence_type_def] >>
     Cases_on ‘allocate_byte_array (LENGTH (code : word8 list)) st’ >> simp[] >>
     rename1 ‘allocate_byte_array _ _ = INL allocated’ >> PairCases_on ‘allocated’ >> simp[]) >>
  irule core_flow_define_ready >>
  simp[core_runtime_value_type_def, value_has_type_def, scalar_has_type_def, elementary_scalar_has_type_def,
       core_ready_value_def, solidityScalarTheory.wrap_integer_in_range,
       solidityScalarTheory.num_to_bytes_length] >>
  qexists_tac ‘ghost’ >> simp[]
QED

Theorem core_flow_result_number_builtin:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  (b = BlobhashBuiltin ∨ b = BlockhashBuiltin) ∧
  check_core_stmts env ctx [DefineStmt x ty (BuiltinOperation b [a])] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (BuiltinOperation b [a])) =
    SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (BuiltinOperation b [a])) st gas)
Proof
  strip_tac >>
  ‘wf_core_atom env ctx (SingleType (UintT 256)) a’ by
    gvs[check_core_stmts_def, wf_core_operation_def, builtin_signature_def, wf_builtin_operand_def] >>
  ‘core_flow_check_atoms env flow [a]’ by
    fs[core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def,
       core_flow_check_atoms_def, AllCaseEqs()] >>
  drule_all core_flow_atom_ready >> strip_tac >>
  ‘∃i. v = ScalarValue (IntegerValue i)’ by
    (Cases_on ‘v’ >> gvs[core_runtime_value_type_def, value_has_type_def] >>
     rename1 ‘scalar_has_type _ _ sc’ >> Cases_on ‘sc’ >>
     gvs[scalar_has_type_def, elementary_scalar_has_type_def]) >>
  gvs[check_core_stmts_def, wf_core_operation_def, builtin_signature_def, wf_builtin_operand_def,
      core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def, AllCaseEqs()] >>
  simp[Once eval_block_def, simple_stmt_def, eval_atoms_def, eval_builtin_def] >>
  irule core_flow_define_ready >>
  asm_simp_tac (srw_ss() ++ wordsLib.SIZES_ss)
    [core_runtime_value_type_def, value_has_type_def, scalar_has_type_def, elementary_scalar_has_type_def,
     core_ready_value_def, solidityScalarTheory.num_to_bytes_length, byteTheory.LENGTH_word_to_bytes] >>
  qexists_tac ‘ghost’ >> simp[]
QED

Triviality erc7201_slot_word_bound:
  erc7201_slot bs < 2 ** 256
Proof
  simp_tac bool_ss [erc7201_slot_def] >>
  qmatch_goalsub_rename_tac ‘w2n w’ >>
  qspec_then ‘w’ mp_tac w2n_lt >>
  simp_tac (srw_ss() ++ wordsLib.SIZES_ss) [dimword_def]
QED

Theorem core_flow_result_hash_builtin:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  (b = Keccak256Builtin ∨ b = Erc7201Builtin) ∧
  check_core_stmts env ctx [DefineStmt x ty (BuiltinOperation b [a])] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (BuiltinOperation b [a])) =
    SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (BuiltinOperation b [a])) st gas)
Proof
  strip_tac >>
  qabbrev_tac ‘item = if b = Keccak256Builtin then BytesT else StringT’ >>
  ‘wf_core_atom env ctx (SingleType (LocatedT MemoryLoc item)) a’ by
    gvs[check_core_stmts_def, wf_core_operation_def, builtin_signature_def, wf_builtin_operand_def, Abbr ‘item’] >>
  ‘core_flow_check_atoms env flow [a]’ by
    fs[core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def,
       core_flow_check_atoms_def, AllCaseEqs()] >>
  drule_all core_flow_atom_ready >> strip_tac >>
  ‘∃ref. v = ReferenceValue ref’ by
    (Cases_on ‘v’ >> gvs[core_runtime_value_type_def, value_has_type_def,
                         scalar_has_type_def, elementary_scalar_has_type_def]) >>
  ‘byte_sequence_type item’ by simp[Abbr ‘item’, byte_sequence_type_def] >>
  ‘value_has_type env (SingleType (LocatedT MemoryLoc item)) (ReferenceValue ref) ∧
   core_ready_reference env heap st.frame.self_address ref’ by
    fs[core_runtime_value_type_def, core_ready_value_def] >>
  ‘∃p. ref = MemoryReference p item’ by (Cases_on ‘ref’ >> gvs[value_has_type_def]) >>
  drule_all core_flow_byte_contents >>
  Cases_on ‘memory_bytes p st’ >> simp[byte_contents_def] >> strip_tac >>
  gvs[check_core_stmts_def, wf_core_operation_def, builtin_signature_def, wf_builtin_operand_def,
      core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def, AllCaseEqs(), Abbr ‘item’] >>
  simp[Once eval_block_def, simple_stmt_def, eval_atoms_def, eval_builtin_def,
       byte_contents_def, byte_sequence_type_def] >>
  irule core_flow_define_ready >>
  asm_simp_tac (srw_ss() ++ wordsLib.SIZES_ss)
    [core_runtime_value_type_def, value_has_type_def, scalar_has_type_def, elementary_scalar_has_type_def,
     core_ready_value_def, solidityScalarTheory.num_to_bytes_length, integer_in_range_def,
     erc7201_slot_word_bound] >>
  qexists_tac ‘ghost’ >> asm_simp_tac (srw_ss() ++ wordsLib.SIZES_ss)
    [core_flow_scratch_write, erc7201_preimage_def, byteTheory.LENGTH_word_to_bytes]
QED

Triviality core_flow_packed_reference:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  value_has_type env (SingleType (LocatedT loc BytesT)) (ReferenceValue ref) ∧
  core_ready_reference env heap st.frame.self_address ref ⇒
  case packed_call_data st (ReferenceValue ref) of
    INL (_,next) => core_flow_state_typed env heap ctx outer flow ghost next
  | INR c => c = PanicCompletion 34 ∨
      c = InvalidCompletion "unsupported: a stored sequence of 2^64 or more elements encoded to memory"
Proof
  strip_tac >> ‘byte_sequence_type BytesT’ by simp[byte_sequence_type_def] >>
  drule_all core_flow_byte_contents >>
  Cases_on ‘byte_contents st ref’ >> simp[packed_call_data_def] >>
  rename1 ‘byte_contents _ _ = INL data’ >> PairCases_on ‘data’ >>
  simp[pairTheory.ELIM_UNCURRY, core_flow_write_at_free]
QED

Triviality core_flow_packed_byte_arg:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  abi_encoder_input_sized env heap st.frame.self_address (LocatedT MemoryLoc BytesT) v ⇒
  case packed_call_data st v of
    INL (_,next) => core_flow_state_typed env heap ctx outer flow ghost next
  | INR c => c = PanicCompletion 34 ∨
      c = InvalidCompletion "unsupported: a stored sequence of 2^64 or more elements encoded to memory"
Proof
  simp[abi_encoder_input_sized_def, abi_encoder_input_typed_def] >> strip_tac >>
  gvs[core_ready_value_def]
  >- simp[packed_call_data_def, pairTheory.ELIM_UNCURRY, core_flow_write_at_free] >>
  irule core_flow_packed_reference >> simp[]
  >- (qexists_tac ‘MemoryLoc’ >> simp[value_has_type_def])
  >- (qexists_tac ‘CalldataLoc’ >> simp[value_has_type_def])
  >- (qexists_tac ‘StorageLoc’ >> simp[value_has_type_def])
QED

Triviality core_flow_precompile_result:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ fresh_core_id ctx x ∧
  (∀bs. LENGTH bs = 32 ∨ allow_empty ∧ bs = [] ⇒
    scalar_has_type env ty (decode bs) ∧
    core_ready_value env heap st.frame.self_address (ScalarValue (decode bs))) ∧
  boundary (name ++ " precompile call outside the model") ∧
  boundary (name ++ " precompile call failed") ⇒
  core_flow_result_typed env boundary heap ctx (bind_core_id x (SingleType ty) ctx) outer
    (core_flow_normal (SOME (core_flow_set_value x CoreReady flow)))
    (case eval_precompile st name address allow_empty decode data of
       INL (v,next) => normal_result (define_binding x (SingleType ty) v next) gas
     | INR c => abrupt_result c initial gas)
Proof
  strip_tac >> simp_tac bool_ss [eval_precompile_def] >>
  Cases_on ‘run_external_call st.frame.self_address address data 0 T external_call_gas
              st.world.accounts st.world.original st.world.transient st.frame.tx_params’ >>
  simp[]
  >- simp[core_flow_result_typed_def, abrupt_result_def] >>
  IF_CASES_TAC >> simp[]
  >- (irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> irule core_flow_state_define >>
      fs[fresh_core_id_def, core_flow_value_typed_def, core_runtime_value_type_def, value_has_type_def] >>
      rename1 ‘received.call_success’ >>
      ‘(memory_write 0 received.call_return (st with return_data := SOME received.call_return)).frame =
       st.frame’ by simp[memory_write_def, memory_touch_def] >>
      gvs[listTheory.LENGTH_NIL] >>
      irule core_flow_scratch_write >> simp[]) >>
  simp[core_flow_result_typed_def, abrupt_result_def]
QED

Theorem core_flow_result_packed_precompile:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  (b = Sha256Builtin ∨ b = Ripemd160Builtin) ∧
  check_core_stmts env ctx [DefineStmt x ty (BuiltinOperation b [a])] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (BuiltinOperation b [a])) =
    SOME exits ∧
  boundary "unsupported: a stored sequence of 2^64 or more elements encoded to memory" ∧
  boundary "sha256 precompile call outside the model" ∧ boundary "sha256 precompile call failed" ∧
  boundary "ripemd160 precompile call outside the model" ∧ boundary "ripemd160 precompile call failed" ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (BuiltinOperation b [a])) st gas)
Proof
  strip_tac >>
  ‘wf_abi_atom env ctx (LocatedT MemoryLoc BytesT) a’ by
    gvs[check_core_stmts_def, wf_core_operation_def, builtin_signature_def, wf_builtin_operand_def] >>
  ‘core_flow_check_atoms env flow [a]’ by
    fs[core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def,
       core_flow_check_atoms_def, AllCaseEqs()] >>
  ‘abi_type_ok env (LocatedT MemoryLoc BytesT)’ by
    simp[abi_type_ok_def, located_type_ok_def, located_layout_ok_def, located_object_shape_def,
         byte_sequence_type_def, memory_type_ok_def, declared_type_ok_def, abi_object_leaves_ok_def,
         mapping_reachable_def, solidityASTTheory.valid_type_shape_def] >>
  drule_all core_flow_abi_atom_sized >> strip_tac >>
  drule_all core_flow_packed_byte_arg >>
  simp[Once eval_block_def, simple_stmt_def, eval_atoms_def, eval_builtin_def] >>
  Cases_on ‘packed_call_data st v’ >> simp[]
  >~ [‘packed_call_data st v = INR _’] >-
    (strip_tac >> gvs[core_flow_result_typed_def, abrupt_result_def])
  >~ [‘packed_call_data st v = INR _’] >-
    (strip_tac >> gvs[core_flow_result_typed_def, abrupt_result_def]) >>
  rename1 ‘packed_call_data _ _ = INL packed’ >> PairCases_on ‘packed’ >> simp[] >> strip_tac >>
  gvs[check_core_stmts_def, wf_core_operation_def, builtin_signature_def, wf_builtin_operand_def,
      core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def, AllCaseEqs()] >>
  irule core_flow_precompile_result >>
  simp[scalar_has_type_def, elementary_scalar_has_type_def, core_ready_value_def, listTheory.LENGTH_DROP] >>
  qexists_tac ‘ghost’ >> simp[]
QED

Theorem core_flow_result_ecrecover:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty (BuiltinOperation EcrecoverBuiltin [h;v;r;s])] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (BuiltinOperation EcrecoverBuiltin [h;v;r;s])) =
    SOME exits ∧
  boundary "ecrecover precompile call outside the model" ∧ boundary "ecrecover precompile call failed" ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (BuiltinOperation EcrecoverBuiltin [h;v;r;s])) st gas)
Proof
  simp[check_core_stmts_def, wf_core_operation_def, builtin_signature_def, wf_builtin_operand_def,
       core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  ‘core_flow_check_atoms env flow [h] ∧ core_flow_check_atoms env flow [v] ∧
   core_flow_check_atoms env flow [r] ∧ core_flow_check_atoms env flow [s]’ by
    fs[core_flow_check_atoms_def, core_flow_operands_ready_def] >>
  MAP_EVERY (fn atom => mp_tac (Q.INST [‘a’ |-> atom, ‘k’ |-> ‘32’] core_flow_fixed_bytes_atom) >>
                         simp[] >> strip_tac) [‘h’,‘r’,‘s’] >>
  mp_tac (Q.INST [‘atom’ |-> ‘v’, ‘ty’ |-> ‘SingleType (UintT 8)’] core_flow_atom_ready) >>
  simp[] >> strip_tac >>
  rename1 ‘eval_atom st.scopes v = SOME vval’ >>
  ‘∃i. vval = ScalarValue (IntegerValue i)’ by
    (Cases_on ‘vval’ >> gvs[core_runtime_value_type_def, value_has_type_def] >>
     rename1 ‘scalar_has_type _ _ sc’ >> Cases_on ‘sc’ >>
     gvs[scalar_has_type_def, elementary_scalar_has_type_def]) >>
  gvs[] >>
  simp[Once eval_block_def, simple_stmt_def, eval_atoms_def, eval_builtin_def,
       pairTheory.ELIM_UNCURRY] >>
  irule core_flow_precompile_result >>
  simp[core_ready_value_def, scalar_has_type_def, elementary_scalar_has_type_def] >>
  qexists_tac ‘ghost’ >> simp[memory_read_def, core_flow_state_memory_touch, memory_store_def] >>
  irule core_flow_state_memory_touch >> irule core_flow_scratch_write >>
  simp[core_flow_write_at_free, solidityScalarTheory.num_to_bytes_length]
QED

Triviality scalar_conversion_identity:
  core_scalar_type env ty ∧ scalar_has_type env ty s ⇒
  eval_conversion env ty ty s = ScalarOk s
Proof
  Cases_on ‘ty’ >> strip_tac
  >~ [‘eval_conversion env (UintT _) _ _’] >-
    (irule solidityScalarTheory.implicit_integer_conversion_id >>
     fs[implicitly_convertible_def, is_integer_type_def, core_scalar_type_def])
  >~ [‘eval_conversion env (IntT _) _ _’] >-
    (irule solidityScalarTheory.implicit_integer_conversion_id >>
     fs[implicitly_convertible_def, is_integer_type_def, core_scalar_type_def])
  >~ [‘eval_conversion env (FixedBytesT _) _ _’] >-
    (rename1 ‘FixedBytesT width’ >> Cases_on ‘s’ >>
     gvs[scalar_has_type_def, elementary_scalar_has_type_def] >>
     rename1 ‘BytesValue bs’ >>
     mp_tac (Q.INST [‘m’ |-> ‘LENGTH (bs : word8 list)’, ‘n’ |-> ‘LENGTH (bs : word8 list)’, ‘bs’ |-> ‘bs’]
       solidityScalarTheory.implicit_bytes_conversion_pads) >> simp[]) >>
  gvs[solidityScalarTheory.eval_conversion_def, core_convertible_def, elementary_convertible_def] >>
  Cases_on ‘s’ >>
  gvs[core_scalar_type_def, solidityASTTheory.is_value_type_def, scalar_has_type_def,
      elementary_scalar_has_type_def, solidityScalarTheory.convert_scalar_def, AllCaseEqs()] >>
  gvs[AllCasePreds()]
QED

Triviality core_scalar_type_binding:
  core_binding_type env ty ∧ scalar_has_type env ty s ⇒ core_scalar_type env ty
Proof
  Cases_on ‘ty’ >> gvs[core_binding_type_def, scalar_has_type_def, elementary_scalar_has_type_def]
QED

Triviality core_flow_convert_source:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  core_atom_literal_ok env a ∧
  wf_core_operation env ctx (SingleType dst) (ConvertOperation dst a) ⇒
  ∃src v. wf_core_atom env ctx (SingleType src) a ∧
    conversion_source_type st.scopes dst a = SOME src ∧
    eval_atom st.scopes a = SOME v ∧ core_runtime_value_type env heap (SingleType src) v ∧
    core_flow_value_typed env heap st.frame.self_address flow ghost (core_flow_atom flow a) v ∧
    (core_convertible env src dst ∨ reference_convertible src dst) ∧
    (core_flow_binding_type ctx a = SOME (SingleType dst) ⇒ src = dst)
Proof
  Cases_on ‘a’
  >- (simp[wf_core_operation_def, AllCaseEqs()] >> strip_tac >> gvs[AllCasePreds()] >>
      rename1 ‘ALOOKUP ctx.bindings y = SOME (SingleType src)’ >>
      ‘core_bindings_typed (core_runtime_value_type env heap) ctx st.scopes’ by
        metis_tac[core_flow_state_typed_def, core_scope_frame_bindings_typed] >>
      fs[core_bindings_typed_def, core_flow_state_typed_def] >>
      qpat_x_assum ‘∀x ty. ALOOKUP ctx.bindings x = SOME ty ⇒ ∃fact b. _’ drule >>
      qpat_x_assum ‘∀x ty. ALOOKUP ctx.bindings x = SOME ty ⇒ ∃b. _’ drule >>
      simp[eval_atom_def, core_flow_binding_type_def, core_flow_atom_def, conversion_source_type_def,
           wf_core_atom_def] >> rpt strip_tac >> gvs[] >> metis_tac[]) >>
  simp[wf_core_operation_def, wf_core_atom_def,
       eval_atom_def, conversion_source_type_def, core_flow_binding_type_def,
       core_convertible_def, elementary_convertible_def] >>
  strip_tac >> rename1 ‘ConstantAtom scalar’ >>
  Cases_on ‘scalar’ >> gvs[core_flow_atom_def, core_flow_value_typed_def, core_ready_value_def,
        core_runtime_value_type_def, value_has_type_def] >>
  rename1 ‘InternalFunctionValue id’ >> Cases_on ‘id’ >>
  gvs[core_flow_atom_def, core_flow_value_typed_def, core_ready_value_def, core_atom_literal_ok_def]
QED

Triviality core_convertible_located:
  wf_core_environment env ∧ core_convertible env (LocatedT loc item) dst ⇒
  dst = LocatedT loc item
Proof
  strip_tac >> Cases_on ‘dst’ >> gvs[core_convertible_def, elementary_convertible_def] >>
  drule_all wf_core_environment_user_value >> simp[is_elementary_type_def]
QED

Triviality core_convertible_to_located:
  wf_core_environment env ∧ core_convertible env src (LocatedT loc item) ⇒
  src = LocatedT loc item
Proof
  strip_tac >> Cases_on ‘src’ >> gvs[core_convertible_def, elementary_convertible_def] >>
  drule_all wf_core_environment_user_value >> simp[is_elementary_type_def]
QED

Triviality core_flow_convert_ready_reference:
  wf_core_environment env ∧ core_binding_type env dst ∧ src ≠ dst ∧
  (core_convertible env src dst ∨ reference_convertible src dst) ∧
  value_has_type env (SingleType src) (ReferenceValue ref) ∧
  core_ready_reference env heap self ref ⇒
  ∃out. convert_byte_reference src dst ref = ValueOk (ReferenceValue out) ∧
    value_has_type env (SingleType dst) (ReferenceValue out) ∧
    core_ready_reference env heap self out
Proof
  rpt (disch_then (CONJUNCTS_THEN2 ASSUME_TAC mp_tac)) >> strip_tac >>
  ‘∃loc item. src = LocatedT loc item’ by
    (Cases_on ‘src’ >> Cases_on ‘ref’ >> gvs[value_has_type_def]) >>
  ‘reference_convertible src dst’ by metis_tac[core_convertible_located] >>
  ‘∃other. dst = LocatedT loc other ∧ byte_sequence_type item ∧ byte_sequence_type other’ by
    (Cases_on ‘dst’ >> gvs[reference_convertible_def]) >>
  ‘located_type_ok env loc other’ by
    gvs[core_binding_type_def, core_scalar_type_def, solidityASTTheory.is_value_type_def] >>
  Cases_on ‘loc’ >> Cases_on ‘ref’ >> gvs[value_has_type_def]
  >~ [‘StorageReference backend _ _ offset _ _’] >-
    (Cases_on ‘backend’ >> Cases_on ‘offset’ >> gvs[value_has_type_def, convert_byte_reference_def,
                                                  core_ready_reference_def]) >>
  gvs[convert_byte_reference_def, value_has_type_def, core_ready_reference_def,
      byte_sequence_type_def, core_heap_reference_ready_def, memory_allocation_type_def,
      core_heap_slot_type_def]

QED

Triviality core_flow_convert_ready_scalar:
  wf_core_environment env ∧ core_binding_type env dst ∧
  (core_convertible env src dst ∨ reference_convertible src dst) ∧
  scalar_has_type env src s ∧ core_ready_value env heap self (ScalarValue s) ⇒
  case eval_conversion env src dst s of
    ScalarOk v => scalar_has_type env dst v ∧ core_ready_value env heap self (ScalarValue v)
  | ScalarPanic _ => T
  | ScalarInvalid => F
Proof
  strip_tac >>
  ‘core_convertible env src dst’ by
    (Cases_on ‘src’ >> Cases_on ‘dst’ >>
     gvs[reference_convertible_def, core_convertible_def, elementary_convertible_def,
         located_value_type_def, scalar_has_type_def, elementary_scalar_has_type_def]) >>
  ‘core_scalar_type env dst’ by
    (Cases_on ‘dst’ >> fs[core_binding_type_def] >>
     drule_all core_convertible_to_located >> disch_then SUBST_ALL_TAC >> Cases_on ‘s’ >>
     gvs[scalar_has_type_def, elementary_scalar_has_type_def]) >>
  drule_all solidityScalarTheory.eval_conversion_progress >>
  Cases_on ‘eval_conversion env src dst s’ >> simp[] >> strip_tac >>
  drule_all solidityScalarTheory.eval_conversion_canonical >> strip_tac >> simp[] >>
  rename1 ‘ScalarOk v’ >> Cases_on ‘v’ >> simp[core_ready_value_def] >>
  rename1 ‘InternalFunctionValue ref’ >> Cases_on ‘ref’ >> simp[] >>
  rename1 ‘InternalFunctionValue (INL id)’ >>
  drule conversion_keeps_function_id >> disch_then SUBST_ALL_TAC >>
  gvs[core_ready_value_def]
QED

Theorem core_flow_result_conversion:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty (ConvertOperation dst a)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (ConvertOperation dst a)) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (ConvertOperation dst a)) st gas)
Proof
  simp[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def,
       core_operation_atoms_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  ‘ty = SingleType dst’ by fs[wf_core_operation_def] >> gvs[] >>
  ‘core_binding_type env dst’ by fs[wf_core_value_type_def] >>
  drule_all core_flow_convert_source >>
  disch_then (qx_choose_then ‘src’ (qx_choose_then ‘v’ (CONJUNCTS_THEN ASSUME_TAC))) >>
  Cases_on ‘core_flow_binding_type ctx a = SOME (SingleType dst)’
  >- (gvs[] >>
      ‘eval_pure_operation env st.scopes (ConvertOperation dst a) = ValueOk v’ by
        (Cases_on ‘v’ >>
         gvs[eval_pure_operation_def, core_runtime_value_type_def, value_has_type_def,
             scalar_outcome_value_def] >>
         drule_all core_scalar_type_binding >> strip_tac >>
         drule_all scalar_conversion_identity >> simp[scalar_outcome_value_def]) >>
      simp[Once eval_block_def, simple_stmt_def, eval_operation_def, outcome_result_def] >>
      irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >>
      irule core_flow_state_define >> fs[fresh_core_id_def]) >>
  fs[AllCaseEqs(), core_flow_operands_ready_def] >>
  ‘core_ready_value env heap st.frame.self_address v’ by
    (irule (CONJUNCT1 core_flow_ready_sound) >>
     qexistsl_tac [‘core_flow_atom flow a’,‘flow’,‘ghost’] >> fs[core_flow_state_typed_def]) >>
  (Cases_on ‘v’
   >- (fs[core_runtime_value_type_def, value_has_type_def] >>
       mp_tac (Q.INST [‘self’ |-> ‘st.frame.self_address’] core_flow_convert_ready_scalar) >>
       simp[] >>
       Cases_on ‘eval_conversion env src dst s’ >> simp[] >> rpt strip_tac >>
       simp[Once eval_block_def, simple_stmt_def, eval_operation_def, eval_pure_operation_def,
            outcome_result_def, scalar_outcome_value_def]
       >- (irule core_flow_define_ready >> simp[core_runtime_value_type_def, value_has_type_def] >>
           qexists_tac ‘ghost’ >> simp[]) >>
       simp[core_flow_result_typed_def, abrupt_result_def])
   >- (fs[core_runtime_value_type_def, core_ready_value_def] >>
       Cases_on ‘src = dst’
       >- (fs[] >>
           simp[Once eval_block_def, simple_stmt_def, eval_operation_def, eval_pure_operation_def,
                outcome_result_def] >>
           irule core_flow_define_ready >> simp[core_runtime_value_type_def, core_ready_value_def] >>
           qexists_tac ‘ghost’ >> simp[]) >>
       rename1 ‘eval_atom st.scopes a = SOME (ReferenceValue ref)’ >>
       mp_tac (Q.INST [‘self’ |-> ‘st.frame.self_address’] core_flow_convert_ready_reference) >>
       simp[] >> strip_tac >>
       simp[Once eval_block_def, simple_stmt_def, eval_operation_def, eval_pure_operation_def,
            outcome_result_def] >>
       irule core_flow_define_ready >> simp[core_runtime_value_type_def, core_ready_value_def] >>
       qexists_tac ‘ghost’ >> simp[]) >>
   fs[core_runtime_value_type_def, value_has_type_def])
QED

Triviality core_flow_writable_target:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ ALOOKUP ctx.targets t = SOME ty ∧
  core_flow_write creation t input flow = SOME out ⇒
  (∃x. ALOOKUP flow.captured t = SOME (CoreBindingTarget x) ∧
       FLOOKUP st.targets (ast_key t) = SOME (BindTarget x) ∧
       ALOOKUP ctx.bindings x = SOME (SingleType ty) ∧ out = core_flow_set_value x input flow) ∨
  ∃ref. FLOOKUP st.targets (ast_key t) = SOME (ValueTarget ref) ∧
        core_reference_type env heap ty ref ∧
        (case ref of CalldataReference _ _ _ => F | ImmutableReference _ => creation ∧ out = flow | _ => T)
Proof
  strip_tac >> fs[core_flow_state_typed_def] >>
  qpat_x_assum ‘∀t ty. ALOOKUP ctx.targets t = SOME ty ⇒ _’ drule >>
  Cases_on ‘ALOOKUP flow.captured t’
  >- gvs[core_flow_write_def] >>
  rename1 ‘ALOOKUP flow.captured t = SOME dest’ >> Cases_on ‘dest’ >> fs[]
  >- (Cases_on ‘input’ >> gvs[core_flow_write_def, AllCaseEqs()]) >>
  rename1 ‘CoreValueTarget fact’ >> Cases_on ‘fact’ >>
  gvs[core_flow_write_def, core_flow_value_typed_def, core_shell_slot_value_def, AllCaseEqs()]
  >- (strip_tac >> gvs[])
  >- (strip_tac >> gvs[]) >>
  rpt strip_tac >> gvs[core_flow_access_ok_def, AllCaseEqs()] >>
  Cases_on ‘ref’ >> gvs[core_flow_access_ok_def]
QED

Triviality core_flow_scalar_default:
  wf_core_environment env ∧ wf_core_function_ids env ∧ core_scalar_type env ty ⇒
  ∃s. default_scalar env ty = SOME s ∧ scalar_has_type env ty s ∧
      core_ready_value env heap self (ScalarValue s)
Proof
  strip_tac >> drule_all default_runtime_scalar_typed >> strip_tac >>
  ‘default_scalar env ty = SOME s’ by
    (Cases_on ‘ty’ >> gvs[default_runtime_value_def, optionTheory.OPTION_MAP_EQ_SOME,
                           core_scalar_type_def, solidityASTTheory.is_value_type_def]) >>
  qexists_tac ‘s’ >> simp[] >> drule default_scalar_ready >> simp[]
QED

Triviality core_flow_reset_binding:
  wf_core_environment env ∧ wf_core_function_ids env ∧ core_scalar_type env ty ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  FLOOKUP st.targets (ast_key t) = SOME (BindTarget x) ∧
  ALOOKUP ctx.bindings x = SOME (SingleType ty) ⇒
  core_flow_result_typed env boundary heap ctx ctx outer
    (core_flow_normal (SOME (core_flow_set_value x CoreReady flow)))
    (eval_stmt n env (ResetTargetStmt t ty) st gas)
Proof
  strip_tac >> drule_all core_flow_scalar_default >>
  disch_then (qspecl_then [‘st.frame.self_address’,‘heap’] strip_assume_tac) >>
  ‘core_runtime_value_type env heap (SingleType ty) (ScalarValue s) ∧
   core_flow_value_typed env heap st.frame.self_address flow ghost CoreReady (ScalarValue s)’ by
    simp[core_runtime_value_type_def, value_has_type_def, core_flow_value_typed_def] >>
  drule_all core_flow_state_update_binding >> strip_tac >>
  simp[Once eval_block_def, simple_stmt_def, reset_target_def, write_target_value_def] >>
  irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> simp[]
QED

Triviality core_flow_reset_immutable:
  wf_core_environment env ∧ wf_core_function_ids env ∧ creation_immutables_typed env st ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  FLOOKUP st.targets (ast_key t) = SOME (ValueTarget (ImmutableReference id)) ∧
  ALOOKUP env.immutables id = SOME ty ⇒
  core_flow_result_typed env boundary heap ctx ctx outer (core_flow_normal (SOME flow))
    (eval_stmt n env (ResetTargetStmt t ty) st gas) ∧
  creation_immutables_typed env (eval_stmt n env (ResetTargetStmt t ty) st gas).state
Proof
  strip_tac >>
  ‘core_scalar_type env ty’ by
    (fs[wf_core_environment_def, listTheory.EVERY_MEM, pairTheory.FORALL_PROD] >>
     drule alistTheory.ALOOKUP_MEM >>
     disch_then (fn th => qpat_x_assum ‘∀x ty. MEM (x,ty) env.immutables ⇒ _’
       (mp_tac o C MATCH_MP th o Q.SPECL [‘id’,‘ty’])) >>
     simp[reference_scalar_type_def]) >>
  drule_all core_flow_scalar_default >>
  disch_then (qspecl_then [‘st.frame.self_address’,‘heap’] strip_assume_tac) >>
  ‘core_immutable_value_typed env ty s’ by metis_tac[core_immutable_value_ready] >>
  ‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
  drule_all write_creation_immutable >> strip_tac >>
  ‘eval_stmt n env (ResetTargetStmt t ty) st gas = normal_result next gas’ by
    simp[Once eval_block_def, simple_stmt_def, reset_target_def] >>
  ‘(normal_result next gas).state = next’ by simp[normal_result_def] >>
  simp[] >>
  irule core_flow_result_normal_at >>
  qexists_tac ‘ghost’ >> irule core_flow_state_heap_extends >> simp[] >>
  qexistsl_tac [‘heap’,‘st’] >> simp[]
QED

Triviality transient_reset_type:
  IS_SOME (storage_bytes ty) ⇒ ¬located_type_ok env StorageLoc ty
Proof
  Cases_on ‘ty’ >>
  simp[storage_bytes_def, located_type_ok_def, located_layout_ok_def,
       located_object_shape_def, byte_sequence_type_def] >>
  rename1 ‘FunctionT kind _ _ _’ >> Cases_on ‘kind’ >> simp[]
QED

Triviality core_flow_reset_transient:
  wf_core_environment env ∧ wf_core_function_ids env ∧ core_scalar_type env ty ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  FLOOKUP st.targets (ast_key t) = SOME
    (ValueTarget (StorageReference TransientStorage addr slot offset ty layout)) ∧
  IS_SOME (storage_bytes ty) ⇒
  core_flow_result_typed env boundary heap ctx ctx outer (core_flow_normal (SOME flow))
    (eval_stmt n env (ResetTargetStmt t ty) st gas)
Proof
  strip_tac >> drule_all core_flow_scalar_default >>
  disch_then (qspecl_then [‘st.frame.self_address’,‘heap’] strip_assume_tac) >>
  ‘∀f. s = InternalFunctionValue (INL f) ⇒ IS_SOME (ALOOKUP env.function_ids f)’ by
    (rpt strip_tac >> gvs[core_ready_value_def]) >>
  ‘∀word. ∃next. write_storage_word env word offset ty s = SOME next’ by
    (gen_tac >> irule write_storage_word_scalar >> fs[optionTheory.IS_SOME_EXISTS] >> metis_tac[]) >>
  simp[Once eval_block_def, simple_stmt_def, reset_target_def, write_target_value_def] >>
  Cases_on ‘st.frame.static_context’
  >- (first_x_assum (qspec_then ‘0w’ strip_assume_tac) >>
      simp[static_storage_write_def, core_flow_result_typed_def, abrupt_result_def]) >>
  simp[] >>
  first_x_assum (qspec_then ‘lookup_storage slot (lookup_transient_storage addr st.world.transient)’ strip_assume_tac) >>
  simp[] >> irule core_flow_result_normal_at >> qexists_tac ‘ghost’ >> simp[]
QED

Theorem core_flow_result_reset:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  (creation ⇒ creation_immutables_typed env st) ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [ResetTargetStmt t ty] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (ResetTargetStmt t ty) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (ResetTargetStmt t ty) st gas)
Proof
  strip_tac >>
  ‘ALOOKUP ctx.targets t = SOME ty ∧ next = ctx’ by
    fs[check_core_stmts_def, AllCaseEqs()] >>
  ‘∃out. core_flow_write creation t CoreReady flow = SOME out ∧ exits = core_flow_normal (SOME out)’ by
    (Cases_on ‘core_flow_write creation t CoreReady flow’ >>
     fs[core_flow_check_leaf_def]) >>
  drule_all core_flow_writable_target >> strip_tac
  >- (‘core_scalar_type env ty’ by
        (‘core_bindings_typed (core_runtime_value_type env heap) ctx st.scopes’ by
           metis_tac[core_flow_state_typed_def, core_scope_frame_bindings_typed] >>
         fs[core_bindings_typed_def] >> first_x_assum drule >>
         rpt strip_tac >>
         Cases_on ‘ty’ >> Cases_on ‘b.binding_value’ >>
         gvs[check_core_stmts_def, AllCaseEqs(), core_scalar_type_def,
             solidityASTTheory.is_value_type_def,
             located_type_ok_def, located_layout_ok_def, located_object_shape_def,
             byte_sequence_type_def, core_runtime_value_type_def, value_has_type_def,
             scalar_has_type_def, elementary_scalar_has_type_def]) >>
      gvs[] >> irule core_flow_reset_binding >> simp[] >> metis_tac[]) >>
  Cases_on ‘ref’ >> gvs[]
  >- (rename1 ‘StorageReference backend _ _ _ _ _’ >> Cases_on ‘backend’
      >- (irule core_flow_result_reset_storage >> simp[] >> metis_tac[]) >>
      fs[core_reference_type_def, value_has_type_def] >>
      ‘core_scalar_type env ty’ by
        (drule_then (qspec_then ‘env’ assume_tac) transient_reset_type >>
         fs[check_core_stmts_def, AllCaseEqs()] >> Cases_on ‘ty’ >> gvs[]) >>
      ‘out = flow’ by
        (fs[core_flow_state_typed_def] >>
         qpat_x_assum ‘∀t ty. ALOOKUP ctx.targets t = SOME ty ⇒ _’ drule >>
         Cases_on ‘ALOOKUP flow.captured t’ >> gvs[] >>
         rename1 ‘ALOOKUP flow.captured t = SOME target’ >> Cases_on ‘target’ >>
         rpt strip_tac >> gvs[] >>
         rename1 ‘CoreValueTarget fact’ >> Cases_on ‘fact’ >>
         gvs[core_flow_write_def, core_flow_value_typed_def, core_shell_slot_value_def, AllCaseEqs()] >>
         rename1 ‘core_flow_access_ok access _’ >> Cases_on ‘access’ >>
         gvs[core_flow_access_ok_def]) >>
      gvs[] >> irule core_flow_reset_transient >> simp[] >> metis_tac[])
  >- (irule core_flow_result_write_memory_byte >> simp[] >>
      metis_tac[])
  >- (irule core_flow_result_reset_memory_word >> simp[] >> metis_tac[]) >>
  fs[core_reference_type_def] >> gvs[] >>
  irule (CONJUNCT1 (UNDISCH core_flow_reset_immutable) |> DISCH_ALL) >>
  simp[] >> metis_tac[]
QED

Theorem core_flow_result_write:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  (creation ⇒ creation_immutables_typed env st) ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [stmt] = SOME next ∧
  core_flow_check_leaf env creation ctx flow stmt = SOME exits ∧
  (stmt = BindReferenceStmt t ty a ∨ stmt = WriteScalarStmt t ty a) ⇒
  core_flow_result_typed env boundary heap ctx next outer exits (eval_stmt n env stmt st gas)
Proof
  rpt (disch_then (CONJUNCTS_THEN2 ASSUME_TAC mp_tac)) >> strip_tac >>
  ‘ALOOKUP ctx.targets t = SOME ty’ by gvs[check_core_stmts_def, AllCaseEqs()] >>
  ‘∃out. core_flow_write creation t (core_flow_atom flow a) flow = SOME out’ by
    (Cases_on ‘core_flow_write creation t (core_flow_atom flow a) flow’ >>
     gvs[core_flow_check_leaf_def]) >>
  (drule_all core_flow_writable_target >> strip_tac
   >- (irule core_flow_result_write_binding >> simp[] >> metis_tac[]) >>
   Cases_on ‘ref’ >> gvs[]
   >- (‘¬located_value_type ty’ by
         (fs[core_reference_type_def, value_has_type_def] >>
          Cases_on ‘ty’ >> gvs[located_value_type_def, storage_type_ok_def, elementary_storage_type_ok_def]) >>
       gvs[check_core_stmts_def, AllCaseEqs()] >>
       irule core_flow_result_write_storage >> simp[check_core_stmts_def] >> metis_tac[])
   >- (‘¬located_value_type ty’ by
         fs[core_reference_type_def, located_value_type_def] >>
       gvs[check_core_stmts_def, AllCaseEqs()] >>
       irule core_flow_result_write_memory_byte >> simp[check_core_stmts_def] >> metis_tac[])
   >- (irule core_flow_result_write_memory_word >> simp[] >> metis_tac[]) >>
   ‘¬located_value_type ty’ by
     (fs[core_reference_type_def, wf_core_environment_def, listTheory.EVERY_MEM, pairTheory.FORALL_PROD] >>
      drule alistTheory.ALOOKUP_MEM >> strip_tac >>
      ‘reference_scalar_type env ty’ by res_tac >>
      Cases_on ‘ty’ >> gvs[located_value_type_def, reference_scalar_type_def,
                            core_scalar_type_def, solidityASTTheory.is_value_type_def]) >>
   gvs[check_core_stmts_def, AllCaseEqs()] >>
   irule (CONJUNCT1 (UNDISCH core_flow_result_write_immutable) |> DISCH_ALL) >>
   simp[check_core_stmts_def] >> metis_tac[])

QED

Theorem core_flow_result_index:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  (st.band.violated ⇒ boundary "unsupported: reserved or out-of-range memory") ∧ boundary "bad storage read" ∧
  check_core_stmts env ctx [DefineStmt x ty (ArrayIndexOperation a index)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (ArrayIndexOperation a index)) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (ArrayIndexOperation a index)) st gas)
Proof
  strip_tac >> Cases_on ‘a’
  >- (rename1 ‘BoundAtom root’ >>
      ‘∃item. ALOOKUP ctx.bindings root = SOME (SingleType item) ∧
         IS_SOME (indexed_element_type item)’ by
        (fs[check_core_stmts_def, AllCaseEqs(), wf_core_operation_def] >>
         Cases_on ‘ALOOKUP ctx.bindings root’ >> gvs[] >>
         rename1 ‘ALOOKUP ctx.bindings root = SOME aty’ >> Cases_on ‘aty’ >> gvs[] >>
         rename1 ‘indexed_element_type item’ >> Cases_on ‘indexed_element_type item’ >> fs[]) >>
      ‘(∃k. item = FixedBytesT k ∧ valid_fixed_bytes_width k) ∨
       (∃loc. item = LocatedT loc BytesT) ∨
       (∃loc elem len. item = LocatedT loc (ArrayT elem len))’ by
        (Cases_on ‘item’ >> fs[indexed_element_type_def, AllCaseEqs()]
         >- (Cases_on ‘valid_fixed_bytes_width n’ >> fs[]) >>
         rename1 ‘LocatedT loc obj’ >> Cases_on ‘obj’ >>
         gvs[indexed_element_type_def, AllCaseEqs()]) >>
      gvs[]
      >- (‘ty = SingleType (FixedBytesT 1)’ by
            fs[check_core_stmts_def, AllCaseEqs(), wf_core_operation_def, indexed_element_type_def] >>
          gvs[] >> irule core_flow_result_index_fixed_bytes >>
          fs[wf_core_atom_def] >> metis_tac[]) >>
      Cases_on ‘loc’ >>
      metis_tac[core_flow_result_index_storage, core_flow_result_index_memory_bytes,
        core_flow_result_index_memory_array, core_flow_result_index_calldata_bytes,
        core_flow_result_index_calldata_array]) >>
  rename1 ‘ConstantAtom scalar’ >> Cases_on ‘scalar’ >>
  fs[check_core_stmts_def, AllCaseEqs(), wf_core_operation_def] >> gvs[] >>
  irule core_flow_result_index_fixed_bytes >>
  simp[check_core_stmts_def, wf_core_operation_def, wf_core_atom_def,
       scalar_has_type_def, elementary_scalar_has_type_def] >> metis_tac[]
QED

Theorem core_flow_result_capture_field:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  (st.band.violated ⇒ boundary "unsupported: reserved or out-of-range memory") ∧
  check_core_stmts env ctx [CaptureReferenceFieldStmt t a nav] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (CaptureReferenceFieldStmt t a nav) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (CaptureReferenceFieldStmt t a nav) st gas)
Proof
  strip_tac >> Cases_on ‘nav’
  >- (irule core_flow_result_capture_memory_field >> metis_tac[]) >>
  ‘∃root. a = BoundAtom root ∧
     (ALOOKUP ctx.bindings root = SOME (SingleType (LocatedT MemoryLoc BytesT)) ∨
      ∃item len. ALOOKUP ctx.bindings root =
        SOME (SingleType (LocatedT MemoryLoc (ArrayT item len))))’ by
    (Cases_on ‘a’ >> fs[check_core_stmts_def, AllCaseEqs()] >> gvs[]) >>
  gvs[]
  >- (irule core_flow_result_capture_memory_byte >> metis_tac[]) >>
  irule core_flow_result_capture_memory_array >> metis_tac[]
QED

Theorem core_flow_result_navigate:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  (st.band.violated ⇒ boundary "unsupported: reserved or out-of-range memory") ∧
  boundary "unsupported: a stored sequence of 2^64 or more elements encoded to memory" ∧
  check_core_stmts env ctx [DefineStmt x ty (NavigateOperation item a nav)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (NavigateOperation item a nav)) =
    SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (NavigateOperation item a nav)) st gas)
Proof
  strip_tac >> Cases_on ‘a’
  >- (rename1 ‘BoundAtom id’ >> Cases_on ‘nav’
      >- (‘(∃s. ALOOKUP ctx.bindings id = SOME (SingleType (LocatedT MemoryLoc (StructT s)))) ∨
          (∃s. ALOOKUP ctx.bindings id = SOME (SingleType (LocatedT CalldataLoc (StructT s)))) ∨
          (∃s. storage_base (ALOOKUP ctx.bindings id) = SOME (StructT s))’ by
            (fs[check_core_stmts_def, wf_core_operation_def, AllCaseEqs()] >>
             Cases_on ‘ALOOKUP ctx.bindings id’ >> gvs[storage_base_def, AllCaseEqs()] >>
             rename1 ‘ALOOKUP ctx.bindings id = SOME bty’ >> Cases_on ‘bty’ >>
             gvs[storage_base_def, AllCaseEqs()]
             >- (rename1 ‘ALOOKUP ctx.bindings id = SOME (SingleType sty)’ >>
                 Cases_on ‘sty’ >> gvs[storage_base_def, AllCaseEqs()] >>
                 rename1 ‘ALOOKUP ctx.bindings id = SOME (SingleType (LocatedT loc obj))’ >>
                 Cases_on ‘loc’ >> Cases_on ‘obj’ >> gvs[storage_base_def, AllCaseEqs()]) >>
             rename1 ‘ALOOKUP ctx.bindings id = SOME (ReferenceType rty)’ >>
             Cases_on ‘rty’ >> gvs[storage_base_def, AllCaseEqs()]) >>
          rpt strip_tac
          >- metis_tac[core_flow_result_navigate_memory_field]
          >- metis_tac[core_flow_result_navigate_calldata_field] >>
          metis_tac[core_flow_result_navigate_storage_field]) >>
      ‘ALOOKUP ctx.bindings id = SOME (SingleType (LocatedT MemoryLoc BytesT)) ∨
       (∃k v. storage_base (ALOOKUP ctx.bindings id) = SOME (MappingT k v)) ∨
       (∃e len. storage_base (ALOOKUP ctx.bindings id) = SOME (ArrayT e len)) ∨
       storage_base (ALOOKUP ctx.bindings id) = SOME BytesT’ by
        (fs[check_core_stmts_def, wf_core_operation_def, AllCaseEqs()] >>
             Cases_on ‘ALOOKUP ctx.bindings id’ >> gvs[storage_base_def, AllCaseEqs()] >>
             rename1 ‘ALOOKUP ctx.bindings id = SOME bty’ >> Cases_on ‘bty’ >>
             gvs[storage_base_def, AllCaseEqs()]
             >- (rename1 ‘ALOOKUP ctx.bindings id = SOME (SingleType sty)’ >>
                 Cases_on ‘sty’ >> gvs[storage_base_def, AllCaseEqs()] >>
                 rename1 ‘ALOOKUP ctx.bindings id = SOME (SingleType (LocatedT loc obj))’ >>
                 Cases_on ‘loc’ >> Cases_on ‘obj’ >> gvs[storage_base_def, AllCaseEqs()]) >>
             rename1 ‘ALOOKUP ctx.bindings id = SOME (ReferenceType rty)’ >>
             Cases_on ‘rty’ >> gvs[storage_base_def, AllCaseEqs()]) >>
      rpt strip_tac
      >- metis_tac[core_flow_result_navigate_memory_byte]
      >- metis_tac[core_flow_result_navigate_mapping] >>
      irule core_flow_result_navigate_storage_index >> simp[] >> metis_tac[]) >>
  Cases_on ‘nav’ >> fs[check_core_stmts_def, wf_core_operation_def, AllCaseEqs()]
QED

Theorem core_flow_result_copy_contents:
  wf_core_environment env ∧ core_safety_environment env ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  (∀reason. storage_abi_boundary reason ⇒ boundary reason) ∧
  check_core_stmts env ctx [CopyContentsStmt guard src dst a b] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (CopyContentsStmt guard src dst a b) = SOME exits ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (CopyContentsStmt guard src dst a b) st gas)
Proof
  strip_tac >>
  ‘∃loc item dest. src = LocatedT loc item ∧ dst = LocatedT StorageLoc dest’ by
    (qpat_x_assum ‘check_core_stmts _ _ _ = _’ mp_tac >>
     simp[check_core_stmts_def] >>
     Cases_on ‘src’ >> simp[] >> Cases_on ‘dst’ >> simp[] >>
     rename1 ‘wf_core_atom env ctx (SingleType (LocatedT loc _)) b’ >>
     Cases_on ‘loc’ >> simp[]) >>
  gvs[] >>
  Cases_on ‘byte_sequence_type item’
  >- metis_tac[core_flow_result_copy_storage_bytes] >>
  irule core_flow_result_copy_storage_objects >> simp[] >> metis_tac[]
QED

Triviality checked_builtin_arity:
  check_core_stmts env ctx [DefineStmt x ty (BuiltinOperation op args)] = SOME next ⇒
  LENGTH args = if op = EcrecoverBuiltin then 4 else 1
Proof
  Cases_on ‘op’ >>
  simp[check_core_stmts_def, AllCaseEqs(), wf_core_operation_def, builtin_signature_def] >>
  rpt strip_tac >> imp_res_tac listTheory.LIST_REL_LENGTH >> fs[]
QED

Triviality core_flow_result_builtin:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [DefineStmt x ty (BuiltinOperation op args)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (BuiltinOperation op args)) =
    SOME exits ∧
  boundary "unsupported: a stored sequence of 2^64 or more elements encoded to memory" ∧
  boundary "sha256 precompile call outside the model" ∧ boundary "sha256 precompile call failed" ∧
  boundary "ripemd160 precompile call outside the model" ∧ boundary "ripemd160 precompile call failed" ∧
  boundary "ecrecover precompile call outside the model" ∧ boundary "ecrecover precompile call failed" ⇒
  core_flow_result_typed env boundary heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty (BuiltinOperation op args)) st gas)
Proof
  strip_tac >> drule checked_builtin_arity >> strip_tac >>
  Cases_on ‘op = EcrecoverBuiltin’
  >- (gvs[listTheory.LENGTH_EQ_NUM_compute] >> metis_tac[core_flow_result_ecrecover]) >>
  gvs[listTheory.LENGTH_EQ_NUM_compute] >>
  Cases_on ‘op’ >> gvs[]
  >- (irule core_flow_result_hash_builtin >> simp[] >> metis_tac[])
  >- (irule core_flow_result_address_builtin >> simp[] >> metis_tac[])
  >- (irule core_flow_result_address_builtin >> simp[] >> metis_tac[])
  >- (irule core_flow_result_address_builtin >> simp[] >> metis_tac[])
  >- (irule core_flow_result_packed_precompile >> simp[] >> metis_tac[])
  >- (irule core_flow_result_number_builtin >> simp[] >> metis_tac[])
  >- (irule core_flow_result_address_builtin >> simp[] >> metis_tac[])
  >- (irule core_flow_result_number_builtin >> simp[] >> metis_tac[])
  >- (irule core_flow_result_packed_precompile >> simp[] >> metis_tac[]) >>
  irule core_flow_result_hash_builtin >> simp[] >> metis_tac[]
QED

Definition core_evaluation_boundary_def:
  core_evaluation_boundary (reserve : num) reason ⇔
    indexed_event_boundary reason ∨
    reason = "unsupported: reserved or out-of-range memory" ∨
    MEM reason
      ["unsupported: ABI encoding of 2^64 or more bytes";
       "unsupported: a partial in-place encoding of a packed array";
       "call outside the model"; "creation outside the model"; "missing call outcome";
       "inconsistent static call outcome"; "missing gasleft observation";
       "sha256 precompile call outside the model"; "sha256 precompile call failed";
       "ripemd160 precompile call outside the model"; "ripemd160 precompile call failed";
       "ecrecover precompile call outside the model"; "ecrecover precompile call failed"]
End

Triviality core_flow_result_operation:
  wf_core_environment env ∧ core_safety_environment env ∧
  core_flow_shape ctx flow ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  core_flow_phase_typed env creation st ∧ LENGTH st.frame.call_data < 2 ** 64 ∧
  check_core_stmts env ctx [DefineStmt x ty op] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty op) = SOME exits ∧
  (case op of InternalCallOperation _ _ => F | FunctionValueCallOperation _ _ => F | _ => T) ⇒
  core_flow_result_typed env (core_evaluation_boundary st.band.reserve) heap ctx next outer exits
    (eval_stmt n env (DefineStmt x ty op) st gas)
Proof
  strip_tac >>
  ‘wf_core_function_ids env’ by fs[core_safety_environment_def] >>
  ‘case st.immutables of NONE => creation_immutables_typed env st
                        | SOME imm => deployed_immutables_typed env imm’ by
    (Cases_on ‘creation’ >> fs[core_flow_phase_typed_def, creation_immutables_typed_def]) >>
  Cases_on ‘op’ >> fs[]
  >- (irule core_flow_result_pure_definitions >> simp[] >> metis_tac[])
  >- (irule core_flow_result_conversion >> metis_tac[])
  >- (irule core_flow_result_pure_definitions >> simp[] >> metis_tac[])
  >- (irule core_flow_result_pure_definitions >> simp[] >> metis_tac[])
  >- (irule core_flow_result_read >>
      simp[core_evaluation_boundary_def, indexed_event_boundary_def, storage_abi_boundary_def] >>
      metis_tac[])
  >- (irule core_flow_result_storage_slot >> metis_tac[])
  >- (irule core_flow_result_declared_reference >> simp[] >> metis_tac[])
  >- (irule core_flow_result_declared_reference >> simp[] >> metis_tac[])
  >- (irule core_flow_result_navigate >>
      simp[core_evaluation_boundary_def, indexed_event_boundary_def, storage_abi_boundary_def] >>
      metis_tac[])
  >- (irule core_flow_result_default_memory >> simp[core_evaluation_boundary_def] >> metis_tac[])
  >- (irule core_flow_result_default_reference >> metis_tac[])
  >- (irule core_flow_result_literal_bytes >> simp[] >> metis_tac[])
  >- (irule core_flow_result_literal_bytes >> simp[] >> metis_tac[])
  >- (irule core_flow_result_allocate_memory >> simp[core_evaluation_boundary_def] >> metis_tac[])
  >- (irule core_flow_result_bytes_to_fixed >> metis_tac[])
  >- (irule core_flow_result_index >>
      simp[core_evaluation_boundary_def, indexed_event_boundary_def, storage_abi_boundary_def] >>
      metis_tac[])
  >- (irule core_flow_result_calldata_slice >> metis_tac[])
  >- (irule core_flow_result_copy_to_memory >>
      simp[core_evaluation_boundary_def, indexed_event_boundary_def] >> metis_tac[])
  >- (irule core_flow_result_array_length >> metis_tac[])
  >- (irule core_flow_result_builtin >>
      simp[core_evaluation_boundary_def, indexed_event_boundary_def, storage_abi_boundary_def] >>
      metis_tac[])
  >- (irule core_flow_result_abi_encode >>
      simp[core_evaluation_boundary_def, indexed_event_boundary_def] >> metis_tac[])
  >- (irule core_flow_result_abi_encode_packed >>
      simp[core_evaluation_boundary_def, indexed_event_boundary_def] >> metis_tac[])
  >- (irule core_flow_result_abi_decode >> simp[core_evaluation_boundary_def] >> metis_tac[])
  >- (irule core_flow_result_try_decode_error >> simp[core_evaluation_boundary_def] >> metis_tac[])
  >- (irule core_flow_result_materialize_revert_data >> metis_tac[])
  >- (irule core_flow_result_array_push >> metis_tac[])
  >- (irule core_flow_result_array_pop >> metis_tac[])
  >- (irule core_flow_result_external_function >> metis_tac[])
  >- (irule core_flow_result_function_member >> metis_tac[])
  >- (irule core_flow_result_external_call_band >>
      simp[core_evaluation_boundary_def, indexed_event_boundary_def] >> metis_tac[])
  >- (irule core_flow_result_low_level_call >>
      simp[core_evaluation_boundary_def, indexed_event_boundary_def, storage_abi_boundary_def] >>
      metis_tac[])
  >- (irule (Q.INST [‘catching’ |-> ‘F’] core_flow_result_create) >>
      simp[core_evaluation_boundary_def, indexed_event_boundary_def] >> metis_tac[])
  >- (irule (Q.INST [‘catching’ |-> ‘T’] core_flow_result_create) >>
      simp[core_evaluation_boundary_def, indexed_event_boundary_def] >> metis_tac[])
  >- (irule core_flow_result_transfer >> simp[core_evaluation_boundary_def] >> metis_tac[])
  >- (irule core_flow_result_self_destruct >> metis_tac[])
  >- (irule core_flow_result_try_external_call_band >>
      simp[core_evaluation_boundary_def, indexed_event_boundary_def] >> metis_tac[])
  >- (irule core_flow_result_environment >> simp[core_evaluation_boundary_def] >> metis_tac[]) >>
  fs[check_core_stmts_def, wf_core_operation_def, AllCaseEqs()]
QED

Theorem core_flow_result_leaf:
  wf_core_environment env ∧ core_safety_environment env ∧
  core_flow_shape ctx flow ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  core_flow_phase_typed env creation st ∧ LENGTH st.frame.call_data < 2 ** 64 ∧
  check_core_stmts env ctx [stmt] = SOME next ∧
  core_flow_check_leaf env creation ctx flow stmt = SOME exits ∧
  (case stmt of DefineStmt _ _ op =>
     (case op of InternalCallOperation _ _ => F | FunctionValueCallOperation _ _ => F | _ => T)
   | _ => T) ⇒
  core_flow_result_typed env (core_evaluation_boundary st.band.reserve) heap ctx next outer exits
    (eval_stmt n env stmt st gas)
Proof
  strip_tac >>
  ‘wf_core_function_ids env’ by fs[core_safety_environment_def] >>
  ‘creation ⇒ creation_immutables_typed env st’ by (strip_tac >> fs[core_flow_phase_typed_def]) >>
  Cases_on ‘stmt’ >> fs[]
  >- (irule core_flow_result_operation >> simp[] >> metis_tac[])
  >- (irule core_flow_result_capture_binding >> metis_tac[])
  >- (irule core_flow_result_capture_value >> metis_tac[])
  >- (irule core_flow_result_capture_field >> simp[core_evaluation_boundary_def] >> metis_tac[])
  >- (irule core_flow_result_reset >> metis_tac[])
  >- (irule core_flow_result_write >> simp[] >> metis_tac[])
  >- (irule core_flow_result_write >> simp[] >> metis_tac[])
  >- (irule core_flow_result_copy_contents >>
      simp[core_evaluation_boundary_def, indexed_event_boundary_def] >> metis_tac[])
  >- fs[core_flow_check_leaf_def]
  >- fs[core_flow_check_leaf_def]
  >- (irule core_flow_result_return >> metis_tac[])
  >- (irule core_flow_result_terminal >> simp[] >> metis_tac[])
  >- (irule core_flow_result_terminal >> simp[] >> metis_tac[])
  >- (irule core_flow_result_terminal >> simp[] >> metis_tac[])
  >- (irule core_flow_result_revert_error >>
      simp[core_evaluation_boundary_def, indexed_event_boundary_def] >> metis_tac[])
  >- (irule core_flow_result_terminal >> simp[] >> metis_tac[])
  >- (irule core_flow_result_emit >> simp[core_evaluation_boundary_def] >> metis_tac[]) >>
  fs[core_flow_check_leaf_def]
QED
