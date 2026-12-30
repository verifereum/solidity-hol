Theory solidityEntryOutputSafety
Ancestors
  solidityABI solidityABIEncodeSafety solidityAST solidityBandProps solidityCoreWf
  solidityEntry solidityEntrySafety solidityEvaluator
  solidityFlowSafety solidityMemory solidityMemorySafety solidityScalar solidityState
  solidityStorageSafety integer words

Triviality entry_return_value_typed:
  abi_type_ok env (external_abi_type ty) ∧
  value_has_type env (SingleType ty) v ∧ core_ready_value env heap self v ⇒
  ∃value. (case ty of LocatedT StorageLoc item => storage_slot_value self item v
                    | _ => SOME v) = SOME value ∧
    abi_encoder_input_typed env heap (external_abi_type ty) value
Proof
  strip_tac >> Cases_on ‘ty’
  >~ [‘LocatedT loc item’] >-
    (Cases_on ‘loc’
     >~ [‘StorageLoc’] >-
       (Cases_on ‘v’ >>
        gvs[value_has_type_def, scalar_has_type_def, elementary_scalar_has_type_def] >>
        rename1 ‘ReferenceValue ref’ >> Cases_on ‘ref’ >> fs[value_has_type_def] >>
        rename1 ‘StorageReference backend owner slot offset rty layout’ >>
        Cases_on ‘backend’ >> Cases_on ‘offset’ >>
        gvs[storage_slot_value_def, external_abi_type_def, value_has_type_def,
            core_ready_value_def, core_ready_reference_def] >>
        irule abi_encoder_scalar_input >> simp[scalar_has_type_def, elementary_scalar_has_type_def,
          integer_in_range_def, integerTheory.INT_LT] >>
        qspec_then ‘slot : 256 word’ mp_tac w2n_lt >>
        simp[dimword_def, fcpTheory.index_bit0, fcpTheory.finite_bit0,
             fcpTheory.index_one, fcpTheory.finite_one]) >>
     fs[external_abi_type_def] >> irule abi_encoder_object_input >>
     simp[] >> metis_tac[]) >>
  Cases_on ‘v’ >> gvs[value_has_type_def, external_abi_type_def] >>
  irule abi_encoder_scalar_input >> simp[]
QED

Theorem entry_return_values_progress:
  ∀tys vs.
    EVERY (abi_type_ok env o external_abi_type) tys ∧
    LIST_REL (λty v. value_has_type env (SingleType ty) v) tys vs ∧
    core_ready_values env heap self vs ⇒
    ∃values. entry_return_values self tys vs = SOME values ∧
      LIST_REL (abi_encoder_input_typed env heap) (MAP external_abi_type tys) values
Proof
  Induct >> Cases_on ‘vs’ >>
  simp[entry_return_values_def, core_ready_value_def] >> rpt strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  drule_all entry_return_value_typed >> strip_tac >> simp[]
QED

Theorem entry_output_call_progress:
  wf_core_environment env ∧ core_heap_typed env heap st ∧
  EVERY (abi_type_ok env o external_abi_type) tys ∧
  LIST_REL (λty v. value_has_type env (SingleType ty) v) tys vs ∧
  core_ready_values env heap st.frame.self_address vs ∧ kind ≠ FallbackEntry ∧
  FST (entry_output_types env tys kind st vs) = INR (InvalidCompletion reason) ⇒
  storage_abi_boundary reason
Proof
  strip_tac >> drule_all entry_return_values_progress >> strip_tac >>
  Cases_on ‘encoded_runtime_values env st (MAP external_abi_type tys) values’ >>
  rename1 ‘encoded_runtime_values _ _ _ _ = (res,next)’ >>
  qpat_x_assum ‘FST (entry_output_types _ _ _ _ _) = _’ mp_tac >>
  Cases_on ‘res’ >> simp[entry_output_types_def, pairTheory.ELIM_UNCURRY]
  >- (rename1 ‘encoded_runtime_values _ _ _ _ = (INL good,next)’ >> Cases_on ‘good’ >> simp[]) >>
  rename1 ‘encoded_runtime_values _ _ _ _ = (INR bad,next)’ >> PairCases_on ‘bad’ >>
  simp[] >> strip_tac >> drule_all encoded_runtime_values_progress >> simp[]
QED

Theorem entry_output_call_completion:
  wf_core_environment env ∧ core_heap_typed env heap st ∧
  EVERY (abi_type_ok env o external_abi_type) tys ∧
  LIST_REL (λty v. value_has_type env (SingleType ty) v) tys vs ∧
  core_ready_values env heap st.frame.self_address vs ∧ kind ≠ FallbackEntry ∧
  FST (entry_output_types env tys kind st vs) = INR c ⇒
  abi_read_failure c ∨ ∃reason. c = InvalidCompletion reason ∧ storage_abi_boundary reason
Proof
  strip_tac >> drule_all entry_return_values_progress >> strip_tac >>
  Cases_on ‘encoded_runtime_values env st (MAP external_abi_type tys) values’ >>
  rename1 ‘encoded_runtime_values _ _ _ _ = (res,next)’ >>
  ‘∀writes. res ≠ INR (FuelExhausted,writes)’ by
    (gen_tac >> mp_tac (Q.INST [‘tys’ |-> ‘MAP external_abi_type tys’, ‘vs’ |-> ‘values’]
      encoded_runtime_values_no_fuel) >> simp[]) >>
  Cases_on ‘res’ >>
  gvs[entry_output_types_def, pairTheory.ELIM_UNCURRY]
  >- (rename1 ‘encoded_runtime_values _ _ _ _ = (INL good,next)’ >>
      PairCases_on ‘good’ >> gvs[]) >>
  rename1 ‘encoded_runtime_values _ _ _ _ = (INR bad,next)’ >>
  PairCases_on ‘bad’ >> gvs[] >>
  drule encoded_runtime_values_abi_outcome >> simp[abi_completion_def] >>
  disch_then strip_assume_tac >> simp[] >>
  Cases_on ‘bad0’ >> gvs[supported_completion_def] >>
  drule_all encoded_runtime_values_progress >> simp[]
QED

Theorem entry_output_fallback_progress:
  fallback_signature_ok ps tys ∧
  LIST_REL (λty v. value_has_type env (SingleType ty) v) tys vs ⇒
  ∃data next. entry_output_types env tys FallbackEntry st vs = (INL data,next)
Proof
  rw[fallback_signature_ok_def, entry_output_types_def] >>
  Cases_on ‘vs’ >> fs[fallback_output_def] >>
  rename1 ‘value_has_type env _ v’ >> Cases_on ‘v’ >>
  fs[value_has_type_def, scalar_has_type_def, elementary_scalar_has_type_def] >>
  rename1 ‘ReferenceValue ref’ >> Cases_on ‘ref’ >>
  gvs[value_has_type_def, byte_contents_def, byte_sequence_type_def, pairTheory.ELIM_UNCURRY] >>
  qmatch_goalsub_rename_tac ‘memory_bytes p st’ >> Cases_on ‘memory_bytes p st’ >> simp[]
QED

Theorem dispatch_return_types:
  wf_core_program env prog ∧ 96 ≤ reserved.base + reserved.reserve ∧
  dispatch env prog reserved fr = DispatchCall p args kind ⇒
  case kind of
    CallEntry => EVERY (abi_type_ok env) (MAP (external_abi_type o SND) p.return_bindings)
  | FallbackEntry => fallback_signature_ok (MAP SND p.parameters) (MAP SND p.return_bindings)
  | CreationEntry => F
Proof
  strip_tac >> drule_all dispatch_core_progress >>
  disch_then (qspec_then ‘fr’ mp_tac) >> simp[] >> strip_tac >>
  Cases_on ‘kind’ >> fs[] >>
  qpat_x_assum ‘dispatch _ _ _ _ = _’ mp_tac >>
  simp[dispatch_def, LET_THM] >>
  qabbrev_tac ‘entry = if 4 ≤ LENGTH fr.call_data then
    lookup_external (TAKE 4 fr.call_data) prog.external_functions else NONE’ >>
  Cases_on ‘entry’ >> simp[]
  >- (Cases_on ‘fr.call_data’ >> Cases_on ‘prog.receive_procedure’ >>
      Cases_on ‘prog.fallback_procedure’ >>
      simp[dispatch_procedure_def, LET_THM, AllCaseEqs()] >>
      TRY (rename1 ‘prog.fallback_procedure = SOME fallback’ >> PairCases_on ‘fallback’ >> simp[]) >>
      rw[] >> fs[wf_core_program_def, wf_core_dispatch_def, plain_procedure_def, AllCaseEqs()] >>
      fs[listTheory.EVERY_MEM] >> res_tac >> gvs[])
  >- (rename1 ‘Abbrev (SOME external = _)’ >>
      ‘MEM external prog.external_functions’ by
        (fs[markerTheory.Abbrev_def, AllCaseEqs()] >>
         imp_res_tac solidityEntrySafetyTheory.lookup_external_member) >>
      ‘abi_procedure env external.external_procedure ∨
       MEM external.external_procedure prog.unsupported_procedures’ by
        (fs[wf_core_program_def, wf_core_dispatch_def, listTheory.EVERY_MEM] >> res_tac) >>
      IF_CASES_TAC >> simp[] >>
      Cases_on ‘lookup_procedure env external.external_procedure’ >> simp[] >>
      IF_CASES_TAC >> simp[] >>
      rename1 ‘lookup_procedure env external.external_procedure = SOME callee’ >>
      Cases_on ‘decode_arguments env (MAP (external_abi_type o SND) callee.parameters)
        (DROP 4 fr.call_data) 4 (reserved.base + reserved.reserve) reserved’ >>
      simp[AllCaseEqs()] >> rw[] >> gvs[] >>
      ‘¬MEM external.external_procedure prog.unsupported_procedures’ by
        (fs[wf_core_program_def, listTheory.EVERY_MEM] >>
         qpat_x_assum ‘∀f. MEM f prog.unsupported_procedures ⇒ _’ (qspec_then ‘external.external_procedure’ mp_tac) >>
         simp[optionTheory.NOT_NONE_SOME]) >>
      drule_all abi_procedure_external_types >> simp[])
QED
