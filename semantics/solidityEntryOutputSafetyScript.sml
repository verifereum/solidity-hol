Theory solidityEntryOutputSafety
Ancestors
  solidityABI solidityABIEncodeSafety solidityAST solidityBandProps solidityCoreWf
  solidityEntry solidityEntryProps solidityEntrySafety solidityEvaluator
  solidityFlowSafety solidityImmutableSafety solidityMemory solidityMemorySafety solidityScalar solidityState
  solidityStorageSafety yulEvaluator integer words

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

Triviality memory_touch_empty_band:
  st.band.reserve = 0 ⇒ (memory_touch p n st).band = st.band
Proof
  simp[memory_touch_def, band_overlaps_def]
QED

Triviality memory_write_empty_band:
  st.band.reserve = 0 ⇒ (memory_write p bs st).band = st.band
Proof
  simp[memory_write_def, memory_touch_empty_band]
QED

Triviality apply_writes_empty_band:
  ∀ws st p. st.band.reserve = 0 ⇒ (apply_writes p ws st).band = st.band
Proof
  Induct >> simp[apply_writes_def] >> Cases >> rw[apply_writes_def] >>
  ‘(memory_write (p + q) r st).band = st.band’ by simp[memory_write_empty_band] >>
  metis_tac[]
QED

Triviality memory_bytes_empty_band:
  st.band.reserve = 0 ⇒ (SND (memory_bytes p st)).band = st.band
Proof
  simp[memory_bytes_def, memory_load_def, memory_read_def, LET_THM,
    memory_touch_empty_band]
QED

Triviality byte_contents_empty_band:
  st.band.reserve = 0 ∧ byte_contents st ref = INL (data,next) ⇒ next.band = st.band
Proof
  strip_tac >> Cases_on ‘ref’ >> gvs[byte_contents_def, AllCaseEqs()]
  >~ [‘storage_byte_contents’] >-
    (simp[scratch_write_def] >> BasicProvers.TOP_CASE_TAC >> simp[memory_write_empty_band]) >>
  drule memory_bytes_empty_band >> disch_then (qspec_then ‘n’ mp_tac) >> fs[Once EQ_SYM_EQ]
QED

Theorem entry_output_empty_band:
  wf_core_environment env ∧ core_heap_typed env heap st ∧
  EVERY (abi_type_ok env o external_abi_type) tys ∧
  LIST_REL (λty v. value_has_type env (SingleType ty) v) tys vs ∧
  core_ready_values env heap st.frame.self_address vs ∧ st.band.reserve = 0 ⇒
  (SND (entry_output_types env tys kind st vs)).band = st.band
Proof
  strip_tac >> Cases_on ‘kind = FallbackEntry’ >> gvs[entry_output_types_def]
  >- (Cases_on ‘vs’ >> gvs[fallback_output_def] >>
      rename1 ‘case h of _ => _’ >> Cases_on ‘t’ >> Cases_on ‘h’ >> gvs[] >>
      rename1 ‘byte_contents st ref’ >> Cases_on ‘byte_contents st ref’ >> gvs[]
      >- (rename1 ‘byte_contents st ref = INL result’ >> PairCases_on ‘result’ >>
          gvs[] >> drule_all byte_contents_empty_band >> simp[]) >>
      rename1 ‘byte_contents st ref = INR c’ >> Cases_on ‘c’ >>
      simp[completion_memory_def, memory_write_empty_band]) >>
  drule_all entry_return_values_progress >> strip_tac >> simp[] >>
  Cases_on ‘encoded_runtime_values env st (MAP external_abi_type tys) values’ >>
  rename1 ‘encoded_runtime_values _ _ _ _ = (res,next)’ >>
  drule_all encoded_runtime_values_progress >> strip_tac >>
  Cases_on ‘res’
  >- (rename1 ‘encoded_runtime_values _ _ _ _ = (INL data,next)’ >>
      PairCases_on ‘data’ >> simp[LET_THM, memory_write_empty_band]) >>
  rename1 ‘encoded_runtime_values _ _ _ _ = (INR err,next)’ >>
  PairCases_on ‘err’ >> simp[apply_writes_empty_band] >>
  Cases_on ‘err0’ >> simp[completion_memory_def, apply_writes_empty_band, memory_write_empty_band]
QED

Theorem entry_output_creation_empty:
  entry_output_types env [] CreationEntry st [] = (INL [],st)
Proof
  simp[entry_output_types_def, entry_return_values_def,
       encoded_runtime_values_def, runtime_abi_values_def, encoder_state_def,
       encoded_abi_tuple_def, encoded_abi_parts_def, memory_write_empty, LET_THM]
QED

Theorem creation_return_bindings_empty:
  wf_core_program env prog ∧ prog.creation_procedure = SOME (f,types) ∧
  lookup_procedure env f = SOME p ⇒ p.return_bindings = []
Proof
  rw[wf_core_program_def, wf_core_dispatch_def] >>
  ‘¬MEM f prog.unsupported_procedures’ by
    (fs[listTheory.EVERY_MEM] >>
     qpat_x_assum ‘∀g. MEM g prog.unsupported_procedures ⇒ _’ (qspec_then ‘f’ mp_tac) >>
     simp[optionTheory.NOT_NONE_SOME]) >>
  gvs[]
QED

Theorem run_entry_frame_success_boundary:
  initial = <|
    world := (if kind = CreationEntry then
      w with original := update_account fr.self_address empty_account_state w.original
      else w);
    frame := fr; immutables := imm; scopes := [];
    memory := FEMPTY; memory_size := 0; targets := FEMPTY;
    return_data := SOME []; band := reserved; call_outcomes := outcomes; call_trace := []
  |> ∧
  entry_memory copy initial = INL initialized ∧
  materialize_arguments env (MAP SND p.parameters) args initialized = INL (values,prepared) ∧
  invoke_source fuel env p.procedure_id values prepared gas = r ∧
  finish_source_frame w r.state.world r.completion = FrameSuccess vs final ∧
  wf_core_environment env ∧ core_heap_typed env heap r.state ∧
  LIST_REL (λty v. value_has_type env (SingleType ty) v) (MAP SND p.return_bindings) vs ∧
  core_ready_values env heap r.state.frame.self_address vs ∧
  (kind = CallEntry ⇒ EVERY (abi_type_ok env o external_abi_type) (MAP SND p.return_bindings)) ∧
  (kind = FallbackEntry ⇒ fallback_signature_ok (MAP SND p.parameters) (MAP SND p.return_bindings)) ∧
  (kind = CreationEntry ⇒ p.return_bindings = [] ∧ creation_immutables_typed env r.state) ∧
  (r.state.band.reserve = 0 ⇒ ¬r.state.band.violated) ∧
  FST (FST (run_entry_frame_with_calls fuel env p args fr w imm reserved copy kind gas outcomes nested)) =
    ContractInvalid reason ⇒
  storage_abi_boundary reason ∨
  (r.unused_gas_evidence ≠ [] ∧ reason = "unconsumed gas observation") ∨
  (r.state.band.reserve ≠ 0 ∧ (SND (entry_output env p kind r.state vs)).band.violated ∧
    reason = "unsupported: reserved memory") ∨
  (IS_SOME outcomes ∧ r.state.call_outcomes ≠ SOME [] ∧ reason = "unconsumed call outcome")
Proof
  rpt strip_tac >>
  ‘r.completion ≠ FuelExhausted ∧ ∀msg. r.completion ≠ InvalidCompletion msg’ by
    (Cases_on ‘r.completion’ >> fs[finish_source_frame_def]) >>
  ‘r.state.band.base + r.state.band.reserve ≤ FST (memory_load 64 r.state)’ by
    fs[core_heap_typed_def, core_heap_header_def] >>
  ‘EVERY (abi_type_ok env o external_abi_type) (MAP SND p.return_bindings)’ by
    (Cases_on ‘kind’ >> gvs[fallback_signature_ok_def, abi_type_ok_def, external_abi_type_def,
       abi_scalar_type_def, is_stored_scalar_type_def, located_type_ok_def,
       located_layout_ok_def, located_object_shape_def, abi_object_leaves_ok_def,
       Once memory_type_ok_def, declared_type_ok_def, byte_sequence_type_def] >>
     simp[Once mapping_reachable_def]) >>
  ‘r.state.band.reserve = 0 ⇒ ¬(SND (entry_output env p kind r.state vs)).band.violated’ by
    (strip_tac >>
     ‘(SND (entry_output env p kind r.state vs)).band = r.state.band’ by
       (simp[entry_output_def] >> irule entry_output_empty_band >> simp[] >> qexists_tac ‘heap’ >> simp[]) >>
     simp[]) >>
  ‘∀c. FST (entry_output env p kind r.state vs) = INR c ⇒
     abi_read_failure c ∨ ∃reason. c = InvalidCompletion reason ∧ storage_abi_boundary reason’ by
    (rpt strip_tac >> Cases_on ‘kind = FallbackEntry’
     >- (fs[] >> drule_all entry_output_fallback_progress >>
         disch_then (qspec_then ‘r.state’ strip_assume_tac) >> gvs[entry_output_def]) >>
     fs[entry_output_def] >> drule_all entry_output_call_completion >> simp[]) >>
  ‘kind = CreationEntry ⇒ ∃values. memory_immutables env 128 env.immutables r.state = SOME values’ by
    (strip_tac >> fs[] >> drule creation_immutables_snapshot >> simp[] >> metis_tac[]) >>
  qpat_x_assum ‘FST (FST (run_entry_frame_with_calls _ _ _ _ _ _ _ _ _ _ _ _ _)) = _’ mp_tac >>
  qpat_x_assum ‘initial = _’ SUBST_ALL_TAC >>
  PURE_ONCE_REWRITE_TAC [run_entry_frame_with_calls_def] >>
  asm_simp_tac bool_ss [LET_THM, sumTheory.sum_case_def, pairTheory.FST, pairTheory.SND,
    frame_observation_case_def] >>
  ‘r.completion = NormalCompletion ∨ r.completion = ReturnCompletion vs’ by
    (Cases_on ‘r.completion’ >> fs[finish_source_frame_def]) >>
  simp[] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[AllCaseEqs(), abi_read_failure_def]) >>
  metis_tac[]
QED

Theorem run_entry_frame_failure_boundary:
  initial = <|
    world := (if kind = CreationEntry then
      w with original := update_account fr.self_address empty_account_state w.original
      else w);
    frame := fr; immutables := imm; scopes := [];
    memory := FEMPTY; memory_size := 0; targets := FEMPTY;
    return_data := SOME []; band := reserved; call_outcomes := outcomes; call_trace := []
  |> ∧
  r = (case entry_memory copy initial of
         INR c => abrupt_result c initial gas
       | INL initialized =>
         case materialize_arguments env (MAP SND p.parameters) args initialized of
           INL (values, prepared) => invoke_source fuel env p.procedure_id values prepared gas
         | INR c => abrupt_result c initialized gas) ∧
  (∀vs final. finish_source_frame w r.state.world r.completion ≠ FrameSuccess vs final) ∧
  r.completion ≠ BreakCompletion ∧ r.completion ≠ ContinueCompletion ∧
  (r.state.band.violated ⇒ reserved.reserve ≠ 0) ∧
  FST (FST (run_entry_frame_with_calls fuel env p args fr w imm reserved copy kind gas outcomes nested)) =
    ContractInvalid reason ⇒
  r.completion = InvalidCompletion reason ∨
  (r.unused_gas_evidence ≠ [] ∧ reason = "unconsumed gas observation") ∨
  (reserved.reserve ≠ 0 ∧ r.state.band.violated ∧ reason = "unsupported: reserved memory") ∨
  (IS_SOME outcomes ∧ r.state.call_outcomes ≠ SOME [] ∧ reason = "unconsumed call outcome")
Proof
  rpt strip_tac >>
  qpat_x_assum ‘FST (FST (run_entry_frame_with_calls _ _ _ _ _ _ _ _ _ _ _ _ _)) = _’ mp_tac >>
  PURE_ONCE_REWRITE_TAC [run_entry_frame_with_calls_def] >>
  PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >>
  qpat_x_assum ‘initial = _’ (mp_tac o SYM) >>
  disch_then (PURE_REWRITE_TAC o single) >>
  qpat_x_assum ‘r = _’ (mp_tac o SYM) >>
  disch_then (PURE_REWRITE_TAC o single) >>
  Cases_on ‘r.completion’ >> gvs[finish_source_frame_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  rpt (BasicProvers.FULL_CASE_TAC >> gvs[])
QED
