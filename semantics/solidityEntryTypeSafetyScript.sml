Theory solidityEntryTypeSafety
Ancestors
  solidityCore solidityCoreExecutionContext solidityCoreExecutionSafety solidityCoreFlow solidityCoreSafety solidityCoreWf solidityEntry solidityEntrySafety solidityEntryOutputSafety
  solidityEvaluator solidityFlowControl solidityImmutableMemorySafety solidityMaterializationSafety solidityMemorySafety solidityImmutableSafety solidityState solidityStorageSafety

Definition core_entry_boundary_def:
  core_entry_boundary prog creation entry reserve reason ⇔
    core_evaluation_boundary reserve reason ∨
    reason = "unconsumed gas observation" ∨
    reason = "unconsumed call outcome" ∨
    (reason = "unknown procedure" ∧ ∃f. entry = SOME f ∧ MEM f prog.unsupported_procedures) ∨
    (reason = "no creation procedure" ∧ creation ∧ prog.creation_procedure = NONE)
End

Theorem run_prepared_core_frame_boundary:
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
  wf_core_environment env ∧
  core_flow_invocation_typed env (core_evaluation_boundary reserved.reserve) heap
    (MAP SND p.return_bindings) prepared r ∧
  (kind = CallEntry ⇒ EVERY (abi_type_ok env o external_abi_type) (MAP SND p.return_bindings)) ∧
  (kind = FallbackEntry ⇒ fallback_signature_ok (MAP SND p.parameters) (MAP SND p.return_bindings)) ∧
  (kind = CreationEntry ⇒ p.return_bindings = [] ∧
    (∀vs. r.completion = ReturnCompletion vs ⇒ creation_immutables_typed env r.state)) ∧
  r.state.band.reserve = reserved.reserve ∧ (r.state.band.violated ⇒ reserved.reserve ≠ 0) ∧
  FST (FST (run_entry_frame_with_calls fuel env p args fr w imm reserved copy kind gas outcomes nested)) =
    ContractInvalid reason ⇒
  core_entry_boundary prog (kind = CreationEntry) entry reserved.reserve reason
Proof
  strip_tac >>
  Cases_on ‘∃vs. r.completion = ReturnCompletion vs’
  >- (qpat_x_assum ‘∃vs. _’ strip_assume_tac >>
      rename1 ‘r.completion = ReturnCompletion returned’ >>
      qpat_x_assum ‘core_flow_invocation_typed _ _ _ _ _ _’ mp_tac >>
      simp[core_flow_invocation_typed_def] >> strip_tac >>
      ‘LIST_REL (λty v. value_has_type env (SingleType ty) v) (MAP SND p.return_bindings) returned’ by
        (fs[listTheory.LIST_REL_MAP1, combinTheory.o_DEF] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> FIRST_ASSUM ACCEPT_TAC) >>
      ‘finish_source_frame w r.state.world r.completion = FrameSuccess returned r.state.world’ by
        simp[finish_source_frame_def] >>
      mp_tac (Q.INST [‘heap’ |-> ‘more’,‘vs’ |-> ‘returned’,‘final’ |-> ‘r.state.world’]
        run_entry_frame_success_boundary) >>
      impl_tac >- (simp[] >> strip_tac >> fs[]) >>
      simp[core_entry_boundary_def, core_evaluation_boundary_def, solidityABIEncodeSafetyTheory.indexed_event_boundary_def] >>
      metis_tac[]) >>
  ‘r.completion ≠ NormalCompletion ∧ r.completion ≠ BreakCompletion ∧ r.completion ≠ ContinueCompletion ∧
    ∀msg. r.completion = InvalidCompletion msg ⇒ core_evaluation_boundary reserved.reserve msg’ by
    (Cases_on ‘r.completion’ >> gvs[core_flow_invocation_typed_def]) >>
  ‘∀vs final. finish_source_frame w r.state.world r.completion ≠ FrameSuccess vs final’ by
    (Cases_on ‘r.completion’ >> gvs[finish_source_frame_def]) >>
  ‘r = (case entry_memory copy initial of
         INR c => abrupt_result c initial gas
       | INL initialized =>
         case materialize_arguments env (MAP SND p.parameters) args initialized of
           INL (values, prepared) => invoke_source fuel env p.procedure_id values prepared gas
         | INR c => abrupt_result c initialized gas)’ by simp[] >>
  mp_tac run_entry_frame_failure_boundary >>
  impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  rw[] >> simp[core_entry_boundary_def, core_evaluation_boundary_def] >>
  metis_tac[core_evaluation_boundary_def]
QED

Theorem call_contract_frame_boundary:
  wf_core_program (core_program_environment prog) prog ∧
  (∀p args kind.
     dispatch (core_program_environment prog) prog (runtime_band reserve) fr =
       DispatchCall p args kind ⇒
     ∀why. run_entry_with_gas fuel (core_program_environment prog) p args fr w
             (SOME imm) (runtime_band reserve) NONE kind gas = ContractInvalid why ⇒
           core_entry_boundary prog F (call_entry_id prog fr) reserve why) ∧
  call_contract_with_gas fuel prog reserve imm fr w gas = ContractInvalid reason ⇒
  core_entry_boundary prog F (call_entry_id prog fr) reserve reason
Proof
  strip_tac >>
  ‘96 ≤ (runtime_band reserve).base + (runtime_band reserve).reserve’ by
    simp[runtime_band_def] >>
  mp_tac (Q.INST [‘env’ |-> ‘core_program_environment prog’,
                 ‘reserved’ |-> ‘runtime_band reserve’] dispatch_core_progress) >> simp[] >>
  Cases_on ‘dispatch (core_program_environment prog) prog (runtime_band reserve) fr’ >>
  gvs[call_contract_with_gas_thm, unconsumed_gas_result_def, AllCaseEqs()] >>
  fs[core_entry_boundary_def]
QED

Theorem call_contract_outcomes_frame_boundary:
  wf_core_program (core_program_environment prog) prog ∧
  (∀p args kind.
     dispatch (core_program_environment prog) prog (runtime_band reserve) fr =
       DispatchCall p args kind ⇒
     ∀why. FST (FST (run_entry_frame_with_calls fuel (core_program_environment prog) p args fr w
                      (SOME imm) (runtime_band reserve) NONE kind gas (SOME outcomes) nested)) =
             ContractInvalid why ⇒
           core_entry_boundary prog F (call_entry_id prog fr) reserve why) ∧
  FST (call_contract_with_outcomes fuel prog reserve imm fr w gas outcomes nested) =
    ContractInvalid reason ⇒
  core_entry_boundary prog F (call_entry_id prog fr) reserve reason
Proof
  strip_tac >>
  ‘96 ≤ (runtime_band reserve).base + (runtime_band reserve).reserve’ by
    simp[runtime_band_def] >>
  mp_tac (Q.INST [‘env’ |-> ‘core_program_environment prog’,
                 ‘reserved’ |-> ‘runtime_band reserve’] dispatch_core_progress) >> simp[] >>
  Cases_on ‘dispatch (core_program_environment prog) prog (runtime_band reserve) fr’ >>
  gvs[call_contract_with_outcomes_def, unconsumed_call_result_def,
      unconsumed_gas_result_def, AllCaseEqs(), LET_THM] >>
  fs[core_entry_boundary_def]
QED

Theorem deploy_contract_frame_boundary:
  wf_core_program (core_program_environment prog) prog ∧
  (∀f payable p args.
     prog.creation_procedure = SOME (f,payable) ∧
     lookup_procedure (core_program_environment prog) f = SOME p ∧
     LIST_REL (decoded_argument_typed (core_program_environment prog) (LENGTH fr.call_data))
       (MAP SND p.parameters) args ⇒
     ∀why. run_entry_with_gas fuel (core_program_environment prog) p args
             (fr with call_data := []) w NONE
             <| base := 128 + 32 * LENGTH prog.immutables; reserve := reserve; violated := F |>
             (if p.parameters = [] then NONE else SOME fr.call_data) CreationEntry gas =
             ContractInvalid why ⇒
           core_entry_boundary prog T (SOME f) reserve why) ∧
  deploy_contract_with_gas fuel prog reserve fr w gas = ContractInvalid reason ⇒
  core_entry_boundary prog T (OPTION_MAP FST prog.creation_procedure) reserve reason
Proof
  strip_tac >>
  Cases_on ‘prog.creation_procedure’ >>
  fs[deploy_contract_with_gas_thm, unconsumed_gas_result_def, core_entry_boundary_def]
  >- (Cases_on ‘gas’ >> gvs[]) >>
  rename1 ‘prog.creation_procedure = SOME entry’ >> PairCases_on ‘entry’ >>
  gvs[deploy_contract_with_gas_thm, unconsumed_gas_result_def] >>
  qpat_x_assum ‘_ = ContractInvalid reason’ mp_tac >>
  IF_CASES_TAC
  >- (Cases_on ‘gas’ >> simp[]) >>
  pop_assum kall_tac >> strip_tac >>
  Cases_on ‘lookup_procedure (core_program_environment prog) entry0’ >> fs[]
  >- (‘MEM entry0 prog.unsupported_procedures’ by
        fs[wf_core_program_def, wf_core_dispatch_def] >>
      Cases_on ‘gas’ >> gvs[core_entry_boundary_def]) >>
  rename1 ‘lookup_procedure _ entry0 = SOME p’ >>
  ‘¬MEM entry0 prog.unsupported_procedures’ by
    (fs[wf_core_program_def, listTheory.EVERY_MEM] >>
     qpat_x_assum ‘∀f. MEM f prog.unsupported_procedures ⇒ _’ (qspec_then ‘entry0’ mp_tac) >>
     simp[]) >>
  ‘EVERY (decoded_type_ok (core_program_environment prog) o SND) p.parameters’ by
    fs[wf_core_program_def, wf_core_dispatch_def] >>
  ‘EVERY (abi_type_ok (core_program_environment prog)) (MAP SND p.parameters)’ by
    (fs[listTheory.EVERY_MAP, listTheory.EVERY_MEM, decoded_type_ok_def] >>
     rpt strip_tac >> first_x_assum drule >> simp[]) >>
  qabbrev_tac ‘reserved : source_band =
    <|base := 32 * LENGTH prog.immutables + 128; reserve := reserve; violated := F|>’ >>
  qabbrev_tac ‘copied = if p.parameters = [] then 0 else 32 * ((LENGTH (fr : source_frame).call_data + 31) DIV 32)’ >>
  qabbrev_tac ‘free = reserve + (32 * LENGTH prog.immutables + (copied + 128))’ >>
  ‘96 ≤ free ∧ reserved.base + reserved.reserve ≤ free’ by
    (simp[Abbr ‘free’, Abbr ‘reserved’] >> decide_tac) >>
  mp_tac (Q.INST [‘tys’ |-> ‘MAP SND p.parameters’,‘bs’ |-> ‘(fr : source_frame).call_data’,‘input_base’ |-> ‘0’,
                 ‘env’ |-> ‘core_program_environment prog’]
     solidityABISafetyTheory.decode_arguments_typed) >>
  simp[] >>
  Cases_on ‘decode_arguments (core_program_environment prog) (MAP SND p.parameters)
    (fr : source_frame).call_data 0 free reserved’ >> gvs[]
  >- (strip_tac >>
      qpat_x_assum ‘∀args. LIST_REL _ _ args ⇒ _’ drule >> simp[]) >>
  strip_tac >> gvs[] >> Cases_on ‘gas’ >> gvs[core_entry_boundary_def]
QED

Theorem prepare_core_frame_context:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  EVERY (core_binding_type env) tys ∧ EVERY (abi_type_ok env o external_abi_type) tys ∧
  LIST_REL (decoded_argument_typed env limit) (MAP external_abi_type tys) args ∧
  initial.memory = FEMPTY ∧ 128 ≤ initial.band.base ∧
  initial.band.base + initial.band.reserve < 2 ** 64 ∧ ¬initial.band.violated ∧
  LENGTH initial.frame.call_data < 2 ** 64 ∧
  (∀bs. copy = SOME bs ⇒ LENGTH bs < 2 ** 64) ∧
  (if creation then
     IS_NONE initial.immutables ∧ 128 + 32 * LENGTH env.immutables ≤ initial.band.base
   else ∃imm. initial.immutables = SOME imm ∧ deployed_immutables_typed env imm) ∧
  entry_memory copy initial = INL initialized ∧
  materialize_arguments env tys args initialized = INL (values,prepared) ⇒
  ∃heap. core_heap_typed env heap prepared ∧
    core_execution_context_typed env creation initial.band.reserve prepared ∧
    LIST_REL (value_has_type env) (MAP SingleType tys) values ∧
    core_ready_values env heap prepared.frame.self_address values
Proof
  strip_tac >>
  drule_all prepare_entry_arguments_typed >> simp[] >> strip_tac >>
  qexists_tac ‘heap’ >> simp[] >>
  drule entry_memory_keeps_immutables >> strip_tac >>
  drule entry_memory_keeps_frame >> strip_tac >>
  drule materialize_arguments_preserves_context >> strip_tac >>
  simp[core_execution_context_typed_def, core_flow_phase_typed_def] >>
  Cases_on ‘creation’ >> fs[] >>
  ‘creation_immutables_typed env initialized’ by
    (irule entry_memory_creation_immutables >> simp[] >>
     qexistsl_tac [‘copy’,‘initial’] >> simp[]) >>
  ‘core_heap_header initialized’ by
    (mp_tac (Q.INST [‘st’ |-> ‘initial’] entry_memory_heap_header) >> simp[] >> metis_tac[]) >>
  drule core_heap_empty >>
  disch_then (qspec_then ‘env’ assume_tac) >>
  irule creation_immutables_preserved_by_words >>
  qexists_tac ‘initialized’ >> simp[] >>
  irule materialize_entry_arguments_preserves_immutable_words >> simp[] >>
  qexistsl_tac [‘env’,‘<|allocations := FEMPTY; initialized_words := {}|>’,‘limit’,‘tys’,‘values’,‘args’] >>
  simp[]
QED

Triviality fallback_arguments_typed:
  lookup_procedure env p.procedure_id = SOME p ∧
  fallback_signature_ok (MAP SND p.parameters) (MAP SND p.return_bindings) ∧
  LENGTH fr.call_data < 2 ** 64 ⇒
  EVERY (abi_type_ok env o external_abi_type) (MAP SND p.parameters) ∧
  LIST_REL (decoded_argument_typed env (LENGTH fr.call_data))
    (MAP (external_abi_type o SND) p.parameters) (fallback_arguments env p.procedure_id fr)
Proof
  strip_tac >>
  fs[fallback_signature_ok_def, fallback_arguments_def, listTheory.MAP_MAP_o,
     combinTheory.o_DEF, solidityCoreWfTheory.abi_type_ok_def,
     external_abi_type_def, solidityASTTheory.valid_type_shape_def,
     solidityCoreWfTheory.declared_type_ok_def, solidityCoreWfTheory.abi_object_leaves_ok_def,
     solidityABISafetyTheory.decoded_argument_typed_def, solidityABISafetyTheory.calldata_extent_def,
     byte_sequence_type_def, located_type_ok_def, located_layout_ok_def,
     solidityASTTheory.outer_location_free_def, solidityASTTheory.location_shape_ok_def, mapping_reachable_def,
     abi_scalar_type_def, located_object_shape_def, memory_type_ok_def,
     solidityASTTheory.is_reference_type_def, solidityASTTheory.contains_mapping_def]
QED

Theorem dispatch_typed_entry:
  wf_core_program env prog ∧ 96 ≤ reserved.base + reserved.reserve ∧
  LENGTH fr.call_data < 2 ** 64 ∧
  dispatch env prog reserved fr = DispatchCall p args kind ⇒
  call_entry_id prog fr = SOME p.procedure_id ∧
  lookup_procedure env p.procedure_id = SOME p ∧ wf_core_procedure env p ∧
  EVERY (abi_type_ok env o external_abi_type) (MAP SND p.parameters) ∧
  LIST_REL (decoded_argument_typed env (LENGTH fr.call_data))
    (MAP (external_abi_type o SND) p.parameters) args ∧
  kind ≠ CreationEntry ∧
  (kind = CallEntry ⇒ EVERY (abi_type_ok env o external_abi_type) (MAP SND p.return_bindings)) ∧
  (kind = FallbackEntry ⇒ fallback_signature_ok (MAP SND p.parameters) (MAP SND p.return_bindings))
Proof
  strip_tac >>
  drule_all dispatch_core_progress >> disch_then (qspec_then ‘fr’ mp_tac) >>
  drule_all dispatch_return_types >>
  Cases_on ‘kind’ >> gvs[listTheory.MAP_MAP_o, listTheory.EVERY_MAP] >>
  strip_tac >> strip_tac >>
  mp_tac (Q.INST [‘env’ |-> ‘env’,‘p’ |-> ‘p’,‘fr’ |-> ‘fr’] fallback_arguments_typed) >>
  simp[listTheory.EVERY_MAP, listTheory.MAP_MAP_o]
QED

Triviality panic_entry_frame_boundary:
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
  r.completion = PanicCompletion 65 ∧
  (r.state.band.violated ⇒ reserved.reserve ≠ 0) ∧
  FST (FST (run_entry_frame_with_calls fuel env p args fr w imm reserved copy kind gas outcomes nested)) =
    ContractInvalid reason ⇒
  core_entry_boundary prog (kind = CreationEntry) entry reserved.reserve reason
Proof
  strip_tac >> mp_tac run_entry_frame_failure_boundary >>
  impl_tac >- (simp[finish_source_frame_def] >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  simp[core_entry_boundary_def, core_evaluation_boundary_def] >> metis_tac[]
QED

Theorem run_typed_core_entry_frame_boundary:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  EVERY (core_binding_type env) (MAP SND p.parameters) ∧
  EVERY (abi_type_ok env o external_abi_type) (MAP SND p.parameters) ∧
  LIST_REL (decoded_argument_typed env limit) (MAP (external_abi_type o SND) p.parameters) args ∧
  128 ≤ reserved.base ∧ reserved.base + reserved.reserve < 2 ** 64 ∧ ¬reserved.violated ∧
  LENGTH fr.call_data < 2 ** 64 ∧ (∀bs. copy = SOME bs ⇒ LENGTH bs < 2 ** 64) ∧
  (if kind = CreationEntry then
     IS_NONE imm ∧ 128 + 32 * LENGTH env.immutables ≤ reserved.base ∧ p.return_bindings = []
   else ∃stored. imm = SOME stored ∧ deployed_immutables_typed env stored) ∧
  (kind = CallEntry ⇒ EVERY (abi_type_ok env o external_abi_type) (MAP SND p.return_bindings)) ∧
  (kind = FallbackEntry ⇒ fallback_signature_ok (MAP SND p.parameters) (MAP SND p.return_bindings)) ∧
  (∀heap values prepared r.
     core_heap_typed env heap prepared ∧
     core_execution_context_typed env (kind = CreationEntry) reserved.reserve prepared ∧
     LIST_REL (value_has_type env) (MAP SingleType (MAP SND p.parameters)) values ∧
     core_ready_values env heap prepared.frame.self_address values ∧
     r = invoke_source fuel env p.procedure_id values prepared gas ⇒
     core_flow_invocation_typed env (core_evaluation_boundary reserved.reserve) heap
       (MAP SND p.return_bindings) prepared r ∧
     (kind = CreationEntry ⇒ ∀vs. r.completion = ReturnCompletion vs ⇒ creation_immutables_typed env r.state) ∧
     r.state.band.reserve = reserved.reserve ∧ (r.state.band.violated ⇒ reserved.reserve ≠ 0)) ∧
  FST (FST (run_entry_frame_with_calls fuel env p args fr w imm reserved copy kind gas outcomes nested)) =
    ContractInvalid reason ⇒
  core_entry_boundary prog (kind = CreationEntry) entry reserved.reserve reason
Proof
  strip_tac >>
  qabbrev_tac ‘initial : source_state = <|
    world := (if kind = CreationEntry then
      w with original := update_account fr.self_address empty_account_state w.original
      else w);
    frame := fr; immutables := imm; scopes := [];
    memory := FEMPTY; memory_size := 0; targets := FEMPTY;
    return_data := SOME []; band := reserved; call_outcomes := outcomes; call_trace := []
  |>’ >>
  ‘initial.band = reserved ∧ initial.memory = FEMPTY ∧ initial.frame = fr ∧
    initial.immutables = imm’ by simp[Abbr ‘initial’] >>
  mp_tac (Q.INST [‘st’ |-> ‘initial’,‘tys’ |-> ‘MAP SND p.parameters’]
    prepare_entry_arguments_typed) >>
  asm_simp_tac bool_ss [listTheory.MAP_MAP_o] >>
  Cases_on ‘entry_memory copy initial’ >> simp[]
  >- (rename1 ‘entry_memory copy initial = INL initialized’ >>
      Cases_on ‘materialize_arguments env (MAP SND p.parameters) args initialized’ >> simp[]
      >- (rename1 ‘_ = INL pair’ >> PairCases_on ‘pair’ >> strip_tac >>
          mp_tac (Q.INST [‘creation’ |-> ‘kind = CreationEntry’,‘tys’ |-> ‘MAP SND p.parameters’,
                         ‘values’ |-> ‘pair0’,‘prepared’ |-> ‘pair1’] prepare_core_frame_context) >>
          impl_tac >-
            (qpat_x_assum ‘if kind = CreationEntry then _ else _’ mp_tac >>
             asm_simp_tac bool_ss [listTheory.MAP_MAP_o] >>
             Cases_on ‘kind = CreationEntry’ >> simp[]) >>
          strip_tac >>
          rename1 ‘core_heap_typed env more pair1’ >>
          qabbrev_tac ‘r = invoke_source fuel env p.procedure_id pair0 pair1 gas’ >>
          qpat_assum ‘∀heap values prepared r. _’ (qspecl_then [‘more’,‘pair0’,‘pair1’,‘r’] mp_tac) >>
          impl_tac >-
            (qpat_x_assum ‘core_execution_context_typed env _ initial.band.reserve pair1’ mp_tac >>
             asm_simp_tac bool_ss [Abbr ‘r’]) >> strip_tac >>
          irule run_prepared_core_frame_boundary >>
          qexistsl_tac [‘args’,‘copy’,‘env’,‘fr’,‘fuel’,‘gas’,‘more’,‘imm’,‘initial’,
                        ‘initialized’,‘nested’,‘outcomes’,‘p’,‘pair1’,‘r’,
                        ‘pair0’,‘w’] >>
          simp[Abbr ‘initial’, Abbr ‘r’] >>
          Cases_on ‘kind’ >> fs[]) >>
      strip_tac >>
      ‘initialized.band = reserved’ by metis_tac[entry_memory_band] >>
      irule panic_entry_frame_boundary >>
      qexistsl_tac [‘args’,‘copy’,‘env’,‘fr’,‘fuel’,‘gas’,‘imm’,‘initial’,‘nested’,‘outcomes’,‘p’,
        ‘abrupt_result (PanicCompletion 65) initialized gas’,‘w’] >>
      simp[Abbr ‘initial’, abrupt_result_def, completion_memory_def, solidityMemoryTheory.memory_write_def,
           solidityMemoryTheory.memory_touch_def, yulEvaluatorTheory.band_overlaps_def] >>
      metis_tac[]) >>
  strip_tac >>
  irule panic_entry_frame_boundary >>
  qexistsl_tac [‘args’,‘copy’,‘env’,‘fr’,‘fuel’,‘gas’,‘imm’,‘initial’,‘nested’,‘outcomes’,‘p’,
    ‘abrupt_result (PanicCompletion 65) initial gas’,‘w’] >>
  simp[Abbr ‘initial’, abrupt_result_def, completion_memory_def, solidityMemoryTheory.memory_write_def,
       solidityMemoryTheory.memory_touch_def, yulEvaluatorTheory.band_overlaps_def] >>
  metis_tac[]
QED

Theorem run_checked_core_entry_boundary:
  wf_core_program env prog ∧
  safe_core_entry env prog (kind = CreationEntry) (SOME p.procedure_id) ∧
  lookup_procedure env p.procedure_id = SOME p ∧
  EVERY (abi_type_ok env o external_abi_type) (MAP SND p.parameters) ∧
  LIST_REL (decoded_argument_typed env limit) (MAP (external_abi_type o SND) p.parameters) args ∧
  128 ≤ reserved.base ∧ reserved.base + reserved.reserve < 2 ** 64 ∧ ¬reserved.violated ∧
  LENGTH fr.call_data < 2 ** 64 ∧ (∀bs. copy = SOME bs ⇒ LENGTH bs < 2 ** 64) ∧
  (if kind = CreationEntry then
     IS_NONE imm ∧ 128 + 32 * LENGTH env.immutables ≤ reserved.base ∧ p.return_bindings = []
   else ∃stored. imm = SOME stored ∧ deployed_immutables_typed env stored) ∧
  (kind = CallEntry ⇒ EVERY (abi_type_ok env o external_abi_type) (MAP SND p.return_bindings)) ∧
  (kind = FallbackEntry ⇒ fallback_signature_ok (MAP SND p.parameters) (MAP SND p.return_bindings)) ∧
  FST (FST (run_entry_frame_with_calls fuel env p args fr w imm reserved copy kind gas outcomes nested)) =
    ContractInvalid reason ⇒
  core_entry_boundary prog (kind = CreationEntry) (SOME p.procedure_id) reserved.reserve reason
Proof
  strip_tac >>
  ‘wf_core_procedure env p’ by metis_tac[wf_core_program_lookup] >>
  ‘¬MEM p.procedure_id prog.unsupported_procedures’ by
    (fs[wf_core_program_def, listTheory.EVERY_MEM] >>
     qpat_x_assum ‘∀f. MEM f prog.unsupported_procedures ⇒ _’ (qspec_then ‘p.procedure_id’ mp_tac) >>
     simp[]) >>
  ‘wf_core_environment env ∧ wf_core_function_ids env’ by
    fs[wf_core_program_def, safe_core_entry_def, core_safety_environment_def] >>
  ‘MEM p.procedure_id (core_reachable_ids (LENGTH env.procedures) env
      (kind = CreationEntry) [p.procedure_id])’ by
    simp[core_reachable_ids_mono] >>
  ‘EVERY (core_binding_type env) (MAP SND p.parameters)’ by
    (fs[wf_core_procedure_def, listTheory.EVERY_MAP, listTheory.EVERY_MEM] >>
     rpt strip_tac >> first_x_assum drule >> rename1 ‘MEM binding p.parameters’ >>
     Cases_on ‘binding’ >> simp[]) >>
  irule run_typed_core_entry_frame_boundary >> asm_simp_tac bool_ss [] >>
  qexistsl_tac [‘args’,‘copy’,‘env’,‘fr’,‘fuel’,‘gas’,‘imm’,‘limit’,‘nested’,‘outcomes’,‘p’,‘w’] >>
  asm_simp_tac bool_ss [] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  mp_tac (Q.SPECL [‘fuel’,‘env’,‘p.procedure_id’,‘values’,‘prepared’,‘gas’,‘prog’,
      ‘kind = CreationEntry’,‘p.procedure_id’,
      ‘core_reachable_ids (LENGTH env.procedures) env (kind = CreationEntry) [p.procedure_id]’,
      ‘(reserved : source_band).reserve’,‘p’,‘heap’] (cj 4 eval_core_type_safe)) >>
  impl_tac >- asm_simp_tac bool_ss [] >> strip_tac >>
  gvs[core_execution_context_preserved_def] >>
  rpt strip_tac >> fs[core_execution_context_after_def, core_execution_context_typed_def, core_flow_phase_typed_def]
QED

Theorem run_dispatched_core_entry_boundary:
  env = core_program_environment prog ∧ wf_core_program env prog ∧
  safe_core_entry env prog F (call_entry_id prog fr) ∧
  deployed_immutables_typed env installed ∧ 128 + reserve < 2 ** 64 ∧ LENGTH fr.call_data < 2 ** 64 ∧
  dispatch env prog (runtime_band reserve) fr = DispatchCall p args kind ∧
  FST (FST (run_entry_frame_with_calls fuel env p args fr w (SOME installed) (runtime_band reserve) NONE kind
             gas outcomes nested)) = ContractInvalid reason ⇒
  core_entry_boundary prog F (call_entry_id prog fr) reserve reason
Proof
  strip_tac >>
  ‘96 ≤ (runtime_band reserve).base + (runtime_band reserve).reserve’ by simp[runtime_band_def] >>
  drule_all dispatch_typed_entry >> strip_tac >>
  mp_tac (Q.INST [‘env’ |-> ‘core_program_environment prog’,‘reserved’ |-> ‘runtime_band reserve’,
     ‘imm’ |-> ‘SOME installed’,‘copy’ |-> ‘NONE’,‘limit’ |-> ‘LENGTH (fr : source_frame).call_data’]
     run_checked_core_entry_boundary) >>
  gvs[runtime_band_def]
QED

Triviality decoded_external_abi_type:
  decoded_type_ok env ty ⇒ external_abi_type ty = ty ∧ abi_type_ok env ty
Proof
  Cases_on ‘ty’ >> simp[decoded_type_ok_def, external_abi_type_def] >>
  rename1 ‘LocatedT loc item’ >> Cases_on ‘loc’ >>
  simp[decoded_type_ok_def, external_abi_type_def, abi_type_ok_def, abi_scalar_type_def, is_stored_scalar_type_def]
QED

Theorem run_creation_core_entry_boundary:
  env = core_program_environment prog ∧ wf_core_program env prog ∧
  safe_core_entry env prog T (OPTION_MAP FST prog.creation_procedure) ∧
  128 + 32 * LENGTH env.immutables + reserve < 2 ** 64 ∧ LENGTH fr.call_data < 2 ** 64 ∧
  prog.creation_procedure = SOME (f,payable) ∧ lookup_procedure env f = SOME p ∧
  LIST_REL (decoded_argument_typed env (LENGTH fr.call_data)) (MAP SND p.parameters) args ∧
  run_entry_with_gas fuel env p args (fr with call_data := []) w NONE
    <|base := 128 + 32 * LENGTH prog.immutables; reserve := reserve; violated := F|>
    (if p.parameters = [] then NONE else SOME fr.call_data) CreationEntry gas = ContractInvalid reason ⇒
  core_entry_boundary prog T (SOME f) reserve reason
Proof
  strip_tac >> gvs[] >>
  ‘p.procedure_id = f’ by metis_tac[wf_core_program_lookup] >>
  ‘¬MEM f prog.unsupported_procedures’ by
    (fs[wf_core_program_def, listTheory.EVERY_MEM] >>
     qpat_x_assum ‘∀f. MEM f prog.unsupported_procedures ⇒ _’ (qspec_then ‘f’ mp_tac) >> simp[]) >>
  ‘p.return_bindings = [] ∧ EVERY (decoded_type_ok (core_program_environment prog)) (MAP SND p.parameters)’ by
    fs[wf_core_program_def, wf_core_dispatch_def, listTheory.EVERY_MAP, combinTheory.o_DEF] >>
  ‘EVERY (abi_type_ok (core_program_environment prog) o external_abi_type) (MAP SND p.parameters) ∧
   MAP (external_abi_type o SND) p.parameters = MAP SND p.parameters’ by
    (fs[listTheory.EVERY_MEM, listTheory.EVERY_MAP, listTheory.MAP_EQ_f] >>
     metis_tac[decoded_external_abi_type]) >>
  mp_tac (Q.INST [‘env’ |-> ‘core_program_environment prog’,‘kind’ |-> ‘CreationEntry’,
    ‘limit’ |-> ‘LENGTH (fr : source_frame).call_data’,‘fr’ |-> ‘fr with call_data := []’,
    ‘reserved’ |-> ‘<|base := 128 + 32 * LENGTH prog.immutables; reserve := reserve; violated := F|>’,
    ‘copy’ |-> ‘if p.parameters = [] then NONE else SOME (fr : source_frame).call_data’,
    ‘outcomes’ |-> ‘NONE’,‘nested’ |-> ‘F’,‘imm’ |-> ‘NONE’] run_checked_core_entry_boundary) >>
  gvs[listTheory.MAP_MAP_o, core_program_environment_def,
      run_entry_with_gas_def, run_entry_frame_def] >>
  Cases_on ‘p.parameters = []’ >> gvs[]
QED

Theorem call_contract_core_type_safe:
  env = core_program_environment prog ∧ wf_core_program env prog ∧
  safe_core_entry env prog F (call_entry_id prog fr) ∧
  deployed_immutables_typed env imm ∧
  128 + reserve < 2 ** 64 ∧ LENGTH fr.call_data < 2 ** 64 ∧
  call_contract_with_gas fuel prog reserve imm fr w gas = ContractInvalid reason ⇒
  core_entry_boundary prog F (call_entry_id prog fr) reserve reason
Proof
  strip_tac >> qpat_x_assum ‘env = _’ SUBST_ALL_TAC >> mp_tac call_contract_frame_boundary >>
  impl_tac >-
    (asm_simp_tac bool_ss [run_entry_with_gas_def, run_entry_frame_def] >> rpt strip_tac >>
     mp_tac (Q.INST [‘env’ |-> ‘core_program_environment prog’,‘installed’ |-> ‘imm’,
        ‘outcomes’ |-> ‘NONE’,‘nested’ |-> ‘F’,‘reason’ |-> ‘why’] run_dispatched_core_entry_boundary) >>
     asm_simp_tac bool_ss []) >>
  simp[]
QED

Theorem call_contract_with_outcomes_core_type_safe:
  env = core_program_environment prog ∧ wf_core_program env prog ∧
  safe_core_entry env prog F (call_entry_id prog fr) ∧
  deployed_immutables_typed env imm ∧
  128 + reserve < 2 ** 64 ∧ LENGTH fr.call_data < 2 ** 64 ∧
  FST (call_contract_with_outcomes fuel prog reserve imm fr w gas tape nested) =
    ContractInvalid reason ⇒
  core_entry_boundary prog F (call_entry_id prog fr) reserve reason
Proof
  strip_tac >> qpat_x_assum ‘env = _’ SUBST_ALL_TAC >>
  mp_tac (Q.INST [‘outcomes’ |-> ‘tape’] call_contract_outcomes_frame_boundary) >>
  impl_tac >-
    (asm_simp_tac bool_ss [] >> rpt strip_tac >>
     mp_tac (Q.INST [‘env’ |-> ‘core_program_environment prog’,‘installed’ |-> ‘imm’,
        ‘outcomes’ |-> ‘SOME tape’,‘reason’ |-> ‘why’] run_dispatched_core_entry_boundary) >>
     asm_simp_tac bool_ss []) >>
  simp[]
QED

Theorem deploy_contract_core_type_safe:
  env = core_program_environment prog ∧ wf_core_program env prog ∧
  safe_core_entry env prog T (OPTION_MAP FST prog.creation_procedure) ∧
  128 + 32 * LENGTH env.immutables + reserve < 2 ** 64 ∧ LENGTH fr.call_data < 2 ** 64 ∧
  deploy_contract_with_gas fuel prog reserve fr w gas = ContractInvalid reason ⇒
  core_entry_boundary prog T (OPTION_MAP FST prog.creation_procedure) reserve reason
Proof
  strip_tac >> qpat_x_assum ‘env = _’ SUBST_ALL_TAC >> mp_tac deploy_contract_frame_boundary >>
  impl_tac >-
    (asm_simp_tac bool_ss [] >> rpt strip_tac >>
     mp_tac (Q.INST [‘env’ |-> ‘core_program_environment prog’,‘reason’ |-> ‘why’] run_creation_core_entry_boundary) >>
     asm_simp_tac bool_ss []) >>
  simp[]
QED

Theorem call_contract_core_type_safe_no_gas:
  env = core_program_environment prog ∧ wf_core_program env prog ∧
  safe_core_entry env prog F (call_entry_id prog fr) ∧
  deployed_immutables_typed env imm ∧
  128 + reserve < 2 ** 64 ∧ LENGTH fr.call_data < 2 ** 64 ∧
  call_contract fuel prog reserve imm fr w = ContractInvalid reason ⇒
  core_entry_boundary prog F (call_entry_id prog fr) reserve reason
Proof
  metis_tac[call_contract_def, call_contract_core_type_safe]
QED

Theorem deploy_contract_core_type_safe_no_gas:
  env = core_program_environment prog ∧ wf_core_program env prog ∧
  safe_core_entry env prog T (OPTION_MAP FST prog.creation_procedure) ∧
  128 + 32 * LENGTH env.immutables + reserve < 2 ** 64 ∧ LENGTH fr.call_data < 2 ** 64 ∧
  deploy_contract fuel prog reserve fr w = ContractInvalid reason ⇒
  core_entry_boundary prog T (OPTION_MAP FST prog.creation_procedure) reserve reason
Proof
  metis_tac[deploy_contract_def, deploy_contract_core_type_safe]
QED
