Theory solidityEntrySafety
Ancestors
  solidityEntry solidityMemory solidityMemorySafety solidityABISafety solidityMaterializationSafety
  solidityABI solidityCoreWf solidityEvaluator yulEvaluator

Theorem entry_memory_heap_header:
  st.memory = FEMPTY ∧ 128 ≤ st.band.base ∧
  st.band.base + st.band.reserve < 2 ** 64 ⇒
  (∃st'. entry_memory copy st = INL st' ∧ core_heap_header st') ∨
  entry_memory copy st = INR (PanicCompletion 65)
Proof
  strip_tac >>
  ‘st.band.base + st.band.reserve < 2 ** 256’ by (fs[] >> decide_tac) >>
  drule_all initial_memory_heap_header >> strip_tac >>
  Cases_on ‘copy’ >> gvs[entry_memory_def] >>
  rename1 ‘LENGTH bs’ >>
  qpat_x_assum ‘core_heap_header _’
    (mp_tac o MATCH_MP (Q.INST [‘bytes_needed’ |-> ‘LENGTH (bs :8 word list)’]
      allocate_memory_heap_header)) >>
  strip_tac >> simp[] >> irule memory_write_heap_header >>
  ‘st.band.base + st.band.reserve < 2 ** 256’ by (fs[] >> decide_tac) >>
  simp[memory_store_load, arithmeticTheory.LESS_MOD] >> decide_tac
QED

Theorem entry_memory_band:
  st.memory = FEMPTY ∧ 128 ≤ st.band.base ∧
  st.band.base + st.band.reserve < 2 ** 64 ∧
  (∀bs. copy = SOME bs ⇒ LENGTH bs < 2 ** 64) ∧
  entry_memory copy st = INL next ⇒ next.band = st.band
Proof
  strip_tac >>
  `st.band.base + st.band.reserve < 2 ** 256` by (fs[] >> decide_tac) >>
  drule_all initial_memory_heap_header >> strip_tac >>
  `(memory_store 64 (st.band.base + st.band.reserve) st).band = st.band` by
    (simp[memory_store_def, memory_write_def, memory_touch_def, band_overlaps_def,
          solidityScalarTheory.num_to_bytes_length] >> decide_tac) >>
  Cases_on `copy` >> gvs[entry_memory_def] >>
  rename1 `LENGTH contents < _` >>
  `LENGTH contents + 31 + 2 ** 64 ≤ 2 ** 256` by (fs[] >> decide_tac) >>
  drule_all (Q.INST [`bytes_needed` |-> `LENGTH (contents : 8 word list)`] allocate_memory_span) >>
  BasicProvers.TOP_CASE_TAC >> gvs[] >>
  rename1 `allocate_memory _ _ = INL allocation` >> PairCases_on `allocation` >> gvs[] >>
  strip_tac >> gvs[memory_store_load, arithmeticTheory.LESS_MOD] >>
  simp[memory_write_def, memory_touch_def, band_overlaps_def, arithmeticTheory.LESS_MOD]
QED

Theorem entry_abi_arguments_typed:
  wf_core_environment env ∧ wf_core_function_ids env ∧ EVERY (abi_type_ok env) tys ∧
  LIST_REL (decoded_argument_typed env limit) tys args ∧
  st.memory = FEMPTY ∧ 128 ≤ st.band.base ∧
  st.band.base + st.band.reserve < 2 ** 64 ∧ ¬st.band.violated ∧
  (∀bs. copy = SOME bs ⇒ LENGTH bs < 2 ** 64) ⇒
  case entry_memory copy st of
    INR c => c = PanicCompletion 65
  | INL initialized =>
      case materialize_arguments env tys args initialized of
        INR c => c = PanicCompletion 65
      | INL (values,next) =>
          ∃heap. core_heap_typed env heap next ∧ next.band = st.band ∧
            LIST_REL (materialized_abi_argument env limit heap) tys values
Proof
  strip_tac >> drule_all entry_memory_heap_header >>
  disch_then (qspec_then `copy` strip_assume_tac) >> simp[] >>
  rename1 `entry_memory copy st = INL initialized` >>
  drule_all entry_memory_band >> strip_tac >>
  drule core_heap_empty >> disch_then (qspec_then `env` assume_tac) >>
  `¬initialized.band.violated` by simp[] >>
  drule_all materialize_abi_arguments_typed >>
  Cases_on `materialize_arguments env tys args initialized` >> gvs[] >>
  rename1 `materialize_arguments _ _ _ _ = INL prepared` >> PairCases_on `prepared` >>
  simp[] >> metis_tac[]
QED

Theorem decode_entry_arguments_typed:
  wf_core_environment env ∧ wf_core_function_ids env ∧ EVERY (abi_type_ok env) tys ∧
  st.memory = FEMPTY ∧ 128 ≤ st.band.base ∧
  st.band.base + st.band.reserve < 2 ** 64 ∧ ¬st.band.violated ∧
  (∀code. copy = SOME code ⇒ LENGTH code < 2 ** 64) ∧ input_size ≤ bound ∧
  st.band.base + st.band.reserve ≤ free ⇒
  case decode_input env tys bs input_size bound input_base free st.band of
    INR c => c = RevertCompletion [] ∨ c = PanicCompletion 65
  | INL (args,_) =>
      (case entry_memory copy st of
         INR c => c = PanicCompletion 65
       | INL initialized =>
           case materialize_arguments env tys args initialized of
             INR c => c = PanicCompletion 65
           | INL (values,next) =>
               ∃heap. core_heap_typed env heap next ∧ next.band = st.band ∧
                 LIST_REL (materialized_abi_argument env (input_base + input_size) heap) tys values)
Proof
  strip_tac >>
  `96 ≤ free` by decide_tac >>
  mp_tac (Q.INST [`reserved` |-> `(st : source_state).band`] decode_input_typed) >>
  simp[] >>
  Cases_on `decode_input env tys bs input_size bound input_base free st.band` >> simp[] >>
  rename1 `decode_input _ _ _ _ _ _ _ _ = INL decoded` >> PairCases_on `decoded` >>
  simp[] >> strip_tac >> irule entry_abi_arguments_typed >> simp[]
QED

Definition call_entry_id_def:
  call_entry_id prog (fr : source_frame) =
    case (if 4 ≤ LENGTH fr.call_data
          then lookup_external (TAKE 4 fr.call_data) prog.external_functions
          else NONE) of
      SOME e => SOME e.external_procedure
    | NONE =>
        case (fr.call_data, prog.receive_procedure) of
          ([],SOME f) => SOME f
        | _ => OPTION_MAP FST prog.fallback_procedure
End

Theorem lookup_external_member:
  ∀es e. lookup_external sel es = SOME e ⇒ MEM e es
Proof
  Induct >> rw[lookup_external_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem abi_procedure_external_types:
  abi_procedure env f ∧ lookup_procedure env f = SOME p ⇒
  EVERY (abi_type_ok env) (MAP (external_abi_type o SND) p.parameters) ∧
  EVERY (abi_type_ok env) (MAP (external_abi_type o SND) p.return_bindings)
Proof
  strip_tac >>
  `EVERY (abi_type_ok env) (MAP (external_abi_type o SND) (p.parameters ++ p.return_bindings))`
    suffices_by simp[] >>
  fs[abi_procedure_def, listTheory.EVERY_MEM, listTheory.MEM_MAP, pairTheory.EXISTS_PROD] >>
  rw[] >> rename1 `(arg_id,arg_ty)` >>
  first_x_assum (drule_then mp_tac) >>
  Cases_on `arg_ty` >> gvs[external_abi_type_def] >>
  rename1 `LocatedT loc element` >> Cases_on `loc` >>
  gvs[external_abi_type_def, abi_type_ok_def, abi_scalar_type_def,
      is_stored_scalar_type_def, solidityASTTheory.valid_type_shape_def,
      declared_type_ok_def, solidityASTTheory.valid_int_width_def]
QED

Triviality abi_procedure_external_args:
  abi_procedure env f ∧ lookup_procedure env f = SOME p ⇒
  EVERY (abi_type_ok env) (MAP (external_abi_type o SND) p.parameters)
Proof
  metis_tac[abi_procedure_external_types]
QED

Triviality dispatch_available:
  wf_core_program env prog ∧ lookup_procedure env f = SOME p ⇒
  ¬MEM f prog.unsupported_procedures
Proof
  simp[wf_core_program_def, listTheory.EVERY_MEM] >> metis_tac[optionTheory.NOT_NONE_SOME]
QED

Triviality lookup_receive:
  wf_core_program env prog ∧ prog.receive_procedure = SOME f ⇒
  case lookup_procedure env f of
    NONE => MEM f prog.unsupported_procedures
  | SOME p => p.procedure_id = f ∧ wf_core_procedure env p ∧ p.parameters = []
Proof
  strip_tac >>
  `plain_procedure env f ∨ MEM f prog.unsupported_procedures` by
    fs[wf_core_program_def, wf_core_dispatch_def] >>
  Cases_on `lookup_procedure env f` >> fs[plain_procedure_def] >>
  imp_res_tac dispatch_available >> imp_res_tac wf_core_program_lookup >> gvs[]
QED

Triviality lookup_fallback:
  wf_core_program env prog ∧ prog.fallback_procedure = SOME (f,payable) ⇒
  case lookup_procedure env f of
    NONE => MEM f prog.unsupported_procedures
  | SOME p => p.procedure_id = f ∧ wf_core_procedure env p ∧
      fallback_signature_ok (MAP SND p.parameters) (MAP SND p.return_bindings)
Proof
  strip_tac >>
  `MEM f prog.unsupported_procedures ∨
    (case lookup_procedure env f of
       NONE => F
     | SOME p => fallback_signature_ok (MAP SND p.parameters) (MAP SND p.return_bindings))` by
    fs[wf_core_program_def, wf_core_dispatch_def] >>
  Cases_on `lookup_procedure env f` >> fs[] >>
  imp_res_tac dispatch_available >> imp_res_tac wf_core_program_lookup >> gvs[]
QED

Triviality lookup_external_procedure:
  wf_core_program env prog ∧ MEM e prog.external_functions ⇒
  case lookup_procedure env e.external_procedure of
    NONE => MEM e.external_procedure prog.unsupported_procedures
  | SOME p => p.procedure_id = e.external_procedure ∧ wf_core_procedure env p ∧
      EVERY (abi_type_ok env) (MAP (external_abi_type o SND) p.parameters)
Proof
  strip_tac >>
  `abi_procedure env e.external_procedure ∨ MEM e.external_procedure prog.unsupported_procedures` by
    (fs[wf_core_program_def, wf_core_dispatch_def, listTheory.EVERY_MEM] >> res_tac >> fs[]) >>
  Cases_on `lookup_procedure env e.external_procedure` >> simp[] >>
  gvs[abi_procedure_def] >>
  imp_res_tac dispatch_available >> imp_res_tac wf_core_program_lookup >> fs[] >>
  irule abi_procedure_external_args >>
  qexists_tac `e.external_procedure` >> simp[abi_procedure_def]
QED

Theorem dispatch_core_progress:
  wf_core_program env prog ∧ 96 ≤ reserved.base + reserved.reserve ⇒
  case dispatch env prog reserved fr of
    DispatchInvalid reason =>
      reason = "unknown procedure" ∧
      ∃f. call_entry_id prog fr = SOME f ∧ MEM f prog.unsupported_procedures
  | DispatchCall p args kind =>
      call_entry_id prog fr = SOME p.procedure_id ∧
      lookup_procedure env p.procedure_id = SOME p ∧ wf_core_procedure env p ∧
      (case kind of
         CallEntry =>
           EVERY (abi_type_ok env) (MAP (external_abi_type o SND) p.parameters) ∧
           LIST_REL (decoded_argument_typed env (LENGTH fr.call_data))
             (MAP (external_abi_type o SND) p.parameters) args
       | FallbackEntry =>
           fallback_signature_ok (MAP SND p.parameters) (MAP SND p.return_bindings) ∧
           args = fallback_arguments env p.procedure_id fr
       | CreationEntry => F)
  | _ => T
Proof
  strip_tac >> simp[dispatch_def, call_entry_id_def, LET_THM] >>
  qabbrev_tac `selector = if 4 ≤ LENGTH fr.call_data
    then lookup_external (TAKE 4 fr.call_data) prog.external_functions else NONE` >>
  Cases_on `selector` >> simp[]
  >- (Cases_on `fr.call_data` >> Cases_on `prog.receive_procedure` >>
      Cases_on `prog.fallback_procedure` >> gvs[dispatch_procedure_def] >>
      TRY (rename1 `prog.fallback_procedure = SOME fallback` >> PairCases_on `fallback` >> gvs[]) >>
      imp_res_tac lookup_receive >> imp_res_tac lookup_fallback >>
      rpt (BasicProvers.TOP_CASE_TAC >> gvs[AllCaseEqs()]))
  >- (rename1 `lookup_procedure env entry.external_procedure` >>
      `4 ≤ LENGTH fr.call_data ∧
       lookup_external (TAKE 4 fr.call_data) prog.external_functions = SOME entry` by
        gvs[markerTheory.Abbrev_def, AllCaseEqs()] >>
      imp_res_tac lookup_external_member >> drule_all lookup_external_procedure >>
      Cases_on `lookup_procedure env entry.external_procedure` >> gvs[] >>
      rw[] >>
      `4 + LENGTH (DROP 4 fr.call_data) = LENGTH fr.call_data` by
        (simp[listTheory.LENGTH_DROP] >> decide_tac) >>
      rename1 `lookup_procedure env entry.external_procedure = SOME p` >>
      mp_tac (Q.INST [`bs` |-> `DROP 4 (fr : source_frame).call_data`, `input_base` |-> `4`,
                      `free` |-> `(reserved : source_band).base + reserved.reserve`,
                      `tys` |-> `MAP (external_abi_type o SND) (p : core_procedure).parameters`]
        decode_arguments_typed) >>
      Cases_on `decode_arguments env (MAP (external_abi_type o SND) p.parameters)
        (DROP 4 fr.call_data) 4 (reserved.base + reserved.reserve) reserved` >>
      gvs[] >> rw[] >> gvs[])
QED
