Theory solidityEntrySafety
Ancestors
  solidityEntry solidityMemory solidityMemorySafety solidityABISafety solidityMaterializationSafety
  solidityABI solidityAST solidityCoreWf solidityEvaluator solidityEvaluatorProps solidityFlowSafety
  solidityState solidityImmutableMemorySafety yulEvaluator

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
    (simp[memory_store_def, memory_write_def, memory_touch_def, band_overlaps_def, yul_memory_in_bounds_def,
          solidityScalarTheory.num_to_bytes_length] >> decide_tac) >>
  Cases_on `copy` >> gvs[entry_memory_def] >>
  rename1 `LENGTH contents < _` >>
  `LENGTH contents + 31 + 2 ** 64 ≤ 2 ** 256` by (fs[] >> decide_tac) >>
  drule_all (Q.INST [`bytes_needed` |-> `LENGTH (contents : 8 word list)`] allocate_memory_span) >>
  BasicProvers.TOP_CASE_TAC >> gvs[] >>
  rename1 `allocate_memory _ _ = INL allocation` >> PairCases_on `allocation` >> gvs[] >>
  strip_tac >> gvs[memory_store_load, arithmeticTheory.LESS_MOD] >>
  ‘st.band.base + st.band.reserve + LENGTH contents < 2 ** 64’ by
    (mp_tac (Q.INST [‘n’ |-> ‘LENGTH (contents : word8 list)’]
       solidityMemoryUpdateTheory.byte_length_le_rounded) >>
     fs[core_heap_header_def] >> decide_tac) >>
  simp[memory_write_def, memory_touch_def, band_overlaps_def, yul_memory_in_bounds_def,
       arithmeticTheory.LESS_MOD] >> decide_tac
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
        INR c => c = PanicCompletion 65 ∨
          c = InvalidCompletion "unsupported: reserved or out-of-range memory"
      | INL (values,next) =>
          ∃heap. core_heap_typed env heap next ∧ next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧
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
    INR c => c = RevertCompletion [] ∨ c = PanicCompletion 65 ∨
      c = InvalidCompletion "unsupported: reserved or out-of-range memory"
  | INL (args,_) =>
      (case entry_memory copy st of
         INR c => c = PanicCompletion 65
       | INL initialized =>
           case materialize_arguments env tys args initialized of
             INR c => c = PanicCompletion 65 ∨
               c = InvalidCompletion "unsupported: reserved or out-of-range memory"
           | INL (values,next) =>
               ∃heap. core_heap_typed env heap next ∧ next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧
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

Theorem materialized_abi_argument_ready:
  abi_type_ok env ty ∧ materialized_abi_argument env limit heap ty v ⇒
  core_ready_value env heap self v
Proof
  Cases_on ‘ty’ >>
  simp[abi_type_ok_def, abi_scalar_type_def, is_stored_scalar_type_def,
       materialized_abi_argument_def]
  >~ [‘LocatedT loc item’] >-
    (Cases_on ‘loc’ >> simp[] >> strip_tac
     >- (gvs[value_has_type_def, core_ready_value_def, core_ready_reference_def] >>
         Cases_on ‘item’ >> gvs[located_type_ok_def, located_layout_ok_def,
           located_object_shape_def, byte_sequence_type_def]) >>
     gvs[decoded_argument_typed_def, core_ready_value_def, core_ready_reference_def,
         abi_type_ok_def, located_type_ok_def, located_layout_ok_def] >>
     Cases_on ‘item’ >>
     gvs[located_object_shape_def, byte_sequence_type_def, calldata_length_def, AllCaseEqs()] >>
     rename1 ‘calldata_extent env (ArrayT element declared) length’ >> Cases_on ‘declared’ >>
     gvs[valid_array_length_def] >> decide_tac) >>
  strip_tac >> Cases_on ‘v’ >> gvs[value_has_type_def, scalar_has_type_def, core_ready_value_def] >>
  rename1 ‘core_ready_value _ _ _ (ScalarValue scalar)’ >>
  Cases_on ‘scalar’ >> gvs[elementary_scalar_has_type_def, core_ready_value_def]
QED

Triviality materialize_entry_argument:
  wf_core_environment env ∧ wf_core_function_ids env ∧ core_binding_type env ty ∧
  abi_type_ok env (external_abi_type ty) ∧
  decoded_argument_typed env limit (external_abi_type ty) v ∧
  core_heap_typed env heap st ⇒
  case (case ty of
          LocatedT MemoryLoc item => materialize_value env item v st
        | _ => INL (call_result_value st.frame.self_address ty v,st)) of
    INR c => c = PanicCompletion 65 ∨
      c = InvalidCompletion "unsupported: reserved or out-of-range memory"
  | INL (value,next) =>
      ∃more. core_heap_typing_extends heap more ∧ core_heap_typed env more next ∧
        next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧ value_has_type env (SingleType ty) value ∧
        core_ready_value env more st.frame.self_address value
Proof
  strip_tac >> Cases_on ‘∃item. ty = LocatedT StorageLoc item’
  >- (gvs[external_abi_type_def, decoded_argument_typed_def, Once decoded_memory_typed_def,
       core_binding_type_def, core_scalar_type_def, is_value_type_def, abi_scalar_type_def] >>
      Cases_on ‘s’ >> gvs[value_has_type_def, call_result_value_def, scalar_has_type_def,
         byte_sequence_type_def, elementary_scalar_has_type_def] >>
      qexists_tac ‘heap’ >> simp[value_has_type_def, core_ready_value_def, core_ready_reference_def]) >>
  ‘external_abi_type ty = ty’ by
    (Cases_on ‘ty’ >> gvs[external_abi_type_def] >> rename1 ‘LocatedT loc _’ >>
     Cases_on ‘loc’ >> gvs[external_abi_type_def]) >>
  ‘abi_type_ok env ty ∧ decoded_argument_typed env limit ty v’ by metis_tac[] >>
  drule_all materialize_abi_argument_progress >>
  qabbrev_tac ‘prepared = case ty of LocatedT MemoryLoc item => materialize_value env item v st
                                  | _ => INL (call_result_value st.frame.self_address ty v,st)’ >>
  Cases_on ‘prepared’ >> simp[] >>
  rename1 ‘INL result’ >> PairCases_on ‘result’ >> simp[] >> strip_tac >>
  drule_all materialized_abi_argument_ready >>
  fs[materialized_abi_argument_def] >> metis_tac[]
QED

Theorem materialize_entry_arguments_progress:
  ∀tys vs st heap.
    wf_core_environment env ∧ wf_core_function_ids env ∧
    EVERY (core_binding_type env) tys ∧ EVERY (abi_type_ok env o external_abi_type) tys ∧
    LIST_REL (decoded_argument_typed env limit) (MAP external_abi_type tys) vs ∧
    core_heap_typed env heap st ⇒
    case materialize_arguments env tys vs st of
      INR c => c = PanicCompletion 65 ∨
        c = InvalidCompletion "unsupported: reserved or out-of-range memory"
    | INL (values,next) =>
        ∃more. core_heap_typing_extends heap more ∧ core_heap_typed env more next ∧
          next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧
          LIST_REL (value_has_type env) (MAP SingleType tys) values ∧
          core_ready_values env more next.frame.self_address values
Proof
  Induct >> Cases_on ‘vs’ >> simp[materialize_arguments_def, core_ready_value_def] >>
  rpt strip_tac
  >- (qexists_tac ‘heap’ >> simp[]) >>
  drule_all materialize_entry_argument >>
  BasicProvers.TOP_CASE_TAC >> simp[]
  >| [ALL_TAC, Cases_on ‘st.band.violated’ >> simp[band_fail_def]] >>
  gvs[] >>
  rename1 ‘_ = INL head_value’ >> PairCases_on ‘head_value’ >> gvs[] >> strip_tac >>
  last_x_assum (qspecl_then [‘t’,‘head_value1’,‘more’] mp_tac) >> simp[] >>
  BasicProvers.TOP_CASE_TAC >> gvs[band_fail_def, DISJ_IMP_THM]
  >| [ALL_TAC, Cases_on ‘head_value1.band.violated’ >> gvs[]] >>
  rename1 ‘materialize_arguments _ _ _ _ = INL tail’ >> PairCases_on ‘tail’ >>
  simp[] >> strip_tac >>
  drule materialize_arguments_frame_world >> strip_tac >>
  ‘head_value1.frame = st.frame’ by
    (‘materialize_arguments env [h'] [h] st = INL ([head_value0],head_value1)’ by
       simp[materialize_arguments_def] >>
     drule materialize_arguments_frame_world >> simp[]) >>
  rename1 ‘core_heap_typing_extends more final_heap’ >> qexists_tac ‘final_heap’ >>
  simp[core_ready_value_def] >>
  metis_tac[core_heap_typing_extends_trans, CONJUNCT1 core_ready_value_extends]
QED

Theorem materialize_entry_arguments_typed:
  ∀tys vs st heap.
    wf_core_environment env ∧ wf_core_function_ids env ∧
    EVERY (core_binding_type env) tys ∧ EVERY (abi_type_ok env o external_abi_type) tys ∧
    LIST_REL (decoded_argument_typed env limit) (MAP external_abi_type tys) vs ∧
    core_heap_typed env heap st ∧ ¬st.band.violated ⇒
    case materialize_arguments env tys vs st of
      INR c => c = PanicCompletion 65 ∨
        c = InvalidCompletion "unsupported: reserved or out-of-range memory"
    | INL (values,next) =>
        ∃more. core_heap_typing_extends heap more ∧ core_heap_typed env more next ∧
          next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧
          LIST_REL (value_has_type env) (MAP SingleType tys) values ∧
          core_ready_values env more next.frame.self_address values
Proof
  rpt strip_tac >> drule_all materialize_entry_arguments_progress >>
  BasicProvers.TOP_CASE_TAC >> simp[band_fail_def]
QED

Theorem prepare_entry_arguments_typed:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  EVERY (core_binding_type env) tys ∧ EVERY (abi_type_ok env o external_abi_type) tys ∧
  LIST_REL (decoded_argument_typed env limit) (MAP external_abi_type tys) args ∧
  st.memory = FEMPTY ∧ 128 ≤ st.band.base ∧
  st.band.base + st.band.reserve < 2 ** 64 ∧ ¬st.band.violated ∧
  (∀code. copy = SOME code ⇒ LENGTH code < 2 ** 64) ⇒
  case entry_memory copy st of
    INR c => c = PanicCompletion 65
  | INL initial =>
      case materialize_arguments env tys args initial of
        INR c => c = PanicCompletion 65 ∨
          c = InvalidCompletion "unsupported: reserved or out-of-range memory"
      | INL (values,next) =>
          ∃heap. core_heap_typed env heap next ∧ next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧
            LIST_REL (value_has_type env) (MAP SingleType tys) values ∧
            core_ready_values env heap next.frame.self_address values
Proof
  strip_tac >> drule_all entry_memory_heap_header >>
  disch_then (qspec_then ‘copy’ strip_assume_tac) >> simp[] >>
  rename1 ‘entry_memory copy st = INL initial’ >>
  drule_all entry_memory_band >> strip_tac >>
  drule core_heap_empty >> disch_then (qspec_then ‘env’ assume_tac) >>
  ‘¬initial.band.violated’ by simp[] >>
  drule_all materialize_entry_arguments_typed >>
  Cases_on ‘materialize_arguments env tys args initial’ >> simp[] >>
  rename1 ‘materialize_arguments _ _ _ _ = INL prepared’ >> PairCases_on ‘prepared’ >>
  simp[] >> metis_tac[]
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
      reason = "unsupported: reserved or out-of-range memory" ∨
      (reason = "unknown procedure" ∧
       ∃f. call_entry_id prog fr = SOME f ∧ MEM f prog.unsupported_procedures)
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

Theorem materialize_entry_arguments_preserves_immutable_words:
  ∀tys vs st heap values next.
    wf_core_environment env ∧ wf_core_function_ids env ∧
    EVERY (core_binding_type env) tys ∧ EVERY (abi_type_ok env o external_abi_type) tys ∧
    LIST_REL (decoded_argument_typed env limit) (MAP external_abi_type tys) vs ∧
    core_heap_typed env heap st ∧ materialize_arguments env tys vs st = INL (values,next) ⇒
    memory_preserves_immutable_words st next
Proof
  Induct >> Cases_on ‘vs’ >> simp[materialize_arguments_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on ‘case h' of
      LocatedT MemoryLoc item => materialize_value env item h st
    | _ => INL (call_result_value st.frame.self_address h' h,st)’ >> fs[] >>
  rename1 ‘_ = INL result’ >> PairCases_on ‘result’ >> fs[] >>
  Cases_on ‘materialize_arguments env tys t result1’ >> fs[] >>
  rename1 ‘materialize_arguments env tys t result1 = INL tail_result’ >>
  PairCases_on ‘tail_result’ >> fs[] >>
  ‘∃more. core_heap_typed env more result1’ by
    (drule_all materialize_entry_argument >> fs[] >> metis_tac[]) >>
  ‘memory_preserves_immutable_words st result1’ by
    (qpat_x_assum ‘(case h' of _ => _) = INL (result0,result1)’ mp_tac >>
     Cases_on ‘h'’ >> simp[] >> rename1 ‘LocatedT loc item’ >>
     Cases_on ‘loc’ >> simp[] >>
     ‘abi_object_leaves_ok env (LENGTH env.type_declarations) item ∧ valid_type_shape item ∧
       declared_type_ok env item ∧ decoded_memory_typed env (LENGTH env.type_declarations) item h’ by
       (fs[external_abi_type_def, abi_type_ok_def, abi_scalar_type_def, is_stored_scalar_type_def,
           located_type_ok_def, located_layout_ok_def, declared_type_ok_def, decoded_argument_typed_def] >>
        drule located_memory_has_shape >> simp[]) >>
     mp_tac (Q.SPECL [‘env’,‘item’,‘h’,‘st’,‘heap’,‘LENGTH env.type_declarations’]
       (CONJUNCT1 materialize_value_progress_with_immutable_words)) >>
     Cases_on ‘materialize_value env item h st’ >> simp[] >>
     rename1 ‘_ = INL pair’ >> PairCases_on ‘pair’ >> rw[] >> simp[]) >>
  irule memory_preserves_immutable_words_trans >> qexists_tac ‘result1’ >> gvs[] >>
  first_x_assum irule >> conj_tac
  >- (qexistsl_tac [‘tail_result0’,‘t’] >> simp[]) >>
  qexists_tac ‘more’ >> simp[]
QED

Theorem entry_memory_keeps_frame:
  entry_memory copy st = INL next ⇒ next.frame = st.frame
Proof
  Cases_on ‘copy’ >> simp[entry_memory_def, AllCaseEqs()] >> strip_tac >>
  gvs[AllCaseEqs(), memory_store_frame_world, memory_write_frame] >>
  drule solidityMemoryDefaultTheory.allocate_memory_preserves_context >>
  simp[memory_store_frame_world, memory_write_frame]
QED
