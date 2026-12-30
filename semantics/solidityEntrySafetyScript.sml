Theory solidityEntrySafety
Ancestors
  solidityEntry solidityMemory solidityMemorySafety solidityABISafety solidityMaterializationSafety
  solidityABI solidityCoreWf yulEvaluator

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
