Theory solidityLeafContextSafety
Ancestors fcp[qualified,ignore_grammar]
  solidityABI solidityABIEncodeSafety solidityCore solidityCoreExecutionContext solidityCoreFlow solidityCoreWf solidityEvaluator
  solidityBandProps[qualified,ignore_grammar]
  solidityFlowControl solidityFlowSafety solidityFlowShape solidityImmutableMemorySafety
  solidityImmutableSafety solidityMemory solidityMemorySafety solidityMemoryUpdate solidityMemoryReadSafety
  solidityState solidityStorageSafety solidityTypeSafety yulEvaluator
  solidityMaterializationSafety solidityABISafety solidityEntrySafety solidityStorageCopySafety

(* Independent of typing, a non-assembly memory access cannot create a band
   violation when the reserve is zero. *)
Definition leaf_fixed_def:
  leaf_fixed (st : source_state) (out : source_state) ⇔
    out.frame = st.frame ∧ out.band.base = st.band.base ∧
    out.band.reserve = st.band.reserve ∧ out.immutables = st.immutables ∧
    (st.band.reserve = 0 ⇒ out.band.violated = st.band.violated)
End

Theorem leaf_fixed_refl[local,simp]:
  leaf_fixed st st
Proof
  simp[leaf_fixed_def]
QED

Theorem leaf_fixed_trans[local]:
  leaf_fixed a b ∧ leaf_fixed b c ⇒ leaf_fixed a c
Proof
  rw[leaf_fixed_def] >> fs[]
QED

Theorem leaf_fixed_updates[local,simp]:
  (leaf_fixed st (out with scopes := scopes) ⇔ leaf_fixed st out) ∧
  (leaf_fixed st (out with targets := targets) ⇔ leaf_fixed st out) ∧
  (leaf_fixed st (out with world := world) ⇔ leaf_fixed st out) ∧
  (leaf_fixed st (out with return_data := data) ⇔ leaf_fixed st out) ∧
  (leaf_fixed st (out with call_outcomes := tape) ⇔ leaf_fixed st out) ∧
  (leaf_fixed st (out with call_trace := trace) ⇔ leaf_fixed st out) ∧
  (leaf_fixed st (define_binding x ty v out) ⇔ leaf_fixed st out)
Proof
  simp[leaf_fixed_def, define_binding_def]
QED

Theorem leaf_fixed_touch[local,simp]:
  leaf_fixed st (memory_touch p n out) ⇔ leaf_fixed st out
Proof
  simp_tac bool_ss [memory_touch_def, LET_THM] >> IF_CASES_TAC >>
  gvs[leaf_fixed_def, band_overlaps_def] >> metis_tac[]
QED

Theorem leaf_fixed_memory[local,simp]:
  (leaf_fixed st (memory_write p bs out) ⇔ leaf_fixed st out) ∧
  (leaf_fixed st (memory_store p w out) ⇔ leaf_fixed st out) ∧
  (leaf_fixed st (SND (memory_load p out)) ⇔ leaf_fixed st out) ∧
  (leaf_fixed st (SND (memory_read p n out)) ⇔ leaf_fixed st out)
Proof
  simp[memory_load_def, memory_store_def, memory_read_def, pairTheory.ELIM_UNCURRY] >>
  rpt conj_tac >>
  simp_tac bool_ss [memory_write_def, leaf_fixed_def, source_state_accfupds] >>
  simp[GSYM leaf_fixed_def]
QED

Theorem leaf_fixed_result[local,simp]:
  (leaf_fixed st (normal_result out gas).state ⇔ leaf_fixed st out) ∧
  (leaf_fixed st (abrupt_result c out gas).state ⇔ leaf_fixed st out)
Proof
  Cases_on `c` >> simp[normal_result_def, abrupt_result_def, completion_memory_def]
QED

Definition leaf_unchanged_def:
  leaf_unchanged st out ⇔ leaf_fixed st out ∧ memory_preserves_immutable_words st out
End

Theorem leaf_unchanged_trans[local]:
  leaf_unchanged st mid ∧ leaf_unchanged mid out ⇒ leaf_unchanged st out
Proof
  simp[leaf_unchanged_def] >> metis_tac[leaf_fixed_trans, memory_preserves_immutable_words_trans]
QED

Theorem leaf_unchanged_context[local]:
  leaf_unchanged st out ∧ core_execution_context_typed env creation reserve st ⇒
  core_execution_context_typed env creation reserve out
Proof
  Cases_on `creation` >>
  rw[leaf_unchanged_def, leaf_fixed_def, core_execution_context_typed_def, core_flow_phase_typed_def] >>
  metis_tac[creation_immutables_preserved_by_words]
QED

Theorem leaf_finish[local]:
  core_execution_context_typed env creation reserve st ∧ leaf_fixed st r.state ∧
  (case r.completion of
     NormalCompletion => core_flow_phase_typed env creation r.state
   | ContinueCompletion => core_flow_phase_typed env creation r.state
   | BreakCompletion => core_flow_phase_typed env creation r.state
   | ReturnCompletion _ => core_flow_phase_typed env creation r.state
   | _ => T) ⇒
  core_execution_context_after env creation reserve st r ∧
  r.state.band.reserve = reserve ∧ (r.state.band.violated ⇒ reserve ≠ 0)
Proof
  Cases_on `r.completion` >>
  rw[core_execution_context_typed_def, core_execution_context_after_def, leaf_fixed_def] >>
  metis_tac[]
QED

Theorem leaf_unchanged_refl[local,simp]:
  leaf_unchanged st st
Proof
  simp[leaf_unchanged_def]
QED

Theorem leaf_words_updates[local,simp]:
  (memory_preserves_immutable_words st (out with scopes := scopes) ⇔
   memory_preserves_immutable_words st out) ∧
  (memory_preserves_immutable_words st (out with targets := targets) ⇔
   memory_preserves_immutable_words st out) ∧
  (memory_preserves_immutable_words st (out with world := world) ⇔
   memory_preserves_immutable_words st out) ∧
  (memory_preserves_immutable_words st (out with return_data := data) ⇔
   memory_preserves_immutable_words st out) ∧
  (memory_preserves_immutable_words st (out with call_outcomes := tape) ⇔
   memory_preserves_immutable_words st out) ∧
  (memory_preserves_immutable_words st (out with call_trace := trace) ⇔
   memory_preserves_immutable_words st out) ∧
  (memory_preserves_immutable_words st (define_binding x ty v out) ⇔
   memory_preserves_immutable_words st out)
Proof
  simp[memory_preserves_immutable_words_def, define_binding_def,
       memory_load_def, memory_read_def, pairTheory.ELIM_UNCURRY]
QED

Theorem leaf_unchanged_updates[local,simp]:
  (leaf_unchanged st (out with scopes := scopes) ⇔ leaf_unchanged st out) ∧
  (leaf_unchanged st (out with targets := targets) ⇔ leaf_unchanged st out) ∧
  (leaf_unchanged st (out with world := world) ⇔ leaf_unchanged st out) ∧
  (leaf_unchanged st (out with return_data := data) ⇔ leaf_unchanged st out) ∧
  (leaf_unchanged st (out with call_outcomes := tape) ⇔ leaf_unchanged st out) ∧
  (leaf_unchanged st (out with call_trace := trace) ⇔ leaf_unchanged st out) ∧
  (leaf_unchanged st (define_binding x ty v out) ⇔ leaf_unchanged st out)
Proof
  simp[leaf_unchanged_def]
QED

Theorem leaf_unchanged_touch[local,simp]:
  (leaf_unchanged st (memory_touch p n out) ⇔ leaf_unchanged st out) ∧
  (leaf_unchanged st (SND (memory_load p out)) ⇔ leaf_unchanged st out) ∧
  (leaf_unchanged st (SND (memory_read p n out)) ⇔ leaf_unchanged st out)
Proof
  `memory_preserves_immutable_words st (memory_touch p n out) ⇔
    memory_preserves_immutable_words st out` by
    (simp_tac bool_ss [memory_touch_def, LET_THM] >> IF_CASES_TAC >>
     simp[memory_preserves_immutable_words_def, memory_load_def, memory_read_def]) >>
  rpt conj_tac >> simp[leaf_unchanged_def, memory_load_def, memory_read_def] >>
  simp_tac bool_ss [memory_touch_def, LET_THM] >>
  IF_CASES_TAC >> simp[memory_preserves_immutable_words_def, memory_load_def, memory_read_def]
QED

Theorem leaf_unchanged_write[local]:
  st.band.base < 2 ** 256 ∧
  (p MOD 2 ** 256 + LENGTH bs ≤ 128 ∨ st.band.base ≤ p MOD 2 ** 256) ⇒
  leaf_unchanged st (memory_write p bs st)
Proof
  strip_tac >> simp[leaf_unchanged_def] >>
  irule memory_write_preserves_immutable_words >> simp[]
QED

Theorem leaf_unchanged_store[local]:
  st.band.base < 2 ** 256 ∧
  (p MOD 2 ** 256 + 32 ≤ 128 ∨ st.band.base ≤ p MOD 2 ** 256) ⇒
  leaf_unchanged st (memory_store p w st)
Proof
  strip_tac >> simp[leaf_unchanged_def] >>
  irule memory_store_preserves_immutable_words >> simp[]
QED

Theorem leaf_unchanged_scratch[local]:
  st.band.base < 2 ** 256 ⇒ leaf_unchanged st (scratch_write w st)
Proof
  Cases_on `w` >> simp[scratch_write_def] >> strip_tac >>
  irule leaf_unchanged_write >> simp[solidityScalarTheory.num_to_bytes_length]
QED

Theorem leaf_finish_normal[local]:
  core_execution_context_typed env creation reserve st ∧ leaf_unchanged st out ⇒
  core_execution_context_after env creation reserve st (normal_result out gas) ∧
  (normal_result out gas).state.band.reserve = reserve ∧
  ((normal_result out gas).state.band.violated ⇒ reserve ≠ 0)
Proof
  strip_tac >> drule_all leaf_unchanged_context >> strip_tac >>
  irule leaf_finish >> fs[leaf_unchanged_def, normal_result_def, core_execution_context_typed_def]
QED

Theorem leaf_finish_abrupt[local]:
  core_execution_context_typed env creation reserve st ∧ leaf_unchanged st out ⇒
  core_execution_context_after env creation reserve st (abrupt_result c out gas) ∧
  (abrupt_result c out gas).state.band.reserve = reserve ∧
  ((abrupt_result c out gas).state.band.violated ⇒ reserve ≠ 0)
Proof
  strip_tac >>
  `core_execution_context_typed env creation reserve out` by metis_tac[leaf_unchanged_context] >>
  irule leaf_finish >> fs[leaf_unchanged_def] >>
  Cases_on `c` >> simp[abrupt_result_def, completion_memory_def] >>
  fs[core_execution_context_typed_def]
QED

Theorem leaf_unchanged_prefix[local]:
  core_heap_header st ∧ memory_preserves_heap_prefix st out ∧
  out.immutables = st.immutables ∧ out.band = st.band ∧ out.frame = st.frame ⇒
  leaf_unchanged st out
Proof
  rw[leaf_unchanged_def, leaf_fixed_def] >>
  irule memory_prefix_preserves_immutable_words >> simp[]
QED

Theorem leaf_base_bound[local]:
  core_heap_header st ⇒ st.band.base < 2 ** 256
Proof
  rw[core_heap_header_def] >> decide_tac
QED

Theorem leaf_unchanged_read_word[local]:
  read_result (read_memory_word env ty p st) = INL (v,out) ⇒ leaf_unchanged st out
Proof
  simp[read_memory_word_def, memory_load_next, pairTheory.ELIM_UNCURRY, read_result_def] >>
  BasicProvers.TOP_CASE_TAC >> simp[] >> strip_tac >> gvs[]
QED

Theorem leaf_unchanged_memory_length[local,simp]:
  leaf_unchanged st (SND (memory_length ty p st))
Proof
  Cases_on `ty` >> simp[memory_length_def] >> BasicProvers.TOP_CASE_TAC >> simp[]
QED

Theorem leaf_unchanged_array_element[local]:
  memory_array_element ty p i st = INL (q,elt,out) ⇒ leaf_unchanged st out
Proof
  Cases_on `ty` >> simp[memory_array_element_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  IF_CASES_TAC >> simp[] >> strip_tac >> gvs[]
QED

Theorem leaf_unchanged_byte_element[local]:
  memory_byte_element p i st = INL (q,out) ⇒ leaf_unchanged st out
Proof
  simp[memory_byte_element_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  IF_CASES_TAC >> simp[] >> strip_tac >> gvs[]
QED

Theorem leaf_unchanged_outcome[local]:
  outcome_result st res = INL (v,out) ⇒ leaf_unchanged st out
Proof
  Cases_on `res` >> simp[outcome_result_def]
QED

Theorem leaf_unchanged_navigate[local]:
  st.band.base < 2 ** 256 ∧ navigate_result env ref key st = INL (v,out) ⇒
  leaf_unchanged st out
Proof
  rw[navigate_result_def, AllCaseEqs()] >> irule leaf_unchanged_write >>
  simp[] >> disj1_tac >> irule arithmeticTheory.LESS_EQ_TRANS >>
  qexists_tac `64` >> simp[navigation_scratch_size]
QED

Theorem leaf_unchanged_bytes[local]:
  st.band.base < 2 ** 256 ∧ byte_contents st ref = INL (bs,out) ⇒ leaf_unchanged st out
Proof
  `∀p. leaf_unchanged st (SND (memory_bytes p st))` by
    simp[memory_bytes_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  Cases_on `ref` >> rw[byte_contents_def, AllCaseEqs()]
  >- (irule leaf_unchanged_scratch >> simp[]) >>
  qpat_x_assum `(bs,out) = memory_bytes _ _` (assume_tac o SYM) >>
  qpat_x_assum `∀p. leaf_unchanged _ _` (qspec_then `n` mp_tac) >> simp[]
QED

Theorem leaf_base_eq[local]:
  leaf_unchanged st out ⇒ out.band.base = st.band.base
Proof
  simp[leaf_unchanged_def, leaf_fixed_def]
QED

Theorem leaf_keep_write[local]:
  leaf_unchanged st out ∧ st.band.base ≤ p ∧ p < 2 ** 256 ⇒
  leaf_unchanged st (memory_write p bs out)
Proof
  strip_tac >> drule leaf_base_eq >> strip_tac >>
  irule leaf_unchanged_trans >> qexists_tac `out` >> simp[] >>
  `st.band.base < 2 ** 256` by metis_tac[arithmeticTheory.LESS_EQ_LESS_TRANS] >>
  irule leaf_unchanged_write >> fs[arithmeticTheory.LESS_MOD]
QED

Theorem leaf_keep_store[local]:
  leaf_unchanged st out ∧ st.band.base ≤ p ∧ p < 2 ** 256 ⇒
  leaf_unchanged st (memory_store p w out)
Proof
  PURE_REWRITE_TAC[memory_store_def] >> MATCH_ACCEPT_TAC leaf_keep_write
QED

Theorem leaf_free_write[local]:
  core_heap_header st ⇒
  leaf_unchanged st (memory_write (FST (memory_load 64 st)) bs (SND (memory_load 64 st)))
Proof
  strip_tac >> irule leaf_keep_write >> simp[] >> fs[core_heap_header_def] >> decide_tac
QED

Theorem leaf_finalize[local]:
  finalize_allocation p sz st = INL out ⇒
  leaf_fixed st out ∧ (st.band.base < 2 ** 256 ⇒ leaf_unchanged st out)
Proof
  simp_tac bool_ss [finalize_allocation_def, LET_THM] >> IF_CASES_TAC >> simp[] >> strip_tac >>
  gvs[] >> strip_tac >> irule leaf_unchanged_store >> fs[]
QED

Theorem leaf_allocate[local]:
  allocate_memory sz st = INL (p,out) ⇒
  p = FST (memory_load 64 st) ∧ leaf_fixed st out ∧
  (st.band.base < 2 ** 256 ⇒ leaf_unchanged st out)
Proof
  simp[allocate_memory_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  BasicProvers.TOP_CASE_TAC >> simp[] >> strip_tac >> gvs[] >>
  drule leaf_finalize >> strip_tac >> conj_tac
  >- (irule leaf_fixed_trans >> qexists_tac `SND (memory_load 64 st)` >> simp[]) >>
  strip_tac >> irule leaf_unchanged_trans >> qexists_tac `SND (memory_load 64 st)` >> simp[] >>
  `leaf_unchanged st (SND (memory_load 64 st))` by simp[] >>
  drule leaf_base_eq >> strip_tac >> first_x_assum irule >> fs[]
QED

Theorem leaf_allocate_byte_array[local]:
  core_heap_header st ∧ allocate_byte_array n st = INL (p,out) ⇒
  p = FST (memory_load 64 st) ∧ leaf_unchanged st out
Proof
  simp[allocate_byte_array_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule leaf_allocate >> strip_tac >> simp[] >> irule leaf_keep_store >>
  fs[core_heap_header_def] >> decide_tac
QED

Theorem leaf_materialize_revert[local]:
  core_heap_header st ∧ materialize_revert_data data st = INL (v,out) ⇒
  leaf_unchanged st out
Proof
  simp[materialize_revert_data_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule_all leaf_allocate_byte_array >> strip_tac >>
  irule leaf_keep_write >> fs[core_heap_header_def] >> decide_tac
QED

Theorem leaf_result_intro[local]:
  core_execution_context_typed env creation reserve st ∧ leaf_fixed st r.state ∧
  (case r.completion of
     NormalCompletion => core_flow_phase_typed env creation r.state
   | ContinueCompletion => core_flow_phase_typed env creation r.state
   | BreakCompletion => core_flow_phase_typed env creation r.state
   | ReturnCompletion _ => core_flow_phase_typed env creation r.state
   | _ => T) ⇒ core_execution_context_preserved env creation reserve st r
Proof
  PURE_REWRITE_TAC[core_execution_context_preserved_def] >> MATCH_ACCEPT_TAC leaf_finish
QED

Theorem leaf_result_constructors[local,simp]:
  core_execution_context_typed env creation reserve st ∧ leaf_unchanged st out ⇒
  core_execution_context_preserved env creation reserve st (normal_result out gas) ∧
  core_execution_context_preserved env creation reserve st (abrupt_result c out gas)
Proof
  simp[core_execution_context_preserved_def] >> metis_tac[leaf_finish_normal, leaf_finish_abrupt]
QED

Theorem leaf_fixed_write_target[local]:
  write_target_value env t v st = SOME out ⇒ leaf_fixed st out
Proof
  simp[write_target_value_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  fs[write_memory_word_def, AllCaseEqs()] >> gvs[]
QED

Theorem leaf_terminal_context[local]:
  core_execution_context_typed env creation reserve st ∧
  ((∃ts. stmt = ReturnStmt ts) ∨ stmt = BreakStmt ∨ stmt = ContinueStmt ∨
   (∃p. stmt = PanicStmt p)) ⇒
  core_execution_context_preserved env creation reserve st (eval_stmt n env stmt st gas)
Proof
  strip_tac >> gvs[Once eval_block_def, simple_stmt_def] >>
  BasicProvers.TOP_CASE_TAC >> simp[]
QED

Theorem leaf_capture_context[local]:
  core_execution_context_typed env creation reserve st ∧
  ((∃t a. stmt = CaptureBindingStmt t a) ∨ (∃t a. stmt = CaptureValueStmt t a) ∨
   (∃t a nav. stmt = CaptureReferenceFieldStmt t a nav)) ⇒
  core_execution_context_preserved env creation reserve st (eval_stmt n env stmt st gas)
Proof
  strip_tac >> gvs[Once eval_block_def, simple_stmt_def] >>
  TRY (rename1 `CaptureReferenceFieldStmt t a nav` >> Cases_on `nav` >>
       simp[Once eval_block_def, simple_stmt_def]) >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  TRY (drule leaf_unchanged_array_element >> simp[]) >>
  drule leaf_unchanged_byte_element >> simp[]
QED

Theorem leaf_unchanged_memory_bytes[local,simp]:
  leaf_unchanged st (SND (memory_bytes p out)) ⇔ leaf_unchanged st out
Proof
  simp[memory_bytes_def, LET_THM, pairTheory.ELIM_UNCURRY]
QED

Theorem leaf_unchanged_word_read[local,simp]:
  leaf_unchanged st (SND (read_memory_word env ty p out)) ⇔ leaf_unchanged st out
Proof
  simp[read_memory_word_def, LET_THM, pairTheory.ELIM_UNCURRY]
QED

Theorem leaf_unchanged_value_reads[local]:
  (∀env fuel ty v reach out.
     leaf_unchanged out (SND (SND (memory_value env fuel ty v reach out)))) ∧
  (∀env fuel ty p n reach out.
     leaf_unchanged out (SND (SND (memory_elements env fuel ty p n reach out)))) ∧
  (∀env fuel tys p reach out.
     leaf_unchanged out (SND (SND (memory_fields env fuel tys p reach out))))
Proof
  ho_match_mp_tac solidityABITheory.memory_value_ind >>
  rpt conj_tac >> rpt gen_tac >> TRY strip_tac >>
  PURE_ONCE_REWRITE_TAC [solidityABITheory.memory_value_def] >>
  simp[LET_THM, pairTheory.ELIM_UNCURRY] >>
  rpt ((pairarg_tac ORELSE BasicProvers.TOP_CASE_TAC) >> gvs[]) >>
  rpt (qpat_x_assum `read_memory_word _ _ _ _ = _`
        (mp_tac o AP_TERM ``SND : (runtime_value + source_completion) # source_state -> source_state``)) >>
  gvs[pairTheory.PAIR_FST_SND_EQ] >> rpt strip_tac >> gvs[] >>
  metis_tac[leaf_unchanged_trans, leaf_unchanged_memory_length, leaf_unchanged_word_read,
            leaf_unchanged_refl]
QED

Theorem leaf_unchanged_array_copy[local,simp]:
  st.band.base < 2 ** 256 ⇒
  leaf_unchanged st (SND (SND (array_copy_value env reach st ty ref)))
Proof
  Cases_on `ref` >> simp[array_copy_value_def, leaf_unchanged_value_reads] >>
  strip_tac >> rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  irule leaf_unchanged_scratch >> fs[]
QED

Theorem leaf_unchanged_array_copy_result[local]:
  array_copy_value env reach st ty ref = (r,k,out) ∧ st.band.base < 2 ** 256 ⇒
  leaf_unchanged st out
Proof
  strip_tac >>
  `leaf_unchanged st (SND (SND (array_copy_value env reach st ty ref)))` by
    (irule leaf_unchanged_array_copy >> fs[]) >>
  pop_assum mp_tac >>
  qpat_x_assum `array_copy_value _ _ _ _ _ = _` (PURE_REWRITE_TAC o single) >> simp[]
QED

Theorem leaf_unchanged_runtime_abi[local,simp]:
  st.band.base < 2 ** 256 ⇒
  leaf_unchanged st (SND (SND (runtime_abi_value env reach st ty v)))
Proof
  strip_tac >> PURE_REWRITE_TAC[runtime_abi_value_def, LET_THM] >>
  qabbrev_tac `element = case ty of LocatedT _ t => t | t => t` >>
  Cases_on `v` >> simp[] >>
  TRY (rename1 `ReferenceValue r` >> Cases_on `r` >> simp[]) >>
  rpt ((pairarg_tac ORELSE BasicProvers.TOP_CASE_TAC) >> gvs[]) >>
  TRY (irule leaf_unchanged_scratch >> fs[] >> NO_TAC) >>
  drule leaf_unchanged_array_copy_result >> fs[]
QED

Theorem leaf_unchanged_runtime_abis[local,simp]:
  ∀tys vs st reach. st.band.base < 2 ** 256 ⇒
    leaf_unchanged st (SND (SND (runtime_abi_values env reach st tys vs)))
Proof
  Induct >> Cases_on `vs` >> simp[Once runtime_abi_values_def, LET_THM] >>
  rpt gen_tac >> strip_tac >>
  rename1 `runtime_abi_value env reach st ty v` >>
  rename1 `runtime_abi_values env _ _ tys vs` >>
  Cases_on `runtime_abi_value env reach st ty v` >>
  rename1 `runtime_abi_value _ _ _ _ _ = (head,trace)` >> PairCases_on `trace` >>
  `leaf_unchanged st trace1` by
    (`leaf_unchanged st (SND (SND (runtime_abi_value env reach st ty v)))` by
       (irule leaf_unchanged_runtime_abi >> fs[]) >>
     pop_assum mp_tac >>
     qpat_assum `runtime_abi_value _ _ _ _ _ = _` (PURE_REWRITE_TAC o single) >> simp[]) >>
  Cases_on `head`
  >- (PairCases_on `x` >> simp[pairTheory.ELIM_UNCURRY] >>
      irule leaf_unchanged_trans >> qexists_tac `trace1` >> simp[] >>
      first_x_assum irule >> drule leaf_base_eq >> fs[]) >>
  PairCases_on `y` >> simp[]
QED

Theorem leaf_unchanged_encoding[local,simp]:
  st.band.base < 2 ** 256 ⇒ leaf_unchanged st (SND (encoded_runtime_values env st tys vs))
Proof
  strip_tac >> simp[encoded_runtime_values_def, encoder_state_def, LET_THM] >>
  rpt ((pairarg_tac ORELSE BasicProvers.TOP_CASE_TAC) >> gvs[]) >>
  `leaf_unchanged st (SND (SND (runtime_abi_values env 0 st tys vs)))` by
    (irule leaf_unchanged_runtime_abis >> fs[]) >>
  pop_assum mp_tac >>
  qpat_assum `runtime_abi_values _ _ _ _ _ = _` (PURE_REWRITE_TAC o single) >> simp[]
QED

Theorem leaf_fixed_scratch[local,simp]:
  leaf_fixed st (scratch_write w out) ⇔ leaf_fixed st out
Proof
  Cases_on `w` >> simp[scratch_write_def]
QED

Theorem leaf_keep_scratch[local]:
  leaf_unchanged st out ∧ st.band.base < 2 ** 256 ⇒
  leaf_unchanged st (scratch_write w out)
Proof
  strip_tac >> drule leaf_base_eq >> strip_tac >>
  irule leaf_unchanged_trans >> qexists_tac `out` >> simp[] >>
  irule leaf_unchanged_scratch >> fs[]
QED

Theorem leaf_header_free[local]:
  core_heap_header st ⇒
  st.band.base ≤ FST (memory_load 64 st) ∧ FST (memory_load 64 st) < 2 ** 64 ∧
  st.band.base < 2 ** 256
Proof
  strip_tac >> drule leaf_base_bound >> fs[core_heap_header_def] >> decide_tac
QED

Theorem leaf_header_touch[local,simp]:
  core_heap_header (memory_touch p sz st) ⇔ core_heap_header st
Proof
  simp[core_heap_header_def, memory_load_touch] >>
  simp_tac bool_ss [memory_touch_def, LET_THM] >> IF_CASES_TAC >> simp[]
QED

Theorem leaf_header_store_fields[local,simp]:
  (core_heap_header (st with world := w) ⇔ core_heap_header st) ∧
  (core_heap_header (st with return_data := d) ⇔ core_heap_header st) ∧
  (core_heap_header (st with call_outcomes := tape) ⇔ core_heap_header st) ∧
  (core_heap_header (st with call_trace := hist) ⇔ core_heap_header st)
Proof
  simp[core_heap_header_def, memory_load_def, memory_read_def]
QED

Theorem leaf_header_free_write[local]:
  core_heap_header st ⇒
  core_heap_header (memory_write (FST (memory_load 64 st)) bs (SND (memory_load 64 st)))
Proof
  strip_tac >>
  `st.band.base ≤ FST (memory_load 64 st) ∧ 128 ≤ st.band.base` by
    (drule leaf_header_free >> fs[core_heap_header_def]) >>
  `FST (memory_load 64 st) < 2 ** 256` by (fs[core_heap_header_def] >> decide_tac) >>
  irule memory_write_heap_header >> simp[memory_load_next, arithmeticTheory.LESS_MOD] >> decide_tac
QED

Theorem leaf_unchanged_forward_revert[local]:
  core_heap_header st ⇒ leaf_unchanged st (forward_revert bs st)
Proof
  strip_tac >> simp[forward_revert_def] >> irule leaf_keep_write >> simp[] >>
  fs[core_heap_header_def] >> decide_tac
QED

Theorem leaf_transfer_context[local]:
  core_heap_header st ∧ core_execution_context_typed env creation reserve st ⇒
  core_execution_context_preserved env creation reserve st (call_transfer reverting x ty target value st gas)
Proof
  strip_tac >> simp[call_transfer_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  irule (cj 2 leaf_result_constructors) >> simp[] >>
  rewrite_tac[forward_revert_def] >> irule leaf_keep_write >> simp[] >>
  fs[core_heap_header_def, memory_load_def, memory_read_def] >> decide_tac
QED

Theorem leaf_self_destruct_context[local]:
  core_execution_context_typed env creation reserve st ⇒
  core_execution_context_preserved env creation reserve st (self_destruct_stmt target st gas)
Proof
  strip_tac >> simp[self_destruct_stmt_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[])
QED

Theorem leaf_revert_context[local]:
  core_heap_header st ∧ core_execution_context_typed env creation reserve st ⇒
  core_execution_context_preserved env creation reserve st (eval_stmt n env (RevertStmt a) st gas)
Proof
  strip_tac >> simp[Once eval_block_def, simple_stmt_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  irule (cj 2 leaf_result_constructors) >> simp[leaf_unchanged_forward_revert]
QED

Theorem leaf_unchanged_byte_source[local]:
  byte_contents st ref = INL (bs,out) ∧ core_heap_header st ⇒
  leaf_unchanged st out ∧ core_heap_header out
Proof
  strip_tac >>
  conj_tac >- (irule leaf_unchanged_bytes >> metis_tac[leaf_base_bound]) >>
  qpat_x_assum `byte_contents _ _ = _` mp_tac >> Cases_on `ref` >>
  rw[byte_contents_def, AllCaseEqs()] >>
  TRY (qpat_x_assum `(_,_) = memory_bytes _ _` mp_tac >>
       simp[memory_bytes_def, memory_load_next, memory_read_def, pairTheory.ELIM_UNCURRY] >>
       rw[] >> NO_TAC) >>
  qmatch_goalsub_abbrev_tac `scratch_write w st` >>
  Cases_on `w` >> simp[scratch_write_def] >>
  irule memory_write_heap_header >> simp[solidityScalarTheory.num_to_bytes_length]
QED

Theorem leaf_unchanged_packed_call[local]:
  packed_call_data st d = INL (bs,out) ∧ core_heap_header st ⇒
  leaf_unchanged st out ∧ core_heap_header out
Proof
  simp[packed_call_data_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  Cases_on `d` >> simp[] >>
  TRY (rename1 `ScalarValue s` >> Cases_on `s` >>
       rw[] >> simp[leaf_free_write, leaf_header_free_write] >> NO_TAC) >>
  rename1 `byte_contents st r` >> Cases_on `byte_contents st r` >> simp[] >>
  PairCases_on `x` >> rw[] >> drule leaf_unchanged_byte_source >> simp[] >> strip_tac >>
  simp[leaf_header_free_write] >>
  irule leaf_unchanged_trans >> qexists_tac `x1` >> simp[leaf_free_write]
QED

Theorem leaf_unchanged_low_data[local]:
  low_level_call_data kind amount d st = INL (bs,out) ∧ core_heap_header st ⇒
  leaf_unchanged st out ∧ core_heap_header out
Proof
  Cases_on `d` >> simp[low_level_call_data_def, leaf_unchanged_packed_call] >>> NTH_GOAL (boolLib.MATCH_ACCEPT_TAC leaf_unchanged_packed_call) 1 >>> NTH_GOAL (boolLib.MATCH_ACCEPT_TAC leaf_unchanged_packed_call) 2 >>
  Cases_on `r` >> simp[] >> TRY (MATCH_ACCEPT_TAC leaf_unchanged_packed_call) >>
  IF_CASES_TAC >> rw[] >> simp[] >>
  drule leaf_unchanged_byte_source >> simp[]
QED

Theorem leaf_low_level_context[local]:
  core_heap_header st ∧ core_execution_context_typed env creation reserve st ⇒
  core_execution_context_preserved env creation reserve st (call_low_level x ty kind target val_arg g data st gas)
Proof
  strip_tac >> simp[call_low_level_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  drule leaf_unchanged_low_data >> simp[] >> strip_tac >>
  TRY (irule (cj 2 leaf_result_constructors) >> simp[] >> NO_TAC) >>
  irule (cj 1 leaf_result_constructors) >> simp[] >>
  irule leaf_unchanged_trans >>
  drule (ONCE_REWRITE_RULE [CONJ_COMM] leaf_materialize_revert) >> simp[] >>
  strip_tac >> pop_assum (irule_at Any) >> simp[]
QED

Theorem leaf_scratch_bytes[local]:
  leaf_unchanged st mid ∧ st.band.base < 2 ** 256 ∧ LENGTH bs ≤ 128 ⇒
  leaf_unchanged st (memory_write 0 bs mid)
Proof
  strip_tac >> drule leaf_base_eq >> strip_tac >>
  irule leaf_unchanged_trans >> qexists_tac `mid` >> simp[] >>
  irule leaf_unchanged_write >> fs[]
QED

Theorem leaf_unchanged_precompile[local]:
  eval_precompile st name addr allow_empty decode input = INL (v,out) ∧
  st.band.base < 2 ** 256 ⇒ leaf_unchanged st out
Proof
  rw[eval_precompile_def, AllCaseEqs()] >>
  irule leaf_scratch_bytes >> fs[]
QED

Theorem leaf_continue_precompile[local]:
  core_heap_header st ∧ leaf_unchanged st mid ∧
  eval_precompile mid name addr allow_empty decode input = INL (v,out) ⇒ leaf_unchanged st out
Proof
  strip_tac >> irule leaf_unchanged_trans >> qexists_tac `mid` >> simp[] >>
  drule leaf_unchanged_precompile >> simp[] >>
  drule leaf_base_eq >> drule leaf_base_bound >> simp[]
QED

Theorem leaf_erc7201_scratch[local]:
  byte_contents st ref = INL (bs,out) ∧ core_heap_header st ⇒
  leaf_unchanged st (memory_write 0 (erc7201_preimage bs) out)
Proof
  strip_tac >> qpat_assum `core_heap_header st` (mp_tac o MATCH_MP leaf_base_bound) >>
  drule leaf_unchanged_byte_source >> simp[] >> strip_tac >> strip_tac >>
  irule leaf_scratch_bytes >> fs[erc7201_preimage_def, byteTheory.LENGTH_word_to_bytes] >>
  EVAL_TAC
  >> (rewrite_tac [fcpTheory.index_bit0] >> gvs [fcpTheory.finite_bit0] >> gvs [fcpTheory.index_one] >> gvs [fcpTheory.finite_one])
QED

Theorem leaf_unchanged_builtin[local]:
  eval_builtin st b vs = INL (v,out) ∧ core_heap_header st ⇒ leaf_unchanged st out
Proof
  strip_tac >> drule leaf_header_free >> strip_tac >>
  qpat_x_assum `eval_builtin _ _ _ = _` mp_tac >>
  simp[eval_builtin_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  rpt strip_tac >> gvs[] >>
  TRY (drule leaf_unchanged_byte_source >> simp[] >> NO_TAC) >>
  TRY (drule (ONCE_REWRITE_RULE [CONJ_COMM] leaf_allocate_byte_array) >> simp[] >>
       strip_tac >> irule leaf_keep_write >> fs[] >> decide_tac >> NO_TAC) >>
  TRY (drule leaf_erc7201_scratch >> simp[] >> NO_TAC) >>
  irule leaf_continue_precompile >> first_assum (irule_at Any) >> simp[] >>
  TRY (drule leaf_unchanged_packed_call >> simp[] >> NO_TAC) >>
  simp[memory_store_def] >> irule leaf_scratch_bytes >>
  simp[leaf_free_write, solidityScalarTheory.num_to_bytes_length] >>
  drule leaf_base_bound >> simp[]
QED

Theorem leaf_result_sum[local]:
  core_execution_context_typed env creation reserve st ∧
  (∀v out. res = INL (v,out) ⇒ leaf_unchanged st out) ⇒
  core_execution_context_preserved env creation reserve st
    (case res of INL (v,out) => normal_result (define_binding x ty v out) gas
               | INR c => abrupt_result c st gas)
Proof
  Cases_on `res` >> simp[] >> strip_tac >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> simp[]
QED

Theorem leaf_read_operation[local]:
  eval_operation env st (ReadOperation ty a) = INL (v,out) ⇒ leaf_unchanged st out
Proof
  simp[eval_operation_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  rpt strip_tac >> gvs[] >> metis_tac[leaf_unchanged_read_word, leaf_unchanged_outcome]
QED

Theorem leaf_length_operation[local]:
  eval_operation env st (ArrayLengthOperation a) = INL (v,out) ⇒ leaf_unchanged st out
Proof
  simp[eval_operation_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  rpt strip_tac >> gvs[] >> metis_tac[leaf_unchanged_outcome, leaf_unchanged_memory_length]
QED

Theorem leaf_bytes_to_fixed_operation[local]:
  core_heap_header st ∧ eval_operation env st (BytesToFixedOperation k a) = INL (v,out) ⇒
  leaf_unchanged st out
Proof
  strip_tac >> drule leaf_base_bound >> strip_tac >>
  qpat_x_assum `eval_operation _ _ _ = _` mp_tac >>
  simp[eval_operation_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  rpt strip_tac >> gvs[] >>
  TRY (rename1 `StorageReference backend _ _ offset _ _` >>
       Cases_on `backend` >> Cases_on `offset` >> gvs[AllCaseEqs()]) >>
  TRY (irule leaf_unchanged_scratch >> fs[] >> NO_TAC) >>
  drule (ONCE_REWRITE_RULE [CONJ_COMM] leaf_unchanged_bytes) >> fs[]
QED

Theorem leaf_index_operation[local]:
  core_heap_header st ∧ eval_operation env st (ArrayIndexOperation a index) = INL (v,out) ⇒
  leaf_unchanged st out
Proof
  strip_tac >> drule leaf_base_bound >> strip_tac >>
  qpat_x_assum `eval_operation _ _ _ = _` mp_tac >>
  simp[eval_operation_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  rpt strip_tac >> gvs[] >>
  TRY (drule leaf_unchanged_outcome >> simp[] >> NO_TAC) >>
  TRY (drule (ONCE_REWRITE_RULE [CONJ_COMM] leaf_unchanged_navigate) >> fs[] >> strip_tac) >>
  TRY (drule leaf_unchanged_byte_source >> simp[] >> strip_tac) >>
  TRY (drule leaf_unchanged_array_element >> strip_tac) >>
  TRY (drule leaf_unchanged_byte_element >> strip_tac) >>
  metis_tac[leaf_unchanged_outcome, leaf_unchanged_read_word, leaf_unchanged_trans]
QED

Theorem leaf_literal_context[local]:
  core_heap_header st ∧ core_execution_context_typed env creation reserve st ∧
  ((∃elt. op = BytesLiteralOperation elt bs) ∨ op = CodeCopyOperation bs) ⇒
  core_execution_context_preserved env creation reserve st (eval_stmt n env (DefineStmt x ty op) st gas)
Proof
  strip_tac >> gvs[Once eval_block_def, simple_stmt_def] >>
  Cases_on `allocate_byte_array (LENGTH bs) st` >> simp[] >>
  rename1 `allocate_byte_array _ _ = INL allocation` >> PairCases_on `allocation` >>
  drule_all leaf_allocate_byte_array >> simp[] >> strip_tac >>
  irule (cj 1 leaf_result_constructors) >> simp[] >> irule leaf_keep_write >>
  fs[core_heap_header_def] >> decide_tac
QED

Theorem leaf_revert_data_context[local]:
  core_heap_header st ∧ core_execution_context_typed env creation reserve st ⇒
  core_execution_context_preserved env creation reserve st
    (eval_stmt n env (DefineStmt x ty (MaterializeRevertDataOperation a)) st gas)
Proof
  strip_tac >> simp[Once eval_block_def, simple_stmt_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  rpt (pairarg_tac >> gvs[]) >>
  irule (cj 1 leaf_result_constructors) >> simp[] >> metis_tac[leaf_materialize_revert]
QED

Theorem leaf_push_context[local]:
  core_heap_header st ∧ core_execution_context_typed env creation reserve st ⇒
  core_execution_context_preserved env creation reserve st (push_storage_array clear env x ty a st gas)
Proof
  strip_tac >> drule leaf_base_bound >> strip_tac >>
  simp[push_storage_array_def, LET_THM] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[leaf_keep_scratch])
QED

Theorem leaf_pop_context[local]:
  core_heap_header st ∧ core_execution_context_typed env creation reserve st ⇒
  core_execution_context_preserved env creation reserve st (pop_storage_array n env x ty a st gas)
Proof
  strip_tac >> drule leaf_base_bound >> strip_tac >>
  simp[pop_storage_array_def, LET_THM] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[leaf_keep_scratch])
QED

Theorem leaf_slice_operation[local]:
  eval_operation env st (CalldataSliceOperation a lo hi) = INL (v,out) ⇒ leaf_unchanged st out
Proof
  simp[eval_operation_def, LET_THM] >> rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >> rw[]
QED

Theorem leaf_target_reference[local]:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  ALOOKUP ctx.targets t = SOME ty ∧ FLOOKUP st.targets (ast_key t) = SOME (ValueTarget ref) ⇒
  core_reference_type env heap ty ref
Proof
  strip_tac >> fs[core_flow_state_typed_def] >>
  qpat_x_assum `∀t ty. ALOOKUP ctx.targets t = SOME ty ⇒ _` drule >>
  Cases_on `ALOOKUP flow.captured t` >> simp[] >>
  rename1 `ALOOKUP flow.captured t = SOME cap` >> Cases_on `cap` >> simp[]
QED

Theorem leaf_memory_byte_slot[local]:
  core_heap_typed env heap st ∧ core_memory_byte_slot heap addr ⇒
  st.band.base ≤ addr ∧ addr < 2 ** 256
Proof
  rw[core_memory_byte_slot_def] >> drule_all core_heap_lookup_allocation >> strip_tac >>
  fs[core_heap_allocation_typed_def, core_heap_typed_def, core_heap_header_def,
     core_heap_extent_def, byte_sequence_type_def] >> decide_tac
QED

Theorem leaf_write_target_other[local]:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ ALOOKUP ctx.targets t = SOME ty ∧
  (∀id. FLOOKUP st.targets (ast_key t) = SOME (ValueTarget (ImmutableReference id)) ⇒
        IS_SOME st.immutables) ∧ write_target_value env t v st = SOME out ⇒
  leaf_unchanged st out
Proof
  strip_tac >>
  `core_heap_typed env heap st` by fs[core_flow_state_typed_def] >>
  qpat_x_assum `write_target_value _ _ _ _ = _` mp_tac >>
  simp[write_target_value_def, LET_THM, AllCaseEqs()] >> strip_tac >> gvs[]
  >- (drule_all leaf_target_reference >> simp[core_reference_type_def] >> strip_tac >>
      drule_all leaf_memory_byte_slot >> strip_tac >> irule leaf_keep_write >> fs[]) >>
  drule_all leaf_target_reference >> simp[core_reference_type_def] >> strip_tac >>
  fs[core_memory_word_slot_def] >> simp[leaf_unchanged_def] >>
  conj_tac >- (fs[write_memory_word_def, AllCaseEqs()] >> gvs[]) >>
  irule memory_slot_write_preserves_immutable_words >> metis_tac[]
QED

Theorem leaf_immutable_target_type[local]:
  wf_core_environment env ∧ core_reference_type env heap ty (ImmutableReference id) ⇒
  ALOOKUP env.immutables id = SOME ty ∧ ¬located_value_type ty
Proof
  fs[core_reference_type_def, wf_core_environment_def, listTheory.EVERY_MEM, pairTheory.FORALL_PROD] >>
  strip_tac >> drule alistTheory.ALOOKUP_MEM >> strip_tac >>
  `reference_scalar_type env ty` by res_tac >>
  Cases_on `ty` >> gvs[located_value_type_def, reference_scalar_type_def,
                       core_scalar_type_def, solidityASTTheory.is_value_type_def]
QED

Theorem leaf_write_fixed[local]:
  (stmt = BindReferenceStmt t ty a ∨ stmt = WriteScalarStmt t ty a ∨
   stmt = ResetTargetStmt t ty) ⇒
  leaf_fixed st (eval_stmt n env stmt st gas).state
Proof
  strip_tac >> gvs[Once eval_block_def, simple_stmt_def, write_target_def, reset_target_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  fs[AllCaseEqs()] >> rpt (qpat_x_assum `_ ∨ _` strip_assume_tac >> gvs[]) >>
  metis_tac[leaf_fixed_write_target]
QED

Theorem leaf_write_other_context[local]:
  core_execution_context_typed env creation reserve st ∧ core_heap_header st ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧ ALOOKUP ctx.targets t = SOME ty ∧
  (∀id. FLOOKUP st.targets (ast_key t) = SOME (ValueTarget (ImmutableReference id)) ⇒
        IS_SOME st.immutables) ∧
  (stmt = BindReferenceStmt t ty a ∨ stmt = WriteScalarStmt t ty a ∨
   stmt = ResetTargetStmt t ty) ⇒
  core_execution_context_preserved env creation reserve st (eval_stmt n env stmt st gas)
Proof
  strip_tac >> drule leaf_base_bound >> strip_tac >>
  gvs[Once eval_block_def, simple_stmt_def, write_target_def, reset_target_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[leaf_keep_scratch]) >>
  irule (cj 1 leaf_result_constructors) >> simp[] >>
  fs[AllCaseEqs()] >> rpt (qpat_x_assum `_ ∨ _` strip_assume_tac >> gvs[]) >>
  irule leaf_write_target_other >>
  qpat_assum `write_target_value _ _ _ _ = _` (irule_at Any) >>
  qpat_assum `core_flow_state_typed _ _ _ _ _ _ _` (irule_at Any) >> simp[]
QED

Theorem leaf_phase_write_context[local]:
  core_execution_context_typed env T reserve st ∧ leaf_fixed st r.state ∧
  creation_immutables_typed env r.state ⇒ core_execution_context_preserved env T reserve st r
Proof
  strip_tac >> irule leaf_result_intro >> Cases_on `r.completion` >>
  simp[core_flow_phase_typed_def]
QED

Theorem leaf_reset_immutable[local]:
  wf_core_environment env ∧ wf_core_function_ids env ∧ creation_immutables_typed env st ∧
  core_heap_typed env heap st ∧
  FLOOKUP st.targets (ast_key t) = SOME (ValueTarget (ImmutableReference id)) ∧
  ALOOKUP env.immutables id = SOME ty ⇒
  creation_immutables_typed env (eval_stmt n env (ResetTargetStmt t ty) st gas).state
Proof
  strip_tac >>
  `core_scalar_type env ty` by
    (fs[wf_core_environment_def, listTheory.EVERY_MEM, pairTheory.FORALL_PROD] >>
     drule alistTheory.ALOOKUP_MEM >> strip_tac >>
     `reference_scalar_type env ty` by res_tac >> fs[reference_scalar_type_def]) >>
  drule_all default_runtime_scalar_typed >> strip_tac >>
  `default_scalar env ty = SOME s` by
    (Cases_on `ty` >> fs[default_runtime_value_def, core_scalar_type_def,
                       solidityASTTheory.is_value_type_def, optionTheory.OPTION_MAP_EQ_SOME]) >>
  `core_immutable_value_typed env ty s` by
    metis_tac[core_immutable_value_ready, solidityFlowUpdateTheory.default_scalar_ready] >>
  drule_all write_creation_immutable >> strip_tac >>
  simp[Once eval_block_def, simple_stmt_def, reset_target_def, normal_result_def]
QED

Theorem leaf_write_context[local]:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  core_execution_context_typed env creation reserve st ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  check_core_stmts env ctx [stmt] = SOME next ∧
  core_flow_check_leaf env creation ctx flow stmt = SOME exits ∧
  (stmt = BindReferenceStmt t ty a ∨ stmt = WriteScalarStmt t ty a ∨
   stmt = ResetTargetStmt t ty) ⇒
  core_execution_context_preserved env creation reserve st (eval_stmt n env stmt st gas)
Proof
  rpt (disch_then (CONJUNCTS_THEN2 ASSUME_TAC mp_tac)) >> disch_tac >>
  `ALOOKUP ctx.targets t = SOME ty` by
    (qpat_assum `stmt = _ ∨ _` strip_assume_tac >> gvs[check_core_stmts_def, AllCaseEqs()]) >>
  Cases_on `creation ∧ ∃id. FLOOKUP st.targets (ast_key t) = SOME (ValueTarget (ImmutableReference id))`
  >- ((gvs[] >>
      `creation_immutables_typed env st` by fs[core_execution_context_typed_def, core_flow_phase_typed_def] >>
      drule_all leaf_target_reference >> strip_tac >>
      drule_all leaf_immutable_target_type >> strip_tac >>
      irule leaf_phase_write_context >> simp[] >> conj_tac >>
      FIRST [metis_tac[leaf_write_fixed],
             fs[check_core_stmts_def] >> NO_TAC,
             drule_all core_flow_result_write_immutable >> simp[] >> NO_TAC,
             irule leaf_reset_immutable >> simp[] >> fs[core_flow_state_typed_def]] >> (metisTools.METIS_TAC []))) >>
  irule leaf_write_other_context >>
  qpat_assum `core_flow_state_typed _ _ _ _ _ _ _` (irule_at Any) >>
  qpat_assum `ALOOKUP ctx.targets t = SOME ty` (irule_at Any) >>
  simp[] >> qexists_tac `a` >> simp[] >> conj_tac
  >- fs[core_flow_state_typed_def, core_heap_typed_def] >>
  rpt strip_tac >> Cases_on `creation` >>
  fs[core_execution_context_typed_def, core_flow_phase_typed_def]
QED

Theorem leaf_apply_writes_fixed[local,simp]:
  ∀ws st out. leaf_fixed st (apply_writes p ws out) ⇔ leaf_fixed st out
Proof
  Induct >> simp[apply_writes_def] >> gen_tac >> PairCases_on `h` >> simp[apply_writes_def]
QED

Theorem leaf_write_call_data_fixed[local,simp]:
  leaf_fixed st (write_call_data p selector bs out) ⇔ leaf_fixed st out
Proof
  simp[write_call_data_def] >> IF_CASES_TAC >> simp[]
QED

Theorem leaf_abi_abrupt[local]:
  solidityBandProps$abi_completion c ∧ leaf_fixed st out ∧
  core_execution_context_typed env creation reserve st ⇒
  core_execution_context_preserved env creation reserve st (abrupt_result c out gas)
Proof
  strip_tac >> irule leaf_result_intro >> Cases_on `c` >>
  fs[solidityBandPropsTheory.abi_completion_def, solidityBandPropsTheory.supported_completion_def,
     abi_read_failure_def, abrupt_result_def]
QED

Theorem leaf_revert_error_context[local]:
  core_heap_header st ∧ core_execution_context_typed env creation reserve st ⇒
  core_execution_context_preserved env creation reserve st
    (eval_stmt n env (RevertErrorStmt selector tys args) st gas)
Proof
  strip_tac >> drule leaf_base_bound >> strip_tac >>
  simp[Once eval_block_def, simple_stmt_def] >>
  Cases_on `eval_atoms st.scopes args` >> simp[] >>
  rename1 `eval_atoms _ _ = SOME vs` >> Cases_on `encoded_runtime_values env st tys vs` >>
  rename1 `encoded_runtime_values _ _ _ _ = (res,mid)` >>
  `leaf_fixed st mid` by
    (`leaf_unchanged st (SND (encoded_runtime_values env st tys vs))` by simp[] >>
     pop_assum mp_tac >> qpat_assum `encoded_runtime_values _ _ _ _ = _`
       (PURE_REWRITE_TAC o single) >> simp[leaf_unchanged_def]) >>
  Cases_on `res` >> rpt (pairarg_tac >> gvs[]) >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  simp[pairTheory.ELIM_UNCURRY] >>
  irule leaf_abi_abrupt >> simp[solidityBandPropsTheory.abi_completion_def, abi_read_failure_def] >>
  drule solidityBandPropsTheory.encoded_runtime_values_abi_outcome >>
  simp[solidityBandPropsTheory.abi_completion_def, abi_read_failure_def]
QED

Theorem leaf_allocated_segment[local]:
  allocate_memory sz st = INL (p,mid) ∧ core_heap_header st ∧
  sz + 31 + 2 ** 64 ≤ 2 ** 256 ⇒
  leaf_unchanged st mid ∧ core_heap_header mid ∧ mid.band.base ≤ p ∧ p + sz < 2 ** 256
Proof
  strip_tac >> drule leaf_allocate >> strip_tac >>
  mp_tac (Q.INST [`bytes_needed` |-> `sz`] allocate_memory_span) >> simp[] >> strip_tac >>
  `sz ≤ (sz + 31) DIV 32 * 32` by
    ((simp[solidityMemoryUpdateTheory.byte_length_le_rounded])) >>
  fs[leaf_unchanged_def, core_heap_header_def] >> decide_tac
QED

Theorem leaf_segment_write[local]:
  core_heap_header st ∧ st.band.base ≤ p ∧ p < 2 ** 256 ⇒
  leaf_unchanged st (memory_write p bs st) ∧ core_heap_header (memory_write p bs st)
Proof
  strip_tac >> conj_tac
  >- (irule leaf_keep_write >> fs[]) >>
  irule memory_write_heap_header >> fs[core_heap_header_def, arithmeticTheory.LESS_MOD] >> decide_tac
QED

Theorem leaf_segment_store[local]:
  core_heap_header st ∧ st.band.base ≤ p ∧ p < 2 ** 256 ⇒
  leaf_unchanged st (memory_store p w st) ∧ core_heap_header (memory_store p w st)
Proof
  PURE_REWRITE_TAC[memory_store_def] >> MATCH_ACCEPT_TAC leaf_segment_write
QED

Theorem leaf_zero_value[local]:
  (∀env fuel ty st p out. zero_value env fuel ty st = INL (p,out) ⇒
     core_memory_default_ok env fuel ty ∧ core_heap_header st ⇒
     leaf_unchanged st out ∧ core_heap_header out) ∧
  (∀env fuel ty p k st out. zero_elements env fuel ty p k st = INL out ⇒
     core_memory_default_ok env fuel ty ∧ core_heap_header st ∧
     st.band.base ≤ p ∧ p + 32 * k < 2 ** 256 ⇒
     leaf_unchanged st out ∧ core_heap_header out) ∧
  (∀env fuel tys p st out. zero_words env fuel tys p st = INL out ⇒
     core_memory_default_fields_ok env fuel tys ∧ core_heap_header st ∧
     st.band.base ≤ p ∧ p + 32 * LENGTH tys < 2 ** 256 ⇒
     leaf_unchanged st out ∧ core_heap_header out)
Proof
  ho_match_mp_tac zero_value_ind >> rpt conj_tac
  >- suspend "value"
  >- suspend "elements"
  >- (simp[Once zero_value_def] >> rw[]) >>
  suspend "words"
QED

Resume leaf_zero_value[value]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> disch_tac >> strip_tac >>
  qpat_x_assum `zero_value _ _ _ _ = _` mp_tac >>
  PURE_ONCE_REWRITE_TAC[zero_value_def] >> Cases_on `ty` >>
  simp_tac bool_ss [solidityASTTheory.sol_type_case_def, sumTheory.INL_11, pairTheory.PAIR_EQ,
    leaf_unchanged_refl] >>
  TRY (strip_tac >> gvs[] >> NO_TAC) >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  strip_tac >> gvs[Once core_memory_default_ok_def] >>
  drule leaf_allocated_segment >> simp[] >> strip_tac >>
  first_x_assum drule >> simp[] >> strip_tac >>
  metis_tac[leaf_unchanged_trans]
QED

Resume leaf_zero_value[elements]:
  rpt gen_tac >> strip_tac >> gen_tac >> disch_tac >> strip_tac >>
  qpat_x_assum `zero_elements _ _ _ _ _ _ = _` mp_tac >>
  PURE_ONCE_REWRITE_TAC[zero_value_def] >> Cases_on `k = 0` >> simp[]
  >- (strip_tac >> gvs[]) >>
  Cases_on `memory_object_type ty` >> simp[]
  >- (Cases_on `zero_value env fuel ty st` >> simp[] >>
      rename1 `zero_value _ _ _ _ = INL pair` >> PairCases_on `pair` >>
      PURE_REWRITE_TAC[pairTheory.pair_case_thm] >> CONV_TAC (DEPTH_CONV BETA_CONV) >> strip_tac >>
      `leaf_unchanged st pair1 ∧ core_heap_header pair1` by
        (qpat_x_assum `_ ⇒ ∀p out. _` mp_tac >> (metisTools.METIS_TAC [])) >>
      `pair1.band.base = st.band.base` by metis_tac[leaf_base_eq] >>
      `p < 2 ** 256` by (fs[] >> decide_tac) >>
      `leaf_unchanged pair1 (memory_store p pair0 pair1) ∧
       core_heap_header (memory_store p pair0 pair1)` by (irule leaf_segment_store >> fs[]) >>
      `p + 32 + 32 * (k - 1) < 2 ** 256` by (fs[] >> decide_tac) >>
      qpat_x_assum `∀v w next. _` (qspecl_then [`(pair0,pair1)`, `pair0`, `pair1`] mp_tac) >>
      impl_tac
      >- (simp[]) >>
      disch_then (qspec_then `out` mp_tac) >>
      impl_tac >- (first_assum ACCEPT_TAC) >>
      impl_tac >- (simp[memory_store_def, memory_write_band_fields] >> decide_tac) >>
      strip_tac >> simp[] >>
      irule leaf_unchanged_trans >> qexists_tac `pair1` >> simp[] >>
      irule leaf_unchanged_trans >> qexists_tac `memory_store p pair0 pair1` >> simp[]) >>
  strip_tac >> gvs[] >> irule leaf_segment_write >> fs[] >> decide_tac
QED

Resume leaf_zero_value[words]:
  rpt gen_tac >> strip_tac >> gen_tac >> disch_tac >> strip_tac >>
  qpat_x_assum `zero_words _ _ _ _ _ = _` mp_tac >>
  PURE_ONCE_REWRITE_TAC[zero_value_def] >>
  Cases_on `zero_value env fuel ty st` >> simp[] >>
  rename1 `zero_value _ _ _ _ = INL pair` >> PairCases_on `pair` >> simp[] >>
  strip_tac >> fs[Once core_memory_default_ok_def] >>
  `leaf_unchanged st pair1 ∧ core_heap_header pair1` by
    ((bossLib.simp [])) >>
  `pair1.band.base = st.band.base` by metis_tac[leaf_base_eq] >>
  `p < 2 ** 256` by (fs[] >> decide_tac) >>
  `leaf_unchanged pair1 (memory_store p pair0 pair1) ∧
   core_heap_header (memory_store p pair0 pair1)` by (irule leaf_segment_store >> fs[]) >>
  qpat_x_assum `core_heap_header (memory_store _ _ _) ∧ _ ⇒ _` mp_tac >>
  impl_tac >- (simp[memory_store_def, memory_write_band_fields] >> decide_tac) >>
  strip_tac >> simp[] >>
  irule leaf_unchanged_trans >> qexists_tac `pair1` >> simp[] >>
  irule leaf_unchanged_trans >> qexists_tac `memory_store p pair0 pair1` >> simp[]
QED

Finalise leaf_zero_value[local]

Theorem leaf_default_context[local]:
  core_heap_header st ∧ core_execution_context_typed env creation reserve st ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (DefaultMemoryOperation elt)) = SOME exits ⇒
  core_execution_context_preserved env creation reserve st
    (eval_stmt n env (DefineStmt x ty (DefaultMemoryOperation elt)) st gas)
Proof
  strip_tac >>
  `core_memory_default_ok env (LENGTH env.type_declarations) elt` by
    fs[core_flow_check_leaf_def, core_flow_define_def, AllCaseEqs()] >>
  simp[Once eval_block_def, simple_stmt_def] >>
  Cases_on `zero_value env (LENGTH env.type_declarations) elt st` >> simp[] >>
  rename1 `zero_value _ _ _ _ = INL pair` >> PairCases_on `pair` >> simp[] >>
  irule (cj 1 leaf_result_constructors) >> simp[] >>
  drule (cj 1 leaf_zero_value) >> simp[]
QED

Theorem leaf_new_memory_array[local]:
  new_memory_array env (ArrayT elt NONE) len st = INL (p,out) ∧ core_heap_header st ∧
  core_memory_default_ok env (LENGTH env.type_declarations) elt ⇒ leaf_unchanged st out
Proof
  simp[new_memory_array_def, LET_THM, AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule leaf_allocated_segment >> (impl_tac >- (simp[] >> decide_tac)) >> strip_tac >>
  rename1 `allocate_memory _ _ = INL (q,mid)` >>
  irule leaf_unchanged_trans >> qexists_tac `mid` >> simp[] >>
  `q < 2 ** 256` by (fs[] >> decide_tac) >>
  `leaf_unchanged mid (memory_store q len mid) ∧ core_heap_header (memory_store q len mid)` by
    (irule leaf_segment_store >> simp[]) >>
  irule leaf_unchanged_trans >> qexists_tac `memory_store q len mid` >> simp[] >>
  drule (cj 2 leaf_zero_value) >>
  impl_tac >- (simp[memory_store_def, memory_write_band_fields] >> fs[] >> decide_tac) >>
  simp[]
QED

Theorem leaf_new_memory_bytes[local]:
  byte_sequence_type elt ∧ core_heap_header st ∧
  new_memory_array env elt len st = INL (p,out) ⇒ leaf_unchanged st out
Proof
  strip_tac >>
  `new_memory_array env elt len st =
    case allocate_byte_array len st of
      INL (q,mid) => INL (q, memory_write (q + 32) (REPLICATE ((len + 31) DIV 32 * 32) 0w) mid)
    | INR c => INR c` by
    (qpat_x_assum `new_memory_array _ _ _ _ = INL _` kall_tac >>
     Cases_on `elt` >> fs[byte_sequence_type_def, new_memory_array_def, allocate_byte_array_def, LET_THM] >>
     Cases_on `2 ** 64 ≤ len` >> fs[] >>
     Cases_on `allocate_memory (32 * ((len + 31) DIV 32) + 32) st` >> simp[] >>
     rename1 `allocate_memory _ _ = INL allocation` >> PairCases_on `allocation` >> simp[]) >>
  Cases_on `allocate_byte_array len st` >> gvs[] >>
  rename1 `allocate_byte_array _ _ = INL pair` >> PairCases_on `pair` >> gvs[] >>
  drule_all leaf_allocate_byte_array >> strip_tac >> irule leaf_keep_write >>
  fs[core_heap_header_def] >> decide_tac
QED

Theorem leaf_allocate_context[local]:
  core_heap_header st ∧ core_execution_context_typed env creation reserve st ∧
  check_core_stmts env ctx [DefineStmt x ty (AllocateMemoryOperation elt a)] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (AllocateMemoryOperation elt a)) = SOME exits ⇒
  core_execution_context_preserved env creation reserve st
    (eval_stmt n env (DefineStmt x ty (AllocateMemoryOperation elt a)) st gas)
Proof
  strip_tac >>
  `(∃item k. elt = ArrayT item (SOME k)) ∨ (∃id. elt = StructT id) ∨
   (∃item. elt = ArrayT item NONE) ∨ byte_sequence_type elt` by
    (fs[check_core_stmts_def, AllCaseEqs()] >> Cases_on `elt` >>
     gvs[wf_core_operation_def, byte_sequence_type_def] >>
     rename1 `ArrayT _ length` >> Cases_on `length` >> simp[]) >>
  pop_assum strip_assume_tac >> gvs[Once eval_block_def, simple_stmt_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  irule (cj 1 leaf_result_constructors) >> simp[] >>
  fs[AllCaseEqs()] >> rpt (qpat_x_assum `_ ∨ _` strip_assume_tac >> gvs[]) >>
  FIRST [drule leaf_allocate >> simp[leaf_base_bound] >> NO_TAC,
         drule (ONCE_REWRITE_RULE [CONJ_COMM] leaf_new_memory_bytes) >> simp[] >> NO_TAC,
         metis_tac[leaf_new_memory_bytes],
         drule leaf_new_memory_array >> simp[] >>
         fs[core_flow_check_leaf_def, core_flow_define_def, AllCaseEqs()]]
QED

Theorem leaf_header_scratch_bytes[local]:
  core_heap_header st ∧ LENGTH bs ≤ 64 ⇒ core_heap_header (memory_write 0 bs st)
Proof
  strip_tac >> irule memory_write_heap_header >> simp[]
QED

Theorem leaf_keep_finalize[local]:
  finalize_allocation p sz mid = INL out ∧ leaf_unchanged st mid ∧ core_heap_header st ⇒
  leaf_unchanged st out
Proof
  strip_tac >> drule leaf_finalize >> strip_tac >> drule leaf_base_eq >> strip_tac >>
  irule leaf_unchanged_trans >> qexists_tac `mid` >> simp[] >>
  qpat_x_assum `_ ⇒ leaf_unchanged mid out` irule >>
  drule leaf_base_bound >> simp[]
QED

Theorem leaf_try_decode[local]:
  try_decode_error kind write data st = INL (v,out) ∧ core_heap_header st ⇒ leaf_unchanged st out
Proof
  strip_tac >>
  qabbrev_tac `start = if write ∧ 3 < LENGTH data then memory_write 0 (TAKE 4 data) st else st` >>
  `leaf_unchanged st start ∧ core_heap_header start` by
    (simp[Abbr `start`] >> IF_CASES_TAC >> simp[] >>
     conj_tac >- (irule leaf_unchanged_write >> simp[leaf_base_bound, listTheory.LENGTH_TAKE_EQ]) >>
     irule leaf_header_scratch_bytes >> simp[listTheory.LENGTH_TAKE_EQ]) >>
  irule leaf_unchanged_trans >> qexists_tac `start` >> simp[] >>
  qpat_x_assum `try_decode_error _ _ _ _ = _` mp_tac >>
  PURE_REWRITE_TAC[try_decode_error_def, LET_THM] >> CONV_TAC (DEPTH_CONV BETA_CONV) >>
  qpat_assum `Abbrev (start = _)` (PURE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  Cases_on `kind` >> simp[LET_THM, pairTheory.ELIM_UNCURRY] >>
  drule (Q.INST [`st` |-> `start`] leaf_base_bound) >> strip_tac >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  rpt strip_tac >> gvs[] >>
  FIRST [irule leaf_unchanged_write >> simp[listTheory.LENGTH_TAKE] >> NO_TAC,
         irule leaf_free_write >> simp[] >> NO_TAC,
         fs[core_heap_header_def] >> decide_tac >> NO_TAC,
         drule leaf_keep_finalize >> simp[leaf_free_write]]
QED

Theorem leaf_navigate_storage_key[local]:
  wf_core_operation env ctx ty (NavigateOperation item a (IndexNavigation index)) ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  eval_atom st.scopes a = SOME (ReferenceValue (StorageReference backend addr slot offset (MappingT key value) layout)) ⇒
  storage_type_ok env (MappingT key value) ∧ wf_abi_atom env ctx (mapping_key_type key) index
Proof
  Cases_on `a` >> fs[wf_core_operation_def] >> strip_tac >>
  rename1 `ALOOKUP ctx.bindings id` >>
  Cases_on `ALOOKUP ctx.bindings id` >> fs[storage_base_def] >>
  rename1 `ALOOKUP ctx.bindings id = SOME bty` >>
  drule_all solidityFlowUpdateTheory.core_flow_bound_value >> strip_tac >> gvs[] >>
  Cases_on `bty` >> fs[core_runtime_value_type_def, core_reference_type_def, value_has_type_def]
  >- (rename1 `SingleType sty` >> Cases_on `sty` >> gvs[value_has_type_def] >>
      rename1 `LocatedT loc obj` >> Cases_on `loc` >> Cases_on `backend` >> Cases_on `offset` >>
      gvs[value_has_type_def, storage_base_def, located_type_ok_def, located_layout_ok_def]) >>
  gvs[storage_base_def, storage_type_ok_def]
QED

Theorem leaf_navigate_checked_index[local]:
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty (NavigateOperation item a (IndexNavigation index))) = SOME exits ⇒
  core_flow_check_atoms env flow [index]
Proof
  simp[core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def, navigation_atoms_def,
       AllCaseEqs()] >> strip_tac >>
  fs[core_flow_navigate_def, navigation_atoms_def, core_flow_check_atoms_def, AllCaseEqs()]
QED

Theorem leaf_byte_contents_bound[local]:
  byte_contents st ref = INL (bs,out) ∧ core_heap_typed env heap st ∧
  core_ready_reference env heap st.frame.self_address ref ⇒ LENGTH bs < 2 ** 64
Proof
  Cases_on `ref` >> simp[byte_contents_def, AllCaseEqs(), core_ready_reference_def] >>
  strip_tac >> gvs[]
  >- (rename1 `StorageReference backend _ _ offset _ _` >>
      Cases_on `backend` >> Cases_on `offset` >> fs[solidityStorageTheory.storage_byte_contents_def, AllCaseEqs()] >>
      gvs[storage_byte_range_length])
  >- (qpat_assum `(bs,out) = memory_bytes _ _` (assume_tac o SYM) >> gvs[byte_sequence_type_def] >>
      FIRST [drule_all (SIMP_RULE (srw_ss()) [byte_sequence_type_def] (Q.INST [`ty` |-> `BytesT`] core_heap_bytes_span)),
             drule_all (SIMP_RULE (srw_ss()) [byte_sequence_type_def] (Q.INST [`ty` |-> `StringT`] core_heap_bytes_span))] >>
      fs[core_heap_typed_def, core_heap_header_def] >> decide_tac) >>
  rename1 `byte_sequence_type ty` >>
  gvs[byte_sequence_type_def, listTheory.LENGTH_TAKE_EQ]
QED

Theorem leaf_mapping_key_extent[local]:
  storage_type_ok env (MappingT key value) ∧ byte_sequence_type key ∧
  wf_abi_atom env ctx (mapping_key_type key) index ∧ core_flow_check_atoms env flow [index] ∧
  core_flow_state_typed env heap ctx outer flow ghost st ⇒
  (∀bs. eval_atom st.scopes index = SOME (ScalarValue (BytesValue bs)) ⇒ LENGTH bs < 2 ** 64) ∧
  (∀ref bs mid. eval_atom st.scopes index = SOME (ReferenceValue ref) ∧
      byte_contents st ref = INL (bs,mid) ⇒ LENGTH bs < 2 ** 64)
Proof
  Cases_on `index`
  >- ((simp[mapping_key_type_def, wf_abi_atom_def] >> strip_tac >>
      rename1 `ALOOKUP ctx.bindings id` >>
      `∃loc. ALOOKUP ctx.bindings id = SOME (SingleType (LocatedT loc key))` by
        (Cases_on `ALOOKUP ctx.bindings id` >> gvs[] >>
         rename1 `ALOOKUP ctx.bindings id = SOME ty` >> Cases_on `ty` >> gvs[] >>
         rename1 `ALOOKUP ctx.bindings id = SOME (SingleType ty)` >> Cases_on `ty` >> gvs[]) >>
      pop_assum strip_assume_tac >>
      `wf_core_atom env ctx (SingleType (LocatedT loc key)) (BoundAtom id)` by simp[wf_core_atom_def] >>
      drule_all core_flow_atom_ready >> strip_tac >> simp[] >>
      Cases_on `v` >> gvs[core_runtime_value_type_def, value_has_type_def, scalar_has_type_def,
                         elementary_scalar_has_type_def, core_ready_value_def] >>
      rpt strip_tac >> drule leaf_byte_contents_bound >> fs[core_flow_state_typed_def] >> (metisTools.METIS_TAC []))) >>
  rename1 `ConstantAtom s` >> Cases_on `s` >>
  simp[mapping_key_type_def, wf_abi_atom_def, core_flow_check_atoms_def, core_atom_literal_ok_def, eval_atom_def]
QED

Theorem leaf_key_preimage[local]:
  core_heap_header st ∧ LENGTH bs < 2 ** 64 ⇒
  leaf_unchanged st (key_preimage_write bs slot st)
Proof
  strip_tac >> simp[key_preimage_write_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  irule leaf_keep_store >> simp[leaf_free_write] >> fs[core_heap_header_def] >> decide_tac
QED

Theorem leaf_key_preimage_read[local]:
  byte_contents st ref = INL (bs,mid) ∧ LENGTH bs < 2 ** 64 ∧ core_heap_header st ⇒
  leaf_unchanged st (key_preimage_write bs slot mid)
Proof
  strip_tac >> drule_all leaf_unchanged_byte_source >> strip_tac >>
  irule leaf_unchanged_trans >> qexists_tac `mid` >> simp[] >>
  irule leaf_key_preimage >> simp[]
QED

Theorem leaf_navigate_after[local]:
  navigate_result env ref k mid = INL (v,out) ∧ leaf_unchanged st mid ∧ core_heap_header st ⇒
  leaf_unchanged st out
Proof
  strip_tac >>
  `mid.band.base < 2 ** 256` by (drule leaf_base_eq >> drule leaf_base_bound >> simp[]) >>
  irule leaf_unchanged_trans >> qexists_tac `mid` >> simp[] >>
  drule_all (ONCE_REWRITE_RULE [CONJ_COMM] leaf_unchanged_navigate) >> simp[]
QED

Theorem leaf_fixed_write_word[local]:
  write_memory_word env ty p v st = INL out ⇒ leaf_fixed st out
Proof
  simp[write_memory_word_def, AllCaseEqs()] >> rw[]
  >> (bossLib.simp [])
QED

Theorem leaf_fixed_loaded[local]:
  memory_load p st = (w,out) ⇒ leaf_fixed st out
Proof
  strip_tac >> `out = SND (memory_load p st)` by simp[] >> pop_assum SUBST1_TAC >> simp[]
QED

Theorem leaf_fixed_sym[local]:
  leaf_fixed a b ⇒ leaf_fixed b a
Proof
  rw[leaf_fixed_def] >> fs[]
QED

Theorem leaf_fixed_input_scratch_store[local]:
  leaf_fixed (if b then scratch_write opt (memory_store p w st) else st) out ⇔
  leaf_fixed st out
Proof
  `leaf_fixed st (if b then scratch_write opt (memory_store p w st) else st)` by (Cases_on `b` >> simp[]) >>
  metis_tac[leaf_fixed_sym, leaf_fixed_trans]
QED

Theorem leaf_stored_copy_fixed[local]:
  (∀env fuel accounts addr slot ty st.
    leaf_fixed st (case materialize_storage env fuel accounts addr slot ty st of
      INL (_,out) => out | INR (_,out) => out)) ∧
  (∀env fuel accounts addr data ty i n p st.
    leaf_fixed st (case materialize_storage_elements env fuel accounts addr data ty i n p st of
      INL out => out | INR (_,out) => out)) ∧
  (∀env fuel accounts addr slot layout fields p st.
    leaf_fixed st (case materialize_storage_fields env fuel accounts addr slot layout fields p st of
      INL out => out | INR (_,out) => out))
Proof
  ho_match_mp_tac materialize_storage_ind >>
  rpt conj_tac >> rpt gen_tac >> TRY strip_tac >>
  simp[Once materialize_storage_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  rpt ((pairarg_tac ORELSE BasicProvers.TOP_CASE_TAC) >> gvs[]) >>
  fs[AllCaseEqs()] >>
  rpt (qpat_x_assum `_ ∨ _` strip_assume_tac >> gvs[]) >>
  TRY (drule leaf_finalize >> strip_tac) >>
  TRY (drule leaf_fixed_write_word >> strip_tac) >>
  gvs[leaf_fixed_input_scratch_store] >>
  TRY (qpat_assum `allocate_memory _ _ = INL (_,_)` (strip_assume_tac o MATCH_MP leaf_allocate)) >>
  TRY (qpat_assum `memory_load _ _ = (_,_)` (mp_tac o MATCH_MP leaf_fixed_loaded) >> disch_tac) >>
  TRY (qmatch_asmsub_abbrev_tac `finalize_allocation _ _ mid` >>
       (irule leaf_fixed_trans >> qexists_tac `mid` >> conj_tac >- (simp[Abbr `mid`]) >> all_tac
        ORELSE all_tac)) >>
  metis_tac[leaf_fixed_trans]
QED

Theorem leaf_materialize_value[local]:
  materialize_value env ty v st = INL (value,out) ∧
  wf_core_environment env ∧ wf_core_function_ids env ∧
  abi_object_leaves_ok env fuel ty ∧ valid_type_shape ty ∧ declared_type_ok env ty ∧
  decoded_memory_typed env fuel ty v ∧ core_heap_typed env heap st ⇒
  leaf_unchanged st out ∧ ∃more. core_heap_typed env more out
Proof
  strip_tac >> drule (cj 1 materialize_value_preserves_context) >> strip_tac >>
  drule_all (cj 1 materialize_value_progress_with_immutable_words) >> simp[] >>
  strip_tac >> simp[leaf_unchanged_def, leaf_fixed_def] >> metis_tac[]
QED

Theorem leaf_copy_calldata[local]:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  located_type_ok env CalldataLoc ty ∧ located_type_ok env MemoryLoc ty ∧
  (∀item k. ty = ArrayT item (SOME k) ⇒ length = k) ∧
  core_heap_typed env heap st ⇒
  case copy_to_memory env fuel (ReferenceValue (CalldataReference data length ty)) st of
    INL (v,out) => leaf_unchanged st out ∧ ∃more. core_heap_typed env more out
  | INR (_,out) => out = st
Proof
  strip_tac >>
  `96 ≤ FST (memory_load 64 st) ∧ st.band.base + st.band.reserve ≤ FST (memory_load 64 st)` by
    (fs[core_heap_typed_def, core_heap_header_def] >> decide_tac) >>
  drule_all copy_calldata_array_typed >>
  disch_then (qspecl_then [`data`, `st.frame.call_data`] mp_tac) >> simp[copy_to_memory_def] >>
  Cases_on `copy_calldata_array env st.frame.call_data ty data length (FST (memory_load 64 st)) st.band` >> simp[] >>
  rename1 `copy_calldata_array _ _ _ _ _ _ _ = INL decoded` >> strip_tac >>
  `abi_object_leaves_ok env (LENGTH env.type_declarations) ty ∧
   located_object_shape MemoryLoc ty ∧ declared_type_ok env ty` by
     fs[located_type_ok_def, located_layout_ok_def, declared_type_ok_def] >>
  drule located_memory_has_shape >> strip_tac >>
  Cases_on `materialize_value env ty decoded st` >> simp[] >>
  rename1 `materialize_value _ _ _ _ = INL res` >> PairCases_on `res` >> gs[] >>
  drule_all leaf_materialize_value >> simp[]
QED

Theorem leaf_copy_storage[local]:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  located_type_ok env StorageLoc ty ∧ located_type_ok env MemoryLoc ty ∧
  (∀id fields. lookup_struct env id = SOME fields ⇒ 32 * LENGTH fields + 31 + 2 ** 64 ≤ 2 ** 256) ∧
  core_heap_typed env heap st ⇒
  case materialize_storage env fuel accounts addr slot ty st of
    INL (_,out) => leaf_unchanged st out
  | INR (c,out) => leaf_fixed st out ∧ solidityBandProps$abi_completion c
Proof
  strip_tac >> mp_tac (Q.INST [`fuel` |-> `fuel`, `accounts` |-> `accounts`,
    `addr` |-> `addr`, `slot` |-> `slot`] materialize_storage_progress) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  Cases_on `materialize_storage env fuel accounts addr slot ty st` >> simp[]
  >- ((rename1 `materialize_storage _ _ _ _ _ _ _ = INL res` >> PairCases_on `res` >> simp[] >>
      strip_tac >> irule leaf_unchanged_prefix >> fs[core_heap_typed_def] >> (metisTools.METIS_TAC []))) >>
  rename1 `materialize_storage _ _ _ _ _ _ _ = INR res` >> PairCases_on `res` >>
  simp[pairTheory.pair_case_thm] >> strip_tac >> conj_tac
  >- (qspecl_then [`env`,`fuel`,`accounts`,`addr`,`slot`,`ty`,`st`] mp_tac (cj 1 leaf_stored_copy_fixed) >> simp[]) >>
  Cases_on `res0` >> fs[solidityBandPropsTheory.abi_completion_def,
    solidityBandPropsTheory.supported_completion_def, abi_read_failure_def]
QED

Theorem leaf_keep_call_data[local]:
  leaf_unchanged st out ∧ st.band.base ≤ p ∧ p + LENGTH prefix < 2 ** 256 ⇒
  leaf_unchanged st (write_call_data p prefix bs out)
Proof
  strip_tac >> simp[write_call_data_def] >> irule leaf_keep_write >>
  conj_tac >- ((bossLib.simp [])) >> (rw [] >> fs [] >> (simp [leaf_keep_write] >> rw []) >> (simp []))
QED

Theorem leaf_allocate_encoding[local]:
  core_execution_context_typed env creation reserve st ∧ core_heap_header mid ∧
  leaf_unchanged st mid ⇒
  core_execution_context_preserved env creation reserve st (allocate_encoding x ty prefix bs spill st mid gas)
Proof
  strip_tac >> drule leaf_base_eq >> strip_tac >> drule leaf_header_free >> strip_tac >>
  simp[allocate_encoding_def, LET_THM, pairTheory.ELIM_UNCURRY] >> IF_CASES_TAC >> simp[] >>
  qmatch_goalsub_abbrev_tac `finalize_allocation p sz before_final` >>
  Cases_on `finalize_allocation p sz before_final` >> simp[] >>
  irule (cj 1 leaf_result_constructors) >> simp[] >>
  drule leaf_finalize >> strip_tac >>
  `leaf_unchanged st before_final` by
    (simp[Abbr `before_final`, Abbr `p`] >> irule leaf_keep_store >>
     conj_tac >- (bossLib.gvs []) >> conj_tac >- decide_tac >> irule leaf_keep_write >>
     conj_tac >- (fs[Abbr `sz`] >> decide_tac) >> conj_tac >- decide_tac >>
     irule leaf_keep_call_data >> fs[] >> decide_tac) >>
  irule leaf_unchanged_trans >> qexists_tac `before_final` >> simp[] >>
  `before_final.band.base = st.band.base` by metis_tac[leaf_base_eq] >>
  fs[] >> decide_tac
QED

Theorem leaf_runtime_abi_output[local]:
  runtime_abi_value env reach st ty v = (res,last,out) ∧ st.band.base < 2 ** 256 ⇒
  leaf_unchanged st out
Proof
  strip_tac >>
  `leaf_unchanged st (SND (SND (runtime_abi_value env reach st ty v)))` by
    (irule leaf_unchanged_runtime_abi >> fs[]) >> pop_assum mp_tac >>
  qpat_assum `runtime_abi_value _ _ _ _ _ = _` (PURE_REWRITE_TAC o single) >> simp[]
QED

Theorem leaf_packed_value[local]:
  st.band.base < 2 ** 256 ⇒ leaf_unchanged st (SND (SND (packed_value env reach st ty v)))
Proof
  strip_tac >> PURE_REWRITE_TAC[packed_value_def] >>
  Cases_on `ty` >> simp_tac bool_ss [solidityASTTheory.sol_type_case_def, pairTheory.SND] >> simp[] >>
  rpt ((pairarg_tac ORELSE BasicProvers.TOP_CASE_TAC) >> gvs[]) >>
  TRY (drule (ONCE_REWRITE_RULE [CONJ_COMM] leaf_unchanged_bytes) >> simp[] >> NO_TAC) >>
  drule leaf_runtime_abi_output >> simp[]
QED

Theorem leaf_packed_values[local]:
  ∀tys vs st reach. st.band.base < 2 ** 256 ⇒
  leaf_unchanged st (SND (SND (packed_values env reach st tys vs)))
Proof
  Induct >> Cases_on `vs` >> simp[Once packed_values_def, LET_THM] >>
  rpt gen_tac >> strip_tac >> rename1 `packed_value env reach st ty v` >>
  Cases_on `packed_value env reach st ty v` >>
  rename1 `packed_value _ _ _ _ _ = (head,trace)` >> PairCases_on `trace` >>
  `leaf_unchanged st trace1` by
    (mp_tac (Q.INST [`ty` |-> `ty`, `v` |-> `v`] leaf_packed_value) >> simp[]) >>
  Cases_on `head` >> simp[] >> rpt (pairarg_tac >> gvs[]) >>
  irule leaf_unchanged_trans >> qexists_tac `trace1` >> simp[] >>
  drule leaf_base_eq >> strip_tac >>
  qpat_x_assum `∀vs st reach. _` (qspecl_then [`t`, `trace1`, `trace0`] mp_tac) >> simp[]
QED

Theorem leaf_packed_encoding[local]:
  st.band.base < 2 ** 256 ⇒ leaf_unchanged st (SND (packed_encoding env st tys vs))
Proof
  strip_tac >> simp[packed_encoding_def, encoder_state_def, LET_THM] >>
  rpt ((pairarg_tac ORELSE BasicProvers.TOP_CASE_TAC) >> gvs[]) >>
  `leaf_unchanged st (SND (SND (packed_values env 0 st tys vs)))` by
    (irule leaf_packed_values >> fs[]) >> gvs[]
QED

Theorem leaf_signature_copy[local]:
  core_heap_typed env heap st ∧
  ((∃p. r = MemoryReference p StringT) ∨
   (∃p len. r = CalldataReference p len StringT) ∨
   (∃owner slot span. r = StorageReference PersistentStorage owner slot 0 StringT span)) ⇒
  case (case r of MemoryReference _ _ => INL (ReferenceValue r,st)
      | _ => copy_to_memory env (LENGTH env.type_declarations) (ReferenceValue r) st) of
    INL (_,out) => leaf_unchanged st out
  | INR (_,out) => leaf_fixed st out
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >> gvs[]
  >- (rename1 `copy_to_memory _ _ (ReferenceValue (CalldataReference p len StringT)) _` >> mp_tac (Q.INST [`ty` |-> `StringT`, `data` |-> `p`, `length` |-> `len`,
      `fuel` |-> `LENGTH env.type_declarations`] copy_calldata_bytes_preserves_prefix) >>
     simp[byte_sequence_type_def] >>
     Cases_on `copy_to_memory env (LENGTH env.type_declarations) (ReferenceValue (CalldataReference p len StringT)) st` >> simp[]
     >- (rename1 `_ = INL res` >> PairCases_on `res` >> simp[] >> strip_tac >> irule leaf_unchanged_prefix >> fs[core_heap_typed_def]) >>
     rename1 `_ = INR res` >> PairCases_on `res` >>
     simp[pairTheory.pair_case_thm] >> rpt strip_tac >>
     fs[copy_to_memory_def, AllCaseEqs()] >> gvs[]) >>
  rename1 `copy_to_memory _ _ (ReferenceValue (StorageReference PersistentStorage owner slot 0 StringT span)) _` >>
  mp_tac (Q.INST [`ty` |-> `StringT`, `addr` |-> `owner`, `accounts` |-> `st.world.accounts`,
    `fuel` |-> `LENGTH env.type_declarations`] materialize_storage_bytes_preserves_prefix) >>
  simp[copy_to_memory_def, byte_sequence_type_def] >>
  Cases_on `materialize_storage env (LENGTH env.type_declarations) st.world.accounts owner slot StringT st` >> simp[]
  >- (rename1 `_ = INL res` >> PairCases_on `res` >> simp[] >> strip_tac >> irule leaf_unchanged_prefix >> fs[core_heap_typed_def]) >>
  rename1 `_ = INR res` >> PairCases_on `res` >> simp[pairTheory.pair_case_thm] >> strip_tac >>
  qspecl_then [`env`,`LENGTH env.type_declarations`,`st.world.accounts`,`owner`,`slot`,`StringT`,`st`]
    mp_tac (cj 1 leaf_stored_copy_fixed) >> simp[]
QED

Theorem leaf_signature_finish[local]:
  core_heap_header st ∧
  (case copied of INL (_,out) => leaf_unchanged (SND (memory_load 64 st)) out
     | INR (_,out) => leaf_fixed (SND (memory_load 64 st)) out) ⇒
  case (case copied of
      INR (c,mid) => INR (c, if abi_read_failure c then mid else st)
    | INL (ReferenceValue (MemoryReference q _),mid) =>
        let (bs,touched) = memory_bytes q mid in
        (case finalize_allocation (FST (memory_load 64 st)) 0 touched of
           INL out => INL (TAKE 4 (Keccak_256_w64 bs),out)
         | INR c => INR (c, if abi_read_failure c then touched else st))
    | INL _ => INR (InvalidCompletion "bad signature",st)) of
    INL (_,out) => leaf_unchanged st out
  | INR (_,out) => leaf_fixed st out
Proof
  Cases_on `copied`
  >- suspend "copied"
  >- suspend "failed"
QED

Resume leaf_signature_finish[copied]:
  PairCases_on `x` >> Cases_on `x0` >> simp[] >>
  Cases_on `r` >> simp[LET_THM, pairTheory.ELIM_UNCURRY] >>
  strip_tac >> `leaf_unchanged st x1` by
    (irule leaf_unchanged_trans >> qexists_tac `SND (memory_load 64 st)` >> simp[]) >>
  rename1 `finalize_allocation _ _ (SND (memory_bytes p x1))` >>
  Cases_on `finalize_allocation (FST (memory_load 64 st)) 0 (SND (memory_bytes p x1))` >> simp[]
  >- (irule leaf_keep_finalize >> qpat_assum `finalize_allocation _ _ _ = INL _` (irule_at Any) >> simp[]) >>
  IF_CASES_TAC >> fs[leaf_unchanged_def, memory_bytes_def, LET_THM, pairTheory.ELIM_UNCURRY]
QED

Resume leaf_signature_finish[failed]:
  PairCases_on `y` >> simp[] >> strip_tac >> IF_CASES_TAC >> simp[] >>
  irule leaf_fixed_trans >> qexists_tac `SND (memory_load 64 st)` >> simp[]
QED

Finalise leaf_signature_finish[local]

Theorem leaf_signature_transport[local]:
  core_heap_typed env heap st ∧
  ((∃p. r = MemoryReference p StringT) ∨
   (∃p len. r = CalldataReference p len StringT) ∨
   (∃owner slot span. r = StorageReference PersistentStorage owner slot 0 StringT span)) ⇒
  case signature_selector env r st of
    INL (_,out) => leaf_unchanged st out
  | INR (_,out) => leaf_fixed st out
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  `core_heap_header st` by fs[core_heap_typed_def] >>
  `core_heap_typed env heap (SND (memory_load 64 st))` by simp[memory_load_next,memory_touch_heap_typed] >>
  PURE_REWRITE_TAC[signature_selector_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  irule (CONV_RULE (DEPTH_CONV BETA_CONV)
    (PURE_REWRITE_RULE [LET_THM,pairTheory.ELIM_UNCURRY] leaf_signature_finish)) >> simp[] >>
  irule leaf_signature_copy >> first_assum (irule_at Any) >> simp[]
QED

Theorem leaf_string_selector_reference[local]:
  core_ready_value env heap self v ∧
  (value_has_type env (SingleType (LocatedT MemoryLoc StringT)) v ∨
   value_has_type env (SingleType (LocatedT CalldataLoc StringT)) v ∨
   value_has_type env (SingleType (LocatedT StorageLoc StringT)) v) ⇒
  ∃r. v = ReferenceValue r ∧
    ((∃p. r = MemoryReference p StringT ∧ core_heap_reference_ready env heap p StringT) ∨
     (∃p len. r = CalldataReference p len StringT) ∨
     (∃owner slot span. r = StorageReference PersistentStorage owner slot 0 StringT span))
Proof
  Cases_on `v` >> simp[value_has_type_def, scalar_has_type_def, elementary_scalar_has_type_def] >>
  rename1 `ReferenceValue ref` >> Cases_on `ref` >>
  simp[value_has_type_def, core_ready_value_def, core_ready_reference_def]
  >- (rename1 `StorageReference backend owner slot offset ty span` >>
      Cases_on `backend` >> Cases_on `offset` >> simp[value_has_type_def]) >>
  rw[] >> fs[]
QED

Theorem leaf_encoding_selector[local]:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  core_flow_check_atoms env flow (option_atoms selector) ∧
  (case selector of
     NONE => T
   | SOME a => wf_core_atom env ctx (SingleType (FixedBytesT 4)) a ∨
       wf_core_atom env ctx (SingleType (LocatedT MemoryLoc StringT)) a ∨
       wf_core_atom env ctx (SingleType (LocatedT CalldataLoc StringT)) a ∨
       wf_core_atom env ctx (SingleType (LocatedT StorageLoc StringT)) a) ⇒
  case encoding_selector env selector st of
    INL (_,out) => leaf_unchanged st out ∧ core_heap_typed env heap out
  | INR (_,out) => leaf_fixed st out
Proof
  Cases_on `selector` >> simp[option_atoms_def]
  >- simp[encoding_selector_def, core_flow_state_typed_def] >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  `core_heap_typed env heap st` by fs[core_flow_state_typed_def] >>
  Cases_on `wf_core_atom env ctx (SingleType (FixedBytesT 4)) x`
  >- (drule_all core_flow_atom_ready >> strip_tac >>
      Cases_on `v` >> fs[core_runtime_value_type_def, value_has_type_def] >>
      rename1 `scalar_has_type env (FixedBytesT 4) scalar` >> Cases_on `scalar` >>
      gvs[scalar_has_type_def, elementary_scalar_has_type_def, encoding_selector_def]) >>
  `∃v. eval_atom st.scopes x = SOME v ∧ core_ready_value env heap st.frame.self_address v ∧
    (value_has_type env (SingleType (LocatedT MemoryLoc StringT)) v ∨
     value_has_type env (SingleType (LocatedT CalldataLoc StringT)) v ∨
     value_has_type env (SingleType (LocatedT StorageLoc StringT)) v)` by
    (qpat_x_assum `wf_core_atom env ctx _ x ∨ _` strip_assume_tac >> gvs[] >>
     drule_all core_flow_atom_ready >> strip_tac >> qexists_tac `v` >>
     Cases_on `v` >> fs[core_runtime_value_type_def]) >>
  drule leaf_string_selector_reference >> (impl_tac >- metis_tac[]) >>
  disch_then (qx_choose_then `r` (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  `eval_atom st.scopes x = SOME (ReferenceValue r)` by metis_tac[] >>
  simp[encoding_selector_def] >>
  drule_all signature_selector_progress >> disch_tac >>
  mp_tac leaf_signature_transport >>
  (impl_tac >- metis_tac[]) >>
  Cases_on `signature_selector env r st` >> simp[] >>
  rename1 `signature_selector _ _ _ = _ res` >> PairCases_on `res` >>
  Cases_on `res0` >> gvs[]
QED

Theorem leaf_encode_selected[local]:
  encoded_runtime_values env selected tys vs = (res,mid) ∧
  wf_core_environment env ∧ core_heap_typed env heap selected ∧
  LIST_REL (abi_encoder_input_typed env heap) tys vs ∧ leaf_unchanged st selected ∧
  core_execution_context_typed env creation reserve st ⇒
  core_execution_context_preserved env creation reserve st
    (case res of (INL (bs,spill)) => allocate_encoding x ty prefix bs spill st mid gas
       | INR (c,ws) => abrupt_result c
           (if abi_read_failure c then apply_writes (FST (memory_load 64 mid) + (LENGTH prefix + 32)) ws
               (write_call_data (FST (memory_load 64 mid) + 32) prefix [] mid) else st) gas)
Proof
  strip_tac >> drule_all encoded_runtime_values_progress >> strip_tac >>
  `leaf_unchanged st mid` by
    (irule leaf_unchanged_trans >> qexists_tac `selected` >> simp[] >>
     `selected.band.base < 2 ** 256` by (irule leaf_base_bound >> fs[core_heap_typed_def]) >>
     `leaf_unchanged selected (SND (encoded_runtime_values env selected tys vs))` by simp[] >>
     pop_assum mp_tac >> qpat_assum `encoded_runtime_values _ _ _ _ = _` (PURE_REWRITE_TAC o single) >> simp[]) >>
  Cases_on `res` >> simp[]
  >- (PairCases_on `x'` >> simp[] >> irule leaf_allocate_encoding >> fs[core_heap_typed_def]) >>
  PairCases_on `y` >> simp[] >> Cases_on `abi_read_failure y0` >> simp[] >>
  irule leaf_abi_abrupt >> fs[leaf_unchanged_def, solidityBandPropsTheory.abi_completion_def]
QED

Theorem leaf_argument[local]:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  abi_type_ok env ty ∧ decoded_argument_typed env limit ty v ∧ core_heap_typed env heap st ⇒
  case (case ty of LocatedT MemoryLoc elt => materialize_value env elt v st
      | _ => INL (call_result_value st.frame.self_address ty v,st)) of
    INL (_,out) => leaf_unchanged st out ∧ ∃more. core_heap_typed env more out
  | INR _ => T
Proof
  strip_tac >> Cases_on `ty` >> simp_tac bool_ss [solidityASTTheory.sol_type_case_def] >> simp[] >>
  TRY (qexists_tac `heap` >> simp[] >> NO_TAC) >>
  rename1 `abi_type_ok env (LocatedT loc elt)` >> Cases_on `loc` >> gvs[] >>
  TRY (qexists_tac `heap` >> simp[] >> NO_TAC) >>
  `located_object_shape MemoryLoc elt ∧ declared_type_ok env elt ∧
   abi_object_leaves_ok env (LENGTH env.type_declarations) elt` by
    fs[abi_type_ok_def, abi_scalar_type_def, is_stored_scalar_type_def,
       located_type_ok_def, located_layout_ok_def, declared_type_ok_def] >>
  drule located_memory_has_shape >> strip_tac >> fs[decoded_argument_typed_def] >>
  Cases_on `materialize_value env elt v st` >> simp[] >>
  rename1 `materialize_value _ _ _ _ = INL res` >> PairCases_on `res` >> simp[] >>
  drule_all leaf_materialize_value >> simp[]
QED

Theorem leaf_arguments[local]:
  ∀tys vs st heap values out.
    materialize_arguments env tys vs st = INL (values,out) ∧
    wf_core_environment env ∧ wf_core_function_ids env ∧
    EVERY (abi_type_ok env) tys ∧ LIST_REL (decoded_argument_typed env limit) tys vs ∧
    core_heap_typed env heap st ⇒ leaf_unchanged st out
Proof
  Induct >> Cases_on `vs` >> simp[materialize_arguments_def] >>
  rpt gen_tac >> strip_tac >> drule_all leaf_argument >>
  BasicProvers.TOP_CASE_TAC >> gvs[] >>
  rename1 `_ = INL (head : runtime_value # source_state)` >> PairCases_on `head` >> gvs[] >>
  strip_tac >> Cases_on `materialize_arguments env tys t head1` >> gvs[] >>
  rename1 `materialize_arguments _ _ _ _ = INL tail` >> PairCases_on `tail` >> gvs[] >>
  irule leaf_unchanged_trans >> qexists_tac `head1` >> simp[] >>
  first_x_assum irule >> qpat_assum `materialize_arguments _ _ _ _ = INL _` (irule_at Any) >>
  asm_rewrite_tac[] >> metis_tac[]
QED

Theorem leaf_decode_reads[local,simp]:
  (leaf_unchanged st (decode_reads r reach out) ⇔ leaf_unchanged st out) ∧
  (core_heap_typed env heap out ⇒ core_heap_typed env heap (decode_reads r reach out))
Proof
  Cases_on `r` >> simp[decode_reads_def, memory_touch_heap_typed]
QED

Theorem leaf_decode_source[local]:
  decode_source st r = INL (bs,len,out) ∧ core_heap_typed env heap st ∧ loc ≠ StorageLoc ∧
  value_has_type env (SingleType (LocatedT loc BytesT)) (ReferenceValue r) ∧
  core_ready_reference env heap st.frame.self_address r ⇒
  leaf_unchanged st out ∧ core_heap_typed env heap out ∧ len ≤ decode_bound r (FST (memory_load 64 out)) len
Proof
  strip_tac >> Cases_on `loc` >> Cases_on `r` >>
  gvs[value_has_type_def, core_ready_reference_def, decode_source_def, byte_contents_def,
      byte_sequence_type_def, LET_THM, pairTheory.ELIM_UNCURRY, memory_load_next,
      memory_touch_heap_typed, decode_bound_def, memory_load_touch] >>
  rename1 `core_heap_reference_ready env heap p BytesT` >>
  `len = FST (memory_load p st) ∧ out = SND (memory_load p st)` by metis_tac[pairTheory.FST,pairTheory.SND] >>
  gvs[memory_load_next, memory_load_touch, memory_touch_heap_typed] >>
  drule_all (SIMP_RULE (srw_ss()) [byte_sequence_type_def, memory_bytes_length]
     (Q.INST [`ty` |-> `BytesT`] core_heap_bytes_span)) >> simp[] >> decide_tac
QED

Theorem leaf_heap_write[local]:
  core_heap_typed env heap mid ∧ leaf_unchanged st mid ∧
  FST (memory_load 64 mid) ≤ p ∧ p < 2 ** 256 ⇒
  leaf_unchanged st (memory_write p bs mid) ∧ core_heap_typed env heap (memory_write p bs mid) ∧
  FST (memory_load 64 (memory_write p bs mid)) = FST (memory_load 64 mid)
Proof
  strip_tac >> drule_all core_heap_write_above_free >> disch_then (qspec_then `bs` strip_assume_tac) >> simp[] >>
  irule leaf_keep_write >> simp[] >> drule leaf_base_eq >> fs[core_heap_typed_def, core_heap_header_def] >> decide_tac
QED

Theorem leaf_call_encoding[local]:
  encoded_runtime_values env (SND (memory_load 64 st)) tys vs = (res,mid) ∧
  wf_core_environment env ∧ core_heap_typed env heap st ∧
  LIST_REL (abi_encoder_input_sized env heap st.frame.self_address) tys vs ⇒
  leaf_unchanged st mid ∧ core_heap_typed env heap mid ∧
  FST (memory_load 64 mid) = FST (memory_load 64 st) ∧
  (∀data spill. res = INL (data,spill) ⇒
     LENGTH data ≤ abi_encoded_tuple_bound env (LENGTH env.type_declarations) tys)
Proof
  strip_tac >>
  `core_heap_header st ∧ core_heap_typed env heap (SND (memory_load 64 st))` by
    (conj_tac >- fs[core_heap_typed_def] >> simp[memory_load_next,memory_touch_heap_typed]) >>
  `LIST_REL (abi_encoder_input_typed env heap) tys vs` by
    (irule listTheory.LIST_REL_mono >>
     qpat_assum `LIST_REL (abi_encoder_input_sized _ _ _) _ _` (irule_at Any) >>
     simp[abi_encoder_input_sized_def]) >>
  `leaf_unchanged st mid` by
    (irule leaf_unchanged_trans >> qexists_tac `SND (memory_load 64 st)` >> simp[] >>
     `st.band.base < 2 ** 256` by simp[leaf_base_bound] >>
     `leaf_unchanged (SND (memory_load 64 st))
        (SND (encoded_runtime_values env (SND (memory_load 64 st)) tys vs))` by
       (irule leaf_unchanged_encoding >> irule leaf_base_bound >> simp[memory_load_next]) >>
     pop_assum mp_tac >> qpat_assum `encoded_runtime_values _ _ _ _ = _` (PURE_REWRITE_TAC o single) >> simp[]) >>
  drule_all encoded_runtime_values_progress >> strip_tac >> simp[memory_load_next,memory_load_touch] >>
  rpt strip_tac >> `FST (encoded_runtime_values env (SND (memory_load 64 st)) tys vs) = INL (data,spill)` by simp[] >>
  drule_all encoded_runtime_values_size >> simp[]
QED

Theorem leaf_create_sent[local]:
  leaf_unchanged st written ∧ core_heap_header written ∧ core_execution_context_typed env creation reserve st ⇒
  core_execution_context_preserved env creation reserve st
   (if st.frame.static_context then abrupt_result AbortCompletion written gas else
    case select_source_create salt initcode value external_call_gas written.frame written.world written.call_outcomes written.call_trace of
      INR reason => abrupt_result (InvalidCompletion reason)
                      (if reason = "creation outside the model" then st else written) gas
    | INL (address,return_bytes,world,outcomes,sites) =>
        let out = written with <|return_data := SOME return_bytes; world := world;
                                  call_outcomes := outcomes; call_trace := sites |> in
        case address of
          NONE => if catching then
              normal_result (define_binding x ty (TupleValue [ScalarValue (BoolValue F);
                    ScalarValue (AddressValue 0w); ScalarValue (BytesValue return_bytes)]) out) gas
            else abrupt_result (RevertCompletion return_bytes) (forward_revert return_bytes out) gas
        | SOME addr => normal_result (define_binding x ty
              (if catching then TupleValue [ScalarValue (BoolValue T); ScalarValue (AddressValue addr);
                       ScalarValue (BytesValue [])] else ScalarValue (AddressValue addr)) out) gas)
Proof
  strip_tac >> simp[LET_THM] >> rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  irule (cj 2 leaf_result_constructors) >> simp[forward_revert_def] >>
  irule leaf_keep_write >>
  `written.band.base = st.band.base` by simp[leaf_base_eq] >>
  fs[memory_load_def, memory_read_def] >> fs[core_heap_header_def, memory_load_def, memory_read_def] >> decide_tac
QED

Theorem leaf_create_context[local]:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  core_execution_context_typed env creation reserve st ∧
  abi_arguments_fit env 0 params ∧ EVERY (abi_type_ok env) params ∧
  LIST_REL (wf_abi_atom env ctx) params args ∧ core_flow_check_atoms env flow args ⇒
  core_execution_context_preserved env creation reserve st (call_create catching env x ty code params value salt args st gas)
Proof
  strip_tac >> drule_all core_flow_abi_atoms_sized >> strip_tac >>
  `core_heap_typed env heap st ∧ core_heap_header st` by fs[core_flow_state_typed_def,core_heap_typed_def] >>
  `st.band.base ≤ FST (memory_load 64 st)` by fs[core_heap_header_def] >>
  simp[call_create_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  Cases_on `eval_atom st.scopes value` >> simp[] >> Cases_on `x'` >> simp[] >>
  rename1 `eval_atom _ _ = SOME (ScalarValue scalar)` >> Cases_on `scalar` >> simp[] >>
  qmatch_goalsub_abbrev_tac `option_CASE salt_result _ _` >>
  Cases_on `salt_result` >> simp[] >>
  qabbrev_tac `p = FST (memory_load 64 st)` >>
  Cases_on `2 ** 64 ≤ p + LENGTH code` >> gvs[] >>
  Cases_on `encoded_runtime_values env (SND (memory_load 64 st)) params vs` >>
  rename1 `encoded_runtime_values _ _ _ _ = (res,mid)` >> drule_all leaf_call_encoding >> strip_tac >>
  Cases_on `res` >> gvs[]
  >- suspend "created"
  >- (rename1 `encoded_runtime_values _ _ _ _ = (INR failure,mid)` >> PairCases_on `failure` >> simp[] >>
      Cases_on `abi_read_failure failure0` >> simp[] >>
      irule leaf_abi_abrupt >> fs[leaf_unchanged_def, solidityBandPropsTheory.abi_completion_def])
QED

Resume leaf_create_context[created]:
  rename1 `encoded_runtime_values _ _ _ _ = (INL payload,mid)` >> PairCases_on `payload` >> simp[] >>
  qabbrev_tac `p = FST (memory_load 64 mid)` >>
  `p + LENGTH code + LENGTH payload0 < 2 ** 256` by (fs[abi_arguments_fit_def] >> decide_tac) >>
  irule (SIMP_RULE (srw_ss()) [LET_THM] leaf_create_sent) >> simp[] >>
  qabbrev_tac `code_state = memory_write p (code ++ payload0) mid` >>
  `leaf_unchanged st code_state ∧ core_heap_typed env heap code_state ∧ FST (memory_load 64 code_state) = p` by
    (mp_tac (Q.INST [`bs` |-> `code ++ payload0`] leaf_heap_write) >>
     fs[Abbr `code_state`] >> strip_tac >> first_x_assum irule >> fs[Abbr `p`] >> decide_tac) >>
  `FST (memory_load 64 code_state) ≤ p + (LENGTH code + LENGTH payload0) ∧
   p + (LENGTH code + LENGTH payload0) < 2 ** 256` by fs[] >>
  drule_all leaf_heap_write >> simp[] >> disch_then (qspec_then `payload1` strip_assume_tac) >>
  fs[core_heap_typed_def]
QED

Finalise leaf_create_context[local]

Theorem leaf_heap_finalize[local]:
  finalize_allocation p sz mid = INL out ∧ core_heap_typed env heap mid ∧ p = FST (memory_load 64 mid) ⇒
  core_heap_typed env heap out
Proof
  strip_tac >> `core_heap_header mid` by fs[core_heap_typed_def] >>
  drule_all finalize_allocation_heap_header >> disch_then (qspec_then `sz` mp_tac) >> simp[] >> strip_tac >>
  `∃q. out = memory_store 64 q mid` by
    (qpat_x_assum `finalize_allocation _ _ _ = INL _` mp_tac >> simp[finalize_allocation_def, LET_THM] >>
     TRY (IF_CASES_TAC >> simp[]) >> metis_tac[]) >>
  `out.band = mid.band ∧ mid.memory_size ≤ out.memory_size` by
    (simp[memory_store_def,memory_write_def,memory_touch_def,solidityScalarTheory.num_to_bytes_length,
      yulEvaluatorTheory.touched_size_def,band_overlaps_def] >> fs[core_heap_header_def] >> decide_tac) >>
  irule core_heap_preserved_by_words >> conj_tac >- simp[] >> qexists_tac `mid` >> asm_rewrite_tac[] >>
  rpt strip_tac >> qpat_x_assum `out = memory_store _ _ _` SUBST1_TAC >>
  irule memory_load_store_disjoint >>
  `a < 2 ** 256 ∧ 96 ≤ a` by (fs[core_heap_header_def] >> decide_tac) >>
  simp[arithmeticTheory.LESS_MOD]
QED

Theorem leaf_abi_return_type[local]:
  call_return_ok env kind ty ⇒ core_binding_type env ty ∧ abi_type_ok env (external_abi_type ty)
Proof
  Cases_on `ty` >>
  simp[call_return_ok_def, decoded_type_ok_def, abi_type_ok_def, external_abi_type_def,
       core_binding_type_def, abi_scalar_type_def, core_scalar_type_def, is_stored_scalar_type_def] >>
  TRY (rename1 `LocatedT loc item` >> Cases_on `loc`) >>
  simp[call_return_ok_def, decoded_type_ok_def, abi_type_ok_def, external_abi_type_def,
       abi_scalar_type_def, core_scalar_type_def, is_stored_scalar_type_def,
       solidityASTTheory.is_value_type_def, declared_type_ok_def, function_type_ok_def,
       solidityASTTheory.valid_type_shape_def, solidityASTTheory.valid_int_width_def]
QED

Theorem leaf_return_materialize[local]:
  materialize_arguments env rets vs st = INL (values,out) ∧
  wf_core_environment env ∧ wf_core_function_ids env ∧
  EVERY (core_binding_type env) rets ∧ EVERY (abi_type_ok env o external_abi_type) rets ∧
  LIST_REL (decoded_argument_typed env limit) (MAP external_abi_type rets) vs ∧ core_heap_typed env heap st ⇒
  leaf_unchanged st out
Proof
  strip_tac >> drule_all materialize_entry_arguments_preserves_immutable_words >> strip_tac >>
  drule_all materialize_entry_arguments_progress >> simp[] >> strip_tac >>
  drule materialize_arguments_preserves_context >> strip_tac >> simp[leaf_unchanged_def, leaf_fixed_def]
QED

Theorem leaf_call_return[local]:
  p = FST (memory_load 64 copied) ∧ core_heap_typed env heap copied ∧ leaf_unchanged st copied ∧
  core_heap_header st ∧ core_execution_context_typed env creation reserve st ∧
  wf_core_environment env ∧ wf_core_function_ids env ∧
  EVERY (core_binding_type env) rets ∧ EVERY (abi_type_ok env o external_abi_type) rets ⇒
  core_execution_context_preserved env creation reserve st
   (case finalize_allocation p bytes_needed copied of
      INR c => abrupt_result c copied gas
    | INL alloc =>
      case decode_arguments env (MAP external_abi_type rets) (FST (memory_read p bytes_needed alloc)) 0
                    (FST (memory_load 64 alloc)) alloc.band of
        INR c => abrupt_result c alloc gas
      | INL rvs =>
          case materialize_arguments env rets rvs alloc of
            INL (values,out) => normal_result (define_binding x ty
               (if catching then TupleValue (ScalarValue (BoolValue T) :: (values ++ [ScalarValue (BytesValue [])]))
                else pack_results values) out) gas
          | INR c => abrupt_result c alloc gas)
Proof
  strip_tac >> Cases_on `finalize_allocation p bytes_needed copied` >> simp[] >>
  rename1 `finalize_allocation _ _ _ = INL alloc` >> drule_all leaf_keep_finalize >> strip_tac >>
  drule_all leaf_heap_finalize >> strip_tac >>
  `96 ≤ FST (memory_load 64 alloc) ∧ alloc.band.base + alloc.band.reserve ≤ FST (memory_load 64 alloc)` by
    (fs[core_heap_typed_def,core_heap_header_def] >> decide_tac) >>
  qabbrev_tac `data = FST (memory_read (FST (memory_load 64 copied)) bytes_needed alloc)` >>
  mp_tac (Q.INST [`tys` |-> `MAP external_abi_type rets`, `bs` |-> `data`,
    `input_base` |-> `0`, `free` |-> `FST (memory_load 64 alloc)`, `reserved` |-> `alloc.band`] decode_arguments_typed) >>
  simp[listTheory.EVERY_MAP,GSYM combinTheory.o_DEF] >>
  Cases_on `decode_arguments env (MAP external_abi_type rets) data 0 (FST (memory_load 64 alloc)) alloc.band` >> simp[] >>
  rename1 `decode_arguments _ _ _ _ _ _ = INL decoded` >> strip_tac >>
  Cases_on `materialize_arguments env rets decoded alloc` >> simp[] >>
  rename1 `materialize_arguments _ _ _ _ = INL result` >> PairCases_on `result` >> simp[] >>
  irule (cj 1 leaf_result_constructors) >> simp[] >> irule leaf_unchanged_trans >> qexists_tac `alloc` >> simp[] >>
  irule leaf_return_materialize >> qpat_assum `materialize_arguments _ _ _ _ = INL _` (irule_at Any) >> metis_tac[]
QED

Theorem leaf_heap_updates[local,simp]:
  (core_heap_typed env heap (st with world := w) ⇔ core_heap_typed env heap st) ∧
  (core_heap_typed env heap (st with call_trace := h) ⇔ core_heap_typed env heap st) ∧
  (core_heap_typed env heap (st with call_outcomes := t) ⇔ core_heap_typed env heap st) ∧
  (core_heap_typed env heap (st with return_data := d) ⇔ core_heap_typed env heap st) ∧
  (FST (memory_load a (st with world := w)) = FST (memory_load a st)) ∧
  (FST (memory_load a (st with call_trace := h)) = FST (memory_load a st)) ∧
  (FST (memory_load a (st with call_outcomes := t)) = FST (memory_load a st)) ∧
  (FST (memory_load a (st with return_data := d)) = FST (memory_load a st))
Proof
  simp[core_heap_typed_def, core_heap_allocation_typed_def, core_heap_word_typed_def,
       read_memory_word_def, memory_load_def, memory_read_def]
QED

Theorem leaf_heap_output[local]:
  p = FST (memory_load 64 mid) ∧ core_heap_typed env heap mid ∧ leaf_unchanged st mid ⇒
  core_heap_typed env heap (call_output p n data mid) ∧
  FST (memory_load 64 (call_output p n data mid)) = p ∧
  leaf_unchanged st (call_output p n data mid)
Proof
  strip_tac >> `p < 2 ** 256` by (fs[core_heap_typed_def,core_heap_header_def] >> decide_tac) >>
  mp_tac (Q.INST [`mid` |-> `memory_touch p n mid`, `bs` |-> `TAKE n data`] leaf_heap_write) >>
  simp[call_output_def,memory_touch_heap_typed,leaf_unchanged_touch,memory_load_touch] >> metis_tac[]
QED

Theorem leaf_call_answer[local]:
  p = FST (memory_load 64 written) ∧ core_heap_typed env heap written ∧ leaf_unchanged st written ∧
  core_heap_header st ∧ core_execution_context_typed env creation reserve st ∧
  wf_core_environment env ∧ wf_core_function_ids env ∧
  EVERY (core_binding_type env) rets ∧ EVERY (abi_type_ok env o external_abi_type) rets ⇒
  core_execution_context_preserved env creation reserve st
    (let output = call_output p out r.call_return
           (written with <| return_data := SOME r.call_return; call_outcomes := rest; call_trace := sites |>) in
     if ¬r.call_success then
       if ¬catching then abrupt_result (RevertCompletion r.call_return) (forward_revert r.call_return output) gas
       else (case default_call_results env rets of
         NONE => abrupt_result (InvalidCompletion "bad try return types") output gas
       | SOME defaults => normal_result (define_binding x ty
           (TupleValue (ScalarValue (BoolValue F) :: defaults ++ [ScalarValue (BytesValue r.call_return)])) output) gas)
     else
       let updated = output with world := source_call_world output.world r in
       let bytes_needed = if dynamic then LENGTH r.call_return else MIN out (LENGTH r.call_return) in
       let copied = if dynamic then memory_write p r.call_return updated else updated in
       case finalize_allocation p bytes_needed copied of
         INR c => abrupt_result c copied gas
       | INL alloc =>
          case decode_arguments env (MAP external_abi_type rets) (FST (memory_read p bytes_needed alloc)) 0
                       (FST (memory_load 64 alloc)) alloc.band of
            INR c => abrupt_result c alloc gas
          | INL rvs =>
             case materialize_arguments env rets rvs alloc of
               INL (values,next) => normal_result (define_binding x ty
                 (if catching then TupleValue (ScalarValue (BoolValue T) :: values ++ [ScalarValue (BytesValue [])])
                    else pack_results values) next) gas
             | INR c => abrupt_result c alloc gas)
Proof
  strip_tac >> simp[LET_THM] >>
  qabbrev_tac `answered = written with <|return_data := SOME r.call_return; call_outcomes := rest; call_trace := sites|>` >>
  qabbrev_tac `output = call_output (FST (memory_load 64 written)) out r.call_return answered` >>
  `core_heap_typed env heap output ∧ FST (memory_load 64 output) = FST (memory_load 64 written) ∧
   leaf_unchanged st output` by
    (mp_tac (Q.INST [`mid` |-> `answered`, `p` |-> `FST (memory_load 64 written)`,
      `n` |-> `out`, `data` |-> `r.call_return`] leaf_heap_output) >> simp[Abbr `output`, Abbr `answered`]) >>
  Cases_on `r.call_success` >> simp[]
  >- suspend "return"
  >- suspend "revert"
QED

Resume leaf_call_answer[return]:
  irule leaf_call_return >> simp[] >> Cases_on `dynamic` >> simp[]
  >- (qabbrev_tac `updated = output with world := source_call_world output.world r` >>
      `core_heap_typed env heap updated ∧ leaf_unchanged st updated ∧ FST (memory_load 64 updated) = p` by simp[Abbr `updated`] >>
      `p < 2 ** 256` by (fs[core_heap_typed_def,core_heap_header_def] >> decide_tac) >>
      mp_tac (Q.INST [`mid` |-> `updated`, `bs` |-> `r.call_return`] leaf_heap_write) >>
      simp[] >> metis_tac[]) >>
  metis_tac[]
QED

Resume leaf_call_answer[revert]:
  Cases_on `catching` >> simp[] >> Cases_on `default_call_results env rets` >> simp[] >>
  irule (cj 2 leaf_result_constructors) >> simp[] >> irule leaf_unchanged_trans >>
  qexists_tac `output` >> simp[] >> irule leaf_unchanged_forward_revert >> fs[core_heap_typed_def]
QED

Finalise leaf_call_answer[local]

Theorem leaf_heap_write_with_pointer[local]:
  core_heap_typed env heap mid ∧ leaf_unchanged st mid ∧
  FST (memory_load 64 mid) = free ∧ free ≤ p ∧ p < 2 ** 256 ⇒
  leaf_unchanged st (memory_write p bs mid) ∧ core_heap_typed env heap (memory_write p bs mid) ∧
  FST (memory_load 64 (memory_write p bs mid)) = free
Proof
  strip_tac >> gvs[] >> irule leaf_heap_write >> simp[]
QED

Theorem leaf_heap_call_data[local]:
  core_heap_typed env heap mid ∧ leaf_unchanged st mid ∧ p = FST (memory_load 64 mid) ∧
  p + (LENGTH selector + LENGTH data) < 2 ** 256 ⇒
  let written = memory_write (p + (LENGTH selector + LENGTH data)) spill
                  (write_call_data p selector data mid) in
    leaf_unchanged st written ∧ core_heap_typed env heap written ∧ FST (memory_load 64 written) = p
Proof
  simp[LET_THM,write_call_data_def] >> strip_tac >>
  qabbrev_tac `prefixed = if selector = [] then mid else memory_write p (selector ++ REPLICATE 28 0w) mid` >>
  `leaf_unchanged st prefixed ∧ core_heap_typed env heap prefixed ∧ FST (memory_load 64 prefixed) = p` by
    (simp[Abbr `prefixed`] >> IF_CASES_TAC >> simp[] >>
     `p < 2 ** 256` by (fs[] >> decide_tac) >>
     (boolLib.irule leaf_heap_write >> simp[])) >>
  `(p + LENGTH selector) < 2 ** 256` by (fs[] >> decide_tac) >>
  qabbrev_tac `packet = memory_write (p + LENGTH selector) data prefixed` >>
  `leaf_unchanged st packet ∧ core_heap_typed env heap packet ∧ FST (memory_load 64 packet) = p` by
    (fs[Abbr `packet`] >> irule leaf_heap_write_with_pointer >> simp[]) >>
  `leaf_unchanged st (memory_write (p + (LENGTH selector + LENGTH data)) spill packet) ∧
   core_heap_typed env heap (memory_write (p + (LENGTH selector + LENGTH data)) spill packet) ∧
   FST (memory_load 64 (memory_write (p + (LENGTH selector + LENGTH data)) spill packet)) = p` by
    (fs[] >> irule leaf_heap_write_with_pointer >> simp[]) >>
  fs[Abbr `packet`,Abbr `prefixed`]
  >> (bossLib.gvs [])
QED

Theorem leaf_external_context[local]:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧ core_execution_context_typed env creation reserve st ∧
  abi_arguments_fit env 32 params ∧ wf_external_call env ctx kind sel params rets target value g args ∧
  core_flow_check_atoms env flow args ⇒
  core_execution_context_preserved env creation reserve st
    (call_external_mode catching env x ty kind sel params rets target value g args st gas)
Proof
  strip_tac >> fs[wf_external_call_def] >>
  drule_all core_flow_abi_atoms_sized >> strip_tac >>
  `core_heap_typed env heap st ∧ core_heap_header st` by fs[core_flow_state_typed_def,core_heap_typed_def] >>
  `EVERY (core_binding_type env) rets ∧ EVERY (abi_type_ok env o external_abi_type) rets` by
    (fs[listTheory.EVERY_MEM,combinTheory.o_DEF] >> metis_tac[leaf_abi_return_type]) >>
  simp[call_external_mode_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  Cases_on `eval_atom st.scopes sel` >> simp[] >> Cases_on `x'` >> simp[] >>
  rename1 `eval_atom _ sel = SOME (ScalarValue scalar)` >> Cases_on `scalar` >> simp[] >>
  rename1 `eval_atom _ sel = SOME (ScalarValue (BytesValue selector))` >>
  Cases_on `eval_atom st.scopes target` >> simp[] >>
  rename1 `eval_atom _ target = SOME tgt` >> Cases_on `tgt` >> simp[] >>
  rename1 `eval_atom _ target = SOME (ScalarValue scalar)` >> Cases_on `scalar` >> simp[] >>
  rename1 `eval_atom _ target = SOME (ScalarValue (AddressValue callee))` >>
  Cases_on `eval_atom st.scopes value` >> simp[] >>
  rename1 `eval_atom _ value = SOME val` >> Cases_on `val` >> simp[] >>
  rename1 `eval_atom _ value = SOME (ScalarValue scalar)` >> Cases_on `scalar` >> simp[] >>
  rename1 `eval_atom _ value = SOME (ScalarValue (IntegerValue v))` >>
  Cases_on `callee_gas st.scopes g` >> simp[] >> rename1 `callee_gas _ _ = SOME limit` >>
  Cases_on `LENGTH selector = 4` >> simp[] >>
  Cases_on `rets = [] ∧ (lookup_account callee st.world.accounts).code = []` >> simp[] >>
  Cases_on `encoded_runtime_values env (SND (memory_load 64 st)) params vs` >>
  rename1 `encoded_runtime_values _ _ _ _ = (res,mid)` >> drule_all leaf_call_encoding >> strip_tac >>
  Cases_on `res` >> gvs[]
  >- suspend "packet"
  >- (rename1 `encoded_runtime_values _ _ _ _ = (INR failure,mid)` >> PairCases_on `failure` >> simp[] >>
      Cases_on `abi_read_failure failure0` >> simp[] >>
      irule leaf_abi_abrupt >> fs[leaf_unchanged_def, solidityBandPropsTheory.abi_completion_def])
QED

Resume leaf_external_context[packet]:
  rename1 `encoded_runtime_values _ _ _ _ = (INL payload,mid)` >> PairCases_on `payload` >> simp[LET_THM] >>
  qabbrev_tac `p = FST (memory_load 64 st)` >>
  `p + (LENGTH selector + LENGTH payload0) < 2 ** 256` by
    (fs[Abbr `p`,core_heap_header_def,abi_arguments_fit_def] >> decide_tac) >>
  qabbrev_tac `written = memory_write (p + (LENGTH payload0 + 4)) payload1
                         (write_call_data p selector payload0 mid)` >>
  `leaf_unchanged st written ∧ core_heap_typed env heap written ∧ FST (memory_load 64 written) = p` by
    (mp_tac (Q.INST [`selector` |-> `selector`, `data` |-> `payload0`, `spill` |-> `payload1`] leaf_heap_call_data) >>
     simp[LET_THM,Abbr `written`]) >>
  Cases_on `(kind = ExternalStaticCall ∨ st.frame.static_context) ∧ v ≠ 0` >> simp[]
  >- (Cases_on `kind = ExternalCall` >> simp[]) >>
  Cases_on `select_source_call kind callee (selector ++ payload0) (Num v) limit written.frame written.world
              written.call_outcomes written.call_trace` >> simp[] >>
  rename1 `select_source_call _ _ _ _ _ _ _ _ _ = INL received` >> PairCases_on `received` >> simp[LET_THM] >>
  qabbrev_tac `dynamic = EXISTS contractABI$is_dynamic
       (abi_types env (LENGTH env.type_declarations) (MAP external_abi_type rets))` >>
  qabbrev_tac `out = if dynamic then 0 else contractABI$head_lengths
       (abi_types env (LENGTH env.type_declarations) (MAP external_abi_type rets)) 0` >>
  mp_tac (Q.INST [`r` |-> `received0`, `rest` |-> `received1`, `sites` |-> `received2`] leaf_call_answer) >>
  Cases_on `dynamic` >> simp[LET_THM,Abbr `out`] >> metis_tac[]
QED

Finalise leaf_external_context[local]

Theorem leaf_define_context[local]:
  wf_core_environment env ∧ core_safety_environment env ∧
  core_flow_shape ctx flow ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  core_execution_context_typed env creation reserve st ∧
  check_core_stmts env ctx [DefineStmt x ty op] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (DefineStmt x ty op) = SOME exits ∧
  (case op of InternalCallOperation _ _ => F | FunctionValueCallOperation _ _ => F | _ => T) ⇒
  core_execution_context_preserved env creation reserve st (eval_stmt n env (DefineStmt x ty op) st gas)
Proof
  strip_tac >>
  `core_heap_header st` by fs[core_flow_state_typed_def, core_heap_typed_def] >>
  Cases_on `op` >> fs[]
  >- (simp[Once eval_block_def, simple_stmt_def, eval_operation_def, outcome_result_def] >> rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> gvs[AllCaseEqs()])
  >- (simp[Once eval_block_def, simple_stmt_def, eval_operation_def, outcome_result_def] >> rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> gvs[AllCaseEqs()])
  >- (simp[Once eval_block_def, simple_stmt_def, eval_operation_def, outcome_result_def] >> rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> gvs[AllCaseEqs()])
  >- (simp[Once eval_block_def, simple_stmt_def, eval_operation_def, outcome_result_def] >> rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> gvs[AllCaseEqs()])
  >- ((simp[Once eval_block_def, simple_stmt_def] >> irule leaf_result_sum >> simp[leaf_read_operation] >> (boolLib.MATCH_ACCEPT_TAC leaf_read_operation)))
  >- (simp[Once eval_block_def, simple_stmt_def, eval_operation_def] >> rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> gvs[AllCaseEqs()])
  >- (simp[Once eval_block_def, simple_stmt_def, eval_operation_def] >> rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> gvs[AllCaseEqs()])
  >- (simp[Once eval_block_def, simple_stmt_def, eval_operation_def] >> rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> gvs[AllCaseEqs()])
  >- suspend "navigate"
  >- (irule leaf_default_context >> simp[] >> metis_tac[])
  >- (simp[Once eval_block_def, simple_stmt_def, eval_operation_def] >> rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> gvs[AllCaseEqs()])
  >- (irule leaf_literal_context >> simp[] >> metis_tac[])
  >- (irule leaf_literal_context >> simp[] >> metis_tac[])
  >- (irule leaf_allocate_context >> simp[] >> metis_tac[])
  >- (simp[Once eval_block_def, simple_stmt_def] >> irule leaf_result_sum >> simp[] >>
      rpt strip_tac >> drule_all leaf_bytes_to_fixed_operation >> simp[])
  >- (simp[Once eval_block_def, simple_stmt_def] >> irule leaf_result_sum >> simp[] >>
      rpt strip_tac >> drule_all leaf_index_operation >> simp[])
  >- (simp[Once eval_block_def, simple_stmt_def] >> irule leaf_result_sum >> simp[] >>
      MATCH_ACCEPT_TAC leaf_slice_operation)
  >- suspend "memory_copy"
  >- ((simp[Once eval_block_def, simple_stmt_def] >> irule leaf_result_sum >> simp[leaf_length_operation] >> (boolLib.MATCH_ACCEPT_TAC leaf_length_operation)))
  >- (simp[Once eval_block_def, simple_stmt_def] >> BasicProvers.TOP_CASE_TAC >> simp[] >>
      irule leaf_result_sum >> simp[] >> rpt strip_tac >> drule_all leaf_unchanged_builtin >> simp[])
  >- suspend "encode"
  >- suspend "encode_packed"
  >- suspend "decode"
  >- (simp[Once eval_block_def, simple_stmt_def] >>
      rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
      irule (cj 1 leaf_result_constructors) >> simp[] >> metis_tac[leaf_try_decode])
  >- (irule leaf_revert_data_context >> simp[])
  >- simp[Once eval_block_def, simple_stmt_def, leaf_push_context]
  >- simp[Once eval_block_def, simple_stmt_def, leaf_pop_context]
  >- (simp[Once eval_block_def, simple_stmt_def, eval_operation_def, outcome_result_def] >> rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> gvs[AllCaseEqs()])
  >- (simp[Once eval_block_def, simple_stmt_def, eval_operation_def, outcome_result_def] >> rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> gvs[AllCaseEqs()])
  >- suspend "external"
  >- simp[Once eval_block_def, simple_stmt_def, leaf_low_level_context]
  >- suspend "create"
  >- suspend "try_create"
  >- simp[Once eval_block_def, simple_stmt_def, leaf_transfer_context]
  >- simp[Once eval_block_def, simple_stmt_def, leaf_self_destruct_context]
  >- suspend "try_external"
  >- (Cases_on `e` >>
      simp[Once eval_block_def, simple_stmt_def, eval_operation_def, outcome_result_def] >>
      rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> gvs[AllCaseEqs()]) >>
  fs[check_core_stmts_def, wf_core_operation_def, AllCaseEqs()]
QED

Resume leaf_define_context[navigate]:
  Cases_on `n'`
  >- (simp[Once eval_block_def, simple_stmt_def] >> irule leaf_result_sum >> simp[] >>
      simp[eval_operation_def] >> rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
      rpt strip_tac >> gvs[] >> metis_tac[leaf_unchanged_outcome]) >>
  `wf_core_operation env ctx ty (NavigateOperation s c (IndexNavigation c'))` by
    fs[check_core_stmts_def, AllCaseEqs()] >>
  drule leaf_navigate_checked_index >> strip_tac >>
  drule leaf_base_bound >> strip_tac >>
  simp[Once eval_block_def, simple_stmt_def] >> irule leaf_result_sum >> simp[] >>
  simp[eval_operation_def] >> rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  rpt strip_tac >> gvs[] >>
  TRY (drule leaf_unchanged_byte_element >> simp[] >> NO_TAC) >>
  TRY (drule (ONCE_REWRITE_RULE [CONJ_COMM] leaf_unchanged_navigate) >> fs[] >> NO_TAC) >>
  drule_all leaf_navigate_storage_key >> strip_tac >>
  drule_all leaf_mapping_key_extent >> strip_tac >>
  drule leaf_navigate_after >> disch_then irule >> simp[] >>
  FIRST [irule leaf_key_preimage >> simp[] >> metis_tac[],
         irule leaf_key_preimage_read >>
         qpat_assum `byte_contents _ _ = _` (irule_at Any) >> simp[] >> metis_tac[]]
QED
Resume leaf_define_context[memory_copy]:
  fs[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def, core_operation_atoms_def,
     AllCaseEqs()] >>
  rename1 `wf_core_operation env ctx ty (CopyToMemoryOperation a)` >>
  `∃id loc src obj. a = BoundAtom id ∧ ty = SingleType (LocatedT MemoryLoc obj) ∧
    located_type_ok env MemoryLoc obj ∧ wf_core_atom env ctx (SingleType (LocatedT loc src)) a ∧
    copy_convertible (loc,src) (MemoryLoc,obj)` by
    (Cases_on `a` >> Cases_on `ty` >> gvs[wf_core_operation_def] >>
     rename1 `wf_core_value_type env (SingleType sol)` >> Cases_on `sol` >> gvs[] >>
     rename1 `wf_core_value_type env (SingleType (LocatedT location _))` >>
     Cases_on `location` >> gvs[] >>
     rename1 `ALOOKUP ctx.bindings key` >>
     Cases_on `ALOOKUP ctx.bindings key` >> gvs[] >>
     rename1 `ALOOKUP ctx.bindings key = SOME source_type` >> Cases_on `source_type` >> gvs[] >>
     rename1 `ALOOKUP ctx.bindings key = SOME (SingleType source)` >> Cases_on `source` >>
     gvs[wf_core_atom_def]) >> gvs[] >>
  `core_flow_check_atoms env flow [BoundAtom id]` by simp[core_flow_check_atoms_def] >>
  `core_heap_typed env heap st` by fs[core_flow_state_typed_def] >>
  `wf_core_function_ids env` by fs[core_safety_environment_def] >>
  `memory_object_type obj ∧ ¬solidityAST$is_value_type obj ∧ obj ≠ FixedBytesT 1` by
    (Cases_on `obj` >> gvs[located_type_ok_def, located_layout_ok_def, located_object_shape_def,
        memory_object_type_def, byte_sequence_type_def, solidityASTTheory.is_value_type_def]) >>
  drule_all core_flow_atom_ready >> strip_tac >>
  Cases_on `v` >> gvs[core_runtime_value_type_def, value_has_type_def, scalar_has_type_def,
                       elementary_scalar_has_type_def, Once copy_convertible_def] >>
  rename1 `eval_atom st.scopes (BoundAtom id) = SOME (ReferenceValue ref)` >>
  Cases_on `loc` >> Cases_on `ref` >>
  gvs[value_has_type_def, core_ready_value_def, core_ready_reference_def]
  >- suspend "storage"
  >- suspend "calldata"
QED

Resume leaf_define_context[storage]:
  rename1 `eval_atom st.scopes (BoundAtom id) = SOME
    (ReferenceValue (StorageReference backend addr slot offset item layout))` >>
  Cases_on `backend` >> Cases_on `offset` >> gvs[value_has_type_def] >>
  `∀id fields. lookup_struct env id = SOME fields ⇒ 32 * LENGTH fields + 31 + 2 ** 64 ≤ 2 ** 256` by
    metis_tac[core_safety_environment_struct_bound] >>
  mp_tac (Q.INST [`fuel` |-> `n + LENGTH env.type_declarations`, `accounts` |-> `st.world.accounts`,
    `ty` |-> `item`] leaf_copy_storage) >> (impl_tac >- asm_rewrite_tac[]) >>
  simp[Once eval_block_def, simple_stmt_def, copy_to_memory_def] >>
  Cases_on `materialize_storage env (n + LENGTH env.type_declarations) st.world.accounts addr slot item st` >>
  simp[]
  >- (rename1 `materialize_storage _ _ _ _ _ _ _ = INL res` >> PairCases_on `res` >> simp[]) >>
  rename1 `materialize_storage _ _ _ _ _ _ _ = INR res` >> PairCases_on `res` >>
  simp[pairTheory.pair_case_thm] >> strip_tac >> irule leaf_abi_abrupt >> simp[]
QED

Resume leaf_define_context[calldata]:
  rename1 `eval_atom st.scopes (BoundAtom id) = SOME
    (ReferenceValue (CalldataReference data length item))` >>
  `∀elem k. item = ArrayT elem (SOME k) ⇒ length = k` by (rpt strip_tac >> gvs[]) >>
  mp_tac (Q.INST [`fuel` |-> `n + LENGTH env.type_declarations`, `ty` |-> `item`] leaf_copy_calldata) >>
  (impl_tac >- asm_rewrite_tac[]) >> simp[Once eval_block_def, simple_stmt_def] >>
  Cases_on `copy_to_memory env (n + LENGTH env.type_declarations)
    (ReferenceValue (CalldataReference data length item)) st` >> simp[]
  >- (rename1 `copy_to_memory _ _ _ _ = INL res` >> PairCases_on `res` >> simp[]) >>
  rename1 `copy_to_memory _ _ _ _ = INR res` >> PairCases_on `res` >>
  simp[pairTheory.pair_case_thm] >> strip_tac >> gvs[]
QED
Resume leaf_define_context[encode]:
  fs[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def,
     wf_core_operation_def, core_operation_atoms_def, AllCaseEqs()] >> gvs[] >>
  rename1 `LIST_REL (wf_abi_atom env ctx) tys args` >>
  rename1 `core_flow_operands_ready flow (option_atoms selector ++ args)` >>
  `core_flow_check_atoms env flow args ∧ core_flow_check_atoms env flow (option_atoms selector)` by
    fs[core_flow_check_atoms_def, core_flow_operands_ready_def, listTheory.EVERY_MEM] >>
  drule_all core_flow_abi_atoms_ready >> strip_tac >>
  drule_all leaf_encoding_selector >>
  simp[Once eval_block_def, simple_stmt_def, abi_encode_def] >>
  Cases_on `encoding_selector env selector st` >> simp[]
  >- (rename1 `encoding_selector _ _ _ = INL selected` >> PairCases_on `selected` >> simp[] >> strip_tac >>
      Cases_on `encoded_runtime_values env selected1 tys vs` >>
      simp[pairTheory.ELIM_UNCURRY] >> irule (SIMP_RULE (srw_ss()) [] leaf_encode_selected) >>
      qpat_assum `encoded_runtime_values _ _ _ _ = _` (irule_at Any) >> simp[] >> metis_tac[]) >>
  rename1 `encoding_selector _ _ _ = INR failure` >> PairCases_on `failure` >> simp[] >> strip_tac >>
  Cases_on `abi_read_failure failure0` >> simp[] >>
  irule leaf_abi_abrupt >> simp[solidityBandPropsTheory.abi_completion_def]
QED
Resume leaf_define_context[encode_packed]:
  fs[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def,
     wf_core_operation_def, core_operation_atoms_def, AllCaseEqs()] >> gvs[] >>
  rename1 `LIST_REL (wf_abi_atom env ctx) tys args` >>
  `core_flow_check_atoms env flow args` by fs[core_flow_check_atoms_def, listTheory.EVERY_MEM] >>
  drule_all checked_packed_encoding_progress >> strip_tac >>
  rename1 `packed_encoding env st tys vs = (res,mid)` >>
  `leaf_unchanged st mid` by
    (drule leaf_base_bound >> strip_tac >> mp_tac leaf_packed_encoding >> simp[]) >>
  simp[Once eval_block_def, simple_stmt_def, abi_encode_packed_def] >>
  Cases_on `res` >> gvs[] >>
  (rename1 `packed_encoding _ _ _ _ = (INL parts,mid)` ORELSE
   rename1 `packed_encoding _ _ _ _ = (INR parts,mid)`) >> PairCases_on `parts` >> simp[] >>
  TRY (irule leaf_allocate_encoding >> fs[core_heap_typed_def] >> NO_TAC) >>
  irule leaf_abi_abrupt >> fs[leaf_unchanged_def] >>
  drule solidityBandPropsTheory.packed_encoding_abi_outcome >> simp[solidityBandPropsTheory.abi_outcome_def]
QED
Resume leaf_define_context[decode]:
  `∀ty. wf_core_operation env ctx ty (AbiDecodeOperation l c) ⇔
     EVERY (decoded_type_ok env) l ∧ ty = call_result_type l ∧
     ∃loc. loc ≠ StorageLoc ∧ wf_core_atom env ctx (SingleType (LocatedT loc BytesT)) c` by
    (simp[wf_core_operation_def] >> gen_tac >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >>
     eq_tac >> strip_tac
     >- (qexists_tac `MemoryLoc` >> simp[])
     >- (qexists_tac `CalldataLoc` >> simp[]) >> Cases_on `loc` >> gvs[]) >>
  fs[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def,
       core_operation_atoms_def, AllCaseEqs()] >> gvs[] >>
  `core_flow_check_atoms env flow [c]` by simp[core_flow_check_atoms_def] >>
  drule_all core_flow_atom_ready >> strip_tac >>
  `∃ref. v = ReferenceValue ref` by
    (Cases_on `v` >>
     gvs[core_runtime_value_type_def, value_has_type_def, scalar_has_type_def, elementary_scalar_has_type_def]) >>
  pop_assum strip_assume_tac >> gvs[core_runtime_value_type_def, core_ready_value_def] >>
  `core_heap_typed env heap st` by fs[core_flow_state_typed_def] >>
  `wf_core_function_ids env` by fs[core_safety_environment_def] >>
  simp[Once eval_block_def, simple_stmt_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  Cases_on `decode_source st ref` >> simp[] >>
  rename1 `decode_source _ _ = INL src` >> PairCases_on `src` >> simp[] >>
  drule_all leaf_decode_source >> strip_tac >>
  IF_CASES_TAC >> simp[] >>
  qabbrev_tac `free = FST (memory_load 64 src2)` >>
  qabbrev_tac `bound = decode_bound ref free src1` >>
  `96 ≤ free ∧ src2.band.base + src2.band.reserve ≤ free` by
    (fs[Abbr `free`, core_heap_typed_def, core_heap_header_def] >> decide_tac) >>
  `EVERY (abi_type_ok env) l` by fs[listTheory.EVERY_MEM, decoded_type_ok_def] >>
  mp_tac (Q.INST [`input_base` |-> `0`, `input_size` |-> `src1`,
    `reserved` |-> `src2.band`, `tys` |-> `l`, `bs` |-> `src0`] decode_input_typed) >>
  simp[] >> Cases_on `decode_input env l src0 src1 bound 0 free src2.band` >> simp[]
  >- suspend "decoded"
  >- (rpt IF_CASES_TAC >> simp[])
QED

Resume leaf_define_context[decoded]:
  rename1 `decode_input _ _ _ _ _ _ _ _ = INL input` >> PairCases_on `input` >> simp[] >>
  strip_tac >> rpt IF_CASES_TAC >> simp[] >>
  Cases_on `materialize_arguments env l input0 (decode_reads ref input1 src2)` >> simp[] >>
  rename1 `materialize_arguments _ _ _ _ = INL res` >> PairCases_on `res` >> simp[] >>
  irule (cj 1 leaf_result_constructors) >> simp[] >>
  irule leaf_unchanged_trans >> qexists_tac `decode_reads ref input1 src2` >> simp[] >>
  irule leaf_arguments >> qpat_assum `materialize_arguments _ _ _ _ = INL _` (irule_at Any) >>
  metis_tac[leaf_decode_reads]
QED
Resume leaf_define_context[external]:
  fs[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def,
     wf_core_operation_def, core_operation_atoms_def, AllCaseEqs()] >> gvs[] >>
  simp[Once eval_block_def, simple_stmt_def] >> irule leaf_external_context >>
  fs[core_safety_environment_def,core_flow_check_atoms_def, core_flow_operands_ready_def,
     listTheory.EVERY_MEM, combinTheory.o_DEF] >> metis_tac[]
QED
Resume leaf_define_context[create]:
  fs[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def,
     wf_core_operation_def, core_operation_atoms_def, AllCaseEqs()] >> gvs[] >>
  simp[Once eval_block_def, simple_stmt_def] >> irule leaf_create_context >>
  fs[core_flow_check_atoms_def, core_flow_operands_ready_def, listTheory.EVERY_MEM, combinTheory.o_DEF] >>
  metis_tac[]
QED
Resume leaf_define_context[try_create]:
  fs[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def,
     wf_core_operation_def, core_operation_atoms_def, AllCaseEqs()] >> gvs[] >>
  simp[Once eval_block_def, simple_stmt_def] >> irule leaf_create_context >>
  fs[core_flow_check_atoms_def, core_flow_operands_ready_def, listTheory.EVERY_MEM, combinTheory.o_DEF] >>
  metis_tac[]
QED
Resume leaf_define_context[try_external]:
  fs[check_core_stmts_def, core_flow_check_leaf_def, core_flow_define_def,
     wf_core_operation_def, core_operation_atoms_def, AllCaseEqs()] >> gvs[] >>
  simp[Once eval_block_def, simple_stmt_def] >> irule leaf_external_context >>
  fs[core_safety_environment_def,core_flow_check_atoms_def, core_flow_operands_ready_def,
     listTheory.EVERY_MEM, combinTheory.o_DEF] >> metis_tac[]
QED
Finalise leaf_define_context[local]

Theorem leaf_event_part_progress[local]:
  event_part env reach st ty v = (res,reached,next) ∧ wf_core_environment env ∧
  core_heap_typed env heap st ∧ abi_encoder_input_typed env heap ty v ∧ reach ≤ FST (memory_load 64 st) ⇒
  leaf_unchanged st next ∧ core_heap_typed env heap next ∧
  FST (memory_load 64 next) = FST (memory_load 64 st) ∧ reached ≤ FST (memory_load 64 st)
Proof
  strip_tac >> Cases_on `runtime_abi_value env reach st ty v` >>
  rename1 `runtime_abi_value _ _ _ _ _ = (encoded, trace)` >> PairCases_on `trace` >>
  drule_all runtime_abi_value_progress >> strip_tac >>
  `leaf_unchanged st trace1` by
    (`leaf_unchanged st (SND (SND (runtime_abi_value env reach st ty v)))` by
        (irule leaf_unchanged_runtime_abi >> irule leaf_base_bound >> fs[core_heap_typed_def]) >>
     pop_assum mp_tac >> qpat_assum `runtime_abi_value _ _ _ _ _ = _` (PURE_REWRITE_TAC o single) >> simp[]) >>
  qpat_x_assum `event_part _ _ _ _ _ = _` mp_tac >> simp[event_part_def, LET_THM] >>
  Cases_on `encoded` >> rpt ((pairarg_tac ORELSE BasicProvers.TOP_CASE_TAC) >> gvs[]) >> rw[]
  >> (metisTools.METIS_TAC [])
QED

Theorem leaf_event_parts_progress[local]:
  ∀args st reach res temps reached next.
    event_parts env reach st args = (res,temps,reached,next) ∧ wf_core_environment env ∧
    core_heap_typed env heap st ∧ EVERY (λ(ty,v). abi_encoder_input_typed env heap ty v) args ∧
    reach ≤ FST (memory_load 64 st) ⇒
    leaf_unchanged st next ∧ core_heap_typed env heap next ∧
    FST (memory_load 64 next) = FST (memory_load 64 st) ∧ reached ≤ FST (memory_load 64 st)
Proof
  Induct >> simp[Once event_parts_def] >> gen_tac >> PairCases_on `h` >>
  simp[Once event_parts_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `event_part env reach st h0 h1` >>
  rename1 `event_part _ _ _ _ _ = (encoded,trace)` >> PairCases_on `trace` >>
  drule_all leaf_event_part_progress >> strip_tac >> Cases_on `encoded` >> gvs[LET_THM,pairTheory.ELIM_UNCURRY]
  >- (rename1 `event_part _ _ _ _ _ = (INL parts,_,_)` >> PairCases_on `parts` >> gvs[LET_THM] >>
      Cases_on `event_parts env trace0 trace1 args` >>
      rename1 `event_parts _ _ _ _ = (out,rest)` >> PairCases_on `rest` >>
      `trace0 ≤ FST (memory_load 64 trace1)` by simp[] >>
      first_x_assum drule_all >> strip_tac >> Cases_on `out` >> gvs[] >> metis_tac[leaf_unchanged_trans]) >>
  rename1 `event_part _ _ _ _ _ = (INR failure,_,_)` >> PairCases_on `failure` >> gvs[]
QED

Theorem leaf_event_temporaries[local]:
  ∀temps st. core_heap_header st ⇒ leaf_unchanged st (SND (write_at_each temps st))
Proof
  Induct >> simp[write_at_each_def,LET_THM,pairTheory.ELIM_UNCURRY] >> rpt strip_tac >>
  irule leaf_unchanged_trans >> qexists_tac `memory_write (FST (memory_load 64 st)) h (SND (memory_load 64 st))` >>
  simp[leaf_header_free_write] >> irule leaf_keep_write >> drule leaf_header_free >> fs[] >> decide_tac
QED

Theorem leaf_event_state[local]:
  event_state st temps reach seen = INL next ∧ leaf_unchanged st seen ∧ core_heap_header seen ⇒
  leaf_unchanged st next
Proof
  simp[event_state_def,encoder_state_def,LET_THM,pairTheory.ELIM_UNCURRY] >>
  IF_CASES_TAC >> simp[] >> rpt strip_tac >>
  metis_tac[leaf_event_temporaries,leaf_unchanged_trans]
QED

Theorem leaf_event_log_words[local]:
  event_log env st logger topic args = (res,next) ∧ wf_core_environment env ∧ core_heap_typed env heap st ∧
  EVERY (λ(ty,indexed,v). indexed ⇒ abi_encoder_input_typed env heap ty v) args ∧
  LIST_REL (abi_encoder_input_typed env heap)
    (MAP FST (FILTER (λ(ty,indexed,v). ¬indexed) args))
    (MAP (SND o SND) (FILTER (λ(ty,indexed,v). ¬indexed) args)) ⇒
  leaf_unchanged st next
Proof
  strip_tac >>
  qabbrev_tac `indexed = MAP (λ(ty,indexed,v). (ty,v)) (FILTER (λ(ty,indexed,v). indexed) args)` >>
  `EVERY (λ(ty,v). abi_encoder_input_typed env heap ty v) indexed` by
    (fs[Abbr `indexed`,listTheory.EVERY_MAP,listTheory.EVERY_MEM,listTheory.MEM_FILTER,pairTheory.ELIM_UNCURRY] >>
     rw[] >> first_x_assum drule >> simp[]) >>
  Cases_on `event_parts env 0 st indexed` >>
  rename1 `event_parts _ _ _ _ = (parts,trace)` >> PairCases_on `trace` >>
  drule_all (SIMP_RULE (srw_ss()) [] (Q.SPECL [`indexed`,`st`,`0`] leaf_event_parts_progress)) >> strip_tac >>
  qpat_x_assum `event_log _ _ _ _ _ = _` mp_tac >>
  simp_tac bool_ss [event_log_def,LET_THM] >>
  qpat_assum `Abbrev (indexed = _)` (PURE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  Cases_on `parts` >> simp[]
  >- suspend "data"
  >- suspend "indexed_failure"
QED

Resume leaf_event_log_words[data]:
  qmatch_goalsub_abbrev_tac `runtime_abi_values env trace1 trace2 tys vs` >>
  `LIST_REL (abi_encoder_input_typed env heap) tys vs ∧ trace1 ≤ FST (memory_load 64 trace2)` by
    simp[Abbr `tys`,Abbr `vs`] >>
  Cases_on `runtime_abi_values env trace1 trace2 tys vs` >>
  rename1 `runtime_abi_values _ _ _ _ _ = (encoded,rd)` >> PairCases_on `rd` >>
  drule_all runtime_abi_values_progress >> strip_tac >>
  `leaf_unchanged st rd1` by
    (irule leaf_unchanged_trans >> qexists_tac `trace2` >> simp[] >>
     `leaf_unchanged trace2 (SND (SND (runtime_abi_values env trace1 trace2 tys vs)))` by
        (irule leaf_unchanged_runtime_abis >> irule leaf_base_bound >> fs[core_heap_typed_def]) >>
     pop_assum mp_tac >> qpat_assum `runtime_abi_values _ _ _ _ _ = _` (PURE_REWRITE_TAC o single) >> simp[]) >>
  `core_heap_header rd1` by fs[core_heap_typed_def] >>
  Cases_on `event_state st trace0 rd0 rd1` >> simp[]
  >- ((drule_all leaf_event_state >> strip_tac >> rpt ((pairarg_tac ORELSE BasicProvers.TOP_CASE_TAC) >> gvs[]) >> (metisTools.METIS_TAC []))) >>
  simp[]
QED

Resume leaf_event_log_words[indexed_failure]:
  rename1 `event_parts _ _ _ _ = (INR failure,_,_,_)` >> PairCases_on `failure` >> simp[] >>
  `core_heap_header trace2` by fs[core_heap_typed_def] >>
  Cases_on `event_state st trace0 trace1 trace2` >> simp[] >>
  drule_all leaf_event_state >> strip_tac >> IF_CASES_TAC >> rw[] >> simp[]
QED

Finalise leaf_event_log_words[local]

Theorem leaf_event_args[local]:
  ∀args count.
    core_flow_state_typed env heap ctx outer flow ghost st ∧
    emit_indexed_count env ctx args = SOME count ∧
    core_flow_check_atoms env flow (MAP (λ(_,_,a). a) args) ⇒
    ∃vs. eval_event_args st.scopes args = SOME vs ∧
      EVERY (λ(ty,indexed,v). indexed ⇒ abi_encoder_input_typed env heap ty v) vs ∧
      LIST_REL (abi_encoder_input_sized env heap st.frame.self_address)
        (MAP FST (FILTER (λ(ty,indexed,v). ¬indexed) vs))
        (MAP (SND o SND) (FILTER (λ(ty,indexed,v). ¬indexed) vs)) ∧
      MAP FST (FILTER (λ(ty,indexed,v). ¬indexed) vs) =
        MAP FST (FILTER (λ(ty,indexed,a). ¬indexed) args)
Proof
  Induct >> simp[eval_event_args_def] >> gen_tac >> PairCases_on `h` >>
  simp[emit_indexed_count_def,AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  `core_flow_check_atoms env flow [h2] ∧ core_flow_check_atoms env flow (MAP (λ(_,_,a). a) args)` by
    fs[core_flow_check_atoms_def,core_flow_operands_ready_def] >>
  first_x_assum drule_all >> strip_tac >> drule_all core_flow_abi_atom_sized >> strip_tac >>
  fs[eval_event_args_def,abi_encoder_input_sized_def]
QED

Theorem leaf_emit_context[local]:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  core_execution_context_typed env creation reserve st ∧
  check_core_stmts env ctx [EmitStmt topic args] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (EmitStmt topic args) = SOME exits ⇒
  core_execution_context_preserved env creation reserve st (eval_stmt n env (EmitStmt topic args) st gas)
Proof
  simp[check_core_stmts_def,core_flow_check_leaf_def,AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule_all leaf_event_args >> strip_tac >>
  `core_heap_typed env heap st ∧ core_heap_header st` by fs[core_flow_state_typed_def,core_heap_typed_def] >>
  Cases_on `event_log env st st.frame.self_address topic vs` >>
  rename1 `event_log _ _ _ _ _ = (logged,seen)` >>
  drule_all event_log_progress >> strip_tac >>
  `leaf_unchanged st seen` by
    (irule leaf_event_log_words >> qpat_assum `event_log _ _ _ _ _ = _` (irule_at Any) >>
     qexists_tac `heap` >> simp[] >> irule listTheory.LIST_REL_mono >>
     qexists_tac `abi_encoder_input_sized env heap st.frame.self_address` >> fs[abi_encoder_input_sized_def]) >>
  simp[Once eval_block_def,simple_stmt_def,emit_event_def,LET_THM,pairTheory.ELIM_UNCURRY] >>
  Cases_on `logged`
  >- suspend "data"
  >- suspend "failure"
QED

Resume leaf_emit_context[data]:
  rename1 `event_log _ _ _ _ _ = (INL payload,seen)` >> PairCases_on `payload` >> simp[] >>
  qabbrev_tac `p = FST (memory_load 64 seen)` >>
  `st.band.base ≤ p ∧ p + LENGTH payload0.data < 2 ** 256` by
    (fs[Abbr `p`,core_event_arguments_fit_def,abi_arguments_fit_def,core_heap_header_def] >>
     (bossLib.gvs [])) >>
  qabbrev_tac `touched = SND (memory_load 64 seen)` >>
  `leaf_unchanged st touched` by simp[Abbr `touched`] >>
  `leaf_unchanged st (memory_write (p + LENGTH payload0.data) payload1 (memory_write p payload0.data touched))` by
    (rpt (irule leaf_keep_write >> simp[]) >> fs[] >> decide_tac) >>
  Cases_on `st.frame.static_context` >> fs[Abbr `touched`]
  >> (bossLib.gvs [])
QED

Resume leaf_emit_context[failure]:
  rename1 `event_log _ _ _ _ _ = (INR failure,seen)` >> PairCases_on `failure` >> simp[] >>
  irule leaf_abi_abrupt >> fs[leaf_unchanged_def] >>
  metis_tac[solidityBandPropsTheory.event_log_abi_outcome]
QED

Finalise leaf_emit_context[local]

Theorem leaf_unchanged_loaded[local]:
  memory_load p st = (w,out) ⇒ leaf_unchanged st out
Proof
  strip_tac >> `leaf_unchanged st (SND (memory_load p st))` by simp[] >>
  pop_assum mp_tac >> qpat_assum `memory_load _ _ = _` (PURE_REWRITE_TAC o single) >> simp[]
QED

Theorem leaf_copy_bytes_storage[local]:
  st.band.base < 2 ** 256 ⇒
  leaf_unchanged st (SND (copy_bytes_to_storage addr slot v cd static st))
Proof
  strip_tac >> Cases_on `v` >>
  TRY (rename1 `ScalarValue s` >> Cases_on `s`) >>
  TRY (rename1 `ReferenceValue ref` >> Cases_on `ref`) >>
  simp[copy_bytes_to_storage_def,LET_THM,pairTheory.ELIM_UNCURRY] >>
  TRY (rename1 `byte_sequence_type ty` >> Cases_on `byte_sequence_type ty` >> simp[]) >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  TRY (drule leaf_unchanged_loaded >> strip_tac) >> simp[leaf_keep_scratch]
QED

Theorem leaf_copy_bytes_mode[local]:
  st.band.base < 2 ** 256 ⇒
  leaf_unchanged st (SND (copy_byte_contents_mode static v dst st))
Proof
  strip_tac >> simp[copy_byte_contents_mode_def,LET_THM] >>
  rpt ((pairarg_tac ORELSE BasicProvers.TOP_CASE_TAC) >> gvs[]) >>
  TRY (simp[leaf_copy_bytes_storage,leaf_keep_scratch] >> NO_TAC) >>
  rename1 `byte_contents st ref = INL (bs,mid)` >>
  drule (ONCE_REWRITE_RULE [CONJ_COMM] leaf_unchanged_bytes) >> simp[] >> strip_tac >>
  irule leaf_unchanged_trans >> qexists_tac `mid` >> simp[] >>
  irule leaf_copy_bytes_storage >> drule leaf_base_eq >> simp[]
QED

Theorem leaf_storage_reads_fixed[local,simp]:
  (leaf_fixed st (SND (source_length ty v mid)) ⇔ leaf_fixed st mid) ∧
  (leaf_fixed st (SND (source_part env ty v i mid)) ⇔ leaf_fixed st mid) ∧
  (leaf_fixed st (SND (store_storage_word static env addr slot off ty x mid)) ⇔ leaf_fixed st mid)
Proof
  simp[source_length_def,source_part_def,store_storage_word_def,LET_THM,pairTheory.ELIM_UNCURRY] >>
  rpt conj_tac >> rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  simp[read_memory_word_def,memory_length_def,LET_THM,pairTheory.ELIM_UNCURRY] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[])
QED

Theorem leaf_storage_scalar_source[local]:
  (case v of
      ReferenceValue (StorageReference _ _ _ _ _ _) =>
        (case read_storage_word env cache off src of
           SOME x => (INL (ScalarValue x), st)
         | NONE => (INR (InvalidCompletion "bad storage read"), st))
    | _ => source_part env src v i st) = (ans,mid) ⇒ leaf_fixed st mid
Proof
  `leaf_fixed st (SND (source_part env src v i st))` by simp[] >>
  Cases_on `v` >> simp[] >>
  TRY (rename1 `ReferenceValue r` >> Cases_on `r` >> simp[]) >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> rw[] >> simp[] >>
  qpat_x_assum `leaf_fixed _ (SND (source_part _ _ _ _ _))` mp_tac >>
  qpat_assum `source_part _ _ _ _ _ = _` (PURE_REWRITE_TAC o single) >> simp[]
QED

Theorem leaf_store_scalar_fixed[local]:
  ∀static env addr data src dst v cache word i n st.
    leaf_fixed st (SND (store_scalar_elements static env addr data src dst v cache word i n st))
Proof
  ho_match_mp_tac store_scalar_elements_ind >> rpt gen_tac >> strip_tac >>
  simp[Once store_scalar_elements_def,LET_THM,pairTheory.ELIM_UNCURRY] >>
  rpt ((pairarg_tac ORELSE BasicProvers.TOP_CASE_TAC) >> gvs[]) >>
  drule leaf_storage_scalar_source >> strip_tac >> simp[] >>
  metis_tac[leaf_fixed_trans,leaf_fixed_updates]
QED

Theorem leaf_store_scalar_fixed_from[local]:
  leaf_fixed st mid ⇒
  leaf_fixed st (SND (store_scalar_elements static env addr data src dst v cache word i n mid))
Proof
  metis_tac[leaf_store_scalar_fixed,leaf_fixed_trans]
QED

Theorem leaf_storage_read_pairs[local]:
  (source_length ty v st = (r,out) ⇒ leaf_fixed st out) ∧
  (source_part env ty v i st = (res,out) ⇒ leaf_fixed st out) ∧
  (store_storage_word static env addr slot off ty x st = (a,out) ⇒ leaf_fixed st out)
Proof
  rpt conj_tac >> strip_tac
  >- (`leaf_fixed st (SND (source_length ty v st))` by simp[] >>
      pop_assum mp_tac >> qpat_assum `source_length _ _ _ = _` (PURE_REWRITE_TAC o single) >> simp[])
  >- (`leaf_fixed st (SND (source_part env ty v i st))` by simp[] >>
      pop_assum mp_tac >> qpat_assum `source_part _ _ _ _ _ = _` (PURE_REWRITE_TAC o single) >> simp[]) >>
  `leaf_fixed st (SND (store_storage_word static env addr slot off ty x st))` by simp[] >>
  pop_assum mp_tac >> qpat_assum `store_storage_word _ _ _ _ _ _ _ _ = _` (PURE_REWRITE_TAC o single) >> simp[]
QED

Theorem leaf_fixed_base_bound[local,simp]:
  leaf_fixed st out ⇒ (out.band.base < 2 ** 256 ⇔ st.band.base < 2 ** 256)
Proof
  simp[leaf_fixed_def] >> metis_tac[]
QED

Theorem leaf_scratch_base[local,simp]:
  (scratch_write w st).band.base = st.band.base
Proof
  Cases_on `w` >> simp[scratch_write_def,memory_store_def,memory_write_def,source_state_accfupds] >>
  simp[memory_touch_def,LET_THM] >> IF_CASES_TAC >> simp[]
QED

Theorem leaf_store_storage_fixed[local]:
  (∀static env fuel addr slot layout src dst v st. st.band.base < 2 ** 256 ⇒
    leaf_fixed st (SND (store_storage_value static env fuel addr slot layout src dst v st))) ∧
  (∀static env fuel addr data layout src dst v i n st. st.band.base < 2 ** 256 ⇒
    leaf_fixed st (SND (store_storage_elements static env fuel addr data layout src dst v i n st))) ∧
  (∀static env fuel addr slot layout field_layout fields v j st. st.band.base < 2 ** 256 ⇒
    leaf_fixed st (SND (store_storage_fields static env fuel addr slot layout field_layout fields v j st)))
Proof
  ho_match_mp_tac store_storage_value_ind >> rpt conj_tac >> rpt gen_tac >> TRY strip_tac >>
  simp[Once store_storage_value_def,LET_THM,pairTheory.ELIM_UNCURRY] >> rpt strip_tac
  >- suspend "value"
  >- suspend "elements"
  >- suspend "fields"
QED

Resume leaf_store_storage_fixed[value]:
  rpt (COND_CASES_TAC >> simp[]) >>
  TRY (simp[GSYM leaf_unchanged_def, leaf_fixed_def] >> NO_TAC) >>
  TRY (`leaf_unchanged st (SND (copy_byte_contents_mode (static ∨ st.frame.static_context) v
      (StorageReference PersistentStorage addr slot 0 dst layout) st))` by simp[leaf_copy_bytes_mode] >>
      fs[leaf_unchanged_def] >> NO_TAC) >>
  Cases_on `src` >> simp[] >> Cases_on `dst` >> simp[] >>
  rpt ((pairarg_tac ORELSE BasicProvers.TOP_CASE_TAC) >> gvs[]) >>
  TRY (drule (cj 1 leaf_storage_read_pairs) >> strip_tac) >> simp[] >>
  TRY (irule leaf_store_scalar_fixed_from >> simp[] >> NO_TAC) >>
  qmatch_goalsub_abbrev_tac `store_storage_elements _ _ _ _ _ _ _ _ _ _ _ prepared` >>
  irule leaf_fixed_trans >> qexists_tac `prepared` >> fs[Abbr `prepared`] >>
  qpat_assum `leaf_fixed _ _` (strip_assume_tac o REWRITE_RULE [leaf_fixed_def]) >> fs[]
QED

Resume leaf_store_storage_fixed[elements]:
  rpt ((pairarg_tac ORELSE BasicProvers.TOP_CASE_TAC) >> gvs[]) >>
  drule (cj 2 leaf_storage_read_pairs) >> strip_tac >> simp[] >>
  rename [`source_part _ _ _ _ _ = (_,read)`, `store_storage_value _ _ _ _ _ _ _ _ _ _ = (_,stored)`] >>
  `read.band.base < 2 ** 256` by fs[leaf_fixed_def] >>
  `leaf_fixed st stored` by (irule leaf_fixed_trans >> qexists_tac `read` >> fs[]) >>
  irule leaf_fixed_trans >> qexists_tac `stored` >> simp[] >>
  `stored.band.base < 2 ** 256` by fs[leaf_fixed_def] >> fs[]
QED

Resume leaf_store_storage_fixed[fields]:
  Cases_on `ALOOKUP (MAP (λm. (m.state_id,m)) field_layout) f` >> simp[] >>
  Cases_on `source_part env src v j st` >>
  rename1 `source_part _ _ _ _ _ = (res,read)` >>
  drule (cj 2 leaf_storage_read_pairs) >> strip_tac >>
  Cases_on `res` >> simp[] >> rename1 `source_part _ _ _ _ _ = (INL value,read)` >>
  `read.band.base < 2 ** 256` by fs[leaf_fixed_def] >>
  Cases_on `is_stored_scalar_type src` >> simp[] >>
  FIRST [qpat_assum `is_stored_scalar_type src` kall_tac >> Cases_on `value` >> simp[],
         Cases_on `src` >> fs[]] >>
  rpt ((pairarg_tac ORELSE BasicProvers.TOP_CASE_TAC) >> simp[]) >>
  TRY (drule (cj 3 leaf_storage_read_pairs) >> strip_tac) >>
  TRY (irule leaf_fixed_trans >> qexists_tac `read` >> fs[] >> NO_TAC) >>
  rename1 `leaf_fixed st (SND (store_storage_fields _ _ _ _ _ _ _ _ _ _ stored))` >>
  `leaf_fixed st stored` by (simp[] >> irule leaf_fixed_trans >> qexists_tac `read` >> fs[]) >>
  `stored.band.base < 2 ** 256` by fs[leaf_fixed_def] >>
  irule leaf_fixed_trans >> qexists_tac `stored` >> fs[]
QED

Finalise leaf_store_storage_fixed[local]

Theorem leaf_storage_value_fixed_from[local]:
  leaf_fixed st mid ∧ st.band.base < 2 ** 256 ⇒
  leaf_fixed st (SND (store_storage_value static env fuel addr slot layout src dst v mid))
Proof
  strip_tac >> irule leaf_fixed_trans >> qexists_tac `mid` >> simp[] >>
  irule (cj 1 leaf_store_storage_fixed) >> fs[leaf_fixed_def]
QED

Theorem leaf_storage_value_fixed_pair[local]:
  store_storage_value static env fuel addr slot layout src dst v mid = (res,out) ∧
  leaf_fixed st mid ∧ st.band.base < 2 ** 256 ⇒ leaf_fixed st out
Proof
  strip_tac >>
  `leaf_fixed st (SND (store_storage_value static env fuel addr slot layout src dst v mid))` by
    (irule leaf_storage_value_fixed_from >> simp[]) >>
  pop_assum mp_tac >> qpat_assum `store_storage_value _ _ _ _ _ _ _ _ _ _ = _` (PURE_REWRITE_TAC o single) >> simp[]
QED

Theorem leaf_snapshot_fixed[local]:
  materialize_storage env fuel accounts addr slot src st = res ⇒
  leaf_fixed st (case res of INL (_,out) => out | INR (_,out) => out)
Proof
  strip_tac >> qpat_x_assum `materialize_storage _ _ _ _ _ _ _ = _` (SUBST1_TAC o SYM) >>
  MATCH_ACCEPT_TAC (cj 1 leaf_stored_copy_fixed)
QED

Theorem leaf_copy_to_storage_fixed[local]:
  st.band.base < 2 ** 256 ⇒ leaf_fixed st (SND (copy_to_storage env fuel guard src v dst static st))
Proof
  strip_tac >> simp[copy_to_storage_def,LET_THM,pairTheory.ELIM_UNCURRY] >>
  rpt ((pairarg_tac ORELSE BasicProvers.TOP_CASE_TAC) >> gvs[]) >>
  TRY (irule leaf_storage_value_fixed_from >> simp[] >> NO_TAC) >>
  drule leaf_snapshot_fixed >> strip_tac >> gvs[] >>
  TRY (irule leaf_fixed_trans >> first_assum (irule_at Any) >> simp[] >> NO_TAC) >>
  irule leaf_storage_value_fixed_pair >>
  qpat_assum `store_storage_value _ _ _ _ _ _ _ _ _ _ = _` (irule_at Any) >> simp[] >>
  irule leaf_fixed_trans >> first_assum (irule_at Any) >> simp[]
QED

Theorem leaf_copy_aggregate_context[local]:
  wf_core_environment env ∧ core_safety_environment env ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧ ¬byte_sequence_type src ∧
  core_execution_context_typed env creation reserve st ∧
  check_core_stmts env ctx
    [CopyContentsStmt guard (LocatedT loc src) (LocatedT StorageLoc dst) a b] = SOME next ∧
  core_flow_check_leaf env creation ctx flow
    (CopyContentsStmt guard (LocatedT loc src) (LocatedT StorageLoc dst) a b) = SOME exits ⇒
  core_execution_context_preserved env creation reserve st
    (eval_stmt n env (CopyContentsStmt guard (LocatedT loc src) (LocatedT StorageLoc dst) a b) st gas)
Proof
  simp[check_core_stmts_def,core_flow_check_leaf_def,core_flow_check_atoms_def,AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  `∃x. a = BoundAtom x` by
    (Cases_on `a` >> gvs[wf_core_atom_def,scalar_has_type_def] >>
     rename1 `ConstantAtom scalar` >> Cases_on `scalar` >>
     gvs[wf_core_atom_def,scalar_has_type_def,elementary_scalar_has_type_def]) >>
  gvs[] >>
  `(case LocatedT loc src of LocatedT _ (ArrayT e len) => SOME (ArrayT e len)
     | LocatedT _ (StructT id) => SOME (StructT id) | _ => NONE) = SOME src` by
    (drule copy_convertible_source_shape >> Cases_on `src` >>
     gvs[located_object_shape_def,byte_sequence_type_def]) >>
  `∃ref. eval_atom st.scopes (BoundAtom x) = SOME (ReferenceValue ref) ∧
     value_has_type env (SingleType (LocatedT loc src)) (ReferenceValue ref) ∧
     core_ready_reference env heap st.frame.self_address ref` by
    (`core_flow_check_atoms env flow [BoundAtom x]` by fs[core_flow_check_atoms_def,core_flow_operands_ready_def] >>
     qpat_x_assum `wf_core_atom env ctx _ b` kall_tac >>
     drule_all core_flow_atom_ready >> strip_tac >> Cases_on `v` >>
     gvs[core_runtime_value_type_def,value_has_type_def,scalar_has_type_def,
         elementary_scalar_has_type_def,core_ready_value_def]) >>
  `∃addr slot layout. storage_type_ok env dst ∧ eval_atom st.scopes b =
    SOME (ReferenceValue (StorageReference PersistentStorage addr slot 0 dst layout))` by
    (`core_flow_check_atoms env flow [b]` by fs[core_flow_check_atoms_def,core_flow_operands_ready_def] >>
     qpat_x_assum `wf_core_atom env ctx _ (BoundAtom x)` kall_tac >>
     drule_all core_flow_atom_ready >> strip_tac >> Cases_on `v` >>
     gvs[core_runtime_value_type_def,value_has_type_def,scalar_has_type_def,elementary_scalar_has_type_def] >>
     rename1 `eval_atom st.scopes b = SOME (ReferenceValue target)` >>
     Cases_on `target` >> gvs[value_has_type_def] >>
     rename1 `StorageReference backend addr slot offset element layout` >>
     Cases_on `backend` >> Cases_on `offset` >>
     gvs[value_has_type_def,located_type_ok_def,located_layout_ok_def]) >>
  suspend "copy"
QED

Resume leaf_copy_aggregate_context[copy]:
  `core_heap_typed env heap st ∧ core_heap_header st` by fs[core_flow_state_typed_def,core_heap_typed_def] >>
  `wf_core_function_ids env` by fs[core_safety_environment_def] >>
  `∀id fields. lookup_struct env id = SOME fields ⇒ 32 * LENGTH fields + 31 + 2 ** 64 ≤ 2 ** 256` by
    metis_tac[core_safety_environment_struct_bound] >>
  simp[Once eval_block_def,simple_stmt_def] >>
  mp_tac (Q.INST [`fuel` |-> `n + LENGTH env.type_declarations`,
     `static` |-> `st.frame.static_context`, `guarded` |-> `guard`] copy_to_storage_progress) >>
  impl_tac >- (simp[] >> rpt strip_tac >>
    qpat_assum `∀id fields. lookup_struct env id = SOME fields ⇒ _`
      (qspecl_then [`id`,`fields`] mp_tac) >> simp[] >> decide_tac) >>
  Cases_on `copy_to_storage env (n + LENGTH env.type_declarations) guard src (ReferenceValue ref)
    (StorageReference PersistentStorage addr slot 0 dst layout) st.frame.static_context st` >>
  rename1 `copy_to_storage _ _ _ _ _ _ _ _ = (res,written)` >> Cases_on `res`
  >- (simp[] >> strip_tac >> irule (cj 1 leaf_result_constructors) >> simp[] >>
      irule leaf_unchanged_prefix >> fs[copy_state_ok_def]) >>
  `leaf_fixed st written` by
    (`leaf_fixed st (SND (copy_to_storage env (n + LENGTH env.type_declarations) guard src (ReferenceValue ref)
        (StorageReference PersistentStorage addr slot 0 dst layout) st.frame.static_context st))` by
        (irule leaf_copy_to_storage_fixed >> simp[leaf_base_bound]) >>
     pop_assum mp_tac >> qpat_assum `copy_to_storage _ _ _ _ _ _ _ _ = _` (PURE_REWRITE_TAC o single) >> simp[]) >>
  rename1 `copy_to_storage _ _ _ _ _ _ _ _ = (INR c,written)` >>
  Cases_on `c` >> simp[] >> TRY strip_tac >> irule leaf_result_intro >> simp[abrupt_result_def]
QED

Finalise leaf_copy_aggregate_context[local]

Theorem leaf_copy_contents_context[local]:
  wf_core_environment env ∧ core_safety_environment env ∧
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  core_execution_context_typed env creation reserve st ∧
  check_core_stmts env ctx [CopyContentsStmt guard src dst a b] = SOME next ∧
  core_flow_check_leaf env creation ctx flow (CopyContentsStmt guard src dst a b) = SOME exits ⇒
  core_execution_context_preserved env creation reserve st (eval_stmt n env (CopyContentsStmt guard src dst a b) st gas)
Proof
  strip_tac >>
  `∃loc item dest. src = LocatedT loc item ∧ dst = LocatedT StorageLoc dest` by
    (qpat_x_assum `check_core_stmts _ _ _ = _` mp_tac >> simp[check_core_stmts_def] >>
     Cases_on `src` >> simp[] >> Cases_on `dst` >> simp[] >>
     rename1 `wf_core_atom env ctx (SingleType (LocatedT loc _)) b` >> Cases_on `loc` >> simp[]) >>
  gvs[] >> Cases_on `byte_sequence_type item`
  >- suspend "bytes" >>
  irule leaf_copy_aggregate_context >> simp[] >> metis_tac[]
QED

Resume leaf_copy_contents_context[bytes]:
  `core_heap_header st` by fs[core_flow_state_typed_def,core_heap_typed_def] >>
  `(case item of ArrayT e len => SOME (ArrayT e len) | StructT s => SOME (StructT s) | _ => NONE) = NONE` by
    (Cases_on `item` >> gvs[byte_sequence_type_def]) >>
  simp[Once eval_block_def,simple_stmt_def,copy_byte_contents_def] >>
  Cases_on `eval_atom st.scopes a` >> simp[] >> rename1 `eval_atom _ a = SOME v` >>
  Cases_on `eval_atom st.scopes b` >> simp[] >> rename1 `eval_atom _ b = SOME target` >>
  Cases_on `target` >> simp[] >> rename1 `SOME (ReferenceValue ref)` >>
  Cases_on `copy_byte_contents_mode st.frame.static_context v ref st` >>
  rename1 `copy_byte_contents_mode _ _ _ _ = (res,written)` >>
  `leaf_unchanged st written` by
    (`leaf_unchanged st (SND (copy_byte_contents_mode st.frame.static_context v ref st))` by
       (irule leaf_copy_bytes_mode >> simp[leaf_base_bound]) >>
     pop_assum mp_tac >> qpat_assum `copy_byte_contents_mode _ _ _ _ = _` (PURE_REWRITE_TAC o single) >> simp[]) >>
  Cases_on `res` >> simp[]
QED

Finalise leaf_copy_contents_context[local]

Theorem core_flow_leaf_context:
  wf_core_environment env ∧ core_safety_environment env ∧
  core_flow_shape ctx flow ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  core_execution_context_typed env creation reserve st ∧
  check_core_stmts env ctx [stmt] = SOME next ∧
  core_flow_check_leaf env creation ctx flow stmt = SOME exits ∧
  (case stmt of DefineStmt _ _ op =>
     (case op of InternalCallOperation _ _ => F | FunctionValueCallOperation _ _ => F | _ => T)
   | _ => T) ∧
  r = eval_stmt n env stmt st gas ⇒
  core_execution_context_after env creation reserve st r ∧
  r.state.band.reserve = reserve ∧ (r.state.band.violated ⇒ reserve ≠ 0)
Proof
  strip_tac >> qpat_x_assum `r = eval_stmt _ _ _ _ _` SUBST_ALL_TAC >>
  `wf_core_function_ids env` by fs[core_safety_environment_def] >>
  `core_heap_header st` by fs[core_flow_state_typed_def,core_heap_typed_def] >>
  PURE_REWRITE_TAC [GSYM core_execution_context_preserved_def] >>
  Cases_on `stmt` >> fs[]
  >- (irule leaf_define_context >> simp[] >> metis_tac[])
  >- (irule leaf_capture_context >> simp[] >> metis_tac[])
  >- (irule leaf_capture_context >> simp[] >> metis_tac[])
  >- (irule leaf_capture_context >> simp[] >> metis_tac[])
  >- (irule leaf_write_context >> simp[] >> metis_tac[])
  >- (irule leaf_write_context >> simp[] >> metis_tac[])
  >- (irule leaf_write_context >> simp[] >> metis_tac[])
  >- (irule leaf_copy_contents_context >> simp[] >> metis_tac[])
  >- fs[core_flow_check_leaf_def]
  >- fs[core_flow_check_leaf_def]
  >- (irule leaf_terminal_context >> simp[])
  >- (irule leaf_terminal_context >> simp[])
  >- (irule leaf_terminal_context >> simp[])
  >- (irule leaf_revert_context >> simp[])
  >- (irule leaf_revert_error_context >> simp[])
  >- (irule leaf_terminal_context >> simp[])
  >- (irule leaf_emit_context >> simp[] >> metis_tac[]) >>
  fs[core_flow_check_leaf_def]
QED
