Theory solidityImmutableMemorySafety
Ancestors
  solidityMemory solidityMemorySafety solidityState

Definition memory_preserves_immutable_words_def:
  memory_preserves_immutable_words (old : source_state) (next : source_state) ⇔
    next.band.base = old.band.base ∧ next.immutables = old.immutables ∧
    ∀a. 128 ≤ a ∧ a + 32 ≤ old.band.base ⇒
      FST (memory_load a next) = FST (memory_load a old)
End

Theorem memory_preserves_immutable_words_refl[simp]:
  memory_preserves_immutable_words st st
Proof
  simp[memory_preserves_immutable_words_def]
QED

Theorem memory_preserves_immutable_words_trans:
  memory_preserves_immutable_words st mid ∧ memory_preserves_immutable_words mid next ⇒
  memory_preserves_immutable_words st next
Proof
  rw[memory_preserves_immutable_words_def] >> fs[]
QED

Theorem memory_touch_preserves_immutable_words[simp]:
  memory_preserves_immutable_words st (memory_touch p n st)
Proof
  simp[memory_preserves_immutable_words_def, memory_touch_def, memory_load_def,
       memory_read_def, pairTheory.ELIM_UNCURRY] >>
  IF_CASES_TAC >> simp[]
QED

Theorem memory_write_preserves_immutable_words:
  st.band.base < 2 ** 256 ∧
  (p MOD 2 ** 256 + LENGTH bytes ≤ 128 ∨ st.band.base ≤ p MOD 2 ** 256) ⇒
  memory_preserves_immutable_words st (memory_write p bytes st)
Proof
  strip_tac >>
  ‘(memory_write p bytes st).immutables = st.immutables’ by
    simp[memory_write_def, memory_touch_def] >>
  simp[memory_preserves_immutable_words_def, memory_write_band_fields] >>
  rpt gen_tac >> strip_tac >>
  ‘a < 2 ** 256’ by decide_tac >>
  simp[memory_load_def, pairTheory.ELIM_UNCURRY] >>
  AP_TERM_TAC >> irule memory_read_write_disjoint >>
  fs[arithmeticTheory.LESS_MOD] >> decide_tac
QED

Theorem memory_store_preserves_immutable_words:
  st.band.base < 2 ** 256 ∧
  (p MOD 2 ** 256 + 32 ≤ 128 ∨ st.band.base ≤ p MOD 2 ** 256) ⇒
  memory_preserves_immutable_words st (memory_store p value st)
Proof
  simp[memory_store_def] >>
  strip_tac >> irule memory_write_preserves_immutable_words >>
  simp[solidityScalarTheory.num_to_bytes_length]
QED

Theorem memory_prefix_preserves_immutable_words:
  core_heap_header old ∧ memory_preserves_heap_prefix old next ∧
  next.immutables = old.immutables ⇒ memory_preserves_immutable_words old next
Proof
  rw[memory_preserves_immutable_words_def, memory_preserves_heap_prefix_def] >>
  simp[memory_load_def, pairTheory.ELIM_UNCURRY] >>
  AP_TERM_TAC >> first_x_assum irule >>
  fs[core_heap_header_def] >> decide_tac
QED

Theorem allocate_memory_preserves_immutable_words:
  core_heap_header st ∧ allocate_memory bytes st = INL (p,next) ⇒
  memory_preserves_immutable_words st next
Proof
  strip_tac >>
  ‘st.band.base < 2 ** 256’ by (fs[core_heap_header_def] >> decide_tac) >>
  qabbrev_tac ‘touched = SND (memory_load 64 st)’ >>
  ‘∀word. memory_preserves_immutable_words st (memory_store 64 word touched)’ by
    (gen_tac >> irule memory_preserves_immutable_words_trans >> qexists_tac ‘touched’ >>
     simp[Abbr ‘touched’, memory_load_def, memory_read_def, pairTheory.ELIM_UNCURRY] >>
     irule memory_store_preserves_immutable_words >>
     simp[memory_touch_def] >>
     IF_CASES_TAC >> fs[]) >>
  qpat_x_assum ‘allocate_memory _ _ = _’ mp_tac >>
  simp[allocate_memory_def, finalize_allocation_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  IF_CASES_TAC >> rw[] >> first_x_assum irule
QED

Theorem memory_word_write_preserves_immutable_words:
  core_heap_header st ∧ st.band.base ≤ p ∧ p < 2 ** 256 ∧
  write_memory_word env ty p value st = INL next ⇒
  memory_preserves_immutable_words st next
Proof
  simp[write_memory_word_def, AllCaseEqs()] >> rw[] >>
  irule memory_store_preserves_immutable_words >>
  simp[arithmeticTheory.LESS_MOD] >> fs[core_heap_header_def] >> decide_tac
QED

Theorem memory_slot_write_preserves_immutable_words:
  core_heap_typed env heap st ∧ FLOOKUP heap.allocations (p,ty) = SOME length ∧
  core_heap_slot_type env ty length i = SOME item ∧
  write_memory_word env item (core_heap_slot_address p ty i) value st = INL next ⇒
  memory_preserves_immutable_words st next
Proof
  rpt strip_tac >>
  ‘core_heap_header st’ by fs[core_heap_typed_def] >>
  ‘core_heap_allocation_typed env heap st p ty length’ by fs[core_heap_typed_def] >>
  drule core_heap_slot_span >> disch_then (qspec_then ‘p’ strip_assume_tac) >>
  irule memory_word_write_preserves_immutable_words >> simp[] >>
  qexistsl_tac [‘env’,‘core_heap_slot_address p ty i’,‘item’,‘value’] >> simp[] >>
  qpat_x_assum ‘core_heap_allocation_typed _ _ _ _ _ _’ mp_tac >>
  simp[core_heap_allocation_typed_def] >> strip_tac >>
  fs[core_heap_header_def] >> decide_tac
QED
