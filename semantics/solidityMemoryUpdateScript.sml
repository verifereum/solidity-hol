Theory solidityMemoryUpdate
Ancestors
  solidityMemorySafety solidityCoreWf solidityMemory solidityStorage yulEvaluator

Theorem core_heap_ready_address:
  core_heap_typed env heap st ∧ core_heap_reference_ready env heap p ty ⇒ p < 2 ** 64
Proof
  rw[core_heap_reference_ready_def] >> simp[] >>
  drule_all core_heap_lookup_allocation >> strip_tac >>
  fs[core_heap_allocation_typed_def, core_heap_typed_def, core_heap_header_def] >> decide_tac
QED

Triviality core_heap_slot_spacing:
  core_heap_slot_address p ty i = core_heap_slot_address p ty j ⇒ i = j
Proof
  rw[core_heap_slot_address_def] >> decide_tac
QED

Triviality core_heap_distinct_slots:
  i ≠ j ⇒
  core_heap_slot_address p ty i + 32 ≤ core_heap_slot_address p ty j ∨
  core_heap_slot_address p ty j + 32 ≤ core_heap_slot_address p ty i
Proof
  simp[core_heap_slot_address_def] >> decide_tac
QED

Triviality core_heap_header_before_slot:
  ty = ArrayT element NONE ⇒ p + 32 ≤ core_heap_slot_address p ty i
Proof
  simp[core_heap_slot_address_def]
QED

Triviality core_heap_header_span:
  ty = BytesT ∨ (∃element. ty = ArrayT element NONE) ⇒ 32 ≤ core_heap_extent ty length
Proof
  rw[core_heap_extent_def, byte_sequence_type_def] >> simp[]
QED

Triviality core_heap_slot_object_type:
  core_heap_slot_type env ty length i = SOME item ⇒
  ty ≠ BytesT ∧ ty ≠ StringT
Proof
  strip_tac >> Cases_on `ty` >> gvs[core_heap_slot_type_def]
QED

Triviality memory_load_store_word_disjoint:
  a < 2 ** 256 ∧ b < 2 ** 256 ∧ (a + 32 ≤ b ∨ b + 32 ≤ a) ⇒
  FST (memory_load b (memory_store a w st)) = FST (memory_load b st)
Proof
  strip_tac >> irule memory_load_store_disjoint >> simp[arithmeticTheory.LESS_MOD]
QED

Triviality memory_store_preserves_band:
  a < 2 ** 256 ∧ st.band.base + st.band.reserve ≤ a ⇒ (memory_store a w st).band = st.band
Proof
  rw[memory_store_def, memory_write_def, memory_touch_def, arithmeticTheory.LESS_MOD,
     band_overlaps_def] >> decide_tac
QED

Triviality memory_store_size_monotone:
  st.memory_size ≤ (memory_store a w st).memory_size
Proof
  simp[memory_store_def, memory_write_def, memory_touch_def, touched_size_def]
QED

Triviality memory_store_heap_header:
  core_heap_header st ∧ 128 ≤ a ∧ a < 2 ** 256 ⇒ core_heap_header (memory_store a w st)
Proof
  strip_tac >> simp[memory_store_def] >>
  irule memory_write_heap_header >> simp[arithmeticTheory.LESS_MOD]
QED

Triviality core_heap_allocation_words_disjoint:
  core_heap_typed env heap st ∧
  FLOOKUP heap.allocations (p,ty) = SOME length ∧
  FLOOKUP heap.allocations (q,qty) = SOME qlen ∧ (p,ty) ≠ (q,qty) ∧
  p ≤ a ∧ a + 32 ≤ p + core_heap_extent ty length ∧
  q ≤ b ∧ b + 32 ≤ q + core_heap_extent qty qlen ⇒
  a + 32 ≤ b ∨ b + 32 ≤ a
Proof
  strip_tac >>
  `core_heap_extent ty length = 0 ∨ core_heap_extent qty qlen = 0 ∨
   p + core_heap_extent ty length ≤ q ∨ q + core_heap_extent qty qlen ≤ p` by
    fs[core_heap_typed_def] >> decide_tac
QED

Triviality core_heap_load_header_after_store:
  core_heap_typed env heap st ∧
  FLOOKUP heap.allocations (p,ty) = SOME length ∧
  core_heap_slot_type env ty length i = SOME item ∧
  FLOOKUP heap.allocations (q,qty) = SOME qlen ∧
  (qty = BytesT ∨ ∃elem. qty = ArrayT elem NONE) ⇒
  FST (memory_load q (memory_store (core_heap_slot_address p ty i) w st)) = FST (memory_load q st)
Proof
  rpt (disch_then (CONJUNCTS_THEN2 ASSUME_TAC mp_tac)) >> disch_tac >>
  qabbrev_tac `a = core_heap_slot_address p ty i` >>
  `p ≤ a ∧ a + 32 ≤ p + core_heap_extent ty length` by
    (drule core_heap_slot_span >> disch_then (qspec_then `p` mp_tac) >> simp[Abbr `a`]) >>
  `core_heap_allocation_typed env heap st p ty length ∧ core_heap_allocation_typed env heap st q qty qlen`
    by simp[core_heap_lookup_allocation] >>
  `a < 2 ** 256 ∧ q < 2 ** 256` by
    (fs[core_heap_allocation_typed_def, core_heap_typed_def, core_heap_header_def] >> decide_tac) >>
  irule memory_load_store_word_disjoint >> simp[] >>
  Cases_on `(p,ty) = (q,qty)`
  >- (imp_res_tac core_heap_slot_object_type >>
      fs[] >> metis_tac[core_heap_header_before_slot]) >>
  `32 ≤ core_heap_extent qty qlen` by (irule core_heap_header_span >> first_assum ACCEPT_TAC) >>
  `q ≤ q ∧ q + 32 ≤ q + core_heap_extent qty qlen` by decide_tac >>
  drule_all core_heap_allocation_words_disjoint >> simp[]
QED

Triviality core_heap_read_other_slot_after_store:
  core_heap_typed env heap st ∧
  FLOOKUP heap.allocations (p,ty) = SOME length ∧
  core_heap_slot_type env ty length i = SOME item ∧
  FLOOKUP heap.allocations (q,qty) = SOME qlen ∧
  core_heap_slot_type env qty qlen j = SOME other_item ∧
  core_heap_slot_address p ty i ≠ core_heap_slot_address q qty j ⇒
  FST (read_memory_word env other_item (core_heap_slot_address q qty j)
         (memory_store (core_heap_slot_address p ty i) w st)) =
  FST (read_memory_word env other_item (core_heap_slot_address q qty j) st)
Proof
  strip_tac >>
  qabbrev_tac `a = core_heap_slot_address p ty i` >>
  qabbrev_tac `b = core_heap_slot_address q qty j` >>
  `p ≤ a ∧ a + 32 ≤ p + core_heap_extent ty length` by
    (simp_tac bool_ss [Abbr `a`] >> irule core_heap_slot_span >> metis_tac[]) >>
  `q ≤ b ∧ b + 32 ≤ q + core_heap_extent qty qlen` by
    (simp_tac bool_ss [Abbr `b`] >> irule core_heap_slot_span >> metis_tac[]) >>
  `core_heap_allocation_typed env heap st p ty length ∧ core_heap_allocation_typed env heap st q qty qlen`
    by simp[core_heap_lookup_allocation] >>
  `a < 2 ** 256 ∧ b < 2 ** 256` by
    (fs[core_heap_allocation_typed_def, core_heap_typed_def, core_heap_header_def] >> decide_tac) >>
  `a + 32 ≤ b ∨ b + 32 ≤ a` by
    (Cases_on `(p,ty) = (q,qty)`
     >- (gvs[Abbr `a`, Abbr `b`] >> metis_tac[core_heap_distinct_slots]) >>
     drule_all core_heap_allocation_words_disjoint >> simp[]) >>
  `FST (memory_load b (memory_store a w st)) = FST (memory_load b st)` by
    (irule memory_load_store_word_disjoint >> simp[]) >>
  simp[read_memory_word_def, LET_THM, pairTheory.ELIM_UNCURRY]
QED

Triviality core_heap_alias_slot_type:
  core_heap_typed env heap st ∧
  FLOOKUP heap.allocations (p,ty) = SOME length ∧
  core_heap_slot_type env ty length i = SOME item ∧
  FLOOKUP heap.allocations (q,qty) = SOME qlen ∧
  core_heap_slot_type env qty qlen j = SOME other_item ∧
  core_heap_slot_address p ty i = core_heap_slot_address q qty j ⇒
  item = other_item
Proof
  strip_tac >>
  `p ≤ core_heap_slot_address p ty i ∧
   core_heap_slot_address p ty i + 32 ≤ p + core_heap_extent ty length` by
    (irule core_heap_slot_span >> metis_tac[]) >>
  `q ≤ core_heap_slot_address q qty j ∧
   core_heap_slot_address q qty j + 32 ≤ q + core_heap_extent qty qlen` by
    (irule core_heap_slot_span >> metis_tac[]) >>
  Cases_on `(p,ty) = (q,qty)`
  >- (gvs[] >> imp_res_tac core_heap_slot_spacing >> gvs[]) >>
  drule_all core_heap_allocation_words_disjoint >> simp[]
QED

Theorem core_heap_store_word:
  core_heap_typed env heap st ∧ FLOOKUP heap.allocations (p,ty) = SOME length ∧
  core_heap_slot_type env ty length i = SOME item ∧ w < 2 ** 256 ∧
  (∃v. word_value env item w = INL v ∧
    case v of
      ScalarValue s => scalar_has_type env item s
    | ReferenceValue (MemoryReference q qty) => qty = item ∧ core_heap_reference_ready env heap q item
    | _ => F) ⇒
  core_heap_typed env
    (heap with initialized_words := core_heap_slot_address p ty i INSERT heap.initialized_words)
    (memory_store (core_heap_slot_address p ty i) w st)
Proof
  strip_tac >>
  qabbrev_tac `a = core_heap_slot_address p ty i` >>
  qabbrev_tac `next = memory_store a w st` >>
  qabbrev_tac `updated = heap with initialized_words := a INSERT heap.initialized_words` >>
  `core_heap_header st ∧ core_heap_allocation_typed env heap st p ty length` by
    fs[core_heap_typed_def] >>
  `p ≤ a ∧ a + 32 ≤ p + core_heap_extent ty length` by
    (simp_tac bool_ss [Abbr `a`] >> irule core_heap_slot_span >> metis_tac[]) >>
  `st.band.base + st.band.reserve ≤ a ∧ 128 ≤ a ∧ a < 2 ** 256` by
    (fs[core_heap_header_def, core_heap_allocation_typed_def] >> decide_tac) >>
  `core_heap_header next ∧ next.band = st.band ∧ st.memory_size ≤ next.memory_size` by
    simp[Abbr `next`, memory_store_heap_header, memory_store_preserves_band, memory_store_size_monotone] >>
  `FST (memory_load 64 next) = FST (memory_load 64 st)` by
    (simp_tac bool_ss [Abbr `next`] >> irule memory_load_store_word_disjoint >> simp[] >> decide_tac) >>
  `core_heap_typing_extends heap updated` by
    simp[core_heap_typing_extends_def, Abbr `updated`, pred_setTheory.SUBSET_DEF] >>
  `core_heap_word_typed env updated item a next` by
    (irule core_heap_word_extends >> qexists_tac `heap` >> simp[] >>
     simp[core_heap_word_typed_def, Abbr `next`, read_memory_word_def, LET_THM, pairTheory.ELIM_UNCURRY,
          memory_store_load] >> qexists_tac `v` >> simp[]) >>
  `∀q qty qlen. FLOOKUP heap.allocations (q,qty) = SOME qlen ⇒
    core_heap_allocation_typed env updated next q qty qlen` by
    (rpt strip_tac >>
     `core_heap_allocation_typed env heap st q qty qlen` by simp[core_heap_lookup_allocation] >>
     `qty = BytesT ∨ (∃elem. qty = ArrayT elem NONE) ⇒ FST (memory_load q next) = FST (memory_load q st)` by
       (strip_tac >> simp_tac bool_ss [Abbr `next`, Abbr `a`] >>
        irule core_heap_load_header_after_store >> metis_tac[]) >>
     fs[core_heap_allocation_typed_def] >> conj_tac
     >- (Cases_on `qty` >> gvs[] >>
         rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> decide_tac) >>
     rpt strip_tac >>
     rename1 `core_heap_slot_type env qty qlen j = SOME other_item` >>
     qabbrev_tac `b = core_heap_slot_address q qty j` >>
     Cases_on `a = b`
     >- (`item = other_item` by (irule core_heap_alias_slot_type >> metis_tac[markerTheory.Abbrev_def]) >> gvs[]) >>
     `b ∈ heap.initialized_words` by fs[Abbr `updated`] >>
     `core_heap_word_typed env updated other_item b st` by
       (irule core_heap_word_extends >> qexists_tac `heap` >> simp[Abbr `b`]) >>
     `FST (read_memory_word env other_item b next) = FST (read_memory_word env other_item b st)` by
       (simp_tac bool_ss [Abbr `next`, Abbr `a`, Abbr `b`] >>
        irule core_heap_read_other_slot_after_store >> metis_tac[markerTheory.Abbrev_def]) >>
     fs[core_heap_word_typed_def]) >>
  fs[core_heap_typed_def, Abbr `updated`] >> metis_tac[markerTheory.Abbrev_def]
QED

Theorem core_heap_read_initialized:
  core_heap_typed env heap st ∧ FLOOKUP heap.allocations (p,ty) = SOME length ∧
  core_heap_slot_type env ty length i = SOME item ∧
  core_heap_slot_address p ty i ∈ heap.initialized_words ⇒
  core_heap_word_typed env heap item (core_heap_slot_address p ty i) st
Proof
  strip_tac >> drule_all core_heap_lookup_allocation >> rw[core_heap_allocation_typed_def]
QED

Theorem core_heap_write_memory_word:
  wf_core_environment env ∧ wf_core_function_ids env ∧ core_heap_typed env heap st ∧
  FLOOKUP heap.allocations (p,ty) = SOME length ∧ core_heap_slot_type env ty length i = SOME item ∧
  ((∃s. v = ScalarValue s ∧ core_scalar_type env item ∧ scalar_has_type env item s ∧
        (∀f. s = InternalFunctionValue (INL f) ⇒ IS_SOME (ALOOKUP env.function_ids f))) ∨
   (∃q. v = ReferenceValue (MemoryReference q item) ∧ memory_object_type item ∧
        core_heap_reference_ready env heap q item)) ⇒
  ∃next. write_memory_word env item (core_heap_slot_address p ty i) v st = INL next ∧
    next.band = st.band ∧
    core_heap_typed env
      (heap with initialized_words := core_heap_slot_address p ty i INSERT heap.initialized_words) next
Proof
  rpt (disch_then (CONJUNCTS_THEN2 ASSUME_TAC mp_tac)) >> disch_tac >>
  `∃w. memory_word env item v = SOME w ∧ w < 2 ** 256 ∧ word_value env item w = INL v` by
    (qpat_x_assum `(∃s. _) ∨ _` strip_assume_tac >> gvs[]
     >- (drule_all scalar_memory_word_roundtrip >> simp[]) >>
     `q < 2 ** 64` by metis_tac[core_heap_ready_address] >>
     fs[memory_reference_word_roundtrip] >> decide_tac) >>
  qabbrev_tac `a = core_heap_slot_address p ty i` >>
  qexists_tac `memory_store a w st` >> simp[write_memory_word_def] >> conj_tac
  >- (irule memory_store_preserves_band >>
      `core_heap_allocation_typed env heap st p ty length` by simp[core_heap_lookup_allocation] >>
      `p ≤ a ∧ a + 32 ≤ p + core_heap_extent ty length` by
        (simp_tac bool_ss [Abbr `a`] >> irule core_heap_slot_span >> metis_tac[]) >>
      fs[core_heap_header_def, core_heap_typed_def, core_heap_allocation_typed_def] >> decide_tac) >>
  simp_tac bool_ss [Abbr `a`] >> irule core_heap_store_word >>
  simp[] >> qpat_x_assum `(∃s. _) ∨ _` strip_assume_tac >> gvs[]
QED
