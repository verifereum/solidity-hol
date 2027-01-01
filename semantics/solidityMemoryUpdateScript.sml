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
  a + 32 < 2 ** 64 ∧ st.band.base + st.band.reserve ≤ a ⇒
  (memory_store a w st).band = st.band
Proof
  ‘a + 32 < 2 ** 64 ⇒ a < 2 ** 256’ by (simp[] >> decide_tac) >>
  rw[memory_store_def, memory_write_def, memory_touch_def, arithmeticTheory.LESS_MOD,
     band_overlaps_def, yul_memory_in_bounds_def, solidityScalarTheory.num_to_bytes_length] >>
  decide_tac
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
  `st.band.base + st.band.reserve ≤ a ∧ 128 ≤ a ∧ a + 32 < 2 ** 64 ∧ a < 2 ** 256` by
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

Theorem memory_touch_heap_typed:
  core_heap_typed env heap st ⇒ core_heap_typed env heap (memory_touch a n st)
Proof
  strip_tac >> irule core_heap_preserved_by_prefix >> conj_tac
  >- (`core_heap_header st` by fs[core_heap_typed_def] >>
      fs[core_heap_header_def, memory_touch_def, memory_load_def, memory_read_def] >>
      rw[] >> fs[]) >>
  qexists_tac `st` >> simp[memory_preserves_heap_prefix_def, memory_touch_def,
     memory_load_def, memory_read_def, touched_size_def] >> rw[]
QED

Theorem memory_touch_outside_band:
  a < 2 ** 256 ∧ yul_memory_in_bounds a n ∧
  (a + n ≤ st.band.base ∨ st.band.base + st.band.reserve ≤ a ∨ n = 0) ⇒
  (memory_touch a n st).band = st.band
Proof
  rw[memory_touch_def, band_overlaps_def, arithmeticTheory.LESS_MOD] >> decide_tac
QED

Theorem core_heap_slot_read:
  core_heap_typed env heap st ∧ FLOOKUP heap.allocations (p,ty) = SOME length ∧
  core_heap_slot_type env ty length i = SOME item ∧
  core_heap_slot_address p ty i ∈ heap.initialized_words ⇒
  ∃v next. read_memory_word env item (core_heap_slot_address p ty i) st = (INL v,next) ∧
    core_heap_typed env heap next ∧ next.band = st.band ∧
    (case v of
       ScalarValue s => scalar_has_type env item s
     | ReferenceValue (MemoryReference q rty) =>
         rty = item ∧ core_heap_reference_ready env heap q item
     | _ => F)
Proof
  strip_tac >> drule_all core_heap_read_initialized >>
  rw[core_heap_word_typed_def] >>
  qabbrev_tac `a = core_heap_slot_address p ty i` >>
  `SND (read_memory_word env item a st) = memory_touch a 32 st` by
    simp[read_memory_word_def, memory_load_def, memory_read_def] >>
  `read_memory_word env item a st = (INL v, memory_touch a 32 st)` by
    metis_tac[pairTheory.PAIR] >>
  simp[memory_touch_heap_typed] >>
  irule memory_touch_outside_band >>
  drule_all core_heap_lookup_allocation >> strip_tac >>
  `p ≤ a ∧ a + 32 ≤ p + core_heap_extent ty length` by
    metis_tac[markerTheory.Abbrev_def, core_heap_slot_span] >>
  fs[core_heap_header_def, core_heap_typed_def, core_heap_allocation_typed_def,
     yul_memory_in_bounds_def] >> decide_tac
QED

Theorem core_heap_array_length:
  core_heap_typed env heap st ∧ core_heap_reference_ready env heap p (ArrayT elem len) ⇒
  ∃n next. memory_length (ArrayT elem len) p st = (n,next) ∧
    core_heap_typed env heap next ∧ next.band = st.band ∧
    (n = 0 ∨ FLOOKUP heap.allocations (p,ArrayT elem len) = SOME n)
Proof
  rw[core_heap_reference_ready_def, byte_sequence_type_def, memory_allocation_type_def]
  >- (`core_heap_header st` by fs[core_heap_typed_def] >>
      fs[core_heap_header_def, memory_length_def, memory_load_def, memory_read_def,
         memory_touch_heap_typed] >>
      irule memory_touch_outside_band >> simp[yul_memory_in_bounds_def]) >>
  drule_all core_heap_lookup_allocation >> strip_tac >> Cases_on `len` >>
  fs[core_heap_allocation_typed_def, memory_length_def, memory_load_def, memory_read_def,
     memory_touch_heap_typed] >>
  irule memory_touch_outside_band >>
  fs[core_heap_typed_def, core_heap_header_def, core_heap_extent_def, byte_sequence_type_def,
     memory_load_def, memory_read_def, yul_memory_in_bounds_def] >> decide_tac
QED

Theorem core_heap_memory_bytes:
  core_heap_typed env heap st ∧ byte_sequence_type ty ∧
  core_heap_reference_ready env heap p ty ⇒
  ∃bs next. memory_bytes p st = (bs,next) ∧
    core_heap_typed env heap next ∧ next.band = st.band
Proof
  strip_tac >>
  `p = 96 ∨ ∃length. FLOOKUP heap.allocations (p,BytesT) = SOME length` by
    (fs[core_heap_reference_ready_def, memory_allocation_type_def] >> metis_tac[]) >>
  pop_assum strip_assume_tac
  >- (`core_heap_header st` by fs[core_heap_typed_def] >>
      gvs[core_heap_header_def, memory_bytes_def, memory_load_def, memory_read_def,
          memory_touch_heap_typed, yul_mem_read_def] >>
      `((memory_touch 96 32 st).band = st.band)` by
        (irule memory_touch_outside_band >> simp[yul_memory_in_bounds_def]) >>
      simp[Once memory_touch_def, band_overlaps_def, yul_memory_in_bounds_def]) >>
  drule_all core_heap_lookup_allocation >> strip_tac >>
  `p < 2 ** 256 ∧ p + 32 < 2 ** 256 ∧
   p + 32 + length < 2 ** 64 ∧ st.band.base + st.band.reserve ≤ p` by
    (fs[core_heap_allocation_typed_def, core_heap_typed_def, core_heap_header_def,
        core_heap_extent_def, byte_sequence_type_def] >> decide_tac) >>
  `((memory_touch p 32 st).band = st.band)` by (irule memory_touch_outside_band >> gvs[yul_memory_in_bounds_def] >> decide_tac) >>
  `((memory_touch (p + 32) length (memory_touch p 32 st)).band = st.band)` by
    (pop_assum (fn th => ONCE_REWRITE_TAC[SYM th] >> ASSUME_TAC th) >>
     irule memory_touch_outside_band >> gvs[yul_memory_in_bounds_def]) >>
  `(memory_touch p 32 st).memory = st.memory` by simp[memory_touch_def] >>
  `FST (memory_load p st) = length` by fs[core_heap_allocation_typed_def] >>
  `p MOD 2 ** 256 = p` by simp[arithmeticTheory.LESS_MOD] >>
  fs[memory_bytes_def, memory_load_def, memory_read_def, memory_touch_heap_typed]
QED

Theorem core_heap_struct_field:
  core_heap_typed env heap st ∧ FLOOKUP heap.allocations (p,StructT id) = SOME length ∧
  lookup_struct env id = SOME fields ∧ ALOOKUP fields f = SOME item ⇒
  ∃i. i < LENGTH fields ∧ EL i fields = (f,item) ∧
    core_heap_slot_type env (StructT id) length i = SOME item ∧
    memory_struct_field env id p f = INL (core_heap_slot_address p (StructT id) i,item)
Proof
  strip_tac >> drule_all core_heap_lookup_allocation >>
  simp[core_heap_allocation_typed_def] >> strip_tac >>
  drule field_position_lookup >> strip_tac >> qexists_tac `i` >>
  simp[core_heap_slot_type_def, core_heap_slot_address_def, memory_struct_field_def,
       listTheory.oEL_THM]
QED

Triviality core_heap_slot_word_address:
  core_heap_typed env heap st ∧ FLOOKUP heap.allocations (p,ty) = SOME length ∧
  core_heap_slot_type env ty length j = SOME item ⇒
  core_heap_slot_address p ty j < 2 ** 256
Proof
  strip_tac >> drule_all core_heap_lookup_allocation >> strip_tac >>
  drule core_heap_slot_span >> disch_then (qspec_then `p` strip_assume_tac) >>
  fs[core_heap_header_def, core_heap_typed_def, core_heap_allocation_typed_def] >>
  decide_tac
QED

Theorem core_heap_allocated_array_element:
  core_heap_typed env heap st ∧ FLOOKUP heap.allocations (p,ArrayT item len) = SOME length ⇒
  case memory_array_element (ArrayT item len) p i st of
    INR c => c = PanicCompletion 50 ∨ c = band_fail st (PanicCompletion 50)
  | INL (q,ty,next) =>
      ty = item ∧ q = core_heap_slot_address p (ArrayT item len) (Num i) ∧
      core_heap_slot_type env (ArrayT item len) length (Num i) = SOME item ∧
      core_heap_typed env heap next ∧ next.band = st.band ∧
      next.frame = st.frame ∧ next.scopes = st.scopes ∧ next.targets = st.targets
Proof
  strip_tac >> drule_all core_heap_lookup_allocation >> strip_tac >>
  `∃next. memory_length (ArrayT item len) p st = (length,next) ∧
    core_heap_typed env heap next ∧ next.band = st.band ∧
    next.frame = st.frame ∧ next.scopes = st.scopes ∧ next.targets = st.targets` by
    (Cases_on `len` >>
     fs[core_heap_allocation_typed_def, memory_length_def, memory_load_def, memory_read_def,
        memory_touch_heap_typed] >>
     conj_tac
     >- (irule memory_touch_outside_band >>
         fs[core_heap_typed_def, core_heap_header_def, memory_load_def, memory_read_def,
            core_heap_extent_def, byte_sequence_type_def, yul_memory_in_bounds_def] >>
         decide_tac) >>
     simp[memory_touch_def]) >>
  simp[memory_array_element_def] >> IF_CASES_TAC
  >- (Cases_on `len` >> simp[band_fail_def]) >>
  simp[] >>
  `Num i < length` by (Cases_on `i` >> fs[]) >>
  `core_heap_slot_type env (ArrayT item len) length (Num i) = SOME item` by
    simp[core_heap_slot_type_def] >>
  drule_all core_heap_slot_word_address >> strip_tac >>
  Cases_on `len` >> fs[memory_data_def, core_heap_slot_address_def, arithmeticTheory.LESS_MOD]
QED

Theorem memory_zero_slot_array_element:
  core_heap_header st ⇒
  memory_array_element (ArrayT item NONE) 96 i st = INR (band_fail st (PanicCompletion 50))
Proof
  strip_tac >>
  `(memory_touch 96 32 st).band = st.band` by
    (irule memory_touch_outside_band >> fs[core_heap_header_def, yul_memory_in_bounds_def]) >>
  fs[core_heap_header_def, memory_array_element_def, memory_length_def, memory_load_def,
     memory_read_def] >>
  `i < 0 ∨ 0 ≤ i` by intLib.COOPER_TAC >> simp[band_fail_def]
QED

Theorem core_heap_ready_array_element:
  core_heap_typed env heap st ∧ core_heap_reference_ready env heap p (ArrayT item len) ⇒
  case memory_array_element (ArrayT item len) p i st of
    INR c => c = PanicCompletion 50 ∨ c = band_fail st (PanicCompletion 50)
  | INL (q,ty,next) =>
      ty = item ∧ q ∈ heap.initialized_words ∧ core_heap_typed env heap next ∧
      next.band = st.band ∧ next.frame = st.frame ∧ next.scopes = st.scopes ∧
      next.targets = st.targets
Proof
  rw[core_heap_reference_ready_def, memory_allocation_type_def, byte_sequence_type_def]
  >- fs[core_heap_typed_def, memory_zero_slot_array_element] >>
  drule_all core_heap_allocated_array_element >> disch_then (qspec_then `i` mp_tac) >>
  Cases_on `memory_array_element (ArrayT item len) p i st` >> simp[] >>
  rename1 `memory_array_element _ _ _ _ = INL result` >> PairCases_on `result` >> simp[]
QED

Theorem core_heap_byte_element:
  core_heap_typed env heap st ∧ byte_sequence_type ty ∧
  core_heap_reference_ready env heap p ty ⇒
  case memory_byte_element p i st of
    INR c => c = band_fail st (PanicCompletion 50)
  | INL (q,next) =>
      (∃n. FLOOKUP heap.allocations (p,BytesT) = SOME n ∧ p + 32 ≤ q ∧ q < p + 32 + n) ∧
      core_heap_typed env heap next ∧ next.band = st.band ∧ next.frame = st.frame ∧
      next.scopes = st.scopes ∧ next.targets = st.targets
Proof
  strip_tac >>
  `p = 96 ∨ ∃n. FLOOKUP heap.allocations (p,BytesT) = SOME n` by
    (fs[core_heap_reference_ready_def, memory_allocation_type_def] >> metis_tac[]) >>
  pop_assum strip_assume_tac
  >- (`core_heap_header st` by fs[core_heap_typed_def] >>
      `(memory_touch 96 32 st).band = st.band` by
        (irule memory_touch_outside_band >> fs[core_heap_header_def, yul_memory_in_bounds_def]) >>
      fs[core_heap_header_def, memory_byte_element_def, memory_load_def, memory_read_def] >>
      `i < 0 ∨ 0 ≤ i` by intLib.COOPER_TAC >> simp[band_fail_def]) >>
  drule_all core_heap_lookup_allocation >> strip_tac >>
  `p + core_heap_extent BytesT n < 2 ** 64 ∧
    st.band.base + st.band.reserve ≤ p ∧ FST (memory_load p st) = n` by
    (fs[core_heap_allocation_typed_def, core_heap_typed_def, core_heap_header_def] >>
     decide_tac) >>
  `p < 2 ** 64` by metis_tac[core_heap_ready_address] >>
  `(memory_touch p 32 st).band = st.band` by
    (irule memory_touch_outside_band >> fs[core_heap_extent_def, byte_sequence_type_def,
         yul_memory_in_bounds_def] >> decide_tac) >>
  simp[memory_byte_element_def, memory_load_def, memory_read_def] >>
  fs[memory_load_def, memory_read_def] >> IF_CASES_TAC
  >- simp[band_fail_def] >>
  `Num i < n` by (Cases_on `i` >> fs[]) >>
  `n ≤ (n + 31) DIV 32 * 32` by
    (mp_tac (Q.SPEC `32` arithmeticTheory.DIVISION) >> simp[] >>
     disch_then (qspec_then `n + 31` assume_tac) >>
     `(n + 31) MOD 32 < 32` by simp[] >> decide_tac) >>
  `p + (Num i + 32) < 2 ** 256` by
    (fs[core_heap_extent_def, byte_sequence_type_def] >> decide_tac) >>
  fs[arithmeticTheory.LESS_MOD, memory_touch_heap_typed] >>
  simp[memory_touch_def] >> decide_tac
QED

Theorem core_heap_write_byte:
  core_heap_typed env heap st ∧ FLOOKUP heap.allocations (p,BytesT) = SOME length ∧
  p + 32 ≤ a ∧ a < p + 32 + length ⇒
  core_heap_typed env heap (memory_write a [b] st) ∧
  (memory_write a [b] st).band = st.band
Proof
  strip_tac >> drule_all core_heap_lookup_allocation >> strip_tac >>
  ‘core_heap_header st’ by fs[core_heap_typed_def] >>
  ‘p + 32 + length ≤ p + core_heap_extent BytesT length’ by
    (simp[core_heap_extent_def, byte_sequence_type_def] >>
     mp_tac (Q.SPEC ‘32’ arithmeticTheory.DIVISION) >> simp[] >>
     disch_then (qspec_then ‘length + 31’ assume_tac) >>
     ‘(length + 31) MOD 32 < 32’ by simp[] >> decide_tac) >>
  ‘st.band.base + st.band.reserve ≤ p ∧ p + core_heap_extent BytesT length < 2 ** 64’ by
    (fs[core_heap_allocation_typed_def, core_heap_header_def] >> decide_tac) >>
  ‘128 ≤ a ∧ a < 2 ** 256’ by (fs[core_heap_header_def] >> decide_tac) >>
  ‘(memory_write a [b] st).band = st.band’ by
    (simp[memory_write_def] >> irule memory_touch_outside_band >> gvs[yul_memory_in_bounds_def] >> decide_tac) >>
  simp[] >>
  ‘∀q. q < 2 ** 256 ∧ (q + 32 ≤ a ∨ a < q) ⇒
    FST (memory_load q (memory_write a [b] st)) = FST (memory_load q st)’ by
    (rpt strip_tac >> simp[memory_load_def, pairTheory.ELIM_UNCURRY] >>
     AP_TERM_TAC >> irule memory_read_write_disjoint >> simp[arithmeticTheory.LESS_MOD] >>
     decide_tac) >>
  ‘FST (memory_load 64 (memory_write a [b] st)) = FST (memory_load 64 st)’ by
    (first_x_assum irule >> simp[] >> decide_tac) >>
  simp[core_heap_typed_def, memory_write_heap_header, arithmeticTheory.LESS_MOD] >>
  reverse conj_tac
  >- fs[core_heap_typed_def] >>
  map_every Q.X_GEN_TAC [`q`,`ty`,`nslots`] >> strip_tac >>
  ‘core_heap_allocation_typed env heap st q ty nslots’ by
    metis_tac[core_heap_lookup_allocation] >>
  ‘q + core_heap_extent ty nslots < 2 ** 64’ by
    (fs[core_heap_allocation_typed_def, core_heap_header_def] >> decide_tac) >>
  ‘(q,ty) = (p,BytesT) ∨ q + core_heap_extent ty nslots ≤ a ∨
     a < q ∨ core_heap_extent ty nslots = 0’ by
    (Cases_on ‘q = p ∧ ty = BytesT’ >> gvs[] >>
     qpat_x_assum ‘core_heap_typed env heap st’ (strip_assume_tac o REWRITE_RULE[core_heap_typed_def]) >>
     qpat_x_assum ‘∀p ty length q other_ty other_length. _’
       (qspecl_then [`q`,`ty`,`nslots`,`p`,`BytesT`,`length`] mp_tac) >>
     gvs[DISJ_IMP_THM] >> decide_tac) >>
  ‘byte_sequence_type ty ∨ (∃e. ty = ArrayT e NONE) ⇒
    FST (memory_load q (memory_write a [b] st)) = FST (memory_load q st)’ by
    (strip_tac >> first_x_assum irule >> fs[core_heap_extent_def, byte_sequence_type_def] >>
     rpt strip_tac >> gvs[] >> decide_tac) >>
  ‘∀i item. core_heap_slot_type env ty nslots i = SOME item ⇒
    FST (memory_load (core_heap_slot_address q ty i) (memory_write a [b] st)) =
    FST (memory_load (core_heap_slot_address q ty i) st)’ by
    (rpt strip_tac >> drule core_heap_slot_span >> disch_then (qspec_then ‘q’ strip_assume_tac) >>
     drule core_heap_slot_object_type >> strip_tac >>
     first_x_assum irule >> gvs[] >> decide_tac) >>
  ‘st.memory_size ≤ (memory_write a [b] st).memory_size’ by
    simp[memory_write_def, memory_touch_def, touched_size_def] >>
  ‘∀i item. core_heap_slot_type env ty nslots i = SOME item ∧
    core_heap_slot_address q ty i ∈ heap.initialized_words ⇒
    core_heap_word_typed env heap item (core_heap_slot_address q ty i) (memory_write a [b] st)’ by
    (rpt strip_tac >>
     ‘FST (memory_load (core_heap_slot_address q ty i) (memory_write a [b] st)) =
      FST (memory_load (core_heap_slot_address q ty i) st)’ by metis_tac[] >>
     drule_all core_heap_read_initialized >>
     simp[core_heap_word_typed_def, read_memory_word_def, pairTheory.ELIM_UNCURRY]) >>
  ‘ty = BytesT ∨ (∃item len. ty = ArrayT item len) ∨ (∃id. ty = StructT id)’ by
    (qpat_x_assum ‘core_heap_allocation_typed env heap st q ty nslots’ mp_tac >>
     Cases_on ‘ty’ >> simp[core_heap_allocation_typed_def] >>
     rename1 ‘ArrayT _ len’ >> Cases_on ‘len’ >> simp[]) >>
  pop_assum strip_assume_tac >> gvs[core_heap_allocation_typed_def, byte_sequence_type_def] >>
  rename1 ‘ArrayT _ len’ >> Cases_on ‘len’ >> gvs[core_heap_allocation_typed_def, byte_sequence_type_def]
QED

Theorem core_heap_slot_store_band:
  core_heap_typed env heap st ∧ FLOOKUP heap.allocations (p,ty) = SOME length ∧
  core_heap_slot_type env ty length i = SOME item ⇒
  (memory_store (core_heap_slot_address p ty i) w st).band = st.band
Proof
  strip_tac >> irule memory_store_preserves_band >>
  drule_all core_heap_lookup_allocation >> strip_tac >>
  drule core_heap_slot_span >> disch_then (qspec_then `p` strip_assume_tac) >>
  fs[core_heap_header_def, core_heap_typed_def, core_heap_allocation_typed_def] >>
  decide_tac
QED

Definition core_heap_slot_value_def:
  core_heap_slot_value env heap item v ⇔
    (∃s. v = ScalarValue s ∧ is_value_type item ∧ valid_type_shape item ∧
         declared_type_ok env item ∧ scalar_has_type env item s ∧
         (∀f. s = InternalFunctionValue (INL f) ⇒ IS_SOME (ALOOKUP env.function_ids f))) ∨
    (∃q. v = ReferenceValue (MemoryReference q item) ∧ memory_object_type item ∧
         core_heap_reference_ready env heap q item)
End

Theorem core_heap_write_slot:
  wf_core_environment env ∧ wf_core_function_ids env ∧ core_heap_typed env heap st ∧
  FLOOKUP heap.allocations (p,ty) = SOME length ∧ core_heap_slot_type env ty length i = SOME item ∧
  core_heap_slot_value env heap item v ⇒
  ∃next. write_memory_word env item (core_heap_slot_address p ty i) v st = INL next ∧
    next.band = st.band ∧
    core_heap_typed env
      (heap with initialized_words := core_heap_slot_address p ty i INSERT heap.initialized_words) next
Proof
  rpt (disch_then (CONJUNCTS_THEN2 ASSUME_TAC mp_tac)) >> disch_tac >>
  qpat_x_assum `core_heap_slot_value _ _ _ _`
    (assume_tac o REWRITE_RULE[core_heap_slot_value_def]) >>
  `∃w. memory_word env item v = SOME w ∧ w < 2 ** 256 ∧ word_value env item w = INL v` by
    (qpat_x_assum `(∃s. _) ∨ _` strip_assume_tac >> gvs[]
     >- (drule_all memory_word_roundtrip >> simp[]) >>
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
  strip_tac >> irule core_heap_write_slot >>
  simp[core_heap_slot_value_def] >> fs[core_scalar_type_def] >> metis_tac[]
QED

Theorem core_heap_write_scratch:
  core_heap_typed env heap st ∧ LENGTH bs ≤ 64 ⇒
  core_heap_typed env heap (memory_write 0 bs st) ∧ (memory_write 0 bs st).band = st.band
Proof
  strip_tac >>
  ‘core_heap_header st’ by fs[core_heap_typed_def] >>
  ‘128 ≤ st.band.base’ by fs[core_heap_header_def] >>
  ‘(memory_write 0 bs st).band = st.band ∧ st.memory_size ≤ (memory_write 0 bs st).memory_size’ by
    (simp[memory_write_def, memory_touch_def, band_overlaps_def, yul_memory_in_bounds_def,
          touched_size_def] >> decide_tac) >>
  ‘core_heap_header (memory_write 0 bs st)’ by (irule memory_write_heap_header >> simp[]) >>
  ‘∀a n. 64 ≤ a ∧ a < 2 ** 256 ⇒ FST (memory_read a n (memory_write 0 bs st)) = FST (memory_read a n st)’ by
    (rpt strip_tac >> irule memory_read_write_disjoint >> simp[arithmeticTheory.LESS_MOD] >> decide_tac) >>
  ‘FST (memory_load 64 (memory_write 0 bs st)) = FST (memory_load 64 st)’ by
    simp[memory_load_def, pairTheory.ELIM_UNCURRY] >>
  ‘FST (memory_load 64 st) < 2 ** 64’ by fs[core_heap_header_def] >>
  ‘∀a n. 128 ≤ a ∧ a + n ≤ FST (memory_load 64 st) ⇒
         FST (memory_read a n (memory_write 0 bs st)) = FST (memory_read a n st)’ by
    (rpt strip_tac >> first_assum irule >> conj_tac
     >- (irule arithmeticTheory.LESS_TRANS >> qexists_tac ‘2 ** 64’ >> fs[] >> decide_tac) >>
     decide_tac) >>
  simp[] >> irule core_heap_preserved_by_prefix >> simp[] >>
  qexists_tac ‘st’ >> simp[memory_preserves_heap_prefix_def]
QED

Theorem memory_write_preserves_heap_prefix:
  core_heap_header old ∧ core_heap_header st ∧ memory_preserves_heap_prefix old st ∧
  FST (memory_load 64 old) ≤ a ∧ a < 2 ** 256 ⇒
  core_heap_header (memory_write a bs st) ∧
  FST (memory_load 64 (memory_write a bs st)) = FST (memory_load 64 st) ∧
  memory_preserves_heap_prefix old (memory_write a bs st)
Proof
  strip_tac >>
  `128 ≤ a ∧ st.band.base + st.band.reserve ≤ a` by
    (fs[core_heap_header_def, memory_preserves_heap_prefix_def] >> decide_tac) >>
  `core_heap_header (memory_write a bs st)` by
    (irule memory_write_heap_header >> simp[arithmeticTheory.LESS_MOD]) >>
  `∀p n. p + n ≤ a ⇒ FST (memory_read p n (memory_write a bs st)) = FST (memory_read p n st)` by
    (rpt strip_tac >> irule memory_read_write_disjoint >>
     `p < 2 ** 256` by decide_tac >> simp[arithmeticTheory.LESS_MOD]) >>
  `FST (memory_load 64 (memory_write a bs st)) = FST (memory_load 64 st)` by
    (simp[memory_load_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
     first_x_assum irule >> decide_tac) >>
  `st.memory_size ≤ (memory_write a bs st).memory_size` by
    simp[memory_write_def, memory_touch_def, touched_size_def] >>
  simp[] >> fs[memory_preserves_heap_prefix_def, memory_write_band_fields] >> rpt strip_tac >>
  qmatch_goalsub_rename_tac `memory_read read_start read_size _` >>
  qpat_x_assum `∀p n. p + n ≤ a ⇒ _` (qspecl_then [`read_start`, `read_size`] mp_tac) >>
  simp[] >> decide_tac
QED

Theorem core_heap_write_above_free:
  core_heap_typed env heap st ∧ FST (memory_load 64 st) ≤ a ∧ a < 2 ** 256 ⇒
  core_heap_typed env heap (memory_write a bs st) ∧
  FST (memory_load 64 (memory_write a bs st)) = FST (memory_load 64 st) ∧
  (yul_memory_in_bounds a (LENGTH bs) ⇒ (memory_write a bs st).band = st.band)
Proof
  strip_tac >> ‘core_heap_header st’ by fs[core_heap_typed_def] >>
  mp_tac (Q.INST [‘old’ |-> ‘st’] memory_write_preserves_heap_prefix) >>
  impl_tac >- simp[memory_preserves_heap_prefix_def] >> strip_tac >>
  simp[] >> conj_tac
  >- (irule core_heap_preserved_by_prefix >> simp[] >> qexists_tac ‘st’ >> simp[]) >>
  strip_tac >> simp[memory_write_def] >> irule memory_touch_outside_band >>
  fs[core_heap_header_def] >> decide_tac
QED

Theorem core_heap_register_fresh_length_object:
  core_heap_typed env heap st ∧ core_heap_header next ∧ memory_preserves_heap_prefix st next ∧
  p = FST (memory_load 64 st) ∧ (ty = BytesT ∨ ∃element. ty = ArrayT element NONE) ∧
  p + core_heap_extent ty length ≤ FST (memory_load 64 next) ∧
  FST (memory_load p next) = length ∧
  (byte_sequence_type ty ∧ length ≠ 0 ⇒ p + 32 + length ≤ next.memory_size) ⇒
  core_heap_typed env (heap with allocations := heap.allocations |+ ((p,ty),length)) next
Proof
  rpt (disch_then (CONJUNCTS_THEN2 ASSUME_TAC mp_tac)) >> disch_tac >>
  irule core_heap_register_allocation >> rpt conj_tac
  >- (rpt strip_tac >>
      `core_heap_allocation_typed env heap st q qty n` by simp[core_heap_lookup_allocation] >>
      fs[core_heap_allocation_typed_def])
  >- (rpt strip_tac >>
      `core_heap_allocation_typed env heap st p ty n` by simp[core_heap_lookup_allocation] >>
      `32 ≤ core_heap_extent ty n` by (irule core_heap_header_span >> first_assum ACCEPT_TAC) >>
      fs[core_heap_allocation_typed_def] >> decide_tac)
  >- (irule core_heap_preserved_by_prefix >> simp[] >> qexists_tac `st` >> simp[]) >>
  simp[core_heap_allocation_typed_def] >> rpt conj_tac
      >- (qpat_x_assum `ty = BytesT ∨ _` strip_assume_tac >>
          simp[memory_allocation_type_def, byte_sequence_type_def])
      >- fs[core_heap_header_def, core_heap_typed_def, memory_preserves_heap_prefix_def]
      >- (qpat_x_assum `ty = BytesT ∨ _` strip_assume_tac >> gvs[byte_sequence_type_def]) >>
      rpt strip_tac >>
      `128 ≤ core_heap_slot_address p ty i ∧
       core_heap_slot_address p ty i + 32 ≤ FST (memory_load 64 st)` by metis_tac[core_heap_initialized_span] >>
  drule core_heap_slot_span >> disch_then (qspec_then `p` strip_assume_tac) >> decide_tac
QED

Theorem allocate_memory_write_length:
  core_heap_header st ∧ 32 ≤ bytes_needed ∧
  bytes_needed + 31 + 2 ** 64 ≤ 2 ** 256 ∧ length < 2 ** 256 ∧
  allocate_memory bytes_needed st = INL (p,next) ⇒
  core_heap_header (memory_store p length next) ∧
  memory_preserves_heap_prefix st (memory_store p length next) ∧
  (memory_store p length next).band = st.band ∧
  p = FST (memory_load 64 st) ∧
  FST (memory_load 64 (memory_store p length next)) = p + (bytes_needed + 31) DIV 32 * 32 ∧
  FST (memory_load p (memory_store p length next)) = length
Proof
  strip_tac >> drule_all allocate_memory_span >> simp[] >> strip_tac >>
  `p < 2 ** 256` by (fs[core_heap_header_def] >> decide_tac) >>
  `FST (memory_load 64 st) ≤ p` by simp[] >>
  `memory_preserves_heap_prefix st next` by metis_tac[allocate_memory_preserves_heap_prefix] >>
  drule_all memory_write_preserves_heap_prefix >>
  disch_then (qspec_then `num_to_bytes 32 length` strip_assume_tac) >>
  `1 ≤ (bytes_needed + 31) DIV 32` by
    (simp[arithmeticTheory.X_LE_DIV] >> decide_tac) >>
  `p + 32 < 2 ** 64` by
    (fs[core_heap_header_def] >> qpat_x_assum `p = FST (memory_load 64 st)` kall_tac >>
     decide_tac) >>
  `(memory_touch p 32 next).band = next.band` by
    (irule memory_touch_outside_band >> fs[yul_memory_in_bounds_def, core_heap_header_def] >>
     decide_tac) >>
  `(memory_store p length next).band = next.band` by
    (qpat_x_assum `p = FST (memory_load 64 st)` (SUBST_ALL_TAC o SYM) >>
     simp[memory_store_def, memory_write_def, solidityScalarTheory.num_to_bytes_length]) >>
  simp[memory_store_load, memory_store_def] >> metis_tac[memory_store_def]
QED

Theorem allocate_dynamic_array_shell_typed:
  core_heap_typed env heap st ∧ length < 2 ** 64 ⇒
  case allocate_memory (32 + 32 * length) st of
    INR c => c = PanicCompletion 65
  | INL (p,next) =>
      p = FST (memory_load 64 st) ∧ (memory_store p length next).band = st.band ∧
      core_heap_typed env
        (heap with allocations := heap.allocations |+ ((p,ArrayT element NONE),length))
        (memory_store p length next)
Proof
  strip_tac >>
  `core_heap_header st` by fs[core_heap_typed_def] >>
  `32 ≤ 32 + 32 * length` by simp[] >>
  `32 + 32 * length + 31 + 2 ** 64 ≤ 2 ** 256 ∧ length < 2 ** 256` by (fs[] >> decide_tac) >>
  drule allocate_memory_heap_header >> disch_then (qspec_then `32 + 32 * length` strip_assume_tac) >> simp[] >>
  drule_all allocate_memory_write_length >> strip_tac >> gvs[] >>
  irule core_heap_register_fresh_length_object >> simp[byte_sequence_type_def, core_heap_extent_def] >>
  qexists_tac `st` >> simp[]
QED

Theorem memory_write_size_covers:
  a < 2 ** 256 ∧ bs ≠ [] ⇒ a + LENGTH bs ≤ (memory_write a bs st).memory_size
Proof
  rw[memory_write_def, memory_touch_def, touched_size_def, arithmeticTheory.LESS_MOD] >>
  `(a + (LENGTH bs + 31)) MOD 32 < 32` by simp[] >>
  qspec_then `a + LENGTH bs + 31` mp_tac
    (SIMP_RULE (srw_ss()) [] (Q.SPEC `32` arithmeticTheory.DIVISION)) >>
  simp[vfmConstantsTheory.word_size_def] >> decide_tac
QED

Triviality memory_load_write_before:
  b + 32 ≤ a ∧ a < 2 ** 256 ⇒
  FST (memory_load b (memory_write a bs st)) = FST (memory_load b st)
Proof
  strip_tac >> `b < 2 ** 256` by decide_tac >>
  `FST (memory_read b 32 (memory_write a bs st)) = FST (memory_read b 32 st)` by
    (irule memory_read_write_disjoint >> simp[arithmeticTheory.LESS_MOD]) >>
  simp[memory_load_def, LET_THM, pairTheory.ELIM_UNCURRY]
QED

Theorem copy_with_cleanup_preserves_heap_prefix:
  core_heap_header old ∧ core_heap_header st ∧ memory_preserves_heap_prefix old st ∧
  FST (memory_load 64 old) ≤ a ∧ a + LENGTH bs < 2 ** 256 ⇒
  core_heap_header (copy_with_cleanup a bs st) ∧
  FST (memory_load 64 (copy_with_cleanup a bs st)) = FST (memory_load 64 st) ∧
  memory_preserves_heap_prefix old (copy_with_cleanup a bs st) ∧
  a + LENGTH bs ≤ (copy_with_cleanup a bs st).memory_size ∧
  ∀b. b + 32 ≤ a ⇒ FST (memory_load b (copy_with_cleanup a bs st)) = FST (memory_load b st)
Proof
  strip_tac >>
  `a < 2 ** 256` by decide_tac >>
  `FST (memory_load 64 old) ≤ a + LENGTH bs` by decide_tac >>
  `core_heap_header (memory_write a bs st) ∧
   FST (memory_load 64 (memory_write a bs st)) = FST (memory_load 64 st) ∧
   memory_preserves_heap_prefix old (memory_write a bs st)` by
    (irule memory_write_preserves_heap_prefix >> simp[]) >>
  `core_heap_header (memory_write (a + LENGTH bs) (REPLICATE 32 0w) (memory_write a bs st)) ∧
   FST (memory_load 64 (memory_write (a + LENGTH bs) (REPLICATE 32 0w) (memory_write a bs st))) =
     FST (memory_load 64 (memory_write a bs st)) ∧
   memory_preserves_heap_prefix old (memory_write (a + LENGTH bs) (REPLICATE 32 0w) (memory_write a bs st))` by
    (irule memory_write_preserves_heap_prefix >> simp[]) >>
  simp[copy_with_cleanup_def] >> conj_tac
  >- (`a + LENGTH bs + LENGTH (REPLICATE 32 (0w : word8)) ≤
       (memory_write (a + LENGTH bs) (REPLICATE 32 0w) (memory_write a bs st)).memory_size` by
        (irule memory_write_size_covers >> simp[]) >> fs[] >> decide_tac) >>
  rpt strip_tac >> `b + 32 ≤ a + LENGTH bs` by decide_tac >>
  simp[memory_load_write_before]
QED

Theorem finalize_scratch_allocation:
  core_heap_header old ∧ core_heap_header st ∧ memory_preserves_heap_prefix old st ⇒
  ∃next. finalize_allocation (FST (memory_load 64 old)) 0 st = INL next ∧
    core_heap_header next ∧ memory_preserves_heap_prefix old next ∧ next.band = st.band ∧
    next.scopes = st.scopes ∧ next.targets = st.targets ∧ next.frame = st.frame ∧
    next.immutables = st.immutables
Proof
  strip_tac >> qabbrev_tac `p = FST (memory_load 64 old)` >>
  `p < 2 ** 64 ∧ p < 2 ** 256 ∧ 128 ≤ st.band.base` by
    (fs[core_heap_header_def, Abbr `p`] >> decide_tac) >>
  `p MOD 2 ** 256 = p` by (irule arithmeticTheory.LESS_MOD >> first_assum ACCEPT_TAC) >>
  `finalize_allocation p 0 st = INL (memory_store 64 p st)` by
    fs[finalize_allocation_def, LET_THM] >>
  `FST (memory_load 64 (memory_store 64 p st)) = p` by simp[memory_store_load] >>
  `FST (memory_load 96 (memory_store 64 p st)) = FST (memory_load 96 st)` by
    (irule memory_load_store_disjoint >> simp[]) >>
  `(memory_store 64 p st).band = st.band` by
    (rw[memory_store_def, memory_write_def, memory_touch_def, band_overlaps_def,
        yul_memory_in_bounds_def, solidityScalarTheory.num_to_bytes_length] >> decide_tac) >>
  `old.memory_size ≤ (memory_store 64 p st).memory_size` by
    (irule arithmeticTheory.LESS_EQ_TRANS >> qexists_tac `st.memory_size` >>
     fs[memory_store_size_monotone, memory_preserves_heap_prefix_def]) >>
  `core_heap_header (memory_store 64 p st)` by
    fs[core_heap_header_def, memory_preserves_heap_prefix_def, Abbr `p`] >>
  `memory_preserves_heap_prefix old (memory_store 64 p st)` by
    (fs[memory_preserves_heap_prefix_def, Abbr `p`] >> rpt strip_tac >>
     `a < 2 ** 256` by
       (irule arithmeticTheory.LESS_EQ_LESS_TRANS >> qexists_tac `FST (memory_load 64 old)` >>
        fs[] >> decide_tac) >>
     `FST (memory_read a n (memory_store 64 (FST (memory_load 64 old)) st)) =
      FST (memory_read a n st)` by
       (simp_tac bool_ss [memory_store_def] >> irule memory_read_write_disjoint >>
        fs[arithmeticTheory.LESS_MOD, solidityScalarTheory.num_to_bytes_length] >> decide_tac) >>
     metis_tac[]) >>
  qexists_tac `memory_store 64 p st` >>
  qpat_assum `Abbrev (p = _)` (PURE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  simp[] >>
  simp[memory_store_def, memory_write_def, memory_touch_def]
QED

Theorem byte_length_le_rounded:
  n ≤ 32 * ((n + 31) DIV 32)
Proof
  qspec_then `n + 31` mp_tac
    (SIMP_RULE (srw_ss()) [] (Q.SPEC `32` arithmeticTheory.DIVISION)) >>
  `(n + 31) MOD 32 < 32` by simp[] >> decide_tac
QED

Theorem new_byte_array_preserves_prefix:
  core_heap_typed env heap st ⇒
  case new_byte_array bs st of
    INR c => c = PanicCompletion 65
  | INL (p,next) =>
      p = FST (memory_load 64 st) ∧ memory_preserves_heap_prefix st next ∧
      core_heap_typed env
        (heap with allocations := heap.allocations |+ ((p,BytesT),LENGTH bs)) next
Proof
  strip_tac >> simp[new_byte_array_def, allocate_byte_array_def] >> IF_CASES_TAC >> simp[] >>
  qabbrev_tac `k = (LENGTH bs + 31) DIV 32` >>
  `32 * k ≤ LENGTH bs + 31` by
    (simp_tac bool_ss [Abbr `k`] >>
     qspec_then `LENGTH bs + 31` mp_tac
       (SIMP_RULE (srw_ss()) [] (Q.SPEC `32` arithmeticTheory.DIVISION)) >> decide_tac) >>
  `32 ≤ 32 * k + 32` by simp[] >>
  `32 * k + 32 + 31 + 2 ** 64 ≤ 2 ** 256 ∧ LENGTH bs < 2 ** 256` by (fs[] >> decide_tac) >>
  `core_heap_header st` by fs[core_heap_typed_def] >>
  drule allocate_memory_heap_header >> disch_then (qspec_then `32 * k + 32` strip_assume_tac) >> simp[] >>
  drule_all allocate_memory_write_length >> strip_tac >>
  `p + 32 + LENGTH bs < 2 ** 256` by (fs[core_heap_header_def] >> decide_tac) >>
  qabbrev_tac `headed = memory_store p (LENGTH bs) st'` >>
  `core_heap_header (copy_with_cleanup (p + 32) bs headed) ∧
   FST (memory_load 64 (copy_with_cleanup (p + 32) bs headed)) = FST (memory_load 64 headed) ∧
   memory_preserves_heap_prefix st (copy_with_cleanup (p + 32) bs headed) ∧
   p + 32 + LENGTH bs ≤ (copy_with_cleanup (p + 32) bs headed).memory_size ∧
   ∀b. b + 32 ≤ p + 32 ⇒
     FST (memory_load b (copy_with_cleanup (p + 32) bs headed)) = FST (memory_load b headed)` by
    (irule copy_with_cleanup_preserves_heap_prefix >> simp[]) >>
  qpat_assum `p = FST (memory_load 64 st)` (SUBST1_TAC o SYM) >>
  qpat_assum `Abbrev (headed = _)` (PURE_REWRITE_TAC o single o SYM o REWRITE_RULE[markerTheory.Abbrev_def]) >>
  conj_tac >- metis_tac[] >>
  irule core_heap_register_fresh_length_object >>
  fs[byte_sequence_type_def, core_heap_extent_def, Abbr `k`] >>
  conj_tac
  >- (mp_tac (Q.SPEC `LENGTH (bs : byte list)` (GEN_ALL byte_length_le_rounded)) >>
      simp[arithmeticTheory.LEFT_ADD_DISTRIB]) >>
  conj_tac >- metis_tac[] >> qexists_tac `st` >> metis_tac[]
QED

Theorem new_byte_array_typed:
  core_heap_typed env heap st ⇒
  case new_byte_array bs st of
    INR c => c = PanicCompletion 65
  | INL (p,next) =>
      p = FST (memory_load 64 st) ∧
      core_heap_typed env
        (heap with allocations := heap.allocations |+ ((p,BytesT),LENGTH bs)) next
Proof
  strip_tac >>
  mp_tac (Q.INST [`bs` |-> `bs`] new_byte_array_preserves_prefix) >> simp[] >>
  Cases_on `new_byte_array bs st` >> simp[] >> PairCases_on `x` >> simp[]
QED

Theorem allocate_written_byte_array_typed:
  core_heap_typed env heap st ∧ len ≤ LENGTH bs ⇒
  case allocate_byte_array len st of
    INR c => c = PanicCompletion 65
  | INL (p,headed) =>
      p = FST (memory_load 64 st) ∧
      core_heap_typed env (heap with allocations := heap.allocations |+ ((p,BytesT),len))
        (memory_write (p + 32) bs headed)
Proof
  strip_tac >> simp[allocate_byte_array_def] >> IF_CASES_TAC >> simp[] >>
  qabbrev_tac `k = (len + 31) DIV 32` >>
  `32 * k ≤ len + 31` by
    (simp_tac bool_ss [Abbr `k`] >>
     qspec_then `len + 31` mp_tac
       (SIMP_RULE (srw_ss()) [] (Q.SPEC `32` arithmeticTheory.DIVISION)) >> decide_tac) >>
  `32 ≤ 32 * k + 32` by simp[] >>
  `32 * k + 32 + 31 + 2 ** 64 ≤ 2 ** 256 ∧ len < 2 ** 256` by (fs[] >> decide_tac) >>
  `core_heap_header st` by fs[core_heap_typed_def] >>
  drule allocate_memory_heap_header >> disch_then (qspec_then `32 * k + 32` strip_assume_tac) >> simp[] >>
  drule_all allocate_memory_write_length >> strip_tac >>
  qabbrev_tac `headed = memory_store p len st'` >>
  `FST (memory_load 64 st) ≤ p + 32 ∧ p + 32 < 2 ** 256` by
    (fs[core_heap_header_def] >> decide_tac) >>
  drule_all memory_write_preserves_heap_prefix >>
  disch_then (qspec_then `bs` strip_assume_tac) >>
  qpat_x_assum `p = FST (memory_load 64 st)` (ASSUME_TAC o SYM) >>
  qpat_assum `Abbrev (headed = _)` (PURE_REWRITE_TAC o single o SYM o REWRITE_RULE[markerTheory.Abbrev_def]) >>
  simp[] >>
  `FST (memory_load p (memory_write (p + 32) bs headed)) = len` by simp[memory_load_write_before] >>
  `p + core_heap_extent BytesT len ≤ FST (memory_load 64 (memory_write (p + 32) bs headed))` by
    (`(32 * k + 32 + 31) DIV 32 = k + 1` by
       (`32 * k + 32 + 31 = (k + 1) * 32 + 31` by decide_tac >>
        pop_assum (fn th => PURE_REWRITE_TAC [th]) >> simp[arithmeticTheory.ADD_DIV_ADD_DIV]) >>
     `len ≤ 32 * k` by simp[Abbr `k`, byte_length_le_rounded] >>
     fs[core_heap_extent_def, byte_sequence_type_def, arithmeticTheory.LEFT_ADD_DISTRIB] >>
     decide_tac) >>
  `(len ≠ 0 ⇒ p + 32 + len ≤ (memory_write (p + 32) bs headed).memory_size)` by
    (strip_tac >> `bs ≠ []` by (Cases_on `bs` >> fs[]) >>
     drule_all memory_write_size_covers >> disch_then (qspec_then `headed` mp_tac) >> decide_tac) >>
  irule core_heap_register_fresh_length_object >>
  simp[byte_sequence_type_def] >> qexists_tac `st` >> simp[]
QED
