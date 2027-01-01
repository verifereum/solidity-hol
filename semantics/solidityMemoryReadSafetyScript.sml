Theory solidityMemoryReadSafety
Ancestors
  solidityABI solidityABISafety solidityABISizeSafety solidityAST solidityCoreWf solidityMemory
  solidityMemorySafety solidityMemoryUpdate yulEvaluator rich_list arithmetic

Definition core_heap_slots_typed_def:
  core_heap_slots_typed env heap a tys ⇔
    ∀i. i < LENGTH tys ⇒
      ∃p ty n j. FLOOKUP heap.allocations (p,ty) = SOME n ∧
        core_heap_slot_type env ty n j = SOME (EL i tys) ∧
        core_heap_slot_address p ty j = a + 32 * i ∧
        core_heap_slot_address p ty j ∈ heap.initialized_words
End

Triviality core_heap_slots_tail:
  core_heap_slots_typed env heap a (ty :: tys) ⇒
  core_heap_slots_typed env heap (a + 32) tys
Proof
  rw[core_heap_slots_typed_def] >>
  first_x_assum (qspec_then ‘SUC i’ mp_tac) >> simp[] >>
  ‘a + 32 * SUC i = a + (32 * i + 32)’ by decide_tac >> simp[]
QED


Triviality core_heap_slots_read_head:
  core_heap_typed env heap st ∧ core_heap_slots_typed env heap a (ty :: tys) ⇒
  ∃v next. read_memory_word env ty a st = (INL v,next) ∧
    core_heap_typed env heap next ∧ next.band = st.band ∧
    ((∃s. v = ScalarValue s ∧ scalar_has_type env ty s) ∨
     (∃q. v = ReferenceValue (MemoryReference q ty) ∧ core_heap_reference_ready env heap q ty))
Proof
  strip_tac >>
  qpat_x_assum ‘core_heap_slots_typed _ _ _ _’
    (mp_tac o Q.SPEC ‘0’ o REWRITE_RULE[core_heap_slots_typed_def]) >>
  simp[] >> strip_tac >> drule_all core_heap_slot_read >> strip_tac >>
  qexistsl_tac [‘v’,‘next’] >> simp[] >> Cases_on ‘v’ >> gvs[] >>
  rename1 ‘ReferenceValue ref’ >> Cases_on ‘ref’ >> gvs[]
QED

Triviality core_heap_array_slots:
  core_heap_typed env heap st ∧ FLOOKUP heap.allocations (p, ArrayT elem len) = SOME n ∧
  core_heap_reference_ready env heap p (ArrayT elem len) ⇒
  core_heap_slots_typed env heap (memory_data (ArrayT elem len) p) (REPLICATE n elem)
Proof
  strip_tac >> drule_all core_heap_lookup_allocation >> strip_tac >>
  ‘p ≠ 96’ by
    (fs[core_heap_typed_def, core_heap_header_def, core_heap_allocation_typed_def] >> decide_tac) >>
  rw[core_heap_slots_typed_def] >>
  qexistsl_tac [‘p’,‘ArrayT elem len’,‘n’,‘i’] >>
  simp[core_heap_slot_type_def, EL_REPLICATE] >>
  conj_tac
  >- (Cases_on ‘len’ >> simp[memory_data_def, core_heap_slot_address_def]) >>
  gvs[core_heap_reference_ready_def, byte_sequence_type_def, memory_allocation_type_def,
      core_heap_slot_type_def]
QED

Triviality core_heap_struct_slots:
  core_heap_typed env heap st ∧ core_heap_reference_ready env heap p (StructT id) ⇒
  ∃fields. lookup_struct env id = SOME fields ∧
    core_heap_slots_typed env heap p (MAP SND fields)
Proof
  rw[core_heap_reference_ready_def, byte_sequence_type_def, memory_allocation_type_def] >>
  drule_all core_heap_lookup_allocation >>
  rw[core_heap_allocation_typed_def] >>
  rw[core_heap_slots_typed_def] >>
  qexistsl_tac [‘p’,‘StructT id’,‘LENGTH fields’,‘i’] >>
  fs[core_heap_slot_type_def, core_heap_slot_address_def, listTheory.oEL_THM,
     listTheory.EL_MAP]
QED

Definition memory_abi_value_typed_def:
  memory_abi_value_typed env heap ty v ⇔
    (∃s. v = ScalarValue s ∧ abi_scalar_type ty ∧ scalar_has_type env ty s) ∨
    (∃q. v = ReferenceValue (MemoryReference q ty) ∧ memory_object_type ty ∧
         core_heap_reference_ready env heap q ty)
End

Triviality heap_word_abi_shape:
  abi_object_leaves_ok env fuel ty ∧
  ((∃s. v = ScalarValue s ∧ scalar_has_type env ty s) ∨
   (∃q. v = ReferenceValue (MemoryReference q ty) ∧ core_heap_reference_ready env heap q ty)) ∧
  (∃a st. FST (read_memory_word env ty a st) = INL v) ⇒
  memory_abi_value_typed env heap ty v
Proof
  rw[memory_abi_value_typed_def] >> Cases_on ‘memory_object_type ty’ >> simp[] >>
  fs[read_memory_word_def, pairTheory.ELIM_UNCURRY] >>
  qabbrev_tac ‘w = FST (memory_load a st)’
  >- (drule memory_reference_word_roundtrip >>
      disch_then (qspecl_then [‘w’,‘env’] mp_tac) >> gvs[])
  >- metis_tac[abi_structural_leaf] >>
  ‘abi_scalar_type ty’ by metis_tac[abi_structural_leaf] >>
  Cases_on ‘ty’ >> gvs[abi_scalar_type_def] >>
  qpat_x_assum ‘word_value _ _ _ = _’ mp_tac >>
  simp[Once word_value_def, memory_object_type_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[])
QED

Triviality core_heap_abi_read_head:
  core_heap_typed env heap st ∧ core_heap_slots_typed env heap a (ty :: tys) ∧
  abi_object_leaves_ok env fuel ty ⇒
  ∃v next. read_memory_word env ty a st = (INL v,next) ∧
    core_heap_typed env heap next ∧ next.band = st.band ∧ memory_abi_value_typed env heap ty v
Proof
  strip_tac >> drule_all core_heap_slots_read_head >> strip_tac >>
  ‘FST (read_memory_word env ty a st) = INL v’ by simp[] >>
  qexistsl_tac [‘v’,‘next’] >> simp[] >> irule heap_word_abi_shape >>
  simp[] >> metis_tac[]
QED

Definition memory_abi_read_typed_def:
  memory_abi_read_typed env heap st encodable (r,reach,next) ⇔
    (∃v. r = INL v ∧ encodable v) ∧ core_heap_typed env heap next ∧ next.band = st.band
End

Triviality memory_abi_read_success:
  memory_abi_read_typed env heap st encodable result ⇒
  ∃v reach next. result = (INL v,reach,next) ∧ encodable v ∧
    core_heap_typed env heap next ∧ next.band = st.band
Proof
  PairCases_on ‘result’ >> rw[memory_abi_read_typed_def] >> metis_tac[]
QED

Theorem core_heap_slots_head_span:
  core_heap_typed env heap st ∧ core_heap_slots_typed env heap p (ty :: tys) ⇒
  p + 32 ≤ FST (memory_load 64 st)
Proof
  strip_tac >>
  `p ∈ heap.initialized_words` by
    (qpat_x_assum `core_heap_slots_typed _ _ _ _`
       (mp_tac o Q.SPEC `0` o REWRITE_RULE [core_heap_slots_typed_def]) >>
     simp[] >> metis_tac[]) >>
  metis_tac[core_heap_initialized_span]
QED

Theorem touched_reach_le:
  reach ≤ free ∧ p + n ≤ free ∧ free < 2 ** 256 ⇒ touched_reach reach p n ≤ free
Proof
  strip_tac >> `p < 2 ** 256` by decide_tac >>
  rw[touched_reach_def, LESS_MOD, MAX_DEF] >> decide_tac
QED

(* The length word is read even for the empty array at the zero slot. *)
Theorem core_heap_dynamic_header_span:
  core_heap_typed env heap st ∧ core_heap_reference_ready env heap p (ArrayT elem NONE) ⇒
  p + 32 ≤ FST (memory_load 64 st)
Proof
  rw[core_heap_reference_ready_def, byte_sequence_type_def, memory_allocation_type_def]
  >- (fs[core_heap_typed_def, core_heap_header_def] >> decide_tac) >>
  drule_all core_heap_lookup_allocation >>
  simp[core_heap_allocation_typed_def, core_heap_extent_def, byte_sequence_type_def] >>
  decide_tac
QED

Theorem yul_mem_read_exact_length:
  ∀n p mem. LENGTH (yul_mem_read mem p n) = n
Proof
  Induct >> simp[yul_mem_read_def]
QED

Theorem memory_load_uint256_bound:
  FST (memory_load p st) < 2 ** 256
Proof
  simp[memory_load_def, memory_read_def] >>
  qspec_then `yul_mem_read st.memory (p MOD 2 ** 256) 32` mp_tac
    (GEN_ALL solidityScalarTheory.num_of_be_bytes_bound) >>
  simp[yul_mem_read_exact_length]
QED

Theorem memory_bytes_length:
  LENGTH (FST (memory_bytes p st)) = FST (memory_load p st)
Proof
  simp[memory_bytes_def, memory_read_def, pairTheory.ELIM_UNCURRY, yul_mem_read_exact_length]
QED

Theorem core_heap_bytes_span:
  core_heap_typed env heap st ∧ byte_sequence_type ty ∧
  core_heap_reference_ready env heap p ty ⇒
  p + 32 + LENGTH (FST (memory_bytes p st)) ≤ FST (memory_load 64 st)
Proof
  strip_tac >> simp[memory_bytes_length] >>
  `p = 96 ∨ ∃n. FLOOKUP heap.allocations (p,BytesT) = SOME n` by
    (fs[core_heap_reference_ready_def, memory_allocation_type_def] >> metis_tac[]) >>
  pop_assum strip_assume_tac
  >- (fs[core_heap_typed_def, core_heap_header_def] >> decide_tac) >>
  drule_all core_heap_lookup_allocation >>
  simp[core_heap_allocation_typed_def, core_heap_extent_def, byte_sequence_type_def] >>
  strip_tac >>
  mp_tac (Q.SPEC `32` DIVISION) >> simp[] >>
  disch_then (qspec_then `n + 31` assume_tac) >>
  `(n + 31) MOD 32 < 32` by simp[] >> decide_tac
QED

Triviality core_heap_array_size:
  core_heap_typed env heap st ∧ core_heap_reference_ready env heap p (ArrayT elem len) ∧
  memory_length (ArrayT elem len) p st = (n,next) ⇒
  case len of NONE => n < 2 ** 64 | SOME k => n = k
Proof
  Cases_on ‘len’ >> simp[memory_length_def] >> strip_tac >>
  drule_all core_heap_array_length >> gvs[memory_length_def] >> strip_tac >> gvs[] >>
  drule_all core_heap_lookup_allocation >>
  fs[core_heap_allocation_typed_def, core_heap_extent_def, byte_sequence_type_def,
     core_heap_typed_def, core_heap_header_def] >> decide_tac
QED

Theorem memory_value_encoding_progress:
  (∀env fuel ty v reach st heap.
     abi_object_leaves_ok env fuel ty ∧ core_heap_typed env heap st ∧
     memory_abi_value_typed env heap ty v ⇒
     memory_abi_read_typed env heap st (λv. IS_SOME (value_abi_value env ty v) ∧ abi_tree_encoding_bounded env fuel ty v)
       (memory_value env fuel ty v reach st)) ∧
  (∀env fuel elem p n reach st heap.
     abi_object_leaves_ok env fuel elem ∧ core_heap_typed env heap st ∧
     core_heap_slots_typed env heap p (REPLICATE n elem) ⇒
     memory_abi_read_typed env heap st (λvs. IS_SOME (values_abi_value env elem vs) ∧ LENGTH vs = n ∧
            EVERY (abi_tree_encoding_bounded env fuel elem) vs)
       (memory_elements env fuel elem p n reach st)) ∧
  (∀env fuel tys p reach st heap.
     abi_object_fields_ok env fuel tys ∧ core_heap_typed env heap st ∧
     core_heap_slots_typed env heap p tys ⇒
     memory_abi_read_typed env heap st (λvs. IS_SOME (fields_abi_value env tys vs) ∧
            LIST_REL (abi_tree_encoding_bounded env fuel) tys vs)
       (memory_fields env fuel tys p reach st))
Proof
  ho_match_mp_tac memory_value_ind >> rpt conj_tac
  >- suspend "value"
  >- suspend "elements"
  >- simp[Once memory_value_def, memory_abi_read_typed_def, Once value_abi_value_def]
  >- suspend "fields"
QED

Resume memory_value_encoding_progress[value]:
  rpt strip_tac >>
  qpat_x_assum ‘memory_abi_value_typed _ _ _ _’
    (strip_assume_tac o REWRITE_RULE[memory_abi_value_typed_def])
  >- (Cases_on ‘ty’ >> gvs[abi_scalar_type_def] >>
      simp[Once memory_value_def, memory_abi_read_typed_def, abi_scalar_encodable, abi_tree_scalar_encoding_bounded, abi_scalar_type_def]) >>
  qpat_x_assum ‘v = ReferenceValue _’ SUBST_ALL_TAC >>
  qpat_x_assum ‘memory_object_type ty’ mp_tac >> Cases_on ‘ty’ >> simp[memory_object_type_def] >>
  pure_once_rewrite_tac[memory_value_def] >>
  simp[LET_THM, pairTheory.ELIM_UNCURRY, byte_sequence_type_def]
  >- (mp_tac (Q.INST [‘ty’ |-> ‘BytesT’, ‘p’ |-> ‘q’] core_heap_memory_bytes) >>
      simp[byte_sequence_type_def] >> strip_tac >>
      simp[memory_abi_read_typed_def, Once value_abi_value_def, abi_value_def] >>
      irule abi_tree_bytes_encoding_bounded >> simp[byte_sequence_type_def] >>
      mp_tac (Q.INST [‘ty’ |-> ‘BytesT’, ‘p’ |-> ‘q’] core_heap_bytes_span) >>
      fs[byte_sequence_type_def, core_heap_typed_def, core_heap_header_def] >> decide_tac)
  >- (mp_tac (Q.INST [‘ty’ |-> ‘StringT’, ‘p’ |-> ‘q’] core_heap_memory_bytes) >>
      simp[byte_sequence_type_def] >> strip_tac >>
      simp[memory_abi_read_typed_def, Once value_abi_value_def, abi_value_def] >>
      irule abi_tree_bytes_encoding_bounded >> simp[byte_sequence_type_def] >>
      mp_tac (Q.INST [‘ty’ |-> ‘StringT’, ‘p’ |-> ‘q’] core_heap_bytes_span) >>
      fs[byte_sequence_type_def, core_heap_typed_def, core_heap_header_def] >> decide_tac)
  >- (rename1 ‘core_heap_reference_ready env heap q (ArrayT elem len)’ >>
      drule_all core_heap_array_length >>
      disch_then (qx_choose_then ‘n’ (qx_choose_then ‘next’ (map_every assume_tac o CONJUNCTS))) >>
      ‘(case len of NONE => n < 2 ** 64 | SOME k => n = k)’ by
        (mp_tac (Q.INST [‘p’ |-> ‘q’] core_heap_array_size) >> simp[]) >>
      ‘core_heap_slots_typed env heap (memory_data (ArrayT elem len) q) (REPLICATE n elem)’ by
        (Cases_on ‘n = 0’ >- simp[core_heap_slots_typed_def] >>
         irule core_heap_array_slots >>
         qpat_x_assum ‘n = 0 ∨ _’ strip_assume_tac >> simp[] >>
         qexists_tac ‘next’ >> simp[]) >>
      ‘abi_object_leaves_ok env fuel elem’ by
        (qpat_x_assum ‘abi_object_leaves_ok _ _ (ArrayT _ _)’ mp_tac >>
         simp[Once abi_object_leaves_ok_def]) >>
      qabbrev_tac ‘reach1 = case len of NONE => touched_reach reach q 32 | SOME k => reach’ >>
      qpat_x_assum ‘∀x1 x2 x3 x4 x5 x6 x7 x8 x9 x10. _’
        (qspecl_then [‘ArrayT elem len’, ‘ReferenceValue (MemoryReference q (ArrayT elem len))’,
                     ‘MemoryReference q (ArrayT elem len)’, ‘q’, ‘ArrayT elem len’, ‘elem’,
                     ‘len’, ‘n’, ‘next’, ‘reach1’] mp_tac) >>
      simp[Abbr ‘reach1’] >> disch_then (qspec_then ‘heap’ mp_tac) >> simp[] >>
      Cases_on ‘memory_elements env fuel elem (memory_data (ArrayT elem len) q) n
        (case len of NONE => touched_reach reach q 32 | SOME k => reach) next’ >>
      rename1 ‘_ = (res,tail)’ >> PairCases_on ‘tail’ >>
      simp[memory_abi_read_typed_def] >> rw[] >>
      simp[Once value_abi_value_def, optionTheory.IS_SOME_MAP] >>
      irule abi_tree_array_encoding_bounded >> simp[])
  >- (rename1 ‘core_heap_reference_ready env heap q (StructT id)’ >>
      drule_all core_heap_struct_slots >> strip_tac >>
      ‘fuel ≠ 0 ∧ abi_object_fields_ok env (fuel − 1) (MAP SND fields)’ by
        (qpat_x_assum ‘abi_object_leaves_ok _ _ (StructT _)’ mp_tac >>
         simp[Once abi_object_leaves_ok_def]) >>
      qpat_x_assum ‘∀x1 x2 x3 x4 x5 x6 x7. _’
        (qspecl_then [‘StructT id’, ‘ReferenceValue (MemoryReference q (StructT id))’,
                     ‘MemoryReference q (StructT id)’, ‘q’, ‘StructT id’, ‘id’, ‘fields’] mp_tac) >>
      simp[] >> disch_then (qspec_then ‘heap’ mp_tac) >> simp[] >>
      Cases_on ‘memory_fields env (fuel − 1) (MAP SND fields) q reach st’ >>
      rename1 ‘_ = (res,tail)’ >> PairCases_on ‘tail’ >>
      simp[memory_abi_read_typed_def] >> rw[] >>
      simp[Once value_abi_value_def, optionTheory.IS_SOME_MAP] >>
      irule abi_tree_struct_encoding_bounded >> metis_tac[])
QED

Resume memory_value_encoding_progress[elements]:
  rpt strip_tac >> Cases_on ‘n’
  >- simp[Once memory_value_def, memory_abi_read_typed_def, Once value_abi_value_def] >>
  rename1 ‘REPLICATE (SUC k) elem’ >>
  ‘core_heap_slots_typed env heap p (elem :: REPLICATE k elem)’ by
    (qpat_x_assum ‘core_heap_slots_typed _ _ _ (REPLICATE _ _)’ mp_tac >> simp[Once REPLICATE]) >>
  drule_all core_heap_abi_read_head >> strip_tac >>
  rename1 ‘read_memory_word env elem p st = (INL w,loaded)’ >>
  ‘core_heap_slots_typed env heap (p + 32) (REPLICATE k elem)’ by
    (irule core_heap_slots_tail >> qexists_tac ‘elem’ >> simp[]) >>
  qpat_x_assum ‘∀x1 x2 x3 x4. _’
    (qspecl_then [‘touched_reach reach p 32’, ‘INL (w:runtime_value)’,‘loaded’,‘w’] mp_tac) >>
  simp[] >> disch_then (qspec_then ‘heap’ mp_tac) >> simp[] >>
  disch_then (strip_assume_tac o MATCH_MP memory_abi_read_success) >>
  rename1 ‘memory_value env fuel elem w _ loaded = (INL v,reached,read_state)’ >>
  qpat_x_assum ‘∀x1 x2 x3 x4 x5 x6 x7 x8 x9. _’
    (qspecl_then [‘touched_reach reach p 32’, ‘INL (w:runtime_value)’,‘loaded’,‘w’,
                 ‘INL (v:runtime_value)’, ‘(reached,read_state)’, ‘reached’, ‘read_state’, ‘v’] mp_tac) >>
  simp[] >> disch_then (qspec_then ‘heap’ mp_tac) >> simp[] >>
  disch_then (strip_assume_tac o MATCH_MP memory_abi_read_success) >>
  pure_once_rewrite_tac[memory_value_def] >>
  simp[LET_THM, memory_abi_read_typed_def, Once value_abi_value_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> fs[])
QED

Resume memory_value_encoding_progress[fields]:
  rpt strip_tac >>
  rename1 ‘core_heap_slots_typed env heap p (ty :: tys)’ >>
  ‘abi_object_leaves_ok env fuel ty ∧ abi_object_fields_ok env fuel tys’ by
    (qpat_x_assum ‘abi_object_fields_ok _ _ _’ mp_tac >> simp[Once abi_object_leaves_ok_def]) >>
  drule_all core_heap_abi_read_head >> strip_tac >>
  rename1 ‘read_memory_word env ty p st = (INL w,loaded)’ >>
  ‘core_heap_slots_typed env heap (p + 32) tys’ by
    (irule core_heap_slots_tail >> qexists_tac ‘ty’ >> simp[]) >>
  qpat_x_assum ‘∀x1 x2 x3 x4. _’
    (qspecl_then [‘touched_reach reach p 32’, ‘INL (w:runtime_value)’,‘loaded’,‘w’] mp_tac) >>
  simp[] >> disch_then (qspec_then ‘heap’ mp_tac) >> simp[] >>
  disch_then (strip_assume_tac o MATCH_MP memory_abi_read_success) >>
  rename1 ‘memory_value env fuel ty w _ loaded = (INL v,reached,read_state)’ >>
  qpat_x_assum ‘∀x1 x2 x3 x4 x5 x6 x7 x8 x9. _’
    (qspecl_then [‘touched_reach reach p 32’, ‘INL (w:runtime_value)’,‘loaded’,‘w’,
                 ‘INL (v:runtime_value)’, ‘(reached,read_state)’, ‘reached’, ‘read_state’, ‘v’] mp_tac) >>
  simp[] >> disch_then (qspec_then ‘heap’ mp_tac) >> simp[] >>
  disch_then (strip_assume_tac o MATCH_MP memory_abi_read_success) >>
  pure_once_rewrite_tac[memory_value_def] >>
  simp[LET_THM, memory_abi_read_typed_def, Once value_abi_value_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> fs[])
QED

Finalise memory_value_encoding_progress

Triviality memory_abi_read_weaken:
  (∀v. stronger v ⇒ weaker v) ∧
  memory_abi_read_typed env heap st stronger result ⇒
  memory_abi_read_typed env heap st weaker result
Proof
  PairCases_on ‘result’ >> simp[memory_abi_read_typed_def] >> metis_tac[]
QED

Theorem memory_value_progress:
  (∀env fuel ty v reach st heap.
     abi_object_leaves_ok env fuel ty ∧ core_heap_typed env heap st ∧
     memory_abi_value_typed env heap ty v ⇒
     memory_abi_read_typed env heap st (IS_SOME o value_abi_value env ty)
       (memory_value env fuel ty v reach st)) ∧
  (∀env fuel elem p n reach st heap.
     abi_object_leaves_ok env fuel elem ∧ core_heap_typed env heap st ∧
     core_heap_slots_typed env heap p (REPLICATE n elem) ⇒
     memory_abi_read_typed env heap st (IS_SOME o values_abi_value env elem)
       (memory_elements env fuel elem p n reach st)) ∧
  (∀env fuel tys p reach st heap.
     abi_object_fields_ok env fuel tys ∧ core_heap_typed env heap st ∧
     core_heap_slots_typed env heap p tys ⇒
     memory_abi_read_typed env heap st (IS_SOME o fields_abi_value env tys)
       (memory_fields env fuel tys p reach st))
Proof
  rpt conj_tac >> rpt strip_tac >> irule memory_abi_read_weaken
  >- (irule_at Any (cj 1 memory_value_encoding_progress) >> simp[])
  >- (irule_at Any (cj 2 memory_value_encoding_progress) >> simp[])
  >- (irule_at Any (cj 3 memory_value_encoding_progress) >> simp[])
QED

Triviality core_heap_free_lt:
  core_heap_typed env heap st ⇒ FST (memory_load 64 st) < 2 ** 256
Proof
  simp[core_heap_typed_def, core_heap_header_def] >> decide_tac
QED

Theorem memory_load_touch:
  FST (memory_load a (memory_touch p n st)) = FST (memory_load a st)
Proof
  simp[memory_load_def, memory_read_def, memory_touch_def]
QED

Theorem memory_load_next:
  SND (memory_load p st) = memory_touch p 32 st
Proof
  simp[memory_load_def, memory_read_def]
QED

Theorem memory_touch_preserves_heap_prefix:
  memory_preserves_heap_prefix st (memory_touch a n st)
Proof
  simp[memory_preserves_heap_prefix_def, memory_load_touch, memory_read_def,
       memory_touch_def, touched_size_def] >> rw[] >> simp[]
QED

Theorem memory_bytes_preserves_heap_prefix:
  memory_preserves_heap_prefix st (SND (memory_bytes p st))
Proof
  simp[memory_bytes_def, memory_read_def, memory_load_next, pairTheory.ELIM_UNCURRY] >>
  irule memory_preserves_heap_prefix_trans >> qexists_tac `memory_touch p 32 st` >>
  simp[memory_touch_preserves_heap_prefix]
QED

Triviality memory_read_free_pointer:
  FST (memory_load 64 (SND (read_memory_word env ty p st))) = FST (memory_load 64 st) ∧
  FST (memory_load 64 (SND (memory_length (ArrayT elem len) p st))) = FST (memory_load 64 st) ∧
  FST (memory_load 64 (SND (memory_bytes p st))) = FST (memory_load 64 st)
Proof
  Cases_on `len` >>
  simp[read_memory_word_def, memory_length_def, memory_bytes_def,
       memory_read_def, memory_load_next, memory_load_touch, pairTheory.ELIM_UNCURRY]
QED

Triviality memory_word_free_pointer:
  read_memory_word env ty p st = (r,next) ⇒
  FST (memory_load 64 next) = FST (memory_load 64 st)
Proof
  metis_tac[pairTheory.SND, cj 1 memory_read_free_pointer]
QED

Triviality memory_length_free_pointer:
  memory_length (ArrayT elem len) p st = (n,next) ⇒
  FST (memory_load 64 next) = FST (memory_load 64 st)
Proof
  metis_tac[pairTheory.SND, cj 2 memory_read_free_pointer]
QED

Theorem memory_value_free_pointer:
  (∀env fuel ty v reach st.
     FST (memory_load 64 (SND (SND (memory_value env fuel ty v reach st)))) =
     FST (memory_load 64 st)) ∧
  (∀env fuel elem p n reach st.
     FST (memory_load 64 (SND (SND (memory_elements env fuel elem p n reach st)))) =
     FST (memory_load 64 st)) ∧
  (∀env fuel tys p reach st.
     FST (memory_load 64 (SND (SND (memory_fields env fuel tys p reach st)))) =
     FST (memory_load 64 st))
Proof
  ho_match_mp_tac memory_value_ind >> rpt conj_tac
  >- suspend "value"
  >- suspend "elements"
  >- simp[Once memory_value_def]
  >- suspend "fields"
QED

Resume memory_value_free_pointer[value]:
  rpt strip_tac >> pure_once_rewrite_tac[memory_value_def] >>
  Cases_on `v` >> simp[] >> rename1 `ReferenceValue ref` >> Cases_on `ref` >> simp[] >>
  Cases_on `ty` >> gvs[LET_THM, pairTheory.ELIM_UNCURRY, memory_read_free_pointer] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[memory_read_free_pointer])
QED

Resume memory_value_free_pointer[elements]:
  rpt strip_tac >> pure_once_rewrite_tac[memory_value_def] >>
  simp[LET_THM, pairTheory.ELIM_UNCURRY] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  drule memory_word_free_pointer >> simp[]
QED

Resume memory_value_free_pointer[fields]:
  rpt strip_tac >> pure_once_rewrite_tac[memory_value_def] >>
  simp[LET_THM, pairTheory.ELIM_UNCURRY] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  drule memory_word_free_pointer >> simp[]
QED

Finalise memory_value_free_pointer

Overload memory_read_context[local] =
  ``λ(st : source_state) (next : source_state).
      next.frame = st.frame ∧ next.scopes = st.scopes ∧ next.targets = st.targets ∧
      next.immutables = st.immutables``

Triviality memory_word_read_context:
  memory_read_context st (SND (read_memory_word env ty p st))
Proof
  simp[read_memory_word_def, LET_THM, pairTheory.ELIM_UNCURRY,
       memory_load_def, memory_read_def, memory_touch_def]
QED

Theorem memory_argument_read_context:
  memory_read_context st (SND (memory_bytes p st)) ∧
  memory_read_context st (SND (memory_length ty p st))
Proof
  ‘∀s a n. memory_read_context s (SND (memory_read a n s))’ by
    simp[memory_read_def, memory_touch_def] >>
  ‘memory_read_context st (SND (memory_load p st))’ by
    simp[memory_load_def, pairTheory.ELIM_UNCURRY] >>
  conj_tac
  >- simp[memory_bytes_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  Cases_on ‘ty’ >> PURE_REWRITE_TAC[memory_length_def, solidityASTTheory.sol_type_case_def] >>
  asm_simp_tac bool_ss [] >>
  rename1 ‘case len of NONE => memory_load p st | SOME k => (k,st)’ >> Cases_on ‘len’ >> simp[]
QED

Theorem memory_value_preserves_context:
  (∀env fuel ty v reach st.
     memory_read_context st (SND (SND (memory_value env fuel ty v reach st)))) ∧
  (∀env fuel item p n reach st.
     memory_read_context st (SND (SND (memory_elements env fuel item p n reach st)))) ∧
  (∀env fuel tys p reach st.
     memory_read_context st (SND (SND (memory_fields env fuel tys p reach st))))
Proof
  ho_match_mp_tac memory_value_ind >>
  conj_tac >- suspend "value" >>
  conj_tac >- suspend "elements" >>
  conj_tac >- simp[memory_value_def] >>
  suspend "fields"
QED

Resume memory_value_preserves_context[value]:
  rpt gen_tac >> strip_tac >> pure_once_rewrite_tac[memory_value_def] >>
  Cases_on ‘v’ >> simp[] >> rename1 ‘ReferenceValue ref’ >> Cases_on ‘ref’ >> simp[] >>
  Cases_on ‘ty’ >>
  PURE_REWRITE_TAC[solidityASTTheory.sol_type_case_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  simp_tac bool_ss [REWRITE_RULE [pairTheory.PAIR_EQ] memory_argument_read_context] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM, pairTheory.ELIM_UNCURRY]) >>
  simp[memory_argument_read_context] >>
  qpat_x_assum ‘memory_length _ _ _ = _’ (mp_tac o AP_TERM (Term ‘SND : num # source_state -> source_state’)) >>
  simp[memory_argument_read_context] >>
  metis_tac[memory_argument_read_context]
QED

Resume memory_value_preserves_context[elements]:
  rpt gen_tac >> strip_tac >> pure_once_rewrite_tac[memory_value_def] >>
  simp[LET_THM, pairTheory.ELIM_UNCURRY] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  qpat_x_assum ‘read_memory_word _ _ _ _ = _’ (mp_tac o AP_TERM
    (Term ‘SND : (runtime_value + source_completion) # source_state -> source_state’)) >>
  simp[memory_word_read_context] >> metis_tac[memory_word_read_context]
QED

Resume memory_value_preserves_context[fields]:
  rpt gen_tac >> strip_tac >> pure_once_rewrite_tac[memory_value_def] >>
  simp[LET_THM, pairTheory.ELIM_UNCURRY] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  qpat_x_assum ‘read_memory_word _ _ _ _ = _’ (mp_tac o AP_TERM
    (Term ‘SND : (runtime_value + source_completion) # source_state -> source_state’)) >>
  simp[memory_word_read_context] >> metis_tac[memory_word_read_context]
QED

Finalise memory_value_preserves_context

Theorem core_heap_array_read_shape:
  core_heap_typed env heap st ∧ core_heap_reference_ready env heap p (ArrayT elem len) ⇒
  ∃n next. memory_length (ArrayT elem len) p st = (n,next) ∧
    core_heap_typed env heap next ∧
    core_heap_slots_typed env heap (memory_data (ArrayT elem len) p) (REPLICATE n elem)
Proof
  strip_tac >> drule_all core_heap_array_length >> strip_tac >>
  qexistsl_tac [`n`,`next`] >> simp[]
  >- simp[core_heap_slots_typed_def] >>
  metis_tac[core_heap_array_slots]
QED

Triviality core_heap_array_header_reach:
  core_heap_typed env heap st ∧ core_heap_reference_ready env heap p (ArrayT elem len) ∧
  reach ≤ FST (memory_load 64 st) ⇒
  (case len of NONE => touched_reach reach p 32 | SOME k => reach) ≤
  FST (memory_load 64 st)
Proof
  Cases_on `len` >> simp[] >> strip_tac >>
  irule touched_reach_le >>
  metis_tac[core_heap_dynamic_header_span, core_heap_free_lt]
QED

Theorem core_heap_bytes_reach:
  core_heap_typed env heap st ∧ byte_sequence_type ty ∧
  core_heap_reference_ready env heap p ty ∧ reach ≤ FST (memory_load 64 st) ⇒
  touched_reach (touched_reach reach p 32) (p + 32) (LENGTH (FST (memory_bytes p st))) ≤
  FST (memory_load 64 st)
Proof
  strip_tac >> drule_all core_heap_bytes_span >> strip_tac >>
  drule core_heap_free_lt >> strip_tac >>
  `p + 32 < 2 ** 256` by decide_tac >>
  simp[touched_reach_memory_bytes, MAX_DEF]
QED

Triviality memory_value_result_free_pointer:
  memory_value env fuel ty w reach st = (r,reached,next) ⇒
  FST (memory_load 64 next) = FST (memory_load 64 st)
Proof
  metis_tac[pairTheory.SND, cj 1 memory_value_free_pointer]
QED

(* Share the successful head-read setup between array elements and struct fields.
   Their induction hypotheses supply the bound on the resulting `reached`. *)
Triviality core_heap_abi_read_item:
  abi_object_leaves_ok env fuel ty ∧ core_heap_typed env heap st ∧
  core_heap_slots_typed env heap p (ty :: tys) ∧ reach ≤ FST (memory_load 64 st) ⇒
  ∃w loaded v reached next.
    read_memory_word env ty p st = (INL w,loaded) ∧
    memory_value env fuel ty w (touched_reach reach p 32) loaded = (INL v,reached,next) ∧
    memory_abi_value_typed env heap ty w ∧
    core_heap_typed env heap loaded ∧ core_heap_typed env heap next ∧
    touched_reach reach p 32 ≤ FST (memory_load 64 loaded) ∧
    FST (memory_load 64 loaded) = FST (memory_load 64 st) ∧
    FST (memory_load 64 next) = FST (memory_load 64 st)
Proof
  strip_tac >>
  `touched_reach reach p 32 ≤ FST (memory_load 64 st)` by
    (irule touched_reach_le >> metis_tac[core_heap_slots_head_span, core_heap_free_lt]) >>
  drule_all core_heap_abi_read_head >> strip_tac >>
  drule memory_word_free_pointer >> strip_tac >>
  drule_all (cj 1 memory_value_progress) >>
  disch_then (qspec_then `touched_reach reach p 32` mp_tac) >>
  disch_then (strip_assume_tac o MATCH_MP memory_abi_read_success) >>
  drule memory_value_result_free_pointer >> strip_tac >>
  metis_tac[]
QED

Theorem memory_value_reach:
  (∀env fuel ty v reach st heap.
     abi_object_leaves_ok env fuel ty ∧ core_heap_typed env heap st ∧
     memory_abi_value_typed env heap ty v ∧ reach ≤ FST (memory_load 64 st) ⇒
     FST (SND (memory_value env fuel ty v reach st)) ≤ FST (memory_load 64 st)) ∧
  (∀env fuel elem p n reach st heap.
     abi_object_leaves_ok env fuel elem ∧ core_heap_typed env heap st ∧
     core_heap_slots_typed env heap p (REPLICATE n elem) ∧ reach ≤ FST (memory_load 64 st) ⇒
     FST (SND (memory_elements env fuel elem p n reach st)) ≤ FST (memory_load 64 st)) ∧
  (∀env fuel tys p reach st heap.
     abi_object_fields_ok env fuel tys ∧ core_heap_typed env heap st ∧
     core_heap_slots_typed env heap p tys ∧ reach ≤ FST (memory_load 64 st) ⇒
     FST (SND (memory_fields env fuel tys p reach st)) ≤ FST (memory_load 64 st))
Proof
  ho_match_mp_tac memory_value_ind >> rpt conj_tac
  >- suspend "value"
  >- suspend "elements"
  >- simp[Once memory_value_def]
  >- suspend "fields"
QED

Resume memory_value_reach[value]:
  rpt strip_tac >>
  qpat_x_assum `memory_abi_value_typed _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[memory_abi_value_typed_def])
  >- (Cases_on `ty` >> simp[Once memory_value_def]) >>
  gvs[] >> qpat_x_assum `memory_object_type ty` mp_tac >>
  Cases_on `ty` >> simp[memory_object_type_def] >>
  pure_once_rewrite_tac[memory_value_def] >>
  simp[LET_THM, pairTheory.ELIM_UNCURRY, byte_sequence_type_def]
  >- (irule core_heap_bytes_reach >> simp[] >> qexistsl_tac [`env`,`heap`,`BytesT`] >>
      simp[byte_sequence_type_def])
  >- (irule core_heap_bytes_reach >> simp[] >> qexistsl_tac [`env`,`heap`,`StringT`] >>
      simp[byte_sequence_type_def])
  >- (rename1 `core_heap_reference_ready env heap q (ArrayT elem len)` >>
      drule_all core_heap_array_read_shape >> strip_tac >>
      drule_all core_heap_array_header_reach >> strip_tac >>
      drule memory_length_free_pointer >> strip_tac >>
      `abi_object_leaves_ok env fuel elem` by
        (qpat_x_assum `abi_object_leaves_ok _ _ (ArrayT _ _)` mp_tac >>
         simp[Once abi_object_leaves_ok_def]) >>
      gvs[] >> first_x_assum (qspec_then `heap` mp_tac) >> simp[])
  >- (rename1 `core_heap_reference_ready env heap q (StructT id)` >>
      drule_all core_heap_struct_slots >> strip_tac >>
      `fuel ≠ 0 ∧ abi_object_fields_ok env (fuel − 1) (MAP SND fields)` by
        (qpat_x_assum `abi_object_leaves_ok _ _ (StructT _)` mp_tac >>
         simp[Once abi_object_leaves_ok_def]) >>
      gvs[] >> first_x_assum (qspec_then `heap` mp_tac) >> simp[])
QED

Resume memory_value_reach[elements]:
  rpt strip_tac >> Cases_on `n`
  >- simp[Once memory_value_def] >>
  rename1 `REPLICATE (SUC k) elem` >>
  `core_heap_slots_typed env heap p (elem :: REPLICATE k elem)` by
    (qpat_x_assum `core_heap_slots_typed _ _ _ (REPLICATE _ _)` mp_tac >> simp[Once REPLICATE]) >>
  drule_all core_heap_abi_read_item >> strip_tac >>
  `core_heap_slots_typed env heap (p + 32) (REPLICATE k elem)` by
    metis_tac[core_heap_slots_tail] >>
  pure_once_rewrite_tac[memory_value_def] >>
  gvs[LET_THM, pairTheory.ELIM_UNCURRY] >>
  `reached ≤ FST (memory_load 64 st)` by
    (qpat_x_assum `∀h. _ ⇒ reached ≤ _` (qspec_then `heap` mp_tac) >> simp[]) >>
  qpat_x_assum `∀h. _ ⇒ FST (SND (memory_elements _ _ _ _ _ _ _)) ≤ _`
    (qspec_then `heap` mp_tac) >> simp[]
QED

Resume memory_value_reach[fields]:
  rpt strip_tac >> rename1 `core_heap_slots_typed env heap p (ty :: tys)` >>
  `abi_object_leaves_ok env fuel ty ∧ abi_object_fields_ok env fuel tys` by
    (qpat_x_assum `abi_object_fields_ok _ _ _` mp_tac >> simp[Once abi_object_leaves_ok_def]) >>
  drule_all core_heap_abi_read_item >> strip_tac >>
  `core_heap_slots_typed env heap (p + 32) tys` by
    metis_tac[core_heap_slots_tail] >>
  pure_once_rewrite_tac[memory_value_def] >>
  gvs[LET_THM, pairTheory.ELIM_UNCURRY] >>
  `reached ≤ FST (memory_load 64 st)` by
    (qpat_x_assum `∀h. _ ⇒ reached ≤ _` (qspec_then `heap` mp_tac) >> simp[]) >>
  qpat_x_assum `∀h. _ ⇒ FST (SND (memory_fields _ _ _ _ _ _)) ≤ _`
    (qspec_then `heap` mp_tac) >> simp[]
QED

Finalise memory_value_reach
