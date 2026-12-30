Theory solidityMemoryReadSafety
Ancestors
  solidityABI solidityABISafety solidityAST solidityCoreWf solidityMemory
  solidityMemorySafety solidityMemoryUpdate yulEvaluator rich_list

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
  ho_match_mp_tac memory_value_ind >> rpt conj_tac
  >- suspend "value"
  >- suspend "elements"
  >- simp[Once memory_value_def, memory_abi_read_typed_def, Once value_abi_value_def]
  >- suspend "fields"
QED

Resume memory_value_progress[value]:
  rpt strip_tac >>
  qpat_x_assum ‘memory_abi_value_typed _ _ _ _’
    (strip_assume_tac o REWRITE_RULE[memory_abi_value_typed_def])
  >- (Cases_on ‘ty’ >> gvs[abi_scalar_type_def] >>
      simp[Once memory_value_def, memory_abi_read_typed_def, abi_scalar_encodable, abi_scalar_type_def]) >>
  qpat_x_assum ‘v = ReferenceValue _’ SUBST_ALL_TAC >>
  qpat_x_assum ‘memory_object_type ty’ mp_tac >> Cases_on ‘ty’ >> simp[memory_object_type_def] >>
  pure_once_rewrite_tac[memory_value_def] >>
  simp[LET_THM, pairTheory.ELIM_UNCURRY, byte_sequence_type_def]
  >- (mp_tac (Q.INST [‘ty’ |-> ‘BytesT’, ‘p’ |-> ‘q’] core_heap_memory_bytes) >>
      simp[byte_sequence_type_def] >> strip_tac >>
      simp[memory_abi_read_typed_def, Once value_abi_value_def, abi_value_def])
  >- (mp_tac (Q.INST [‘ty’ |-> ‘StringT’, ‘p’ |-> ‘q’] core_heap_memory_bytes) >>
      simp[byte_sequence_type_def] >> strip_tac >>
      simp[memory_abi_read_typed_def, Once value_abi_value_def, abi_value_def])
  >- (rename1 ‘core_heap_reference_ready env heap q (ArrayT elem len)’ >>
      drule_all core_heap_array_length >>
      disch_then (qx_choose_then ‘n’ (qx_choose_then ‘next’ (map_every assume_tac o CONJUNCTS))) >>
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
      simp[Once value_abi_value_def, optionTheory.IS_SOME_MAP])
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
      simp[Once value_abi_value_def, optionTheory.IS_SOME_MAP])
QED

Resume memory_value_progress[elements]:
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

Resume memory_value_progress[fields]:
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

Finalise memory_value_progress
