Theory solidityMaterializationSafety
Ancestors
  solidityABISafety solidityImmutableMemorySafety solidityMemoryDefault solidityMemorySafety solidityMemoryUpdate solidityABI solidityMemory
  solidityCoreWf solidityAST solidityEvaluator solidityStorage solidityStorageSafety finite_map alist rich_list

Triviality abi_scalar_slot_value:
  abi_scalar_type ty ∧ valid_type_shape ty ∧ declared_type_ok env ty ∧
  scalar_has_type env ty s ⇒ core_heap_slot_value env heap ty (ScalarValue s)
Proof
  Cases_on `ty` >> gvs[abi_scalar_type_def, is_stored_scalar_type_def,
    core_heap_slot_value_def, is_value_type_def, scalar_has_type_def] >>
  Cases_on `s` >> gvs[elementary_scalar_has_type_def] >> rw[] >> gvs[]
QED

Triviality wf_struct_field_types:
  wf_core_environment env ∧ lookup_struct env id = SOME fields ⇒
  EVERY (λty. valid_type_shape ty ∧ declared_type_ok env ty) (MAP SND fields)
Proof
  rw[wf_core_environment_def, lookup_struct_def, AllCaseEqs()] >>
  imp_res_tac ALOOKUP_MEM >>
  fs[listTheory.EVERY_MEM, listTheory.MEM_MAP] >> rw[] >>
  first_x_assum drule >> simp[wf_type_declaration_def, listTheory.EVERY_MEM] >>
  Cases_on `y` >> simp[] >> strip_tac >>
  qpat_x_assum `∀e. MEM e fields ⇒ _` (qspec_then `(q,r)` mp_tac) >> simp[]
QED

Triviality core_heap_array_slot:
  oEL j (REPLICATE n element) = SOME item ⇒
  core_heap_slot_type env (ArrayT element len) n j = SOME item
Proof
  simp[listTheory.oEL_EQ_EL, EL_REPLICATE, core_heap_slot_type_def]
QED

Triviality core_heap_struct_slot:
  lookup_struct env id = SOME fields ∧ oEL j (MAP SND fields) = SOME item ⇒
  core_heap_slot_type env (StructT id) (LENGTH fields) j = SOME item
Proof
  simp[listTheory.oEL_EQ_EL, listTheory.EL_MAP, core_heap_slot_type_def]
QED

Triviality core_heap_array_slots_ready:
  FLOOKUP heap.allocations (p,ArrayT element len) = SOME n ∧
  (∀j item. oEL j (REPLICATE n element) = SOME item ⇒
     core_heap_slot_address p (ArrayT element len) j ∈ heap.initialized_words) ⇒
  core_heap_reference_ready env heap p (ArrayT element len)
Proof
  simp[core_heap_reference_ready_def, memory_allocation_type_def, byte_sequence_type_def,
       core_heap_slot_type_def, listTheory.oEL_EQ_EL, EL_REPLICATE] >>
  metis_tac[]
QED

Triviality core_heap_struct_slots_ready:
  lookup_struct env id = SOME fields ∧
  FLOOKUP heap.allocations (p,StructT id) = SOME (LENGTH fields) ∧
  (∀j item. oEL j (MAP SND fields) = SOME item ⇒
     core_heap_slot_address p (StructT id) j ∈ heap.initialized_words) ⇒
  core_heap_reference_ready env heap p (StructT id)
Proof
  simp[core_heap_reference_ready_def, memory_allocation_type_def, byte_sequence_type_def,
       core_heap_slot_type_def, listTheory.oEL_EQ_EL, listTheory.EL_MAP] >>
  rpt strip_tac >>
  qexists_tac `LENGTH fields` >> simp[] >> metis_tac[]
QED

Overload materialize_keeps_context[local] =
  ``λ(old : source_state) (next : source_state).
    next.frame = old.frame ∧ next.immutables = old.immutables ∧
    next.scopes = old.scopes ∧ next.targets = old.targets``

Triviality new_byte_array_preserves_context:
  new_byte_array bs st = INL (p,next) ⇒ materialize_keeps_context st next
Proof
  simp[new_byte_array_def, AllCaseEqs()] >> rw[] >>
  drule allocate_byte_array_preserves_context >> strip_tac >>
  asm_simp_tac bool_ss [copy_with_cleanup_def, memory_write_def, memory_touch_def,
    LET_THM, combinTheory.K_THM, solidityStateTheory.source_state_accfupds]
QED

Theorem materialize_value_preserves_context:
  (∀env ty v st value next. materialize_value env ty v st = INL (value,next) ⇒
     materialize_keeps_context st next) ∧
  (∀env tys vs p st next. materialize_words env tys vs p st = INL next ⇒
     materialize_keeps_context st next)
Proof
  ho_match_mp_tac materialize_value_ind >>
  rpt strip_tac >> qpat_x_assum ‘_ = INL _’ mp_tac >>
  simp[Once materialize_value_def, LET_THM] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  rw[] >> imp_res_tac allocate_memory_preserves_context >>
  imp_res_tac new_byte_array_preserves_context >>
  gvs[write_memory_word_def, AllCaseEqs(), memory_store_def, memory_write_def, memory_touch_def] >>
  rpt IF_CASES_TAC >> gvs[]
QED

Theorem materialize_value_progress_with_immutable_words:
  (∀env ty v st heap fuel.
     wf_core_environment env ∧ wf_core_function_ids env ∧
     abi_object_leaves_ok env fuel ty ∧ valid_type_shape ty ∧ declared_type_ok env ty ∧
     decoded_memory_typed env fuel ty v ∧ core_heap_typed env heap st ⇒
     case materialize_value env ty v st of
       INR c => c = PanicCompletion 65 ∨
                c = InvalidCompletion "unsupported: reserved or out-of-range memory"
     | INL (value,next) =>
         ∃heap1. core_heap_typing_extends heap heap1 ∧
           core_heap_typed env heap1 next ∧ next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧
           core_heap_slot_value env heap1 ty value ∧
           memory_preserves_immutable_words st next) ∧
  (∀env tys vs a st heap fuel p ty length i.
     wf_core_environment env ∧ wf_core_function_ids env ∧
     abi_object_fields_ok env fuel tys ∧
     EVERY (λitem. valid_type_shape item ∧ declared_type_ok env item) tys ∧
     LIST_REL (decoded_memory_typed env fuel) tys vs ∧
     core_heap_typed env heap st ∧
     FLOOKUP heap.allocations (p,ty) = SOME length ∧
     a = core_heap_slot_address p ty i ∧
     (∀j item. oEL j tys = SOME item ⇒ core_heap_slot_type env ty length (i + j) = SOME item) ⇒
     case materialize_words env tys vs a st of
       INR c => c = PanicCompletion 65 ∨
                c = InvalidCompletion "unsupported: reserved or out-of-range memory"
     | INL next =>
         ∃heap1. core_heap_typing_extends heap heap1 ∧
           core_heap_typed env heap1 next ∧ next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧
           (∀j item. oEL j tys = SOME item ⇒
             core_heap_slot_address p ty (i + j) ∈ heap1.initialized_words) ∧
           memory_preserves_immutable_words st next)
Proof
  ho_match_mp_tac materialize_value_ind >> rpt conj_tac
  >- suspend "value"
  >- (simp[Once materialize_value_def, listTheory.oEL_def] >>
      rpt strip_tac >> qexists_tac `heap` >> simp[])
  >- suspend "words"
  >- simp[]
  >- simp[]
QED

Resume materialize_value_progress_with_immutable_words[words]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  pure_once_rewrite_tac[materialize_value_def] >>
  fs[Once abi_object_leaves_ok_def] >>
  qpat_x_assum `∀heap fuel. _` (qspecl_then [`heap`, `fuel`] mp_tac) >>
  simp[] >>
  Cases_on `materialize_value env ty v st` >> gvs[] >>
  TRY (qpat_x_assum `materialize_value _ _ _ _ = INR _` (K ALL_TAC) >>
       Cases_on `st.band.violated` >> gvs[band_fail_def]) >>
  rename1 `materialize_value _ _ _ _ = INL head_result` >>
  PairCases_on `head_result` >> gvs[] >> strip_tac >>
  rename1 `FLOOKUP heap.allocations (p,object_ty) = SOME length` >>
  `FLOOKUP heap1.allocations (p,object_ty) = SOME length` by
    fs[core_heap_typing_extends_def] >>
  `core_heap_slot_type env object_ty length i = SOME ty` by
    (first_x_assum (qspecl_then [`0`, `ty`] mp_tac) >>
     simp[listTheory.oEL_def]) >>
  drule_all core_heap_write_slot >> strip_tac >> simp[] >>
  `memory_preserves_immutable_words st next` by
    (irule memory_preserves_immutable_words_trans >> qexists_tac `head_result1` >> simp[] >>
     irule memory_slot_write_preserves_immutable_words >> simp[] >>
     qexistsl_tac [`env`,`heap1`,`i`,`ty`,`length`,`p`,`object_ty`,`head_result0`] >> simp[]) >>
  qabbrev_tac `written = heap1 with initialized_words :=
    core_heap_slot_address p object_ty i INSERT heap1.initialized_words` >>
  `core_heap_typing_extends heap1 written` by simp[Abbr `written`] >>
  `FLOOKUP written.allocations (p,object_ty) = SOME length` by simp[Abbr `written`] >>
  `core_heap_slot_address p object_ty i + 32 = core_heap_slot_address p object_ty (i + 1)` by
    (simp[core_heap_slot_address_def] >> decide_tac) >>
  `∀j item. oEL j tys = SOME item ⇒
    core_heap_slot_type env object_ty length (i + 1 + j) = SOME item` by
    (rpt strip_tac >>
     qpat_x_assum `∀j item. oEL j (_ :: _) = SOME item ⇒ _`
       (qspecl_then [`j + 1`, `item`] mp_tac) >>
     simp[listTheory.oEL_def] >>
     `i + (j + 1) = i + 1 + j` by decide_tac >> simp[]) >>
  qpat_x_assum `∀s. write_memory_word _ _ _ _ _ = INL s ⇒ _` (qspec_then `next` mp_tac) >>
  simp[] >>
  disch_then (qspecl_then [`written`, `fuel`, `p`, `object_ty`, `length`, `i + 1`] mp_tac) >>
  simp[] >> BasicProvers.TOP_CASE_TAC >> gvs[band_fail_def] >> strip_tac >> gvs[] >>
  rename1 `core_heap_typing_extends written final_heap` >>
  qexists_tac `final_heap` >> simp[] >> conj_tac
  >- (irule core_heap_typing_extends_trans >> qexists_tac `heap1` >> simp[] >>
      irule core_heap_typing_extends_trans >> qexists_tac `written` >> simp[]) >>
  reverse conj_tac
  >- (irule memory_preserves_immutable_words_trans >> qexists_tac `next` >> simp[]) >>
  rpt gen_tac >> Cases_on `j` >> simp[listTheory.oEL_def]
  >- (strip_tac >> qpat_x_assum `core_heap_typing_extends written _` mp_tac >>
      simp[core_heap_typing_extends_def, pred_setTheory.SUBSET_DEF, Abbr `written`]) >>
  `i + SUC n = i + 1 + n` by decide_tac >> simp[]
QED

Triviality materialize_scalar_typed:
  abi_scalar_type ty ∧ valid_type_shape ty ∧ declared_type_ok env ty ∧
  scalar_has_type env ty s ⇒
  materialize_value env ty (ScalarValue s) st = INL (ScalarValue s,st) ∧
  core_heap_slot_value env heap ty (ScalarValue s)
Proof
  strip_tac >> conj_tac
  >- (pure_once_rewrite_tac[materialize_value_def] >>
      Cases_on `ty` >> gvs[abi_scalar_type_def, is_stored_scalar_type_def, byte_sequence_type_def] >>
      Cases_on `s` >> simp[]) >>
  drule_all abi_scalar_slot_value >> simp[]
QED

Triviality decoded_abi_typed_scalar:
  abi_scalar_type ty ∧ decoded_memory_typed env fuel ty v ⇒
  ∃s. v = ScalarValue s ∧ scalar_has_type env ty s
Proof
  Cases_on `ty` >> simp[abi_scalar_type_def, is_stored_scalar_type_def,
    Once decoded_memory_typed_def, byte_sequence_type_def]
QED

Triviality materialize_bytes_typed:
  byte_sequence_type ty ∧ core_heap_typed env heap st ⇒
  case materialize_value env ty (ScalarValue (BytesValue bs)) st of
    INR c => c = PanicCompletion 65 ∨
                c = InvalidCompletion "unsupported: reserved or out-of-range memory"
  | INL (value,next) =>
      ∃heap1. core_heap_typing_extends heap heap1 ∧
        core_heap_typed env heap1 next ∧ next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧
        memory_preserves_heap_prefix st next ∧
        core_heap_slot_value env heap1 ty value
Proof
  strip_tac >>
  drule new_byte_array_preserves_prefix >> disch_then (qspec_then `bs` assume_tac) >>
  qpat_x_assum `byte_sequence_type ty` strip_assume_tac >>
  fs[byte_sequence_type_def] >>
  pure_once_rewrite_tac[materialize_value_def] >> simp[byte_sequence_type_def] >>
  Cases_on `new_byte_array bs st` >> gvs[] >>
  rename1 `new_byte_array _ _ = INL allocated` >> PairCases_on `allocated` >> gvs[] >>
  qexists_tac `heap with allocations :=
    heap.allocations |+ ((FST (memory_load 64 st),BytesT),LENGTH bs)` >>
  simp[core_heap_slot_value_def, memory_object_type_def,
       core_heap_reference_ready_def, memory_allocation_type_def, byte_sequence_type_def,
       FLOOKUP_UPDATE, core_heap_slot_type_def] >>
  fs[memory_preserves_heap_prefix_def] >> irule core_heap_allocate_extends >> metis_tac[]
QED

Resume materialize_value_progress_with_immutable_words[value]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `abi_scalar_type ty`
  >- (drule_all decoded_abi_typed_scalar >> strip_tac >> gvs[] >>
      drule_all materialize_scalar_typed >>
      disch_then (qspecl_then [`st`, `heap`] strip_assume_tac) >>
      simp[] >> qexists_tac `heap` >> simp[]) >>
  Cases_on `byte_sequence_type ty`
  >- (`∃bs. v = ScalarValue (BytesValue bs)` by
        (Cases_on `ty` >> fs[byte_sequence_type_def, Once decoded_memory_typed_def]) >>
      qpat_x_assum `v = ScalarValue (BytesValue _)` SUBST_ALL_TAC >>
      drule_all materialize_bytes_typed >> disch_then (qspec_then `bs` mp_tac) >>
      Cases_on `materialize_value env ty (ScalarValue (BytesValue bs)) st` >> simp[] >>
      rename1 `materialize_value _ _ _ _ = INL result` >> PairCases_on `result` >>
      rw[] >> qexists_tac `heap1` >> simp[] >>
      irule memory_prefix_preserves_immutable_words >>
      fs[core_heap_typed_def] >>
      drule (CONJUNCT1 materialize_value_preserves_context) >> simp[]) >>
  Cases_on `ty` >>
  gvs[Once abi_object_leaves_ok_def, byte_sequence_type_def, Once decoded_memory_typed_def] >>
  pure_once_rewrite_tac[materialize_value_def] >> gvs[LET_THM]
  >- suspend "array"
  >- suspend "struct"
QED

Resume materialize_value_progress_with_immutable_words[struct]:
  rename1 `lookup_struct env id = SOME fields` >>
  fs[decoded_memory_fields_list_rel] >> imp_res_tac listTheory.LIST_REL_LENGTH >> fs[] >>
  qpat_x_assum `LENGTH fields = LENGTH vs` (assume_tac o SYM) >>
  `32 * LENGTH fields + 31 + 2 ** 64 ≤ 2 ** 256` by (fs[] >> decide_tac) >>
  mp_tac (Q.INST [`ty` |-> `StructT id`,
    `length` |-> `LENGTH (fields : (ast_id # sol_type) list)`] allocate_memory_shell_typed) >>
  impl_tac >- metis_tac[] >>
  Cases_on `allocate_memory (32 * LENGTH fields) st` >> simp[] >>
  rename1 `allocate_memory _ _ = INL allocated` >> PairCases_on `allocated` >>
  simp[] >> strip_tac >>
  qabbrev_tac `fresh_heap = heap with allocations :=
    heap.allocations |+ ((allocated0,StructT id),LENGTH fields)` >>
  `core_heap_typing_extends heap fresh_heap` by
    (simp[Abbr `fresh_heap`] >> irule core_heap_allocate_extends >> metis_tac[]) >>
  `FLOOKUP fresh_heap.allocations (allocated0,StructT id) = SOME (LENGTH fields)` by
    simp[Abbr `fresh_heap`, FLOOKUP_UPDATE] >>
  imp_res_tac wf_struct_field_types >>
  qpat_x_assum `∀p st1. allocate_memory _ _ = INL (p,st1) ⇒ _`
    (qspecl_then [`allocated0`, `allocated1`] mp_tac) >> simp[] >>
  disch_then (qspecl_then [`fresh_heap`, `fuel - 1`, `allocated0`, `StructT id`,
                          `LENGTH fields`, `0`] mp_tac) >>
  simp[core_heap_slot_address_def] >>
  impl_tac >- metis_tac[core_heap_struct_slot] >>
  BasicProvers.TOP_CASE_TAC >> gvs[core_heap_slot_address_def, band_fail_def] >> strip_tac >> gvs[] >>
  rename1 `core_heap_typing_extends fresh_heap final_heap` >>
  qexists_tac `final_heap` >> simp[] >> conj_tac
  >- (irule core_heap_typing_extends_trans >> qexists_tac `fresh_heap` >> simp[]) >>
  reverse conj_tac
  >- (irule memory_preserves_immutable_words_trans >> qexists_tac `allocated1` >>
      simp[] >> irule allocate_memory_preserves_immutable_words >> fs[core_heap_typed_def] >>
      qexistsl_tac [`32 * LENGTH fields`,`FST (memory_load 64 st)`] >> simp[]) >>
  simp[core_heap_slot_value_def, memory_object_type_def] >>
  irule core_heap_struct_slots_ready >> simp[core_heap_slot_address_def] >>
  fs[core_heap_typing_extends_def] >> metis_tac[]
QED

Triviality abi_array_fields_ok:
  ∀n. abi_object_leaves_ok env fuel item ⇒
  abi_object_fields_ok env fuel (REPLICATE n item)
Proof
  Induct >> simp[Once abi_object_leaves_ok_def]
QED

Triviality allocate_array_shell:
  core_heap_typed env heap st ∧ n < 2 ** 64 ∧ (∀k. len = SOME k ⇒ n = k) ⇒
  case allocate_memory (32 * n + if len = NONE then 32 else 0) st of
    INL (p,next) =>
      p = FST (memory_load 64 st) ∧
      (if len = NONE then memory_store p n next else next).band = st.band ∧
      core_heap_typed env (heap with allocations := heap.allocations |+ ((p,ArrayT item len),n))
        (if len = NONE then memory_store p n next else next)
  | INR c => c = PanicCompletion 65
Proof
  Cases_on `len` >> simp[]
  >- (strip_tac >>
      SUBST1_TAC (numLib.DECIDE ``32 * n + 32 = 32 + 32 * n``) >>
      irule (SIMP_RULE (srw_ss()) [] allocate_dynamic_array_shell_typed) >> simp[]) >>
  strip_tac >>
  gvs[] >>
  irule allocate_memory_shell_typed >>
  simp[] >> decide_tac
QED

Resume materialize_value_progress_with_immutable_words[array]:
  rename1 `valid_type_shape (ArrayT item len)` >>
  fs[decoded_memory_elements_list_rel, declared_type_ok_def, valid_type_shape_def] >>
  `abi_object_fields_ok env fuel (REPLICATE (LENGTH vs) item)` by
    simp[abi_array_fields_ok] >>
  mp_tac (Q.INST [`n` |-> `LENGTH (vs : runtime_value list)`] allocate_array_shell) >>
  impl_tac >- simp[] >>
  Cases_on `allocate_memory (32 * LENGTH vs + if len = NONE then 32 else 0) st` >> simp[] >>
  rename1 `allocate_memory _ _ = INL allocated` >> PairCases_on `allocated` >>
  simp[] >> strip_tac >>
  qabbrev_tac `fresh_heap = heap with allocations :=
    heap.allocations |+ ((allocated0,ArrayT item len),LENGTH vs)` >>
  `core_heap_typing_extends heap fresh_heap` by
    (simp[Abbr `fresh_heap`] >> irule core_heap_allocate_extends >>
     Cases_on `len` >> metis_tac[]) >>
  `FLOOKUP fresh_heap.allocations (allocated0,ArrayT item len) = SOME (LENGTH vs)` by
    simp[Abbr `fresh_heap`, FLOOKUP_UPDATE] >>
  `(if len = NONE then allocated0 + 32 else allocated0) =
    core_heap_slot_address allocated0 (ArrayT item len) 0` by
    (Cases_on `len` >> simp[core_heap_slot_address_def]) >>
  qpat_x_assum `allocated0 = FST (memory_load 64 st)` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `∀p st1. INL (allocated0,allocated1) = INL (p,st1) ⇒ _`
    (qspecl_then [`allocated0`, `allocated1`] mp_tac) >> simp[] >>
  disch_then (qspecl_then [`fresh_heap`, `fuel`, `allocated0`, `ArrayT item len`,
                          `LENGTH vs`, `0`] mp_tac) >>
  simp[] >> impl_tac >- metis_tac[core_heap_array_slot] >>
  BasicProvers.TOP_CASE_TAC >> gvs[band_fail_def] >> strip_tac >> gvs[] >>
  rename1 `core_heap_typing_extends fresh_heap final_heap` >>
  qexists_tac `final_heap` >> simp[] >> conj_tac
  >- (irule core_heap_typing_extends_trans >> qexists_tac `fresh_heap` >> simp[]) >>
  reverse conj_tac
  >- (irule memory_preserves_immutable_words_trans >>
      qexists_tac `if len = NONE then memory_store allocated0 (LENGTH vs) allocated1 else allocated1` >>
      simp[] >>
      `core_heap_header st` by fs[core_heap_typed_def] >>
      `memory_preserves_immutable_words st allocated1` by
        metis_tac[allocate_memory_preserves_immutable_words] >>
      Cases_on `len` >> fs[] >>
      irule memory_preserves_immutable_words_trans >> qexists_tac `allocated1` >> simp[] >>
      `allocated0 = FST (memory_load 64 st)` by
        (drule allocate_memory_heap_header >>
         disch_then (qspec_then `32 * LENGTH vs + 32` mp_tac) >> simp[]) >>
      `allocated0 < 2 ** 256` by (fs[core_heap_header_def] >> decide_tac) >>
      irule memory_store_preserves_immutable_words >>
      fs[memory_preserves_immutable_words_def, core_heap_header_def, arithmeticTheory.LESS_MOD] >>
      decide_tac) >>
  simp[core_heap_slot_value_def, memory_object_type_def] >>
  irule core_heap_array_slots_ready >> simp[] >>
  fs[core_heap_typing_extends_def] >> metis_tac[]
QED

Finalise materialize_value_progress_with_immutable_words

Theorem materialize_value_progress:
  (∀env ty v st heap fuel.
     wf_core_environment env ∧ wf_core_function_ids env ∧
     abi_object_leaves_ok env fuel ty ∧ valid_type_shape ty ∧ declared_type_ok env ty ∧
     decoded_memory_typed env fuel ty v ∧ core_heap_typed env heap st ⇒
     case materialize_value env ty v st of
       INR c => c = PanicCompletion 65 ∨
                c = InvalidCompletion "unsupported: reserved or out-of-range memory"
     | INL (value,next) =>
         ∃heap1. core_heap_typing_extends heap heap1 ∧
           core_heap_typed env heap1 next ∧ next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧
           core_heap_slot_value env heap1 ty value) ∧
  (∀env tys vs a st heap fuel p ty length i.
     wf_core_environment env ∧ wf_core_function_ids env ∧
     abi_object_fields_ok env fuel tys ∧
     EVERY (λitem. valid_type_shape item ∧ declared_type_ok env item) tys ∧
     LIST_REL (decoded_memory_typed env fuel) tys vs ∧
     core_heap_typed env heap st ∧
     FLOOKUP heap.allocations (p,ty) = SOME length ∧
     a = core_heap_slot_address p ty i ∧
     (∀j item. oEL j tys = SOME item ⇒ core_heap_slot_type env ty length (i + j) = SOME item) ⇒
     case materialize_words env tys vs a st of
       INR c => c = PanicCompletion 65 ∨
                c = InvalidCompletion "unsupported: reserved or out-of-range memory"
     | INL next =>
         ∃heap1. core_heap_typing_extends heap heap1 ∧
           core_heap_typed env heap1 next ∧ next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧
           ∀j item. oEL j tys = SOME item ⇒
             core_heap_slot_address p ty (i + j) ∈ heap1.initialized_words)
Proof
  conj_tac >> rpt gen_tac >> strip_tac
  >- (drule_all (CONJUNCT1 materialize_value_progress_with_immutable_words) >>
      Cases_on `materialize_value env ty v st` >> simp[] >>
      rename1 `_ = INL result` >> PairCases_on `result` >> simp[] >> metis_tac[]) >>
  drule_all (CONJUNCT2 materialize_value_progress_with_immutable_words) >>
  Cases_on `materialize_words env tys vs a st` >> simp[] >> metis_tac[]
QED

Theorem materialize_value_typed:
  (∀env ty v st heap fuel.
     wf_core_environment env ∧ wf_core_function_ids env ∧
     abi_object_leaves_ok env fuel ty ∧ valid_type_shape ty ∧ declared_type_ok env ty ∧
     decoded_memory_typed env fuel ty v ∧ core_heap_typed env heap st ∧ ¬st.band.violated ⇒
     case materialize_value env ty v st of
       INR c => c = PanicCompletion 65 ∨
        c = InvalidCompletion "unsupported: reserved or out-of-range memory"
     | INL (value,next) =>
         ∃heap1. core_heap_typing_extends heap heap1 ∧
           core_heap_typed env heap1 next ∧ next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧
           core_heap_slot_value env heap1 ty value) ∧
  (∀env tys vs a st heap fuel p ty length i.
     wf_core_environment env ∧ wf_core_function_ids env ∧
     abi_object_fields_ok env fuel tys ∧
     EVERY (λitem. valid_type_shape item ∧ declared_type_ok env item) tys ∧
     LIST_REL (decoded_memory_typed env fuel) tys vs ∧
     core_heap_typed env heap st ∧ ¬st.band.violated ∧
     FLOOKUP heap.allocations (p,ty) = SOME length ∧
     a = core_heap_slot_address p ty i ∧
     (∀j item. oEL j tys = SOME item ⇒ core_heap_slot_type env ty length (i + j) = SOME item) ⇒
     case materialize_words env tys vs a st of
       INR c => c = PanicCompletion 65 ∨
        c = InvalidCompletion "unsupported: reserved or out-of-range memory"
     | INL next =>
         ∃heap1. core_heap_typing_extends heap heap1 ∧
           core_heap_typed env heap1 next ∧ next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧
           ∀j item. oEL j tys = SOME item ⇒
             core_heap_slot_address p ty (i + j) ∈ heap1.initialized_words)
Proof
  conj_tac >> rpt gen_tac >> strip_tac
  >- (drule_all (CONJUNCT1 materialize_value_progress) >>
      Cases_on `materialize_value env ty v st` >> simp[band_fail_def]) >>
  drule_all (CONJUNCT2 materialize_value_progress) >>
  Cases_on `materialize_words env tys vs a st` >> simp[band_fail_def]
QED

Definition materialized_abi_argument_def:
  materialized_abi_argument env limit heap ty v ⇔
    value_has_type env (SingleType ty) v ∧
    case ty of
      LocatedT MemoryLoc element =>
        ∃p. v = ReferenceValue (MemoryReference p element) ∧
            core_heap_reference_ready env heap p element
    | LocatedT CalldataLoc _ => decoded_argument_typed env limit ty v
    | _ => T
End

Triviality materialized_abi_arguments_extend:
  ∀tys vs. core_heap_typing_extends heap next ∧
    LIST_REL (materialized_abi_argument env limit heap) tys vs ⇒
    LIST_REL (materialized_abi_argument env limit next) tys vs
Proof
  Induct >> Cases_on `vs` >> simp[] >> strip_tac >>
  fs[materialized_abi_argument_def] >>
  BasicProvers.TOP_CASE_TAC >> gvs[] >> BasicProvers.TOP_CASE_TAC >> gvs[] >>
  metis_tac[core_heap_ready_extends]
QED

Theorem located_memory_has_shape:
  located_object_shape MemoryLoc ty ⇒
  valid_type_shape ty ∧ outer_location_free ty ∧ memory_object_type ty ∧ ¬is_value_type ty
Proof
  Induct_on `ty` >>
  gvs[located_object_shape_def, valid_type_shape_def, outer_location_free_def,
      memory_object_type_def, byte_sequence_type_def, is_value_type_def] >>
  rpt strip_tac >> gvs[] >> Cases_on `ty` >>
  gvs[is_stored_scalar_type_def, outer_location_free_def]
QED

Theorem copy_calldata_to_memory_progress:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  located_type_ok env CalldataLoc ty ∧ located_type_ok env MemoryLoc ty ∧
  (∀item n. ty = ArrayT item (SOME n) ⇒ length = n) ∧
  core_heap_typed env heap st ⇒
  case copy_to_memory env fuel (ReferenceValue (CalldataReference data length ty)) st of
    INR (c,next) => next = st ∧
      (c = RevertCompletion [] ∨ c = PanicCompletion 65 ∨
                c = InvalidCompletion "unsupported: reserved or out-of-range memory")
  | INL (value,next) =>
      ∃more. core_heap_typing_extends heap more ∧ core_heap_typed env more next ∧
        core_heap_slot_value env more ty value ∧ next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧
        materialize_keeps_context st next
Proof
  strip_tac >>
  ‘96 ≤ FST (memory_load 64 st) ∧ st.band.base + st.band.reserve ≤ FST (memory_load 64 st)’ by
    (fs[core_heap_typed_def, core_heap_header_def] >> decide_tac) >>
  drule_all (Q.INST [‘cd’ |-> ‘(st : source_state).frame.call_data’, ‘data’ |-> ‘data’]
    copy_calldata_array_typed) >>
  disch_then (qspecl_then [‘st’,‘data’] mp_tac) >>
  simp[copy_to_memory_def] >>
  Cases_on ‘copy_calldata_array env st.frame.call_data ty data length (FST (memory_load 64 st)) st.band’ >>
  simp[DISJ_IMP_THM] >>
  rename1 ‘copy_calldata_array _ _ _ _ _ _ _ = INL decoded’ >> strip_tac >>
  ‘abi_object_leaves_ok env (LENGTH env.type_declarations) ty ∧
   located_object_shape MemoryLoc ty ∧ declared_type_ok env ty’ by
    fs[located_type_ok_def, located_layout_ok_def, declared_type_ok_def] >>
  drule located_memory_has_shape >> strip_tac >>
  drule_all (CONJUNCT1 materialize_value_progress) >>
  Cases_on ‘materialize_value env ty decoded st’ >> simp[DISJ_IMP_THM] >>
  rename1 ‘materialize_value _ _ _ _ = INL result’ >> PairCases_on ‘result’ >>
  simp[] >> strip_tac >> drule (CONJUNCT1 materialize_value_preserves_context) >>
  metis_tac[]
QED

Theorem copy_calldata_bytes_preserves_prefix:
  byte_sequence_type ty ∧ core_heap_typed env heap st ⇒
  case copy_to_memory env fuel (ReferenceValue (CalldataReference data length ty)) st of
    INR (c,_) => c = RevertCompletion [] ∨ c = PanicCompletion 65 ∨
                 c = InvalidCompletion "unsupported: reserved or out-of-range memory"
  | INL (value,next) =>
      ∃more. core_heap_typed env more next ∧ core_heap_slot_value env more ty value ∧
        next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧ memory_preserves_heap_prefix st next ∧
        materialize_keeps_context st next
Proof
  strip_tac >>
  `located_type_ok env CalldataLoc ty ∧ (∀item n. ty ≠ ArrayT item (SOME n))` by
    (Cases_on `ty` >> fs[byte_sequence_type_def, located_type_ok_def,
     located_layout_ok_def, located_object_shape_def, declared_type_ok_def,
     valid_type_shape_def, Once abi_object_leaves_ok_def, abi_scalar_type_def,
     memory_type_ok_def, mapping_reachable_def]) >>
  `96 ≤ FST (memory_load 64 st) ∧ st.band.base + st.band.reserve ≤ FST (memory_load 64 st)` by
    (fs[core_heap_typed_def, core_heap_header_def] >> decide_tac) >>
  mp_tac (Q.INST [`cd` |-> `(st : source_state).frame.call_data`, `data` |-> `data`,
    `free` |-> `FST (memory_load 64 st)`, `reserved` |-> `(st : source_state).band`,
    `env` |-> `env`, `ty` |-> `ty`, `length` |-> `length`] copy_calldata_array_typed) >>
  impl_tac >- metis_tac[] >> simp[copy_to_memory_def] >>
  Cases_on `copy_calldata_array env st.frame.call_data ty data length (FST (memory_load 64 st)) st.band` >>
  simp[DISJ_IMP_THM] >> strip_tac >>
  `∃bs. x = ScalarValue (BytesValue bs)` by
    (Cases_on `ty` >> fs[byte_sequence_type_def, Once decoded_memory_typed_def]) >>
  qpat_x_assum `x = ScalarValue (BytesValue _)` SUBST_ALL_TAC >>
  drule_all materialize_bytes_typed >> disch_then (qspec_then `bs` mp_tac) >>
  Cases_on `materialize_value env ty (ScalarValue (BytesValue bs)) st` >> simp[DISJ_IMP_THM] >>
  rename1 `materialize_value _ _ _ _ = INL result` >> PairCases_on `result` >>
  simp[] >> strip_tac >> drule (CONJUNCT1 materialize_value_preserves_context) >>
  metis_tac[]
QED

Triviality materialize_abi_argument_progress:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  abi_type_ok env ty ∧ decoded_argument_typed env limit ty v ∧
  core_heap_typed env heap st ⇒
  case (case ty of
          LocatedT MemoryLoc element => materialize_value env element v st
        | _ => INL (call_result_value st.frame.self_address ty v, st)) of
    INR c => c = PanicCompletion 65 ∨
                c = InvalidCompletion "unsupported: reserved or out-of-range memory"
  | INL (value,next) =>
      ∃heap1. core_heap_typing_extends heap heap1 ∧ core_heap_typed env heap1 next ∧
        next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧ materialized_abi_argument env limit heap1 ty value
Proof
  strip_tac >> Cases_on `abi_scalar_type ty`
  >- (Cases_on `ty` >> fs[abi_scalar_type_def, is_stored_scalar_type_def,
        decoded_argument_typed_def, Once decoded_memory_typed_def, byte_sequence_type_def] >>
      simp[call_result_value_def, materialized_abi_argument_def, value_has_type_def] >>
      qexists_tac `heap` >> simp[]) >>
  Cases_on `ty` >> fs[abi_type_ok_def] >>
  rename1 `LocatedT loc element` >> Cases_on `loc` >> gvs[]
  >- suspend "memory_argument"
  >- suspend "calldata_argument"
QED

Resume materialize_abi_argument_progress[calldata_argument]:
  fs[decoded_argument_typed_def] >> gvs[call_result_value_def] >>
  qexists_tac `heap` >>
  simp[materialized_abi_argument_def, value_has_type_def, decoded_argument_typed_def]
QED

Resume materialize_abi_argument_progress[memory_argument]:
  `located_object_shape MemoryLoc element ∧ declared_type_ok env element` by
    fs[located_type_ok_def, located_layout_ok_def, declared_type_ok_def] >>
  imp_res_tac located_memory_has_shape >>
  fs[decoded_argument_typed_def] >>
  drule_all (CONJUNCT1 materialize_value_progress) >>
  Cases_on `materialize_value env element v st` >> simp[] >>
  rename1 `materialize_value _ _ _ _ = INL materialized` >> PairCases_on `materialized` >>
  simp[] >> strip_tac >>
  fs[core_heap_slot_value_def] >> gvs[] >>
  qexists_tac `heap1` >> simp[materialized_abi_argument_def, value_has_type_def]
QED

Finalise materialize_abi_argument_progress

Theorem materialize_abi_argument:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  abi_type_ok env ty ∧ decoded_argument_typed env limit ty v ∧
  core_heap_typed env heap st ∧ ¬st.band.violated ⇒
  case (case ty of
          LocatedT MemoryLoc element => materialize_value env element v st
        | _ => INL (call_result_value st.frame.self_address ty v, st)) of
    INR c => c = PanicCompletion 65 ∨
        c = InvalidCompletion "unsupported: reserved or out-of-range memory"
  | INL (value,next) =>
      ∃heap1. core_heap_typing_extends heap heap1 ∧ core_heap_typed env heap1 next ∧
        next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧ materialized_abi_argument env limit heap1 ty value
Proof
  strip_tac >> drule_all materialize_abi_argument_progress >>
  BasicProvers.TOP_CASE_TAC >> simp[band_fail_def]
QED

Theorem materialize_abi_arguments_progress:
  ∀tys vs st heap.
    wf_core_environment env ∧ wf_core_function_ids env ∧
    EVERY (abi_type_ok env) tys ∧ LIST_REL (decoded_argument_typed env limit) tys vs ∧
    core_heap_typed env heap st ⇒
    case materialize_arguments env tys vs st of
      INR c => c = PanicCompletion 65 ∨
               c = InvalidCompletion "unsupported: reserved or out-of-range memory"
    | INL (values,next) =>
        ∃heap1. core_heap_typing_extends heap heap1 ∧ core_heap_typed env heap1 next ∧
          next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧ LIST_REL (materialized_abi_argument env limit heap1) tys values
Proof
  Induct >> Cases_on `vs` >> simp[materialize_arguments_def]
  >- (rpt strip_tac >> qexists_tac `heap` >> simp[]) >>
  rpt strip_tac >>
  drule_all materialize_abi_argument_progress >>
  BasicProvers.TOP_CASE_TAC >> gvs[band_fail_def, DISJ_IMP_THM]
  >| [ALL_TAC, Cases_on `st.band.violated` >> gvs[]] >>
  rename1 `_ = INL head_value` >> PairCases_on `head_value` >> gvs[] >>
  strip_tac >>
  last_x_assum (qspecl_then [`t`, `head_value1`, `heap1`] mp_tac) >>
  simp[] >> BasicProvers.TOP_CASE_TAC >> gvs[band_fail_def, DISJ_IMP_THM]
  >| [ALL_TAC, Cases_on `head_value1.band.violated` >> gvs[]] >>
  rename1 `materialize_arguments _ _ _ _ = INL tail_values` >> PairCases_on `tail_values` >>
  simp[] >> strip_tac >>
  rename1 `core_heap_typing_extends heap1 final_heap` >>
  qexists_tac `final_heap` >> simp[] >> conj_tac
  >- (irule core_heap_typing_extends_trans >> qexists_tac `heap1` >> simp[]) >>
  drule_all (Q.SPECL [`[h]`, `[head_value0]`] materialized_abi_arguments_extend
    |> SIMP_RULE (srw_ss()) []) >> simp[]
QED

Theorem materialize_abi_arguments_typed:
  ∀tys vs st heap.
    wf_core_environment env ∧ wf_core_function_ids env ∧
    EVERY (abi_type_ok env) tys ∧ LIST_REL (decoded_argument_typed env limit) tys vs ∧
    core_heap_typed env heap st ∧ ¬st.band.violated ⇒
    case materialize_arguments env tys vs st of
      INR c => c = PanicCompletion 65 ∨
        c = InvalidCompletion "unsupported: reserved or out-of-range memory"
    | INL (values,next) =>
        ∃heap1. core_heap_typing_extends heap heap1 ∧ core_heap_typed env heap1 next ∧
          next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧ LIST_REL (materialized_abi_argument env limit heap1) tys values
Proof
  rpt strip_tac >> drule_all materialize_abi_arguments_progress >>
  BasicProvers.TOP_CASE_TAC >> simp[band_fail_def]
QED

Theorem materialize_arguments_preserves_context:
  ∀tys vs st values next. materialize_arguments env tys vs st = INL (values,next) ⇒
    materialize_keeps_context st next
Proof
  Induct >> Cases_on ‘vs’ >> rw[materialize_arguments_def, AllCaseEqs()] >>
  imp_res_tac (CONJUNCT1 materialize_value_preserves_context) >>
  first_x_assum drule >> strip_tac >> gvs[]
QED

(* Hold the bodies of proof-only abbreviations opaque to the simplifier.
 * Their local equations unfold them explicitly, like ordinary definitions. *)
Theorem storage_copy_marker_cong[local]:
  marker$stmarker (x : 'a) = marker$stmarker x
Proof
  REFL_TAC
QED

val _ = augment_srw_ss [simpLib.SSFRAG {
  name = SOME "storage_copy_abbreviations", convs = [], rewrs = [], ac = [],
  filter = NONE, dprocs = [], congs = [storage_copy_marker_cong]}]

(* A storage copy may change memory, but not the rest of the live frame. *)
Overload storage_copy_state_ok[local] = Term `marker$stmarker (λold next.
  memory_preserves_heap_prefix old next ∧
  next.band.base = old.band.base ∧ next.band.reserve = old.band.reserve ∧
  next.frame = old.frame ∧ next.immutables = old.immutables ∧
  next.scopes = old.scopes ∧ next.targets = old.targets)`

Theorem storage_copy_state_ok_def[local]:
  storage_copy_state_ok old next ⇔
    memory_preserves_heap_prefix old next ∧
    next.band.base = old.band.base ∧ next.band.reserve = old.band.reserve ∧
    next.frame = old.frame ∧ next.immutables = old.immutables ∧
    next.scopes = old.scopes ∧ next.targets = old.targets
Proof
  pure_rewrite_tac[markerTheory.stmarker_def] >> BETA_TAC >> REFL_TAC
QED

Theorem storage_copy_state_refl[local,simp]:
  storage_copy_state_ok st st
Proof
  simp[storage_copy_state_ok_def, memory_preserves_heap_prefix_def]
QED

Theorem storage_copy_state_trans[local]:
  storage_copy_state_ok old mid ∧ storage_copy_state_ok mid next ⇒
  storage_copy_state_ok old next
Proof
  simp[storage_copy_state_ok_def] >> metis_tac[memory_preserves_heap_prefix_trans]
QED

Theorem storage_copy_write_fields[local,simp]:
  (memory_write a bs st).frame = st.frame ∧
  (memory_write a bs st).immutables = st.immutables ∧
  (memory_write a bs st).scopes = st.scopes ∧
  (memory_write a bs st).targets = st.targets
Proof
  simp[memory_write_def, memory_touch_def]
QED

Theorem storage_copy_store_fields[local,simp]:
  (memory_store a w st).frame = st.frame ∧
  (memory_store a w st).immutables = st.immutables ∧
  (memory_store a w st).scopes = st.scopes ∧
  (memory_store a w st).targets = st.targets
Proof
  simp[memory_store_def]
QED

Theorem storage_copy_load_free[local]:
  core_heap_header st ⇒
  core_heap_header (SND (memory_load 64 st)) ∧
  FST (memory_load 64 (SND (memory_load 64 st))) = FST (memory_load 64 st) ∧
  storage_copy_state_ok st (SND (memory_load 64 st))
Proof
  simp[storage_copy_state_ok_def, core_heap_header_def,
       memory_preserves_heap_prefix_def, memory_load_def, memory_read_def,
       memory_touch_def, yulEvaluatorTheory.band_overlaps_def,
       yulEvaluatorTheory.yul_memory_in_bounds_def,
       yulEvaluatorTheory.touched_size_def, arithmeticTheory.NOT_LESS]
QED

Theorem storage_copy_scratch[local]:
  core_heap_header st ⇒
  core_heap_header (scratch_write w st) ∧
  storage_copy_state_ok st (scratch_write w st) ∧
  ∀a. 32 ≤ a ∧ a < 2 ** 256 ⇒
      FST (memory_load a (scratch_write w st)) = FST (memory_load a st)
Proof
  Cases_on `w` >> simp[scratch_write_def] >> strip_tac >>
  qabbrev_tac `bs = num_to_bytes 32 (w2n x)` >>
  `LENGTH bs = 32` by simp[Abbr `bs`, solidityScalarTheory.num_to_bytes_length] >>
  `128 ≤ st.band.base ∧ FST (memory_load 64 st) < 2 ** 64` by fs[core_heap_header_def] >>
  `∀a n. 32 ≤ a ∧ a < 2 ** 256 ⇒
      FST (memory_read a n (memory_write 0 bs st)) = FST (memory_read a n st)` by
    (rpt strip_tac >> irule memory_read_write_disjoint >> simp[arithmeticTheory.LESS_MOD]) >>
  `∀a. 32 ≤ a ∧ a < 2 ** 256 ⇒
      FST (memory_load a (memory_write 0 bs st)) = FST (memory_load a st)` by
    simp[memory_load_def, pairTheory.ELIM_UNCURRY] >>
  simp[] >> conj_tac
  >- (irule memory_write_heap_header >> simp[]) >>
  `(memory_write 0 bs st).band = st.band ∧ st.memory_size ≤ (memory_write 0 bs st).memory_size` by
    (simp[memory_write_def, memory_touch_def, yulEvaluatorTheory.band_overlaps_def,
       yulEvaluatorTheory.yul_memory_in_bounds_def,
          yulEvaluatorTheory.touched_size_def] >> decide_tac) >>
  simp[storage_copy_state_ok_def, memory_preserves_heap_prefix_def] >>
  rpt strip_tac >> first_assum irule >> fs[] >> decide_tac
QED

Theorem storage_copy_write_after[local]:
  core_heap_header old ∧ core_heap_header st ∧ storage_copy_state_ok old st ∧
  FST (memory_load 64 old) ≤ a ∧ a < 2 ** 256 ⇒
  core_heap_header (memory_write a bs st) ∧
  FST (memory_load 64 (memory_write a bs st)) = FST (memory_load 64 st) ∧
  storage_copy_state_ok old (memory_write a bs st)
Proof
  simp[storage_copy_state_ok_def] >> strip_tac >>
  mp_tac (Q.INST [`old` |-> `old`, `st` |-> `st`, `a` |-> `a`, `bs` |-> `bs`]
    memory_write_preserves_heap_prefix) >> simp[memory_write_band_fields]
QED

Theorem storage_copy_store_after[local]:
  core_heap_header old ∧ core_heap_header st ∧ storage_copy_state_ok old st ∧
  FST (memory_load 64 old) ≤ a ∧ a < 2 ** 256 ⇒
  core_heap_header (memory_store a w st) ∧
  FST (memory_load 64 (memory_store a w st)) = FST (memory_load 64 st) ∧
  storage_copy_state_ok old (memory_store a w st)
Proof
  rewrite_tac[memory_store_def] >> MATCH_ACCEPT_TAC storage_copy_write_after
QED

Theorem storage_copy_load_before[local]:
  a + 32 ≤ b ∧ b < 2 ** 256 ⇒
  FST (memory_load a (memory_write b bs st)) = FST (memory_load a st)
Proof
  strip_tac >> simp[memory_load_def, pairTheory.ELIM_UNCURRY] >>
  AP_TERM_TAC >> irule memory_read_write_disjoint >>
  `a < 2 ** 256` by decide_tac >> simp[arithmeticTheory.LESS_MOD]
QED

Theorem storage_copy_store_before[local]:
  a + 32 ≤ b ∧ b < 2 ** 256 ⇒
  FST (memory_load a (memory_store b w st)) = FST (memory_load a st)
Proof
  simp[memory_store_def, storage_copy_load_before]
QED

Theorem storage_copy_finalize[local]:
  core_heap_header st ∧ p = FST (memory_load 64 st) ∧
  bytes_needed + 31 + 2 ** 64 ≤ 2 ** 256 ⇒
  case finalize_allocation p bytes_needed st of
    INR c => c = PanicCompletion 65
  | INL next =>
      core_heap_header next ∧ storage_copy_state_ok st next ∧
      FST (memory_load 64 next) = p + (bytes_needed + 31) DIV 32 * 32 ∧
      ∀a. 128 ≤ a ∧ a < 2 ** 256 ⇒
        FST (memory_load a next) = FST (memory_load a st)
Proof
  strip_tac >>
  `128 ≤ st.band.base ∧ p < 2 ** 64` by fs[core_heap_header_def] >>
  `bytes_needed + 31 < 2 ** 256` by (fs[] >> decide_tac) >>
  qabbrev_tac `q = p + (bytes_needed + 31) DIV 32 * 32` >>
  `q < 2 ** 256` by
    (mp_tac (Q.SPEC `32` arithmeticTheory.DIVISION) >> simp[] >>
     disch_then (qspec_then `bytes_needed + 31` mp_tac) >> simp[Abbr `q`] >> fs[] >> decide_tac) >>
  `p ≤ q` by (simp[Abbr `q`] >> decide_tac) >>
  `finalize_allocation p bytes_needed st =
   if 2 ** 64 ≤ q then INR (PanicCompletion 65) else INL (memory_store 64 q st)` by
    (pure_rewrite_tac[finalize_allocation_def, LET_THM] >>
     `((bytes_needed + 31) MOD 2 ** 256 DIV 32 * 32) =
       (bytes_needed + 31) DIV 32 * 32` by simp[arithmeticTheory.LESS_MOD] >>
     pop_assum (SUBST1_TAC) >>
     qpat_x_assum `Abbrev (q = _)` (fn th => pure_rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     `q MOD 2 ** 256 = q` by simp[arithmeticTheory.LESS_MOD] >>
     `¬(q < p)` by decide_tac >> simp[]) >>
  drule_all finalize_allocation_heap_header >>
  disch_then (qspec_then `bytes_needed` mp_tac) >>
  Cases_on `2 ** 64 ≤ q` >> simp[] >> strip_tac >> gvs[memory_store_load] >>
  `(memory_store 64 q st).band = st.band ∧ st.memory_size ≤ (memory_store 64 q st).memory_size` by
    (simp[memory_store_def, memory_write_def, memory_touch_def,
          solidityScalarTheory.num_to_bytes_length, yulEvaluatorTheory.band_overlaps_def,
       yulEvaluatorTheory.yul_memory_in_bounds_def,
          yulEvaluatorTheory.touched_size_def] >> decide_tac) >>
  `∀a n. 128 ≤ a ∧ a < 2 ** 256 ⇒
      FST (memory_read a n (memory_store 64 q st)) = FST (memory_read a n st)` by
    (rpt strip_tac >> simp[memory_store_def] >> irule memory_read_write_disjoint >>
     simp[arithmeticTheory.LESS_MOD, solidityScalarTheory.num_to_bytes_length]) >>
  `q < 2 ** 256` by (fs[] >> decide_tac) >>
  simp[storage_copy_state_ok_def, memory_preserves_heap_prefix_def, memory_store_load] >>
  simp[memory_load_def, pairTheory.ELIM_UNCURRY]
QED

Theorem finalize_copied_string:
  core_heap_typed env heap st ∧ p = FST (memory_load 64 st) ∧
  offset < 2 ** 64 ∧ length < 2 ** 64 ∧ offset + 36 + length ≤ LENGTH data ∧
  length = abi_word data (offset + 4) ∧ written = memory_write p (DROP 4 data) st ⇒
  case finalize_allocation p (offset + 32 + length) written of
    INR c => c = PanicCompletion 65
  | INL next =>
      ∃more. core_heap_typing_extends heap more ∧ core_heap_typed env more next ∧
        core_heap_reference_ready env more (p + offset) StringT ∧
        next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧
        next.frame = st.frame ∧ next.scopes = st.scopes ∧
        next.targets = st.targets ∧ next.immutables = st.immutables
Proof
  strip_tac >> ‘core_heap_header st’ by fs[core_heap_typed_def] >>
  ‘128 ≤ p ∧ p < 2 ** 64’ by (fs[core_heap_header_def] >> decide_tac) >>
  ‘p < 2 ** 256 ∧ p + offset < 2 ** 256 ∧ offset + 32 + length + 31 + 2 ** 64 ≤ 2 ** 256’ by
    (fs[] >> decide_tac) >>
  ‘core_heap_header written ∧ FST (memory_load 64 written) = p ∧ storage_copy_state_ok st written’ by
    (qpat_assum ‘written = _’ SUBST1_TAC >>
     mp_tac (Q.INST [‘old’ |-> ‘st’, ‘a’ |-> ‘p’, ‘bs’ |-> ‘DROP 4 data’] storage_copy_write_after) >>
     simp[]) >>
  ‘FST (memory_load (p + offset) written) = length’ by
    (‘FST (memory_read (p + offset) 32 written) = TAKE 32 (DROP (offset + 4) data)’ by
       (‘DROP (offset + 4) data = DROP offset (DROP 4 data)’ by simp_tac bool_ss [DROP_DROP_T] >>
        pop_assum SUBST1_TAC >> qpat_assum ‘written = _’ SUBST1_TAC >>
        irule memory_read_written_slice >>
        simp[listTheory.LENGTH_DROP] >> decide_tac) >>
     qpat_x_assum ‘length = abi_word _ _’ SUBST1_TAC >>
     simp_tac bool_ss [memory_load_def, abi_word_def, LET_THM, pairTheory.ELIM_UNCURRY, pairTheory.FST] >>
     pop_assum SUBST1_TAC >> REFL_TAC) >>
  mp_tac (Q.INST [‘st’ |-> ‘written’, ‘p’ |-> ‘p’,
    ‘bytes_needed’ |-> ‘offset + 32 + length’] storage_copy_finalize) >>
  impl_tac >- simp[] >> Cases_on ‘finalize_allocation p (offset + 32 + length) written’ >>
  simp_tac bool_ss [sumTheory.sum_case_def] >> strip_tac >>
  rename1 ‘storage_copy_state_ok written next’ >>
  ‘storage_copy_state_ok st next’ by metis_tac[storage_copy_state_trans] >>
  ‘core_heap_typed env heap next’ by
    (irule core_heap_preserved_by_prefix >> simp[] >> qexists_tac ‘st’ >> fs[storage_copy_state_ok_def]) >>
  ‘p + offset + 32 + length ≤ FST (memory_load 64 next)’ by
    (mp_tac (Q.INST [‘n’ |-> ‘offset + 32 + length’] byte_length_le_rounded) >> simp[] >> decide_tac) >>
  ‘FST (memory_load (p + offset) next) = length’ by
    (qpat_x_assum ‘∀a. _ ⇒ FST (memory_load a next) = _’ (qspec_then ‘p + offset’ mp_tac) >>
     simp[] >> fs[] >> decide_tac) >>
  ‘p + offset + 32 + length ≤ next.memory_size’ by
    (‘offset + 32 + length ≤ LENGTH (DROP 4 data)’ by (simp[listTheory.LENGTH_DROP] >> decide_tac) >>
     ‘DROP 4 data ≠ []’ by (strip_tac >> fs[] >> decide_tac) >>
     ‘p + LENGTH (DROP 4 data) ≤ written.memory_size’ by
       (qpat_assum ‘written = _’ SUBST1_TAC >> irule memory_write_size_covers >> simp[]) >>
     qpat_assum ‘storage_copy_state_ok written next’ mp_tac >>
     simp_tac bool_ss [storage_copy_state_ok_def, memory_preserves_heap_prefix_def] >>
     strip_tac >> decide_tac) >>
  ‘∀q qty len. FLOOKUP heap.allocations (q,qty) = SOME len ⇒ q + core_heap_extent qty len ≤ p’ by
    (rpt strip_tac >>
     ‘core_heap_allocation_typed env heap st q qty len’ by (irule core_heap_lookup_allocation >> simp[]) >>
     fs[core_heap_allocation_typed_def]) >>
  ‘∀n. FLOOKUP heap.allocations (p + offset,BytesT) ≠ SOME n’ by
    (rpt strip_tac >> first_x_assum drule >> simp[core_heap_extent_def, byte_sequence_type_def] >> decide_tac) >>
  ‘next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧
   next.frame = st.frame ∧ next.scopes = st.scopes ∧ next.targets = st.targets ∧
   next.immutables = st.immutables’ by
    (qpat_assum ‘storage_copy_state_ok st next’ mp_tac >>
     simp_tac bool_ss [storage_copy_state_ok_def] >>
     strip_tac >> asm_rewrite_tac[]) >>
  ‘core_heap_allocation_typed env heap next (p + offset) BytesT length’ by
    (simp_tac bool_ss [core_heap_allocation_typed_def, core_heap_extent_def, byte_sequence_type_def,
        memory_allocation_type_def, core_heap_slot_type_def, sol_type_distinct, sol_type_case_def,
        optionTheory.NOT_NONE_SOME] >>
     qpat_assum ‘core_heap_header st’ (strip_assume_tac o REWRITE_RULE [core_heap_header_def]) >>
     simp_tac bool_ss [] >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE (rpt strip_tac >> decide_tac))) >>
  ‘core_heap_typed env (heap with allocations := heap.allocations |+ ((p + offset,BytesT),length)) next’ by
    (irule core_heap_register_allocation >> asm_simp_tac bool_ss [] >>
     rpt strip_tac >> qpat_assum ‘∀q qty len. _ ⇒ _ ≤ p’ drule >> decide_tac) >>
  qexists_tac ‘heap with allocations := heap.allocations |+ ((p + offset,BytesT),length)’ >>
  simp[core_heap_reference_ready_def, memory_allocation_type_def, core_heap_slot_type_def,
       byte_sequence_type_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  simp[core_heap_typing_extends_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  rpt strip_tac >> PairCases_on ‘key’ >> gvs[] >> metis_tac[]
QED

Overload storage_copy_completion_ok[local] = Term `marker$stmarker (λc.
  (∃code. c = PanicCompletion code) ∨ c = FuelExhausted ∨
  (∃reason. c = InvalidCompletion reason ∧ storage_abi_boundary reason))`

Theorem storage_copy_completion_ok_def[local]:
  storage_copy_completion_ok c ⇔
    (∃code. c = PanicCompletion code) ∨ c = FuelExhausted ∨
    (∃reason. c = InvalidCompletion reason ∧ storage_abi_boundary reason)
Proof
  pure_rewrite_tac[markerTheory.stmarker_def] >> BETA_TAC >> REFL_TAC
QED

Overload storage_copy_result_ok[local] = Term `marker$stmarker (λP result.
  case result of INL x => P x | INR (c,_) => storage_copy_completion_ok c)`

Theorem storage_copy_result_ok_def[local]:
  storage_copy_result_ok P result ⇔
    case result of INL x => P x | INR (c,_) => storage_copy_completion_ok c
Proof
  pure_once_rewrite_tac[markerTheory.stmarker_def] >> BETA_TAC >> (simp[storage_copy_completion_ok_def])
QED

Theorem storage_copy_result_cases[local,simp]:
  (storage_copy_result_ok P (INL x) ⇔ P x) ∧
  (storage_copy_result_ok P (INR (c,st)) ⇔ storage_copy_completion_ok c)
Proof
  simp[storage_copy_result_ok_def]
QED

Theorem storage_copy_boundary_cases[local,simp]:
  storage_copy_completion_ok (PanicCompletion code) ∧
  storage_copy_completion_ok FuelExhausted ∧
  storage_copy_completion_ok (InvalidCompletion "bad storage read") ∧
  storage_copy_completion_ok (InvalidCompletion
    "unsupported: a stored sequence of 2^64 or more elements encoded to memory")
Proof
  simp[storage_copy_completion_ok_def, storage_abi_boundary_def]
QED

Overload storage_copy_value_ok[local] = Term `marker$stmarker (λenv heap st ty result.
  ∃heap1. core_heap_typing_extends heap heap1 ∧ core_heap_typed env heap1 (SND result) ∧
    storage_copy_state_ok st (SND result) ∧ core_heap_slot_value env heap1 ty (FST result))`

Theorem storage_copy_value_ok_def[local]:
  storage_copy_value_ok env heap st ty (value,next) ⇔
    ∃heap1. core_heap_typing_extends heap heap1 ∧ core_heap_typed env heap1 next ∧
      storage_copy_state_ok st next ∧ core_heap_slot_value env heap1 ty value
Proof
  pure_rewrite_tac[markerTheory.stmarker_def] >> simp_tac bool_ss [pairTheory.FST, pairTheory.SND]
QED

Theorem storage_copy_bytes_cover[local]:
  length ≤ LENGTH (storage_byte_data accounts addr slot length)
Proof
  simp[storage_byte_data_def] >> IF_CASES_TAC
  >- (simp[listTheory.LENGTH_TAKE, storage_byte_range_length] >> decide_tac) >>
  simp[storage_byte_range_length] >>
  `(length + 31) MOD 32 < 32` by simp[] >>
  qspec_then `length + 31` mp_tac
    (SIMP_RULE (srw_ss()) [] (Q.SPEC `32` arithmeticTheory.DIVISION)) >>
  simp[Once arithmeticTheory.MULT_COMM] >> decide_tac
QED

Theorem storage_copy_write_size[local]:
  a < 2 ** 256 ∧ bs ≠ [] ⇒ a + LENGTH bs ≤ (memory_write a bs st).memory_size
Proof
  rw[memory_write_def, memory_touch_def, yulEvaluatorTheory.touched_size_def, arithmeticTheory.LESS_MOD] >>
  `(a + (LENGTH bs + 31)) MOD 32 < 32` by simp[] >>
  qspec_then `a + LENGTH bs + 31` mp_tac
    (SIMP_RULE (srw_ss()) [] (Q.SPEC `32` arithmeticTheory.DIVISION)) >>
  simp[vfmConstantsTheory.word_size_def] >> decide_tac
QED

Triviality write_call_data_after_heap:
  core_heap_header old ∧ core_heap_header st ∧ storage_copy_state_ok old st ∧
  FST (memory_load 64 old) ≤ p ∧ p + LENGTH prefix + LENGTH bs < 2 ** 256 ⇒
  core_heap_header (write_call_data p prefix bs st) ∧
  FST (memory_load 64 (write_call_data p prefix bs st)) = FST (memory_load 64 st) ∧
  storage_copy_state_ok old (write_call_data p prefix bs st) ∧
  (prefix ++ bs ≠ [] ⇒ p + LENGTH prefix + LENGTH bs ≤ (write_call_data p prefix bs st).memory_size)
Proof
  strip_tac >>
  qabbrev_tac ‘selected = if prefix = [] then st else memory_write p (prefix ++ REPLICATE 28 0w) st’ >>
  ‘p < 2 ** 256’ by decide_tac >>
  ‘core_heap_header selected ∧ FST (memory_load 64 selected) = FST (memory_load 64 st) ∧
   storage_copy_state_ok old selected ∧
   (prefix ≠ [] ⇒ p + LENGTH prefix ≤ selected.memory_size)’ by
    (Cases_on ‘prefix = []’ >> simp[Abbr ‘selected’] >>
     drule_all storage_copy_write_after >>
     disch_then (qspec_then ‘prefix ++ REPLICATE 28 (0w : word8)’ strip_assume_tac) >>
     simp[] >>
     ‘prefix ++ REPLICATE 28 (0w : word8) ≠ []’ by simp[] >>
     drule_all storage_copy_write_size >> disch_then (qspec_then ‘st’ mp_tac) >> simp[]) >>
  ‘FST (memory_load 64 old) ≤ p + LENGTH prefix ∧ p + LENGTH prefix < 2 ** 256’ by decide_tac >>
  mp_tac (Q.INST [‘a’ |-> ‘p + LENGTH (prefix : word8 list)’, ‘st’ |-> ‘selected’, ‘old’ |-> ‘old’,
                 ‘bs’ |-> ‘bs’] storage_copy_write_after) >>
  simp[] >> strip_tac >>
  ‘write_call_data p prefix bs st = memory_write (p + LENGTH prefix) bs selected’ by
    simp[write_call_data_def, Abbr ‘selected’] >>
  pop_assum SUBST1_TAC >> simp[] >> strip_tac >>
  Cases_on ‘bs = []’
  >- (gvs[] >> ‘selected.memory_size ≤ (memory_write (p + LENGTH prefix) [] selected).memory_size’ by
       (simp[memory_write_def, memory_touch_def, yulEvaluatorTheory.touched_size_def] >> decide_tac) >>
      decide_tac) >>
  drule_all storage_copy_write_size >> disch_then (qspec_then ‘selected’ mp_tac) >> decide_tac
QED

Theorem allocate_encoding_progress:
  core_heap_typed env heap st ∧ byte_sequence_type item ∧
  allocate_encoding x (SingleType (LocatedT MemoryLoc item)) prefix bs spill entry st gas = result ⇒
  (∃next.
    result = normal_result (define_binding x (SingleType (LocatedT MemoryLoc item))
      (ReferenceValue (MemoryReference (FST (memory_load 64 st)) item)) next) gas ∧
    core_heap_typed env
      (heap with allocations := heap.allocations |+
         ((FST (memory_load 64 st),BytesT),LENGTH prefix + LENGTH bs)) next ∧
    next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧
    materialize_keeps_context st next) ∨
  result.completion = PanicCompletion 65 ∨
  result.completion = InvalidCompletion "unsupported: reserved or out-of-range memory" ∨
  result.completion = InvalidCompletion "unsupported: ABI encoding of 2^64 or more bytes"
Proof
  strip_tac >> pop_assum (SUBST1_TAC o SYM) >>
  PURE_REWRITE_TAC[allocate_encoding_def, LET_THM, pairTheory.ELIM_UNCURRY,
    pairTheory.FST, pairTheory.SND] >>
  qabbrev_tac ‘length = LENGTH prefix + LENGTH bs’ >>
  Cases_on ‘2 ** 64 ≤ length’ >- simp[abrupt_result_def] >>
  asm_simp_tac bool_ss [] >>
  qabbrev_tac ‘p = FST (memory_load 64 st)’ >>
  qabbrev_tac ‘loaded = SND (memory_load 64 st)’ >>
  ‘core_heap_header st’ by fs[core_heap_typed_def] >>
  ‘128 ≤ p ∧ p + 32 + length < 2 ** 256 ∧ length < 2 ** 256 ∧
   32 + length + 31 + 2 ** 64 ≤ 2 ** 256’ by
    (fs[Abbr ‘p’, Abbr ‘length’, core_heap_header_def] >> decide_tac) >>
  drule storage_copy_load_free >> strip_tac >>
  qabbrev_tac ‘written = write_call_data (p + 32) prefix bs loaded’ >>
  ‘core_heap_header written ∧ FST (memory_load 64 written) = p ∧
   storage_copy_state_ok st written ∧ (length ≠ 0 ⇒ p + 32 + length ≤ written.memory_size)’ by
    (simp_tac bool_ss [Abbr ‘written’] >>
     mp_tac (Q.INST [‘p’ |-> ‘p + 32’, ‘st’ |-> ‘loaded’, ‘old’ |-> ‘st’] write_call_data_after_heap) >>
     impl_tac >- (fs[Abbr ‘p’, Abbr ‘loaded’, Abbr ‘length’] >> decide_tac) >>
     strip_tac >> fs[Abbr ‘p’, Abbr ‘loaded’, Abbr ‘length’, GSYM arithmeticTheory.ADD_ASSOC] >>
     Cases_on ‘prefix’ >> Cases_on ‘bs’ >> simp[]) >>
  qabbrev_tac ‘spilled = memory_write (p + 32 + length) spill written’ >>
  ‘core_heap_header spilled ∧ FST (memory_load 64 spilled) = p ∧ storage_copy_state_ok st spilled’ by
    (simp_tac bool_ss [Abbr ‘spilled’] >>
     mp_tac (Q.INST [‘a’ |-> ‘p + 32 + length’, ‘st’ |-> ‘written’, ‘old’ |-> ‘st’, ‘bs’ |-> ‘spill’]
       storage_copy_write_after) >> impl_tac >- (fs[Abbr ‘p’] >> decide_tac) >> simp[]) >>
  qabbrev_tac ‘prepared = memory_store p length spilled’ >>
  ‘core_heap_header prepared ∧ FST (memory_load 64 prepared) = p ∧ storage_copy_state_ok st prepared’ by
    (simp_tac bool_ss [Abbr ‘prepared’] >>
     mp_tac (Q.INST [‘a’ |-> ‘p’, ‘w’ |-> ‘length’, ‘st’ |-> ‘spilled’, ‘old’ |-> ‘st’]
       storage_copy_store_after) >> fs[Abbr ‘p’] >> decide_tac) >>
  ‘FST (memory_load p prepared) = length’ by
    (simp[Abbr ‘prepared’, memory_store_load, arithmeticTheory.LESS_MOD] >> decide_tac) >>
  ‘length ≠ 0 ⇒ p + 32 + length ≤ prepared.memory_size’ by
    (strip_tac >>
     ‘written.memory_size ≤ prepared.memory_size’ by
       (simp[Abbr ‘prepared’, Abbr ‘spilled’, memory_store_def, memory_write_def, memory_touch_def,
             yulEvaluatorTheory.touched_size_def] >> decide_tac) >>
     decide_tac) >>
  mp_tac (Q.INST [‘st’ |-> ‘prepared’, ‘bytes_needed’ |-> ‘32 + length’] storage_copy_finalize) >>
  simp[] >> Cases_on ‘finalize_allocation p (length + 32) prepared’ >> simp[] >> strip_tac
  >- (rename1 ‘normal_result (define_binding _ _ _ final) gas’ >>
      ‘storage_copy_state_ok st final’ by metis_tac[storage_copy_state_trans] >>
      ‘FST (memory_load p final) = length’ by
        (qpat_x_assum ‘∀a. _ ⇒ FST (memory_load a final) = _’ (qspec_then ‘p’ mp_tac) >>
         ‘p < 2 ** 256’ by decide_tac >> fs[]) >>
      ‘p + core_heap_extent BytesT length ≤ FST (memory_load 64 final)’ by
        (mp_tac (Q.INST [`n` |-> `length + 32`] byte_length_le_rounded) >>
         simp[core_heap_extent_def, byte_sequence_type_def] >> decide_tac) >>
      ‘length ≠ 0 ⇒ p + 32 + length ≤ final.memory_size’ by
        (qpat_assum ‘storage_copy_state_ok prepared final’ mp_tac >>
         simp_tac bool_ss [storage_copy_state_ok_def, memory_preserves_heap_prefix_def] >>
         strip_tac >> qpat_x_assum ‘length ≠ 0 ⇒ _’ mp_tac >> decide_tac) >>
      qpat_x_assum ‘storage_copy_state_ok st final’
        (strip_assume_tac o REWRITE_RULE [storage_copy_state_ok_def]) >>
      ‘final.band.base = st.band.base ∧ final.band.reserve = st.band.reserve’ by
        (qpat_assum ‘memory_preserves_heap_prefix st final’ mp_tac >>
         simp_tac bool_ss [memory_preserves_heap_prefix_def] >> strip_tac >> asm_rewrite_tac[]) >>
      disj1_tac >> qexists_tac ‘final’ >>
      ‘core_heap_typed env (heap with allocations := heap.allocations |+ ((p,BytesT),length)) final’ by
        (irule core_heap_register_fresh_length_object >> simp[byte_sequence_type_def] >>
         qexists_tac ‘st’ >> simp[Abbr ‘p’]) >>
      simp[] >>
      Cases_on ‘item’ >> gvs[byte_sequence_type_def]) >>
  Cases_on ‘prepared.band.violated’ >> simp[abrupt_result_def, band_fail_def]
QED

(* Writes before finalization preserve the previous heap and the just-written length. *)
Theorem storage_copy_bytes_prepare[local]:
  core_heap_header st ∧ length < 2 ** 64 ∧
  p = FST (memory_load 64 st) ∧ loaded = SND (memory_load 64 st) ∧
  length ≤ LENGTH bs ⇒
  let next = memory_write (p + 32) bs (scratch_write scratch (memory_store p length loaded)) in
    core_heap_header next ∧ storage_copy_state_ok st next ∧
    FST (memory_load 64 next) = p ∧ FST (memory_load p next) = length ∧
    (length ≠ 0 ⇒ p + 32 + length ≤ next.memory_size)
Proof
  strip_tac >>
  `128 ≤ p ∧ p + 32 < 2 ** 256 ∧ length < 2 ** 256` by
    (fs[core_heap_header_def] >> decide_tac) >>
  drule storage_copy_load_free >> strip_tac >> pure_rewrite_tac[LET_THM] >>
  qabbrev_tac `headed = memory_store p length loaded` >>
  `core_heap_header headed ∧ FST (memory_load 64 headed) = p ∧
   storage_copy_state_ok st headed` by
    (simp_tac bool_ss [Abbr `headed`] >>
     mp_tac (Q.INST [`a` |-> `p`, `w` |-> `length`, `old` |-> `st`, `st` |-> `loaded`]
       storage_copy_store_after) >> fs[] >> decide_tac) >>
  `FST (memory_load p headed) = length` by simp[Abbr `headed`, memory_store_load] >>
  drule storage_copy_scratch >> disch_then (qspec_then `scratch` strip_assume_tac) >>
  qabbrev_tac `scratched = scratch_write scratch headed` >>
  `storage_copy_state_ok st scratched` by
    ((irule storage_copy_state_trans >> qexists_tac `headed` >> simp[] >> (metisTools.METIS_TAC []))) >>
  `FST (memory_load 64 scratched) = p ∧ FST (memory_load p scratched) = length` by
    (fs[] >> decide_tac) >>
  `FST (memory_load 64 st) ≤ p + 32` by simp[] >>
  mp_tac (Q.INST [`a` |-> `p + 32`, `bs` |-> `bs`, `st` |-> `scratched`, `old` |-> `st`]
    storage_copy_write_after) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >> simp[storage_copy_load_before] >>
  strip_tac >>
  `bs ≠ []` by (Cases_on `bs` >> fs[]) >>
  `p + 32 + LENGTH bs ≤ (memory_write (p + 32) bs scratched).memory_size` by
    (irule storage_copy_write_size >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  gvs[] >> decide_tac
QED

Theorem storage_copy_bytes[local]:
  core_heap_typed env heap st ∧ byte_sequence_type ty ⇒
  storage_copy_result_ok (storage_copy_value_ok env heap st ty)
    (materialize_storage env fuel accounts addr slot ty st)
Proof
  strip_tac >> pure_once_rewrite_tac[materialize_storage_def] >> simp[] >>
  reverse (Cases_on `storage_byte_length accounts addr slot`) >> simp[]
  >- (simp[storage_byte_length_def, LET_THM, AllCaseEqs()] >> gvs[storage_byte_length_def]) >>
  rename1 `storage_byte_length _ _ _ = INL length` >>
  Cases_on `2 ** 64 ≤ length` >> gvs[pairTheory.ELIM_UNCURRY] >>
  qabbrev_tac `p = FST (memory_load 64 st)` >>
  qabbrev_tac `prepared = memory_write (p + 32) (storage_byte_data accounts addr slot length)
    (scratch_write (long_bytes_scratch accounts addr slot)
      (memory_store p length (SND (memory_load 64 st))))` >>
  `core_heap_header st` by fs[core_heap_typed_def] >>
  `core_heap_header prepared ∧ storage_copy_state_ok st prepared ∧
   FST (memory_load 64 prepared) = p ∧ FST (memory_load p prepared) = length ∧
   (length ≠ 0 ⇒ p + 32 + length ≤ prepared.memory_size)` by
    (simp_tac bool_ss [Abbr `prepared`] >>
     irule (BETA_RULE (REWRITE_RULE [LET_THM] storage_copy_bytes_prepare)) >>
     simp[storage_copy_bytes_cover, Abbr `p`]) >>
  qabbrev_tac `k = (length + 31) DIV 32` >>
  `32 * k + 32 + 31 + 2 ** 64 ≤ 2 ** 256` by
    (`k ≤ length + 31` by simp[Abbr `k`, arithmeticTheory.DIV_LESS_EQ] >> fs[] >> decide_tac) >>
  mp_tac (Q.INST [`st` |-> `prepared`, `bytes_needed` |-> `32 * k + 32`] storage_copy_finalize) >>
  simp[arithmeticTheory.ADD_DIV_ADD_DIV, GSYM arithmeticTheory.ADD_ASSOC,
       Once arithmeticTheory.MULT_COMM] >>
  Cases_on `finalize_allocation p (32 * k + 32) prepared` >> simp[] >> strip_tac >>
  rename1 `storage_copy_state_ok prepared next` >>
  `storage_copy_state_ok st next` by metis_tac[storage_copy_state_trans] >>
  `p = FST (memory_load 64 st)` by simp[Abbr `p`] >>
  `128 ≤ p ∧ p < 2 ** 256` by
    (qpat_assum `core_heap_header st` mp_tac >>
     simp_tac (srw_ss()) [core_heap_header_def, Abbr `p`] >> decide_tac) >>
  `FST (memory_load p next) = length` by
    (qpat_assum `∀a. _ ⇒ FST (memory_load a next) = _` (qspec_then `p` mp_tac) >>
     impl_tac >- (fs[] >> NO_TAC) >> disch_then SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  `prepared.memory_size ≤ next.memory_size` by
    (qpat_assum `storage_copy_state_ok prepared next` mp_tac >>
     simp_tac bool_ss [storage_copy_state_ok_def, memory_preserves_heap_prefix_def]) >>
  `memory_preserves_heap_prefix st next` by
    (qpat_assum `storage_copy_state_ok st next` mp_tac >> simp_tac bool_ss [storage_copy_state_ok_def]) >>
  `p + core_heap_extent BytesT length ≤ FST (memory_load 64 next)` by
    (qpat_assum `FST (memory_load 64 next) = _` SUBST1_TAC >>
     `length ≤ 32 * k` by simp[Abbr `k`, byte_length_le_rounded] >>
     simp_tac (srw_ss()) [core_heap_extent_def, byte_sequence_type_def,
       arithmeticTheory.LEFT_ADD_DISTRIB] >> decide_tac) >>
  pure_rewrite_tac[storage_copy_value_ok_def] >>
  qexists_tac `heap with allocations := heap.allocations |+ ((p,BytesT),length)` >>
  rpt conj_tac
  >- (irule core_heap_allocate_extends >> simp_tac bool_ss [] >> metis_tac[])
  >- (irule core_heap_register_fresh_length_object >>
      `length ≠ 0 ⇒ p + 32 + length ≤ next.memory_size` by
        (strip_tac >> res_tac >> decide_tac) >>
      simp_tac (srw_ss()) [byte_sequence_type_def] >>
      rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE (qexists_tac `st` >> rpt conj_tac >> first_assum ACCEPT_TAC)))
  >- first_assum ACCEPT_TAC >>
  qpat_x_assum `byte_sequence_type ty` mp_tac >>
  simp_tac (srw_ss()) [core_heap_slot_value_def, byte_sequence_type_def] >>
  strip_tac >> pop_assum SUBST1_TAC >>
  simp_tac (srw_ss()) [memory_object_type_def, core_heap_reference_ready_def,
    memory_allocation_type_def, byte_sequence_type_def, FLOOKUP_UPDATE, core_heap_slot_type_def]
QED

(* The memory checker may cut a recursive edge to an already visited struct.
 * Keep a closed set of the struct declarations checked along those paths. *)
Overload storage_copy_struct_ids[local] = Term `
  WFREC (measure sol_type_size)
    (λids ty. case ty of ArrayT t _ => ids t | StructT id => {id} | _ => {})`

Theorem storage_copy_struct_ids_step[local]:
  storage_copy_struct_ids ty =
    case ty of ArrayT t _ => storage_copy_struct_ids t | StructT id => {id} | _ => {}
Proof
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV
    [MATCH_MP relationTheory.WFREC_THM (Q.ISPEC `sol_type_size` prim_recTheory.WF_measure)])) >>
  Cases_on `ty` >> simp[relationTheory.RESTRICT_DEF, prim_recTheory.measure_def, sol_type_size_def]
QED

Theorem storage_copy_struct_ids_def[local]:
  storage_copy_struct_ids (ArrayT ty len) = storage_copy_struct_ids ty ∧
  storage_copy_struct_ids (StructT id) = {id} ∧
  storage_copy_struct_ids BoolT = {} ∧
  storage_copy_struct_ids (UintT n) = {} ∧
  storage_copy_struct_ids (IntT n) = {} ∧
  storage_copy_struct_ids (AddressT payability) = {} ∧
  storage_copy_struct_ids (FixedBytesT n) = {} ∧
  storage_copy_struct_ids (FixedPointT signed n decimals) = {} ∧
  storage_copy_struct_ids BytesT = {} ∧
  storage_copy_struct_ids StringT = {} ∧
  storage_copy_struct_ids (MappingT key value) = {} ∧
  storage_copy_struct_ids (EnumT id) = {} ∧
  storage_copy_struct_ids (ContractT id) = {} ∧
  storage_copy_struct_ids (UserValueT id) = {} ∧
  storage_copy_struct_ids (FunctionT kind mutability args rets) = {} ∧
  storage_copy_struct_ids (LocatedT loc ty) = {}
Proof
  rpt conj_tac >> CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [storage_copy_struct_ids_step])) >> simp[]
QED

Overload storage_copy_memory_item[local] = Term `marker$stmarker (λids ty.
  (is_stored_scalar_type ty ∨ located_object_shape MemoryLoc ty) ∧
  storage_copy_struct_ids ty ⊆ ids)`

Theorem storage_copy_memory_item_def[local]:
  storage_copy_memory_item ids ty ⇔
    (is_stored_scalar_type ty ∨ located_object_shape MemoryLoc ty) ∧
    storage_copy_struct_ids ty ⊆ ids
Proof
  pure_rewrite_tac[markerTheory.stmarker_def] >> BETA_TAC >> REFL_TAC
QED

Overload storage_copy_struct_checked[local] = Term `marker$stmarker (λenv ids id.
  ∃fields. lookup_struct env id = SOME fields ∧
    EVERY (storage_copy_memory_item ids) (MAP SND fields))`

Theorem storage_copy_struct_checked_def[local]:
  storage_copy_struct_checked env ids id ⇔
    ∃fields. lookup_struct env id = SOME fields ∧
      EVERY (storage_copy_memory_item ids) (MAP SND fields)
Proof
  pure_rewrite_tac[markerTheory.stmarker_def] >> BETA_TAC >> REFL_TAC
QED

Theorem storage_copy_memory_item_mono[local]:
  ids ⊆ ids1 ∧ EVERY (storage_copy_memory_item ids) tys ⇒
  EVERY (storage_copy_memory_item ids1) tys
Proof
  simp[listTheory.EVERY_MEM, storage_copy_memory_item_def] >>
  metis_tac[pred_setTheory.SUBSET_TRANS]
QED

Theorem storage_copy_struct_checked_mono[local]:
  ids ⊆ ids1 ∧ storage_copy_struct_checked env ids id ⇒
  storage_copy_struct_checked env ids1 id
Proof
  rw[storage_copy_struct_checked_def] >>
  metis_tac[storage_copy_memory_item_mono]
QED

Theorem storage_copy_struct_collect:
  (∀env n seen ty. memory_type_ok env n seen ty ⇒
    ∃ids. storage_copy_struct_ids ty ⊆ ids ∧
      ∀id. id ∈ ids ∧ ¬MEM id (MAP FST seen) ⇒ storage_copy_struct_checked env ids id) ∧
  (∀env n seen tys. memory_fields_ok env n seen tys ⇒
    ∃ids. EVERY (storage_copy_memory_item ids) tys ∧
      ∀id. id ∈ ids ∧ ¬MEM id (MAP FST seen) ⇒ storage_copy_struct_checked env ids id)
Proof
  ho_match_mp_tac memory_type_ok_ind >> rpt conj_tac >>
  TRY (simp[Once memory_type_ok_def, storage_copy_struct_ids_def] >>
       rpt strip_tac >> qexists_tac `{}` >> simp[] >> NO_TAC) >>
  TRY (simp[Once memory_type_ok_def, storage_copy_struct_ids_def, listTheory.MAP_MAP_o,
            combinTheory.o_DEF, ETA_AX] >> NO_TAC)
  >- suspend "struct"
  >- suspend "cons"
QED

Resume storage_copy_struct_collect[struct]:
  rpt strip_tac >> fs[Once memory_type_ok_def, storage_copy_struct_ids_def] >>
  Cases_on `ALOOKUP seen id` >> gvs[]
  >- (Cases_on `lookup_struct env id` >> gvs[] >>
      qexists_tac `id INSERT ids` >> simp[] >> rpt strip_tac >> gvs[]
      >- (simp[storage_copy_struct_checked_def] >>
          irule storage_copy_memory_item_mono >> qexists_tac `ids` >> simp[pred_setTheory.SUBSET_DEF]) >>
      irule storage_copy_struct_checked_mono >> qexists_tac `ids` >>
      simp[pred_setTheory.SUBSET_DEF] >>
      Cases_on `id' = id` >> gvs[storage_copy_struct_checked_def]) >>
  qexists_tac `{id}` >> simp[] >>
  drule ALOOKUP_MEM >> simp[listTheory.MEM_MAP] >> metis_tac[pairTheory.FST]
QED

Resume storage_copy_struct_collect[cons]:
  rpt gen_tac >> strip_tac >> simp[Once memory_type_ok_def] >>
  disch_then (CONJUNCTS_THEN2 (CONJUNCTS_THEN ASSUME_TAC) ASSUME_TAC) >>
  last_x_assum drule >> strip_tac >> first_x_assum drule >> strip_tac >>
  rename1 `storage_copy_struct_ids ty ⊆ head_ids` >>
  rename1 `EVERY (storage_copy_memory_item tail_ids) tys` >>
  qexists_tac `head_ids ∪ tail_ids` >> conj_tac
  >- (simp[] >> conj_tac
      >- fs[storage_copy_memory_item_def, pred_setTheory.SUBSET_DEF] >>
      irule storage_copy_memory_item_mono >> qexists_tac `tail_ids` >>
      simp[pred_setTheory.SUBSET_DEF]) >>
  simp[] >> gen_tac >> disch_tac >> irule storage_copy_struct_checked_mono >>
  Cases_on `id ∈ head_ids`
  >- (qexists_tac `head_ids` >> fs[pred_setTheory.SUBSET_DEF]) >>
  qexists_tac `tail_ids` >> fs[pred_setTheory.SUBSET_DEF]
QED

Finalise storage_copy_struct_collect[local]

Theorem storage_copy_scalar_shape[local]:
  storage_type_ok env ty ∧ is_stored_scalar_type ty ⇒
  is_value_type ty ∧ valid_type_shape ty
Proof
  Cases_on `ty` >>
  simp[storage_type_ok_def, elementary_storage_type_ok_def, is_value_type_def,
       valid_type_shape_def, is_stored_scalar_type_def]
QED

Theorem storage_copy_read_slot[local]:
  storage_type_ok env ty ∧ is_stored_scalar_type ty ∧ declared_type_ok env ty ∧
  read_storage env accounts addr s offset ty = SOME scalar ⇒
  core_heap_slot_value env heap ty (ScalarValue scalar)
Proof
  strip_tac >> drule read_storage_scalar_typed >> strip_tac >>
  drule_all storage_copy_scalar_shape >> simp[core_heap_slot_value_def]
QED

Theorem storage_copy_scalar_encoding[local]:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  core_heap_slot_value env heap ty (ScalarValue scalar) ⇒
  ∃w. memory_word env ty (ScalarValue scalar) = SOME w ∧ w < 2 ** 256 ∧
      word_value env ty w = INL (ScalarValue scalar) ∧ scalar_has_type env ty scalar
Proof
  simp[core_heap_slot_value_def] >> strip_tac >> drule_all memory_word_roundtrip >> simp[]
QED

Theorem storage_copy_load_word_typed[local]:
  FST (memory_load a next) = FST (memory_load a st) ⇒
  (core_heap_word_typed env heap ty a next ⇔ core_heap_word_typed env heap ty a st)
Proof
  simp[core_heap_word_typed_def, read_memory_word_def, pairTheory.ELIM_UNCURRY]
QED

Overload storage_copy_written_words[local] = Term `marker$stmarker (λenv heap ty q n st.
  ∀j. j < n ⇒ core_heap_word_typed env heap ty (q + 32 * j) st)`

Theorem storage_copy_written_words_def[local]:
  storage_copy_written_words env heap ty q n st ⇔
    ∀j. j < n ⇒ core_heap_word_typed env heap ty (q + 32 * j) st
Proof
  pure_rewrite_tac[markerTheory.stmarker_def] >> BETA_TAC >> REFL_TAC
QED

Theorem storage_copy_written_cons[local]:
  core_heap_word_typed env heap ty q written ∧
  storage_copy_written_words env heap ty (q + 32) n next ∧
  FST (memory_load q next) = FST (memory_load q written) ⇒
  storage_copy_written_words env heap ty q (SUC n) next
Proof
  simp[storage_copy_written_words_def] >> strip_tac >> Cases
  >- (simp [] >> metis_tac [storage_copy_load_word_typed]) >>
  simp[] >> rpt strip_tac >>
  `q + 32 * SUC n' = q + 32 + 32 * n'` by decide_tac >> simp[]
QED

(* Scalar arrays write in unallocated memory, keeping the free pointer fixed. *)
Theorem storage_copy_scalar_elements[local]:
  ∀n i q st.
    wf_core_environment env ∧ wf_core_function_ids env ∧
    storage_type_ok env ty ∧ is_stored_scalar_type ty ∧ declared_type_ok env ty ∧
    core_heap_header st ∧ FST (memory_load 64 st) ≤ q ∧ q + 32 * n < 2 ** 256 ⇒
    storage_copy_result_ok (λnext.
      core_heap_header next ∧ storage_copy_state_ok st next ∧
      FST (memory_load 64 next) = FST (memory_load 64 st) ∧
      (∀a. a + 32 ≤ q ⇒ FST (memory_load a next) = FST (memory_load a st)) ∧
      storage_copy_written_words env heap ty q n next)
      (materialize_storage_elements env fuel accounts addr data ty i n q st)
Proof
  Induct
  >- simp[Once materialize_storage_def, storage_copy_written_words_def] >>
  rpt gen_tac >> strip_tac >> pure_once_rewrite_tac[materialize_storage_def] >> simp[] >>
  drule storage_type_ok_element_location >> disch_then (qspecl_then [`i`,`data`] mp_tac) >>
  Cases_on `storage_element_location env data ty i` >> simp[] >>
  rename1 `_ = SOME loc` >> PairCases_on `loc` >> simp[] >>
  Cases_on `read_storage env accounts addr loc0 loc1 ty` >> simp[] >>
  drule_all storage_copy_read_slot >> disch_then (qspec_then `heap` assume_tac) >>
  drule_all storage_copy_scalar_encoding >> strip_tac >> simp[write_memory_word_def] >>
  qabbrev_tac `written = memory_store q w st` >>
  `q < 2 ** 256 ∧ q + 32 * SUC n = q + 32 + 32 * n` by (fs[] >> decide_tac) >>
  `core_heap_header written ∧ FST (memory_load 64 written) = FST (memory_load 64 st) ∧
   storage_copy_state_ok st written` by
    (simp_tac bool_ss [Abbr `written`] >>
     MATCH_MP_TAC (Q.INST [`old` |-> `st`] storage_copy_store_after) >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >>
  `core_heap_word_typed env heap ty q written` by
    (simp[Abbr `written`, core_heap_word_typed_def, read_memory_word_def,
          pairTheory.ELIM_UNCURRY, memory_store_load] >> metis_tac[]) >>
  qpat_x_assum `∀i q st. _` (qspecl_then [`i + 1`,`q + 32`,`written`] mp_tac) >>
  impl_tac >- (simp[] >> fs[] >> decide_tac) >>
  reverse (Cases_on `materialize_storage_elements env fuel accounts addr data ty (i + 1) n (q + 32) written`)
  >- (rename1 `_ = INR failed` >> PairCases_on `failed` >> simp[]) >>
  simp[] >> strip_tac >> rename1 `storage_copy_state_ok written next` >>
  `storage_copy_state_ok st next` by metis_tac[storage_copy_state_trans] >>
  `storage_copy_written_words env heap ty q (SUC n) next` by
    ((irule (Q.INST [`written` |-> `written`] storage_copy_written_cons) >> simp[] >> (metisTools.METIS_TAC []))) >>
  simp[] >> rpt strip_tac >> simp[Abbr `written`, storage_copy_store_before]
QED

Theorem storage_copy_slot_next[local]:
  core_heap_slot_address p ty i + 32 = core_heap_slot_address p ty (i + 1)
Proof
  simp[core_heap_slot_address_def] >> decide_tac
QED

Theorem storage_copy_allocation_bound[local]:
  core_heap_typed env heap st ∧ FLOOKUP heap.allocations (q,qty) = SOME k ⇒
  q + core_heap_extent qty k ≤ FST (memory_load 64 st)
Proof
  strip_tac >> drule_all core_heap_lookup_allocation >> simp[core_heap_allocation_typed_def]
QED

Theorem storage_copy_array_address[local]:
  core_heap_slot_address p (ArrayT ty len) i =
    (if len = NONE then p + 32 else p) + 32 * i
Proof
  Cases_on `len` >> simp[core_heap_slot_address_def]
QED

Theorem storage_copy_array_slot_type[local,simp]:
  core_heap_slot_type env (ArrayT ty len) n j = SOME item ⇔ j < n ∧ item = ty
Proof
  simp[core_heap_slot_type_def, arithmeticTheory.NOT_LESS_EQUAL, EQ_SYM_EQ]
QED

Theorem storage_copy_array_extent[local]:
  core_heap_extent (ArrayT ty len) n = (if len = NONE then 32 else 0) + 32 * n
Proof
  Cases_on `len` >> simp[core_heap_extent_def, byte_sequence_type_def] >> decide_tac
QED

Theorem storage_copy_array_alloc_shape[local]:
  (∀k. len = SOME k ⇒ n = k) ⇒
  (∃element. ArrayT ty len = ArrayT element NONE) ∨
  (∃element. ArrayT ty len = ArrayT element (SOME n))
Proof
  Cases_on `len` >> simp[]
QED

Theorem storage_copy_register_array[local]:
  core_heap_typed env heap old ∧ core_heap_header st ∧ memory_preserves_heap_prefix old st ∧
  p = FST (memory_load 64 old) ∧ p + core_heap_extent (ArrayT ty len) n ≤ FST (memory_load 64 st) ∧
  (∀k. len = SOME k ⇒ n = k) ∧ (len = NONE ⇒ FST (memory_load p st) = n) ⇒
  core_heap_typed env (heap with allocations := heap.allocations |+ ((p,ArrayT ty len),n)) st
Proof
  Cases_on `len`
  >- (simp[] >> strip_tac >> irule core_heap_register_fresh_length_object >>
      simp[byte_sequence_type_def] >> (metisTools.METIS_TAC [])) >>
  simp[] >> strip_tac >> irule core_heap_register_allocation >> rpt conj_tac
  >- (rpt strip_tac >> drule_all storage_copy_allocation_bound >> simp[])
  >- (rpt strip_tac >> drule_all core_heap_lookup_allocation >> simp[core_heap_allocation_typed_def])
  >- (irule core_heap_preserved_by_prefix >> simp[] >> qexists_tac `old` >> simp[]) >>
  `st.band.base + st.band.reserve ≤ p` by
    (qpat_assum `memory_preserves_heap_prefix old st` mp_tac >>
     qpat_assum `core_heap_typed env heap old` mp_tac >>
     simp_tac bool_ss [memory_preserves_heap_prefix_def, core_heap_typed_def, core_heap_header_def] >>
     metis_tac[]) >>
  simp_tac (srw_ss()) [core_heap_allocation_typed_def, memory_allocation_type_def, byte_sequence_type_def] >>
  rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE ALL_TAC) >>
  rpt gen_tac >> gvs[] >> gvs[] >> strip_tac >>
  drule_all core_heap_initialized_span >>
  simp_tac (srw_ss()) [storage_copy_array_address] >> decide_tac
QED

Overload storage_copy_array_words[local] = Term `marker$stmarker (λp ty len n.
  {core_heap_slot_address p (ArrayT ty len) i | i < n})`

Theorem storage_copy_array_words_def[local]:
  storage_copy_array_words p ty len n = {core_heap_slot_address p (ArrayT ty len) i | i < n}
Proof
  pure_rewrite_tac[markerTheory.stmarker_def] >> BETA_TAC >> REFL_TAC
QED

Theorem storage_copy_array_init[local]:
  core_heap_typed env heap st ∧ FLOOKUP heap.allocations (p,ArrayT ty len) = SOME n ∧
  (∀q qty m. FLOOKUP heap.allocations (q,qty) = SOME m ∧ (q,qty) ≠ (p,ArrayT ty len) ⇒
     q + core_heap_extent qty m ≤ p) ∧
  (∀i. i < n ⇒ core_heap_word_typed env heap ty (core_heap_slot_address p (ArrayT ty len) i) st) ⇒
  core_heap_typed env
    (heap with initialized_words := heap.initialized_words ∪ storage_copy_array_words p ty len n) st
Proof
  strip_tac >>
  qabbrev_tac `marked = heap with initialized_words := heap.initialized_words ∪ storage_copy_array_words p ty len n` >>
  `core_heap_typing_extends heap marked ∧ marked.allocations = heap.allocations` by
    simp[Abbr `marked`, core_heap_typing_extends_def, pred_setTheory.SUBSET_DEF] >>
  qpat_assum `core_heap_typed env heap st` (strip_assume_tac o REWRITE_RULE [core_heap_typed_def]) >>
  simp_tac bool_ss [core_heap_typed_def] >> rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (rpt gen_tac >> strip_tac >> rename1 `FLOOKUP marked.allocations (q,qty) = SOME m` >>
      `core_heap_allocation_typed env heap st q qty m` by metis_tac[] >>
      gvs[core_heap_allocation_typed_def] >> rpt strip_tac >> irule core_heap_word_extends >>
      qexists_tac `heap` >> simp[] >>
      qpat_x_assum `_ ∈ marked.initialized_words` mp_tac >>
      simp[Abbr `marked`, storage_copy_array_words_def] >> strip_tac >> simp[] >>
      Cases_on `(q,qty) = (p,ArrayT ty len)`
      >- gvs[] >>
      `q + core_heap_extent qty m ≤ p` by metis_tac[] >>
      drule core_heap_slot_span >> disch_then (qspec_then `q` strip_assume_tac) >>
      Cases_on `len` >> fs[storage_copy_array_address] >> decide_tac)
  >- (simp[Abbr `marked`, storage_copy_array_words_def] >> metis_tac[storage_copy_array_slot_type]) >>
  simp[] >> metis_tac[]
QED

Theorem storage_copy_array_ready[local]:
  FLOOKUP heap.allocations (p,ArrayT ty len) = SOME n ∧
  (∀j. j < n ⇒ core_heap_slot_address p (ArrayT ty len) j ∈ heap.initialized_words) ⇒
  core_heap_slot_value env heap (ArrayT ty len) (ReferenceValue (MemoryReference p (ArrayT ty len)))
Proof
  simp[core_heap_slot_value_def, memory_object_type_def] >>
  strip_tac >> irule core_heap_array_slots_ready >>
  simp[listTheory.oEL_EQ_EL, EL_REPLICATE]
QED

Overload storage_copy_array_prepare[local] = Term `marker$stmarker (λslot p (len : num option) n loaded.
  if len = NONE then scratch_write (SOME slot) (memory_store p n loaded) else loaded)`

Theorem storage_copy_array_prepare_def[local]:
  storage_copy_array_prepare slot p (len : num option) n loaded =
    if len = NONE then scratch_write (SOME slot) (memory_store p n loaded) else loaded
Proof
  pure_rewrite_tac[markerTheory.stmarker_def] >> BETA_TAC >> REFL_TAC
QED

Theorem storage_copy_array_prepare_props[local]:
  core_heap_header old ∧ core_heap_header loaded ∧ storage_copy_state_ok old loaded ∧
  p = FST (memory_load 64 old) ∧ n < 2 ** 64 ⇒
  let prepared = storage_copy_array_prepare slot p len n loaded in
    core_heap_header prepared ∧ storage_copy_state_ok old prepared ∧
    FST (memory_load 64 prepared) = FST (memory_load 64 loaded) ∧
    (len = NONE ⇒ FST (memory_load p prepared) = n)
Proof
  Cases_on `len` >> pure_rewrite_tac[LET_THM, storage_copy_array_prepare_def] >> simp_tac (srw_ss()) [] >>
  strip_tac >>
  `128 ≤ p ∧ p < 2 ** 256 ∧ n < 2 ** 256` by (fs[core_heap_header_def] >> decide_tac) >>
  qabbrev_tac `headed = memory_store p n loaded` >>
  `core_heap_header headed ∧ FST (memory_load 64 headed) = FST (memory_load 64 loaded) ∧
   storage_copy_state_ok old headed` by
    (simp_tac bool_ss [Abbr `headed`] >> MATCH_MP_TAC storage_copy_store_after >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >>
  drule storage_copy_scratch >> disch_then (qspec_then `SOME slot` strip_assume_tac) >>
  `FST (memory_load p headed) = n` by simp[Abbr `headed`, memory_store_load] >>
  `storage_copy_state_ok old (scratch_write (SOME slot) headed)` by metis_tac[storage_copy_state_trans] >>
  gvs[] >> rpt conj_tac >> first_assum (irule o iffLR) ORELSE (fs[] >> decide_tac)
QED

Theorem storage_copy_scalar_array_mark[local]:
  core_heap_typed env heap old ∧ core_heap_header next ∧ storage_copy_state_ok old next ∧
  p = FST (memory_load 64 old) ∧ p + core_heap_extent (ArrayT ty len) n ≤ FST (memory_load 64 next) ∧
  (∀k. len = SOME k ⇒ n = k) ∧ (len = NONE ⇒ FST (memory_load p next) = n) ∧
  storage_copy_written_words env heap ty (if len = NONE then p + 32 else p) n next ⇒
  storage_copy_value_ok env heap old (ArrayT ty len)
    (ReferenceValue (MemoryReference p (ArrayT ty len)),next)
Proof
  strip_tac >>
  qabbrev_tac `shell = heap with allocations := heap.allocations |+ ((p,ArrayT ty len),n)` >>
  `core_heap_typing_extends heap shell` by
    (simp_tac bool_ss [Abbr `shell`] >> irule core_heap_allocate_extends >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE metis_tac[storage_copy_array_alloc_shape])) >>
  `core_heap_typed env shell next` by
    (simp_tac bool_ss [Abbr `shell`] >> MATCH_MP_TAC (Q.INST [`old` |-> `old`] storage_copy_register_array) >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE fs[storage_copy_state_ok_def])) >>
  `FLOOKUP shell.allocations (p,ArrayT ty len) = SOME n` by simp[Abbr `shell`, FLOOKUP_UPDATE] >>
  qabbrev_tac `marked = shell with initialized_words := shell.initialized_words ∪ storage_copy_array_words p ty len n` >>
  `core_heap_typing_extends shell marked` by
    simp[Abbr `marked`, core_heap_typing_extends_def, pred_setTheory.SUBSET_DEF] >>
  simp_tac bool_ss [storage_copy_value_ok_def] >> qexists_tac `marked` >> rpt conj_tac
  >- metis_tac[core_heap_typing_extends_trans]
  >- (simp_tac bool_ss [Abbr `marked`] >> irule storage_copy_array_init >>
      rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE ALL_TAC)
      >- (rpt gen_tac >> strip_tac >>
          `FLOOKUP heap.allocations (q,qty) = SOME m` by
            (qpat_x_assum `FLOOKUP shell.allocations (q,qty) = SOME m` mp_tac >>
             simp_tac (srw_ss()) [Abbr `shell`, FLOOKUP_UPDATE] >>
             IF_CASES_TAC >> gvs[]) >>
          metis_tac[storage_copy_allocation_bound]) >>
      fs[storage_copy_written_words_def, storage_copy_array_address] >>
      rpt strip_tac >> irule core_heap_word_extends >> qexists_tac `heap` >> gvs[])
  >- first_assum ACCEPT_TAC >>
  irule storage_copy_array_ready >> simp[Abbr `marked`, storage_copy_array_words_def] >>
  metis_tac[]
QED

Theorem storage_copy_finalize_array[local]:
  core_heap_typed env heap st ∧ core_heap_header written ∧ storage_copy_state_ok st written ∧
  p = FST (memory_load 64 st) ∧ FST (memory_load 64 written) = p ∧ n < 2 ** 64 ∧
  (∀k. len = SOME k ⇒ n = k) ∧ (len = NONE ⇒ FST (memory_load p written) = n) ∧
  storage_copy_written_words env heap ty (if len = NONE then p + 32 else p) n written ⇒
  storage_copy_result_ok (storage_copy_value_ok env heap st (ArrayT ty len))
    (case finalize_allocation p (32 * n + if len = NONE then 32 else 0) written of
       INL next => INL (ReferenceValue (MemoryReference p (ArrayT ty len)),next)
     | INR c => INR (c,written))
Proof
  strip_tac >>
  qabbrev_tac `bytes_needed = 32 * n + if len = NONE then 32 else 0` >>
  `bytes_needed + 31 + 2 ** 64 ≤ 2 ** 256` by
    (Cases_on `len` >> fs[Abbr `bytes_needed`] >> decide_tac) >>
  `(bytes_needed + 31) DIV 32 * 32 = bytes_needed` by
    (Cases_on `len` >> simp[Abbr `bytes_needed`, arithmeticTheory.ADD_DIV_ADD_DIV,
      GSYM arithmeticTheory.ADD_ASSOC, Once arithmeticTheory.MULT_COMM] >> decide_tac) >>
  mp_tac (Q.INST [`st` |-> `written`, `p` |-> `p`, `bytes_needed` |-> `bytes_needed`] storage_copy_finalize) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE metis_tac[])) >>
  Cases_on `finalize_allocation p bytes_needed written` >> simp_tac (srw_ss()) [] >> strip_tac >> simp_tac (srw_ss()) [] >>
  rename1 `storage_copy_state_ok written next` >>
  `storage_copy_state_ok st next` by metis_tac[storage_copy_state_trans] >>
  `128 ≤ p ∧ p < 2 ** 256 ∧ p + bytes_needed < 2 ** 256` by
    (qpat_assum `core_heap_typed env heap st` mp_tac >>
     qpat_assum `core_heap_header next` mp_tac >>
     simp_tac bool_ss [core_heap_typed_def, core_heap_header_def] >>
     rpt strip_tac >> fs[] >> decide_tac) >>
  MATCH_MP_TAC (Q.INST [`n` |-> `n`] storage_copy_scalar_array_mark) >>
  rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE ALL_TAC)
  >- ((qpat_assum `FST (memory_load 64 next) = _` SUBST1_TAC >>
      qpat_assum `(bytes_needed + 31) DIV 32 * 32 = bytes_needed` SUBST1_TAC >>
      Cases_on `len` >> simp_tac (srw_ss()) [storage_copy_array_extent, Abbr `bytes_needed`] >> (bossLib.simp [])))
  >- (strip_tac >> qpat_assum `∀a. _ ⇒ FST (memory_load a next) = _` (qspec_then `p` mp_tac) >>
      impl_tac >- (rpt conj_tac >> (bossLib.gvs [])) >>
      disch_then SUBST1_TAC >> metis_tac[]) >>
  simp_tac bool_ss [storage_copy_written_words_def] >> rpt strip_tac >>
  qabbrev_tac `a = (if len = NONE then p + 32 else p) + 32 * j` >>
  `128 ≤ a ∧ a < 2 ** 256` by (Cases_on `len` >> fs[Abbr `bytes_needed`, Abbr `a`] >> decide_tac) >>
  qpat_assum `∀a. _ ⇒ FST (memory_load a next) = _` (qspec_then `a` mp_tac) >>
  impl_tac >- (rpt conj_tac >> (bossLib.gvs [])) >>
  disch_then (fn th => pure_rewrite_tac[REWRITE_RULE [] (MATCH_MP storage_copy_load_word_typed th)]) >>
  gvs[storage_copy_written_words_def, Abbr `a`]
QED

Theorem storage_copy_fixed_length[local]:
  storage_array_data accounts addr slot (ArrayT ty len) = (n,data) ⇒
  ∀k. len = SOME k ⇒ n = k
Proof
  Cases_on `len` >> simp[storage_array_data_def]
QED

Theorem storage_copy_array_scalars[local]:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  storage_type_ok env ty ∧ is_stored_scalar_type ty ∧ declared_type_ok env ty ∧ core_heap_typed env heap st ⇒
  storage_copy_result_ok (storage_copy_value_ok env heap st (ArrayT ty len))
    (materialize_storage env fuel accounts addr slot (ArrayT ty len) st)
Proof
  strip_tac >> pure_once_rewrite_tac[materialize_storage_def] >> simp[byte_sequence_type_def] >>
  Cases_on `storage_array_data accounts addr slot (ArrayT ty len)` >>
  rename1 `_ = (n,data)` >> drule storage_copy_fixed_length >> strip_tac >> simp[] >>
  Cases_on `2 ** 64 ≤ n` >> fs[pairTheory.ELIM_UNCURRY] >>
  qabbrev_tac `p = FST (memory_load 64 st)` >> qabbrev_tac `loaded = SND (memory_load 64 st)` >>
  `memory_load 64 st = (p,loaded)` by simp[Abbr `p`, Abbr `loaded`, pairTheory.PAIR] >>
  pop_assum (fn th => simp_tac (srw_ss()) [th]) >>
  `core_heap_header st` by fs[core_heap_typed_def] >>
  drule storage_copy_load_free >> strip_tac >>
  qabbrev_tac `prepared = storage_copy_array_prepare slot p len n loaded` >>
  `core_heap_header prepared ∧ storage_copy_state_ok st prepared ∧
   FST (memory_load 64 prepared) = p ∧ (len = NONE ⇒ FST (memory_load p prepared) = n)` by
    (simp_tac bool_ss [Abbr `prepared`] >>
     mp_tac (Q.INST [`old` |-> `st`, `loaded` |-> `loaded`, `p` |-> `p`, `n` |-> `n`, `len` |-> `len`,
       `slot` |-> `slot`] storage_copy_array_prepare_props) >>
     simp[Abbr `p`, Abbr `loaded`, LET_THM]) >>
  `p < 2 ** 64` by (qpat_assum `core_heap_header st` mp_tac >>
    simp_tac (srw_ss()) [core_heap_header_def, Abbr `p`]) >>
  qabbrev_tac `q = if len = NONE then p + 32 else p` >>
  `q + 32 * n < 2 ** 256 ∧ p ≤ q ∧ (len = NONE ⇒ p + 32 ≤ q)` by
    (Cases_on `len` >> fs[Abbr `q`] >> decide_tac) >>
  `storage_copy_result_ok (λnext.
     core_heap_header next ∧ storage_copy_state_ok prepared next ∧ FST (memory_load 64 next) = p ∧
     (∀a. a + 32 ≤ q ⇒ FST (memory_load a next) = FST (memory_load a prepared)) ∧
     storage_copy_written_words env heap ty q n next)
    (materialize_storage_elements env fuel accounts addr data ty 0 n q prepared)` by
    (qpat_assum `FST (memory_load 64 prepared) = p` (SUBST1_TAC o SYM) >>
     MATCH_MP_TAC storage_copy_scalar_elements >> simp[]) >>
  qpat_assum `Abbrev (prepared = _)`
    (fn th => pure_rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def, storage_copy_array_prepare_def] th)]) >>
  reverse (Cases_on `materialize_storage_elements env fuel accounts addr data ty 0 n q prepared`)
  >- (rename1 `_ = INR failed` >> PairCases_on `failed` >> fs[]) >>
  fs[] >> rename1 `storage_copy_state_ok prepared written` >>
  `storage_copy_state_ok st written` by metis_tac[storage_copy_state_trans] >>
  MATCH_MP_TAC storage_copy_finalize_array >>
  rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE ALL_TAC)
  >- simp[Abbr `p`]
  >- simp[]
  >- (strip_tac >> fs[]) >>
  fs[Abbr `q`]
QED

Theorem storage_copy_allocate_effect[local]:
  core_heap_header st ∧ bytes_needed + 31 + 2 ** 64 ≤ 2 ** 256 ∧
  allocate_memory bytes_needed st = INL (p,next) ⇒
  p = FST (memory_load 64 st) ∧ core_heap_header next ∧ storage_copy_state_ok st next
Proof
  strip_tac >> drule_all allocate_memory_span >> simp[] >> strip_tac >>
  `memory_preserves_heap_prefix st next` by metis_tac[allocate_memory_preserves_heap_prefix] >>
  qpat_assum `core_heap_header st` (mp_tac o MATCH_MP storage_copy_load_free) >> strip_tac >>
  qabbrev_tac `loaded = SND (memory_load 64 st)` >>
  `memory_load 64 st = (p,loaded)` by simp[Abbr `loaded`, pairTheory.PAIR] >>
  `loaded.frame = st.frame ∧ loaded.immutables = st.immutables ∧
   loaded.scopes = st.scopes ∧ loaded.targets = st.targets` by fs[storage_copy_state_ok_def] >>
  qpat_x_assum `allocate_memory _ _ = INL _` mp_tac >>
  qpat_x_assum `memory_load 64 st = (p,loaded)` (fn th =>
    simp_tac (srw_ss()) [allocate_memory_def, LET_THM, finalize_allocation_def, th]) >>
  IF_CASES_TAC >> simp_tac (srw_ss()) [] >> strip_tac >>
  qpat_x_assum `_ = next` (SUBST_ALL_TAC o SYM) >> simp[storage_copy_state_ok_def]
QED

Theorem storage_copy_write_registered[local]:
  wf_core_environment env ∧ wf_core_function_ids env ∧ core_heap_typed env heap st ∧
  FLOOKUP heap.allocations (p,ty) = SOME length ∧ core_heap_slot_type env ty length i = SOME item ∧
  core_heap_slot_value env heap item v ∧ core_heap_header old ∧ storage_copy_state_ok old st ∧
  FST (memory_load 64 old) ≤ core_heap_slot_address p ty i ⇒
  ∃next. write_memory_word env item (core_heap_slot_address p ty i) v st = INL next ∧
    core_heap_typed env (heap with initialized_words := core_heap_slot_address p ty i INSERT heap.initialized_words) next ∧
    storage_copy_state_ok old next
Proof
  strip_tac >> drule_all core_heap_write_slot >> strip_tac >>
  `core_heap_header st` by fs[core_heap_typed_def] >>
  drule_all core_heap_lookup_allocation >> strip_tac >>
  drule core_heap_slot_span >> disch_then (qspec_then `p` strip_assume_tac) >>
  `core_heap_slot_address p ty i < 2 ** 256` by
    (fs[core_heap_allocation_typed_def, core_heap_header_def] >> decide_tac) >>
  qexists_tac `next` >> rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE ALL_TAC) >>
  qpat_x_assum `write_memory_word _ _ _ _ _ = _` mp_tac >>
  Cases_on `memory_word env item v` >> simp[write_memory_word_def] >> strip_tac >>
  qpat_x_assum `_ = next` (SUBST_ALL_TAC o SYM) >>
  drule_all storage_copy_store_after >> simp[]
QED

Theorem storage_copy_slot_lookup_extends[local]:
  core_heap_typing_extends heap heap1 ∧ FLOOKUP heap.allocations key = SOME length ⇒
  FLOOKUP heap1.allocations key = SOME length
Proof
  simp[core_heap_typing_extends_def]
QED

Theorem storage_copy_slot_init_extends[local]:
  core_heap_typing_extends heap heap1 ∧ a ∈ heap.initialized_words ⇒ a ∈ heap1.initialized_words
Proof
  simp[core_heap_typing_extends_def, pred_setTheory.SUBSET_DEF]
QED

Overload storage_copy_common[local] = Term `marker$stmarker (λenv ids.
  wf_core_environment env ∧ wf_core_function_ids env ∧
  (∀id fields. lookup_struct env id = SOME fields ⇒ 32 * LENGTH fields + 31 + 2 ** 64 ≤ 2 ** 256) ∧
  ∀id. id ∈ ids ⇒ storage_copy_struct_checked env ids id)`

Theorem storage_copy_common_def[local]:
  storage_copy_common env ids ⇔
    wf_core_environment env ∧ wf_core_function_ids env ∧
    (∀id fields. lookup_struct env id = SOME fields ⇒ 32 * LENGTH fields + 31 + 2 ** 64 ≤ 2 ** 256) ∧
    ∀id. id ∈ ids ⇒ storage_copy_struct_checked env ids id
Proof
  pure_rewrite_tac[markerTheory.stmarker_def] >> BETA_TAC >> REFL_TAC
QED

Overload storage_copy_item_ok[local] = Term `marker$stmarker (λenv ids ty.
  storage_type_ok env ty ∧ declared_type_ok env ty ∧ storage_copy_memory_item ids ty)`

Theorem storage_copy_item_ok_def[local]:
  storage_copy_item_ok env ids ty ⇔
    storage_type_ok env ty ∧ declared_type_ok env ty ∧ storage_copy_memory_item ids ty
Proof
  pure_rewrite_tac[markerTheory.stmarker_def] >> BETA_TAC >> REFL_TAC
QED

Theorem storage_copy_array_item[local]:
  storage_copy_item_ok env ids (ArrayT ty len) ⇒ storage_copy_item_ok env ids ty
Proof
  Cases_on `len` >>
  rw[storage_copy_item_ok_def, storage_copy_memory_item_def, storage_copy_struct_ids_def,
     located_object_shape_def, storage_type_ok_def, declared_type_ok_def]
  >> (bossLib.simp [])
QED

Theorem storage_copy_layout_lookup[local]:
  wf_core_environment env ∧ lookup_struct env id = SOME fields ∧
  lookup_struct_layout env id = SOME layout ⇒
  EVERY (λ(f,ty). storage_type_ok env ty ∧ ∃v. ALOOKUP (MAP (λv. (v.state_id,v)) layout.struct_fields) f = SOME v) fields
Proof
  rw[wf_core_environment_def, lookup_struct_layout_def] >>
  drule ALOOKUP_MEM >> strip_tac >>
  qpat_x_assum `EVERY _ env.struct_layouts` (mp_tac o REWRITE_RULE [listTheory.EVERY_MEM]) >>
  disch_then drule >> simp[wf_core_struct_layout_def] >> strip_tac >> gvs[] >>
  rw[listTheory.EVERY_MEM, listTheory.MEM_MAP, PULL_EXISTS] >>
  `ALOOKUP (MAP (λv. (v.state_id,v)) layout.struct_fields) v.state_id = SOME v` by
    (irule ALOOKUP_ALL_DISTINCT_MEM >>
     simp[listTheory.MAP_MAP_o, combinTheory.o_DEF, listTheory.MEM_MAP] >> metis_tac[]) >>
  qpat_x_assum `EVERY _ layout.struct_fields` (mp_tac o REWRITE_RULE [listTheory.EVERY_MEM]) >>
  disch_then drule >> simp[wf_core_state_variable_def]
QED

Theorem storage_copy_struct_items[local]:
  storage_copy_common env ids ∧ storage_copy_item_ok env ids (StructT id) ∧
  lookup_struct env id = SOME fields ∧ lookup_struct_layout env id = SOME layout ⇒
  EVERY (λ(f,ty). storage_copy_item_ok env ids ty ∧
    ∃v. ALOOKUP (MAP (λv. (v.state_id,v)) layout.struct_fields) f = SOME v) fields
Proof
  simp[storage_copy_common_def, storage_copy_item_ok_def, storage_copy_memory_item_def,
       storage_copy_struct_ids_def] >> strip_tac >>
  drule_all wf_struct_field_types >> strip_tac >>
  drule_all storage_copy_layout_lookup >> strip_tac >>
  `storage_copy_struct_checked env ids id` by simp[] >>
  gvs[storage_copy_struct_checked_def, listTheory.EVERY_MEM, listTheory.MEM_MAP, PULL_EXISTS,
      pairTheory.FORALL_PROD, storage_copy_item_ok_def, storage_copy_memory_item_def] >>
  metis_tac[pairTheory.SND]
QED

Overload storage_copy_item_read[local] = Term `marker$stmarker (λenv fuel accounts addr s offset ty st.
  if is_stored_scalar_type ty then
    case read_storage env accounts addr s offset ty of
      SOME v => INL (ScalarValue v,st)
    | NONE => INR (InvalidCompletion "bad storage read",st)
  else materialize_storage env fuel accounts addr s ty st)`

Theorem storage_copy_item_read_def[local]:
  storage_copy_item_read env fuel accounts addr s offset ty st =
    if is_stored_scalar_type ty then
      case read_storage env accounts addr s offset ty of
        SOME v => INL (ScalarValue v,st)
      | NONE => INR (InvalidCompletion "bad storage read",st)
    else materialize_storage env fuel accounts addr s ty st
Proof
  pure_rewrite_tac[markerTheory.stmarker_def] >> BETA_TAC >> REFL_TAC
QED

Theorem storage_copy_item_read_ok[local]:
  core_heap_typed env heap st ∧ storage_copy_item_ok env ids ty ∧
  (¬is_stored_scalar_type ty ⇒ storage_copy_result_ok (storage_copy_value_ok env heap st ty)
    (materialize_storage env fuel accounts addr s ty st)) ⇒
  storage_copy_result_ok (storage_copy_value_ok env heap st ty)
    (storage_copy_item_read env fuel accounts addr s offset ty st)
Proof
  Cases_on `is_stored_scalar_type ty` >> simp[storage_copy_item_read_def] >>
  simp[storage_copy_item_ok_def] >> strip_tac >>
  Cases_on `read_storage env accounts addr s offset ty` >> simp[storage_copy_value_ok_def] >>
  qexists_tac `heap` >> simp[] >> irule storage_copy_read_slot >> metis_tac[]
QED

Overload storage_copy_cursor[local] = Term `marker$stmarker (λenv heap old st p obj length i items.
  core_heap_typed env heap st ∧ core_heap_header old ∧ storage_copy_state_ok old st ∧
  FST (memory_load 64 old) ≤ p ∧ FLOOKUP heap.allocations (p,obj) = SOME length ∧
  ∀j item. oEL j items = SOME item ⇒ core_heap_slot_type env obj length (i + j) = SOME item)`

Theorem storage_copy_cursor_def[local]:
  storage_copy_cursor env heap old st p obj length i items ⇔
    core_heap_typed env heap st ∧ core_heap_header old ∧ storage_copy_state_ok old st ∧
    FST (memory_load 64 old) ≤ p ∧ FLOOKUP heap.allocations (p,obj) = SOME length ∧
    ∀j item. oEL j items = SOME item ⇒ core_heap_slot_type env obj length (i + j) = SOME item
Proof
  pure_rewrite_tac[markerTheory.stmarker_def] >> BETA_TAC >> REFL_TAC
QED

Overload storage_copy_loop_ok[local] = Term `marker$stmarker (λenv heap old p obj i n next.
  ∃heap1. core_heap_typing_extends heap heap1 ∧ core_heap_typed env heap1 next ∧
    storage_copy_state_ok old next ∧
    ∀j. j < n ⇒ core_heap_slot_address p obj (i + j) ∈ heap1.initialized_words)`

Theorem storage_copy_loop_ok_def[local]:
  storage_copy_loop_ok env heap old p obj i n next ⇔
    ∃heap1. core_heap_typing_extends heap heap1 ∧ core_heap_typed env heap1 next ∧
      storage_copy_state_ok old next ∧
      ∀j. j < n ⇒ core_heap_slot_address p obj (i + j) ∈ heap1.initialized_words
Proof
  pure_rewrite_tac[markerTheory.stmarker_def] >> BETA_TAC >> REFL_TAC
QED

Theorem storage_copy_loop_nil[local]:
  storage_copy_cursor env heap old st p obj length i [] ⇒
  storage_copy_loop_ok env heap old p obj i 0 st
Proof
  simp[storage_copy_cursor_def, storage_copy_loop_ok_def] >> metis_tac[core_heap_typing_extends_refl]
QED

Theorem storage_copy_loop_cons[local]:
  core_heap_typing_extends heap marked ∧ core_heap_slot_address p obj i ∈ marked.initialized_words ∧
  storage_copy_loop_ok env marked old p obj (i + 1) n next ⇒
  storage_copy_loop_ok env heap old p obj i (SUC n) next
Proof
  simp[storage_copy_loop_ok_def] >> strip_tac >> qexists_tac `heap1` >> simp[] >> conj_tac
  >- metis_tac[core_heap_typing_extends_trans] >>
  Cases >> simp[]
  >- metis_tac[storage_copy_slot_init_extends] >>
  rename1 `j < n ⇒ _` >> strip_tac >>
  `i + SUC j = i + 1 + j` by decide_tac >> simp[]
QED

Theorem storage_copy_write_child[local]:
  storage_copy_common env ids ∧ storage_copy_cursor env heap old st p obj length i (item :: items) ∧
  storage_copy_value_ok env heap st item (v,mid) ⇒
  ∃marked next. write_memory_word env item (core_heap_slot_address p obj i) v mid = INL next ∧
    core_heap_typing_extends heap marked ∧ core_heap_slot_address p obj i ∈ marked.initialized_words ∧
    storage_copy_cursor env marked old next p obj length (i + 1) items
Proof
  simp[storage_copy_value_ok_def, storage_copy_common_def, storage_copy_cursor_def] >> strip_tac >>
  `FLOOKUP heap1.allocations (p,obj) = SOME length` by metis_tac[storage_copy_slot_lookup_extends] >>
  `storage_copy_state_ok old mid` by metis_tac[storage_copy_state_trans] >>
  `core_heap_slot_type env obj length i = SOME item` by
    (qpat_assum `∀j item'. oEL j (_ :: _) = _ ⇒ _` (qspecl_then [`0`,`item`] mp_tac) >>
     simp_tac (srw_ss()) [listTheory.oEL_def]) >>
  `FST (memory_load 64 old) ≤ core_heap_slot_address p obj i` by
    (drule core_heap_slot_span >> disch_then (qspec_then `p` strip_assume_tac) >> decide_tac) >>
  drule_all storage_copy_write_registered >> strip_tac >>
  qabbrev_tac `added = core_heap_slot_address p obj i` >>
  qexists_tac `heap1 with initialized_words := added INSERT heap1.initialized_words` >>
  rename1 `storage_copy_state_ok old next` >> qexists_tac `next` >> simp[] >> conj_tac
  >- (irule core_heap_typing_extends_trans >> qexists_tac `heap1` >> simp[]) >>
  rpt strip_tac >>
  qpat_assum `∀j item'. oEL j (_ :: _) = _ ⇒ _` (qspec_then `SUC j` mp_tac) >>
  simp[listTheory.oEL_def] >> `i + SUC j = i + 1 + j` by decide_tac >> simp[]
QED

Theorem storage_copy_write_then[local]:
  storage_copy_common env ids ∧ storage_copy_cursor env heap old st p obj length i (item :: items) ∧
  storage_copy_result_ok (storage_copy_value_ok env heap st item) r ∧
  (∀v mid next marked. r = INL (v,mid) ∧
    write_memory_word env item (core_heap_slot_address p obj i) v mid = INL next ∧
    storage_copy_cursor env marked old next p obj length (i + 1) items ⇒
    storage_copy_result_ok (storage_copy_loop_ok env marked old p obj (i + 1) (LENGTH items)) (tail next)) ⇒
  storage_copy_result_ok (storage_copy_loop_ok env heap old p obj i (SUC (LENGTH items)))
    (case r of INR failed => INR failed | INL (v,mid) =>
      case write_memory_word env item (core_heap_slot_address p obj i) v mid of
        INR c => INR (c,mid) | INL next => tail next)
Proof
  reverse (Cases_on `r`)
  >- (PairCases_on `y` >> simp[]) >>
  PairCases_on `x` >> simp[] >> strip_tac >>
  drule_all storage_copy_write_child >> strip_tac >> simp[] >>
  first_x_assum drule_all >> simp[] >>
  Cases_on `tail next` >> gvs[storage_copy_result_ok_def] >>
  metis_tac[storage_copy_loop_cons]
QED

Theorem storage_copy_object_cases[local]:
  storage_copy_item_ok env ids ty ∧ ¬is_stored_scalar_type ty ∧ ¬byte_sequence_type ty ⇒
  (∃item len. ty = ArrayT item len) ∨ (∃id. ty = StructT id)
Proof
  Cases_on `ty` >>
  simp[storage_copy_item_ok_def, storage_copy_memory_item_def, located_object_shape_def,
       byte_sequence_type_def, is_stored_scalar_type_def]
QED

Theorem storage_copy_scratch_typed[local]:
  core_heap_typed env heap st ⇒ core_heap_typed env heap (scratch_write slot st)
Proof
  strip_tac >> `core_heap_header st` by fs[core_heap_typed_def] >>
  drule storage_copy_scratch >> disch_then (qspec_then `slot` strip_assume_tac) >>
  irule core_heap_preserved_by_prefix >> simp[] >> qexists_tac `st` >>
  fs[storage_copy_state_ok_def]
QED

Theorem storage_copy_array_allocated[local]:
  core_heap_typed env heap st ∧ n < 2 ** 64 ∧ (∀k. len = SOME k ⇒ n = k) ⇒
  case allocate_memory (32 * n + if len = NONE then 32 else 0) st of
    INR c => c = PanicCompletion 65
  | INL (p,loaded) =>
      let shell = heap with allocations := heap.allocations |+ ((p,ArrayT item len),n);
          prepared = storage_copy_array_prepare slot p len n loaded in
      p = FST (memory_load 64 st) ∧ storage_copy_state_ok st prepared ∧
      core_heap_typing_extends heap shell ∧ core_heap_typed env shell prepared ∧
      FLOOKUP shell.allocations (p,ArrayT item len) = SOME n
Proof
  strip_tac >>
  mp_tac (Q.INST [`n` |-> `n`, `len` |-> `len`, `item` |-> `item`] allocate_array_shell) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  Cases_on `allocate_memory (32 * n + if len = NONE then 32 else 0) st` >> simp[] >>
  rename1 `_ = INL allocated` >> PairCases_on `allocated` >> simp[LET_THM] >> strip_tac >>
  rename1 `allocate_memory _ st = INL (p,loaded)` >>
  `core_heap_header st` by fs[core_heap_typed_def] >>
  `32 * n + (if len = NONE then 32 else 0) + 31 + 2 ** 64 ≤ 2 ** 256` by
    (Cases_on `len` >> fs[] >> decide_tac) >>
  drule_all storage_copy_allocate_effect >> strip_tac >>
  qpat_x_assum `p = FST (memory_load 64 st)` (SUBST_ALL_TAC o SYM) >>
  `p = FST (memory_load 64 st)` by (simp [] >> metis_tac [storage_copy_allocate_effect]) >>
  rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE ALL_TAC)
  >- ((mp_tac (Q.INST [`old` |-> `st`, `p` |-> `p`, `slot` |-> `slot`, `len` |-> `len`,
       `n` |-> `n`, `loaded` |-> `loaded`] storage_copy_array_prepare_props) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      simp_tac (srw_ss()) [LET_THM] >> (bossLib.simp [])))
  >- (irule core_heap_allocate_extends >>
      rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE metis_tac[storage_copy_array_alloc_shape]))
  >- (Cases_on `len` >> gvs[storage_copy_array_prepare_def, storage_copy_scratch_typed]) >>
  simp[FLOOKUP_UPDATE]
QED

(* The two loops share the same memory cursor: the slots before it are
 * initialized, and the remaining item types agree with the allocation. *)
Theorem storage_copy_typed_rec:
  (∀env fuel accounts addr slot ty st heap ids.
    storage_copy_common env ids ∧ storage_copy_item_ok env ids ty ∧
    ¬is_stored_scalar_type ty ∧ core_heap_typed env heap st ⇒
    storage_copy_result_ok (storage_copy_value_ok env heap st ty)
      (materialize_storage env fuel accounts addr slot ty st)) ∧
  (∀env fuel accounts addr data item off n q st heap ids old p obj length i.
    storage_copy_common env ids ∧ storage_copy_item_ok env ids item ∧
    storage_copy_cursor env heap old st p obj length i (REPLICATE n item) ∧
    q = core_heap_slot_address p obj i ⇒
    storage_copy_result_ok (storage_copy_loop_ok env heap old p obj i n)
      (materialize_storage_elements env fuel accounts addr data item off n q st)) ∧
  (∀env fuel accounts addr slot layout fields q st heap ids old p obj length i.
    storage_copy_common env ids ∧
    EVERY (λ(f,ty). storage_copy_item_ok env ids ty ∧
      ∃v. ALOOKUP (MAP (λv. (v.state_id,v)) layout) f = SOME v) fields ∧
    storage_copy_cursor env heap old st p obj length i (MAP SND fields) ∧
    q = core_heap_slot_address p obj i ⇒
    storage_copy_result_ok (storage_copy_loop_ok env heap old p obj i (LENGTH fields))
      (materialize_storage_fields env fuel accounts addr slot layout fields q st))
Proof
  ho_match_mp_tac materialize_storage_ind >> rpt conj_tac
  >- suspend "object"
  >- suspend "elements"
  >- (simp[Once materialize_storage_def] >> metis_tac[storage_copy_loop_nil])
  >- suspend "fields"
QED

Resume storage_copy_typed_rec[object]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `byte_sequence_type ty`
  >- metis_tac[storage_copy_bytes] >>
  drule_all storage_copy_object_cases >> strip_tac >> gvs[] >>
  pure_once_rewrite_tac[materialize_storage_def] >> simp[byte_sequence_type_def]
  >- suspend "array"
  >- suspend "struct"
QED

Resume storage_copy_typed_rec[array]:
  drule storage_copy_array_item >> strip_tac >>
  Cases_on `is_stored_scalar_type item`
  >- (mp_tac (Q.INST [`ty` |-> `item`] storage_copy_array_scalars) >>
      impl_tac >- fs[storage_copy_common_def, storage_copy_item_ok_def] >>
      disch_then (mp_tac o ONCE_REWRITE_RULE [CONJUNCT1 materialize_storage_def]) >>
      simp[byte_sequence_type_def]) >>
  Cases_on `storage_array_data accounts addr slot (ArrayT item len)` >> simp[] >>
  rename1 `_ = (n,data)` >> drule storage_copy_fixed_length >> strip_tac >>
  Cases_on `2 ** 64 ≤ n` >> fs[] >>
  `n < 2 ** 64` by simp[] >>
  mp_tac (Q.INST [`item` |-> `item`, `n` |-> `n`] storage_copy_array_allocated) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  Cases_on `allocate_memory (32 * n + if len = NONE then 32 else 0) st` >> simp[] >>
  rename1 `_ = INL allocated` >> PairCases_on `allocated` >> simp[LET_THM] >> strip_tac >>
  rename1 `allocate_memory _ st = INL (p,loaded)` >>
  qpat_x_assum `p = FST (memory_load 64 st)` (fn th => SUBST_ALL_TAC (SYM th) >> assume_tac th) >>
  qabbrev_tac `shell = heap with allocations := heap.allocations |+ ((p,ArrayT item len),n)` >>
  qabbrev_tac `prepared = if len = NONE then scratch_write (SOME slot) (memory_store p n loaded) else loaded` >>
  fs[storage_copy_array_prepare_def] >>
  `FLOOKUP shell.allocations (p,ArrayT item len) = SOME n` by simp[Abbr `shell`, FLOOKUP_UPDATE] >>
  `core_heap_header st` by fs[core_heap_typed_def] >>
  `(if len = NONE then p + 32 else p) = core_heap_slot_address p (ArrayT item len) 0` by
    simp[storage_copy_array_address] >>
  `storage_copy_cursor env shell st prepared p (ArrayT item len) n 0 (REPLICATE n item)` by
    (simp_tac (srw_ss()) [storage_copy_cursor_def] >> rpt conj_tac >>
     (first_assum ACCEPT_TAC ORELSE ALL_TAC) >>
     simp[listTheory.oEL_EQ_EL, EL_REPLICATE]) >>
  qpat_x_assum `∀heap' ids' old p' obj length i. _` (qspecl_then
    [`shell`, `ids`, `st`, `p`, `ArrayT item len`, `n`, `0`] mp_tac) >>
  simp[] >>
  reverse (Cases_on `materialize_storage_elements env fuel accounts addr data item 0 n
    (core_heap_slot_address p (ArrayT item len) 0) prepared`)
  >- (rename1 `_ = INR failed` >> PairCases_on `failed` >> gvs[]) >>
  gvs[] >> strip_tac >>
  fs[storage_copy_loop_ok_def, storage_copy_value_ok_def] >>
  qexists_tac `heap1` >> simp[] >> conj_tac
  >- metis_tac[core_heap_typing_extends_trans] >>
  irule storage_copy_array_ready >> simp[] >> metis_tac[storage_copy_slot_lookup_extends]
QED

Resume storage_copy_typed_rec[struct]:
  `IS_SOME (lookup_struct env id) ∧ IS_SOME (lookup_struct_layout env id)` by
    fs[storage_copy_item_ok_def, storage_type_ok_def, declared_type_ok_def] >>
  Cases_on `lookup_struct env id` >> gvs[] >> rename1 `lookup_struct env id = SOME fields` >>
  Cases_on `lookup_struct_layout env id` >> gvs[] >> rename1 `lookup_struct_layout env id = SOME layout` >>
  Cases_on `fuel = 0` >> gvs[] >>
  `32 * LENGTH fields + 31 + 2 ** 64 ≤ 2 ** 256` by (fs[storage_copy_common_def] >> (metisTools.METIS_TAC [])) >>
  mp_tac (Q.INST [`ty` |-> `StructT id`, `length` |-> `LENGTH (fields : (ast_id # sol_type) list)`] allocate_memory_shell_typed) >>
  impl_tac >- (simp_tac (srw_ss()) [] >> (bossLib.gvs [])) >>
  Cases_on `allocate_memory (32 * LENGTH fields) st` >> simp[] >>
  rename1 `_ = INL allocated` >> PairCases_on `allocated` >> simp[] >> strip_tac >>
  rename1 `allocate_memory _ st = INL (p,loaded)` >>
  qpat_x_assum `p = FST (memory_load 64 st)` (fn th => SUBST_ALL_TAC (SYM th) >> assume_tac th) >>
  qabbrev_tac `shell = heap with allocations := heap.allocations |+ ((p,StructT id),LENGTH fields)` >>
  `core_heap_header st` by fs[core_heap_typed_def] >>
  drule_all storage_copy_allocate_effect >> strip_tac >>
  `core_heap_typing_extends heap shell` by
    (simp_tac bool_ss [Abbr `shell`] >> irule core_heap_allocate_extends >> metis_tac[]) >>
  `FLOOKUP shell.allocations (p,StructT id) = SOME (LENGTH fields)` by simp[Abbr `shell`, FLOOKUP_UPDATE] >>
  `storage_copy_cursor env shell st loaded p (StructT id) (LENGTH fields) 0 (MAP SND fields)` by
    (simp_tac (srw_ss()) [storage_copy_cursor_def] >> rpt conj_tac >>
     (first_assum ACCEPT_TAC ORELSE ALL_TAC)
     >- simp[] >>
     rpt strip_tac >> irule core_heap_struct_slot >> simp[]) >>
  drule_all storage_copy_struct_items >> strip_tac >>
  qpat_x_assum `∀q st'. INL _ = INL (q,st') ⇒ _`
    (qspecl_then [`p`,`loaded`] mp_tac) >> simp_tac (srw_ss()) [] >> strip_tac >>
  qpat_x_assum `∀heap' ids' old p' obj length i. _` (qspecl_then
    [`shell`, `ids`, `st`, `p`, `StructT id`, `LENGTH fields`, `0`] mp_tac) >>
  simp[core_heap_slot_address_def] >>
  reverse (Cases_on `materialize_storage_fields env (fuel - 1) accounts addr slot layout.struct_fields fields p loaded`)
  >- (rename1 `_ = INR failed` >> PairCases_on `failed` >> gvs[]) >>
  gvs[] >> strip_tac >>
  fs[storage_copy_loop_ok_def, storage_copy_value_ok_def] >>
  qexists_tac `heap1` >> simp[] >> conj_tac
  >- metis_tac[core_heap_typing_extends_trans] >>
  simp[core_heap_slot_value_def, memory_object_type_def] >> irule core_heap_struct_slots_ready >>
  simp[listTheory.oEL_EQ_EL] >> metis_tac[storage_copy_slot_lookup_extends]
QED

Resume storage_copy_typed_rec[elements]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `n`
  >- (fs[Once materialize_storage_def] >> metis_tac[storage_copy_loop_nil, rich_listTheory.REPLICATE]) >>
  rename1 `REPLICATE (SUC n) item` >>
  pure_once_rewrite_tac[materialize_storage_def] >> simp[] >>
  `storage_type_ok env item` by fs[storage_copy_item_ok_def] >>
  drule storage_type_ok_element_location >> disch_then (qspecl_then [`off`,`data`] mp_tac) >>
  Cases_on `storage_element_location env data item off` >> simp[] >>
  rename1 `_ = SOME loc` >> PairCases_on `loc` >> simp[] >>
  qpat_x_assum `q = core_heap_slot_address p obj i` SUBST_ALL_TAC >>
  `storage_copy_cursor env heap old st p obj length i (item :: REPLICATE n item)` by
    fs[rich_listTheory.REPLICATE] >>
  `storage_copy_result_ok (storage_copy_value_ok env heap st item)
     (storage_copy_item_read env fuel accounts addr loc0 loc1 item st)` by
    ((MATCH_MP_TAC (Q.INST [`ids` |-> `ids`] storage_copy_item_read_ok) >>
     fs[storage_copy_cursor_def] >> strip_tac >>
     qpat_assum `¬is_stored_scalar_type item ⇒ ∀_ _. _` (fn ih => drule ih) >>
     disch_then (qspecl_then [`heap`, `ids`] mp_tac) >> simp[])) >>
  pure_once_rewrite_tac[GSYM storage_copy_item_read_def] >>
  pure_rewrite_tac[storage_copy_slot_next] >>
  ho_match_mp_tac (SIMP_RULE (srw_ss()) [rich_listTheory.LENGTH_REPLICATE]
    (Q.INST [`items` |-> `REPLICATE n item`] storage_copy_write_then)) >>
  rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE ALL_TAC) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `∀loc s offset value pair v mid next. _`
    (qspecl_then [`(loc0,loc1)`,`loc0`,`loc1`,
      `storage_copy_item_read env fuel accounts addr loc0 loc1 item st`, `(v,st1)`, `v`, `st1`, `st2`] mp_tac) >>
  simp_tac (srw_ss()) [GSYM storage_copy_item_read_def, storage_copy_slot_next] >>
  impl_tac >- (bossLib.simp []) >>
  disch_then (qspecl_then [`marked`,`ids`,`old`,`p`,`obj`,`length`,`i + 1`] mp_tac) >>
  simp[]
QED

Resume storage_copy_typed_rec[fields]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> simp[] >> strip_tac >>
  qpat_x_assum `q = core_heap_slot_address p obj i` SUBST_ALL_TAC >>
  pure_once_rewrite_tac[materialize_storage_def] >> simp[] >>
  qabbrev_tac `s = (slot : 256 word) + v.state_slot` >>
  `storage_copy_result_ok (storage_copy_value_ok env heap st ty)
     (storage_copy_item_read env fuel accounts addr s v.state_offset ty st)` by
    (MATCH_MP_TAC (Q.INST [`ids` |-> `ids`] storage_copy_item_read_ok) >>
     fs[storage_copy_cursor_def] >> strip_tac >>
     qpat_assum `¬is_stored_scalar_type ty ⇒ ∀_ _. _` (fn ih => drule ih) >>
     disch_then (qspecl_then [`heap`, `ids`] mp_tac) >> simp[]) >>
  pure_once_rewrite_tac[GSYM storage_copy_item_read_def] >>
  pure_rewrite_tac[storage_copy_slot_next] >>
  ho_match_mp_tac (SIMP_RULE (srw_ss()) []
    (Q.INST [`items` |-> `MAP SND (fields : (ast_id # sol_type) list)`] storage_copy_write_then)) >>
  rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE ALL_TAC) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `∀v s value pair x mid next. _`
    (qspecl_then [`v`,`s`, `storage_copy_item_read env fuel accounts addr s v.state_offset ty st`,
      `(x,st1)`, `x`, `st1`, `st2`] mp_tac) >>
  simp_tac (srw_ss()) [GSYM storage_copy_item_read_def, storage_copy_slot_next] >>
  impl_tac >- simp[Abbr `s`] >>
  disch_then (qspecl_then [`marked`,`ids`,`old`,`p`,`obj`,`length`,`i + 1`] mp_tac) >>
  simp[]
QED

Finalise storage_copy_typed_rec[local]

Theorem materialize_storage_bytes_preserves_prefix:
  byte_sequence_type ty ∧ core_heap_typed env heap st ⇒
  case materialize_storage env fuel accounts addr slot ty st of
    INR (InvalidCompletion reason, _) => storage_abi_boundary reason
  | INR (PanicCompletion _, _) => T
  | INR (FuelExhausted, _) => T
  | INR _ => F
  | INL (value,next) =>
      ∃more. core_heap_typed env more next ∧ core_heap_slot_value env more ty value ∧
        memory_preserves_heap_prefix st next ∧
        materialize_keeps_context st next
Proof
  strip_tac >>
  `storage_copy_result_ok (storage_copy_value_ok env heap st ty)
    (materialize_storage env fuel accounts addr slot ty st)` by
    (irule storage_copy_bytes >> simp[]) >>
  Cases_on `materialize_storage env fuel accounts addr slot ty st` >> simp[]
  >- (PairCases_on `x` >> fs[storage_copy_value_ok_def, storage_copy_state_ok_def] >>
      metis_tac[]) >>
  PairCases_on `y` >> Cases_on `y0` >> fs[storage_copy_completion_ok_def]
QED

Theorem materialize_storage_layout_progress:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  storage_type_ok env ty ∧ declared_type_ok env ty ∧ located_object_shape MemoryLoc ty ∧
  memory_type_ok env (LENGTH env.type_declarations) [] ty ∧
  (∀id fields. lookup_struct env id = SOME fields ⇒
     32 * LENGTH fields + 31 + 2 ** 64 ≤ 2 ** 256) ∧
  core_heap_typed env heap st ⇒
  case materialize_storage env fuel accounts addr slot ty st of
    INR (InvalidCompletion reason, _) => storage_abi_boundary reason
  | INR (PanicCompletion _, _) => T
  | INR (FuelExhausted, _) => T
  | INR _ => F
  | INL (value,next) =>
      ∃heap1. core_heap_typing_extends heap heap1 ∧
        core_heap_typed env heap1 next ∧
        core_heap_slot_value env heap1 ty value ∧
        memory_preserves_heap_prefix st next ∧ next.frame = st.frame ∧
        next.immutables = st.immutables ∧ next.scopes = st.scopes ∧
        next.targets = st.targets
Proof
  strip_tac >>
  `¬is_stored_scalar_type ty` by
    (Cases_on `ty` >> fs[located_object_shape_def, byte_sequence_type_def,
                         is_stored_scalar_type_def]) >>
  drule (CONJUNCT1 storage_copy_struct_collect) >> simp[] >>
  disch_then (qx_choose_then `ids` strip_assume_tac) >>
  `storage_copy_result_ok (storage_copy_value_ok env heap st ty)
    (materialize_storage env fuel accounts addr slot ty st)` by
    ((irule (CONJUNCT1 storage_copy_typed_rec) >> simp[] >> qexists_tac `ids` >>
     simp[storage_copy_common_def, storage_copy_item_ok_def, storage_copy_memory_item_def] >> (bossLib.gvs []))) >>
  Cases_on `materialize_storage env fuel accounts addr slot ty st`
  >- (PairCases_on `x` >>
      fs[storage_copy_value_ok_def, storage_copy_state_ok_def] >> metis_tac[]) >>
  PairCases_on `y` >> Cases_on `y0` >> fs[storage_copy_completion_ok_def]
QED

Theorem materialize_storage_progress:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  located_type_ok env StorageLoc ty ∧ located_type_ok env MemoryLoc ty ∧
  (∀id fields. lookup_struct env id = SOME fields ⇒
     32 * LENGTH fields + 31 + 2 ** 64 ≤ 2 ** 256) ∧
  core_heap_typed env heap st ⇒
  case materialize_storage env fuel accounts addr slot ty st of
    INR (InvalidCompletion reason, _) => storage_abi_boundary reason
  | INR (PanicCompletion _, _) => T
  | INR (FuelExhausted, _) => T
  | INR _ => F
  | INL (value,next) =>
      ∃heap1. core_heap_typing_extends heap heap1 ∧
        core_heap_typed env heap1 next ∧
        core_heap_slot_value env heap1 ty value ∧
        memory_preserves_heap_prefix st next ∧ next.frame = st.frame ∧
        next.immutables = st.immutables ∧ next.scopes = st.scopes ∧
        next.targets = st.targets
Proof
  strip_tac >> irule materialize_storage_layout_progress >>
  fs[located_type_ok_def, located_layout_ok_def, declared_type_ok_def] >> metis_tac[]
QED

Theorem materialize_storage_typed:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  located_type_ok env StorageLoc ty ∧ located_type_ok env MemoryLoc ty ∧
  (∀id fields. lookup_struct env id = SOME fields ⇒
     32 * LENGTH fields + 31 + 2 ** 64 ≤ 2 ** 256) ∧
  core_heap_typed env heap st ∧ ¬st.band.violated ⇒
  case materialize_storage env fuel accounts addr slot ty st of
    INR (InvalidCompletion reason, _) => storage_abi_boundary reason
  | INR _ => T
  | INL (value,next) =>
      ∃heap1. core_heap_typing_extends heap heap1 ∧
        core_heap_typed env heap1 next ∧
        core_heap_slot_value env heap1 ty value ∧
        memory_preserves_heap_prefix st next ∧ next.frame = st.frame ∧
        next.immutables = st.immutables ∧ next.scopes = st.scopes ∧
        next.targets = st.targets
Proof
  strip_tac >>
  mp_tac (Q.INST [`env` |-> `env`, `ty` |-> `ty`, `heap` |-> `heap`, `st` |-> `st`,
    `fuel` |-> `fuel`, `accounts` |-> `accounts`, `addr` |-> `addr`, `slot` |-> `slot`]
    materialize_storage_progress) >>
  impl_tac >- asm_rewrite_tac[] >>
  Cases_on `materialize_storage env fuel accounts addr slot ty st` >> simp[] >>
  rename1 `materialize_storage _ _ _ _ _ _ _ = INR result` >> PairCases_on `result` >>
  Cases_on `result0` >> simp[]
QED
