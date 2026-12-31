Theory solidityStorageCopySafety
Ancestors
  solidityABI solidityABIEncodeSafety solidityABISafety solidityCalldataSafety solidityCoreWf
  solidityEvaluator solidityFlowSafety solidityMaterializationSafety solidityMemory
  solidityMemoryReadSafety solidityMemorySafety solidityMemoryUpdate solidityState
  solidityStorage solidityStorageSafety solidityAST solidityScalar solidityCore
  arithmetic list rich_list alist finite_map pair option pred_set

Definition copy_state_ok_def:
  copy_state_ok env heap st next ⇔
    core_heap_typed env heap next ∧ memory_preserves_heap_prefix st next ∧
    FST (memory_load 64 next) = FST (memory_load 64 st) ∧
    next.band = st.band ∧ next.frame = st.frame ∧ next.scopes = st.scopes ∧
    next.targets = st.targets ∧ next.immutables = st.immutables
End

Definition copy_error_ok_def:
  copy_error_ok c ⇔
    case c of
      InvalidCompletion reason => reason = "bad storage read"
    | AbortCompletion => T
    | PanicCompletion _ => T
    | RevertCompletion _ => T
    | FuelExhausted => T
    | _ => F
End

Definition copy_result_ok_def:
  copy_result_ok env heap st post (res,next) ⇔
    case res of INL x => copy_state_ok env heap st next ∧ post x
              | INR c => copy_error_ok c
End

Theorem copy_result_rules[local,simp]:
  (copy_result_ok env heap st post (INL x,next) ⇔ copy_state_ok env heap st next ∧ post x) ∧
  (copy_result_ok env heap st post (INR c,next) ⇔ copy_error_ok c)
Proof
  simp[copy_result_ok_def]
QED

Theorem copy_state_refl[local,simp]:
  copy_state_ok env heap st st ⇔ core_heap_typed env heap st
Proof
  simp[copy_state_ok_def, memory_preserves_heap_prefix_def]
QED

Theorem copy_state_trans[local]:
  copy_state_ok env heap st mid ∧ copy_state_ok env heap mid next ⇒
  copy_state_ok env heap st next
Proof
  rw[copy_state_ok_def] >> metis_tac[memory_preserves_heap_prefix_trans]
QED

Theorem copy_state_heap[local]:
  copy_state_ok env heap st next ⇒ core_heap_typed env heap next
Proof
  simp[copy_state_ok_def]
QED

Theorem copy_world[local,simp]:
  core_heap_typed env heap (st with world := w) ⇔ core_heap_typed env heap st
Proof
  simp[core_heap_typed_def, core_heap_allocation_typed_def, core_heap_header_def,
       core_heap_word_typed_def, read_memory_word_def, memory_load_def, memory_read_def]
QED

Theorem copy_state_world[local,simp]:
  (copy_state_ok env heap st (next with world := w) ⇔ copy_state_ok env heap st next) ∧
  (copy_state_ok env heap (st with world := w) next ⇔ copy_state_ok env heap st next)
Proof
  simp[copy_state_ok_def, memory_preserves_heap_prefix_def,
       memory_load_def, memory_read_def]
QED

Theorem copy_state_touch[local]:
  core_heap_typed env heap st ∧ (memory_touch a n st).band = st.band ⇒
  copy_state_ok env heap st (memory_touch a n st)
Proof
  strip_tac >> simp[copy_state_ok_def, memory_touch_heap_typed,
    memory_touch_preserves_heap_prefix, memory_load_touch] >>
  simp[memory_touch_def] >> rw[]
QED

Theorem copy_state_scratch[local]:
  core_heap_typed env heap st ⇒ copy_state_ok env heap st (scratch_write w st)
Proof
  strip_tac >> drule scratch_write_preserves_heap >> simp[copy_state_ok_def] >>
  disch_then (qspec_then `w` strip_assume_tac) >> simp[] >>
  Cases_on `w` >> simp[scratch_write_def,memory_write_def,memory_touch_def] >> rw[]
QED

Theorem copy_state_scratch_world[local]:
  core_heap_typed env heap st ⇒ copy_state_ok env heap st (scratch_write w (st with world := world))
Proof
  strip_tac >> mp_tac (Q.INST [`st` |-> `st with world := world`] copy_state_scratch) >> simp[]
QED

Theorem copy_result_after[local]:
  copy_state_ok env heap st mid ∧ copy_result_ok env heap mid post r ⇒
  copy_result_ok env heap st post r
Proof
  PairCases_on `r` >> Cases_on `r0` >> simp[] >> metis_tac[copy_state_trans]
QED

(* Only array layers intervene between an item and its struct declaration. *)
Definition copy_struct_id_def:
  (copy_struct_id (ArrayT ty len) = copy_struct_id ty) ∧
  (copy_struct_id (StructT id) = SOME id) ∧
  (copy_struct_id _ = NONE)
End

Definition copy_item_def:
  copy_item ids ty ⇔
    (is_stored_scalar_type ty ∨ located_object_shape MemoryLoc ty) ∧
    ∀id. copy_struct_id ty = SOME id ⇒ id ∈ ids
End

Definition copy_struct_checked_def:
  copy_struct_checked env ids id ⇔
    ∃fields. lookup_struct env id = SOME fields ∧ EVERY (copy_item ids) (MAP SND fields)
End

Theorem copy_struct_checked_mono[local]:
  ids ⊆ more ∧ copy_struct_checked env ids id ⇒ copy_struct_checked env more id
Proof
  rw[copy_struct_checked_def] >> qexists_tac `fields` >>
  fs[EVERY_MEM, copy_item_def, SUBSET_DEF] >> metis_tac[]
QED

(* The checker uses a fuel bound and a path-local list of visited structs.
   At the root (empty path), this set contains every reachable declaration
   and certifies all of its fields, independently of the evaluator's fuel. *)
Theorem copy_struct_collect[local]:
  (∀env n seen ty. memory_type_ok env n seen ty ⇒
    ∃ids. (∀id. copy_struct_id ty = SOME id ⇒ id ∈ ids) ∧
      ∀id. id ∈ ids ∧ ¬MEM id (MAP FST seen) ⇒ copy_struct_checked env ids id) ∧
  (∀env n seen tys. memory_fields_ok env n seen tys ⇒
    ∃ids. EVERY (copy_item ids) tys ∧
      ∀id. id ∈ ids ∧ ¬MEM id (MAP FST seen) ⇒ copy_struct_checked env ids id)
Proof
  ho_match_mp_tac memory_type_ok_ind >> rpt conj_tac >>
  TRY (simp[Once memory_type_ok_def, copy_struct_id_def] >>
       rpt strip_tac >> qexists_tac `{}` >> simp[] >> NO_TAC) >>
  TRY (simp[Once memory_type_ok_def, copy_struct_id_def, MAP_MAP_o,
            combinTheory.o_DEF, ETA_AX] >> NO_TAC)
  >- suspend "struct"
  >- suspend "cons"
QED

Resume copy_struct_collect[struct]:
  rpt strip_tac >> fs[Once memory_type_ok_def, copy_struct_id_def] >>
  Cases_on `ALOOKUP seen id` >> gvs[]
  >- (Cases_on `lookup_struct env id` >> gvs[] >>
      qexists_tac `id INSERT ids` >> simp[] >> rpt strip_tac >> gvs[]
      >- (simp[copy_struct_checked_def] >>
          fs[EVERY_MEM, copy_item_def] >> metis_tac[]) >>
      irule copy_struct_checked_mono >> qexists_tac `ids` >> simp[SUBSET_DEF] >>
      Cases_on `id' = id` >> gvs[copy_struct_checked_def]) >>
  qexists_tac `{id}` >> simp[] >>
  drule ALOOKUP_MEM >> simp[MEM_MAP] >> metis_tac[FST]
QED

Resume copy_struct_collect[cons]:
  rpt gen_tac >> strip_tac >> simp[Once memory_type_ok_def] >>
  disch_then (CONJUNCTS_THEN2 (CONJUNCTS_THEN ASSUME_TAC) ASSUME_TAC) >>
  last_x_assum drule >> strip_tac >> first_x_assum drule >> strip_tac >>
  rename1 `EVERY (copy_item tail_ids) tys` >>
  rename1 `∀id. copy_struct_id ty = SOME id ⇒ id ∈ head_ids` >>
  qexists_tac `head_ids ∪ tail_ids` >> simp[] >> conj_tac
  >- (fs[copy_item_def, EVERY_MEM] >> metis_tac[]) >>
  rpt strip_tac >> irule copy_struct_checked_mono >>
  Cases_on `id ∈ head_ids`
  >- (qexists_tac `head_ids` >> fs[SUBSET_DEF]) >>
  qexists_tac `tail_ids` >> fs[SUBSET_DEF]
QED

Finalise copy_struct_collect[local]

Theorem copy_memory_shape_locations[local]:
  ∀ty. located_object_shape MemoryLoc ty ⇒ located_object_shape loc ty
Proof
  Cases_on `loc` >> Induct >> simp[located_object_shape_def, byte_sequence_type_def] >> metis_tac[]
QED

Theorem copy_reflexive_shape[local]:
  ∀ty. located_object_shape MemoryLoc ty ⇒ copy_convertible (loc,ty) (StorageLoc,ty)
Proof
  Induct >> simp[located_object_shape_def, Once copy_convertible_def, byte_sequence_type_def]
  >- (qx_gen_tac `len` >> Cases_on `len` >> simp[implicitly_convertible_def] >>
      disch_tac >> conj_tac >>
      FIRST [irule copy_memory_shape_locations >> fs[located_object_shape_def] >> NO_TAC,
             Cases_on `located_object_shape MemoryLoc ty` >> fs[]]) >>
  Cases_on `loc` >> simp[located_object_shape_def]
QED

Theorem copy_layout[local]:
  wf_core_environment env ∧ lookup_struct_layout env id = SOME l ⇒
  ∃fields. lookup_struct env id = SOME fields ∧
    ∀f ty. MEM (f,ty) fields ⇒ ∃m.
      ALOOKUP (MAP (λm. (m.state_id,m)) l.struct_fields) f = SOME m ∧
      m.state_type = ty ∧ wf_core_state_variable env m
Proof
  rw[wf_core_environment_def, lookup_struct_layout_def] >>
  drule ALOOKUP_MEM >> strip_tac >>
  qpat_x_assum `EVERY _ env.struct_layouts` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then drule >> simp[wf_core_struct_layout_def] >> strip_tac >> gvs[] >>
  simp[MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
  rename1 `MEM m l.struct_fields` >> qexists_tac `m` >> simp[] >> conj_tac
  >- (irule ALOOKUP_ALL_DISTINCT_MEM >>
      simp[MAP_MAP_o, combinTheory.o_DEF, MEM_MAP] >> metis_tac[]) >>
  fs[EVERY_MEM]
QED

Theorem copy_array_storage_type[local]:
  storage_type_ok env (ArrayT e len) ⇒ storage_type_ok env e
Proof
  Cases_on `len` >> simp[storage_type_ok_def]
QED

Theorem copy_scalar_location[local]:
  is_stored_scalar_type ty ∧ valid_type_shape ty ⇒
  ∃slot off. storage_element_location env data ty i = SOME (slot,off)
Proof
  Cases_on `ty` >> simp[storage_element_location_def, storage_bytes_def, valid_type_shape_def,
    valid_int_width_def, valid_fixed_bytes_width_def, valid_fixed_point_def] >>
  rpt strip_tac >> gvs[DIV_EQ_0, X_LT_DIV] >>
  TRY (rename1 `case k of InternalFn => _ | ExternalFn => _` >> Cases_on `k` >> simp[]) >>
  decide_tac
QED

Definition copy_source_def:
  copy_source env heap loc ty v ⇔
    case loc of
      MemoryLoc => ∃p. v = ReferenceValue (MemoryReference p ty) ∧
                       core_heap_reference_ready env heap p ty
    | CalldataLoc => ∃pos n. v = ReferenceValue (CalldataReference pos n ty)
    | StorageLoc => ∃addr slot l. v = ReferenceValue (StorageReference PersistentStorage addr slot 0 ty l)
End

Definition copy_scalar_def:
  copy_scalar env ty s ⇔ scalar_has_type env ty s ∧
     ∀f. s = InternalFunctionValue (INL f) ⇒ IS_SOME (ALOOKUP env.function_ids f)
End

Definition copy_part_value_def:
  copy_part_value env heap loc ty v ⇔
    if is_stored_scalar_type ty then ∃s. v = ScalarValue s ∧ copy_scalar env ty s
    else copy_source env heap loc ty v
End

Definition copy_part_at_def:
  copy_part_at env heap src v ty i ⇔
    case src of
      ArrayT e len => ty = e ∧
        (∀p. v = ReferenceValue (MemoryReference p src) ⇒
             ∃n. FLOOKUP heap.allocations (p,src) = SOME n ∧ i < n)
    | StructT id => ∃fields f. lookup_struct env id = SOME fields ∧
                       i < LENGTH fields ∧ EL i fields = (f,ty)
    | _ => F
End

Theorem copy_source_guard[local]:
  copy_source env heap loc src v ⇒
    ¬(case v of
         ReferenceValue (MemoryReference _ rty) => rty ≠ src
       | ReferenceValue (CalldataReference _ _ rty) => rty ≠ src
       | ReferenceValue (StorageReference PersistentStorage _ _ 0 rty _) => rty ≠ src
       | _ => T)
Proof
  Cases_on `loc` >> simp[copy_source_def] >> rw[] >> simp[]
QED

Theorem copy_source_array_length[local]:
  copy_source env heap loc (ArrayT ty len) v ∧ core_heap_typed env heap st ⇒
  ∃n next. source_length (ArrayT ty len) v st = (INL n,next) ∧
    copy_state_ok env heap st next ∧
    (∀i. i < n ⇒ copy_part_at env heap (ArrayT ty len) v ty i)
Proof
  Cases_on `loc` >> simp[copy_source_def, PULL_EXISTS] >> rpt strip_tac >> gvs[] >>
  simp[source_length_def, copy_part_at_def, PULL_EXISTS]
  >~ [`memory_length _ _ st`] >- (
    drule_all core_heap_array_length >> strip_tac >> simp[] >>
    rename1 `memory_length _ p st = (n,next)` >>
    `copy_state_ok env heap st next` suffices_by (fs[] >> metis_tac[]) >>
    Cases_on `len` >> gvs[memory_length_def] >>
    `next = memory_touch p 32 st` by metis_tac[memory_load_next, SND] >>
    gvs[] >> irule copy_state_touch >> simp[]) >>
  simp[]
QED

Theorem copy_memory_shape_object[local]:
  located_object_shape MemoryLoc ty ⇒ memory_object_type ty
Proof
  Cases_on `ty` >> simp[located_object_shape_def, memory_object_type_def, byte_sequence_type_def]
QED

Theorem copy_memory_scalar_id[local]:
  word_value env ty w = INL (ScalarValue (InternalFunctionValue (INL f))) ⇒
  IS_SOME (ALOOKUP env.function_ids f)
Proof
  simp[Once word_value_def, AllCaseEqs()] >>
  Cases_on `ty` >> gvs[memory_object_type_def, word_type_def, AllCaseEqs(), stored_value_def] >>
  rpt strip_tac >> gvs[AllCaseEqs(), stored_value_def] >>
  metis_tac[scalar_of_number_function_id]
QED

Theorem copy_memory_ref_shape[local]:
  word_value env ty w = INL (ReferenceValue r) ⇒ memory_object_type ty
Proof
  simp[Once word_value_def, AllCaseEqs()]
QED

Theorem copy_memory_scalar_shape[local]:
  is_stored_scalar_type ty ⇒ ¬memory_object_type ty
Proof
  Cases_on `ty` >> simp[memory_object_type_def]
QED

Theorem copy_memory_slot[local]:
  core_heap_typed env heap st ∧ FLOOKUP heap.allocations (p,src) = SOME n ∧
  core_heap_slot_type env src n i = SOME ty ∧
  core_heap_slot_address p src i ∈ heap.initialized_words ∧
  (is_stored_scalar_type ty ∨ located_object_shape MemoryLoc ty) ⇒
  copy_result_ok env heap st (copy_part_value env heap MemoryLoc ty)
    (read_memory_word env ty (core_heap_slot_address p src i) st)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule_all core_heap_slot_read >> strip_tac >> simp[] >>
  conj_tac
  >- (`next = memory_touch (core_heap_slot_address p src i) 32 st` by
       fs[read_memory_word_def, memory_load_def, memory_read_def] >>
      gvs[] >> irule copy_state_touch >> simp[]) >>
  qpat_x_assum `read_memory_word _ _ _ _ = _` mp_tac >>
  simp[read_memory_word_def, ELIM_UNCURRY] >> strip_tac >>
  Cases_on `is_stored_scalar_type ty` >> gvs[copy_part_value_def, copy_source_def]
  >- (Cases_on `v` >> gvs[copy_scalar_def] >>
      metis_tac[copy_memory_scalar_id, copy_memory_ref_shape, copy_memory_scalar_shape]) >>
  `memory_object_type ty` by metis_tac[copy_memory_shape_object] >>
  fs[Once word_value_def] >> gvs[]
QED

Theorem copy_part_memory[local]:
  core_heap_typed env heap st ∧ copy_source env heap MemoryLoc src v ∧
  copy_part_at env heap src v ty i ∧
  (is_stored_scalar_type ty ∨ located_object_shape MemoryLoc ty) ⇒
  copy_result_ok env heap st (copy_part_value env heap MemoryLoc ty) (source_part env ty v i st)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >> gvs[copy_source_def] >>
  Cases_on `src` >> gvs[copy_part_at_def, source_part_def] >>
  rename1 `core_heap_reference_ready env heap p _` >>
  qpat_x_assum `core_heap_reference_ready _ _ _ _` mp_tac >>
  simp[core_heap_reference_ready_def, memory_allocation_type_def, byte_sequence_type_def] >>
  strip_tac >> gvs[] >>
  TRY (rename1 `lookup_struct env id = SOME fields` >>
    drule_all core_heap_lookup_allocation >> strip_tac >>
    gvs[core_heap_allocation_typed_def] >>
    `core_heap_slot_type env (StructT id) (LENGTH fields) i = SOME ty` by
      (simp[core_heap_slot_type_def, oEL_THM] >> (bossLib.gvs [])) >>
    qpat_x_assum `∀i item. _ ⇒ _ ∈ _` drule >> strip_tac >>
    `core_heap_slot_address p (StructT id) i = 32 * i + p` by (simp[core_heap_slot_address_def] >> decide_tac) >>
    pop_assum (fn th => PURE_ONCE_REWRITE_TAC[GSYM th]) >>
    irule copy_memory_slot >> simp[] >> NO_TAC) >>
  TRY (drule_all core_heap_lookup_allocation >>
       fs[core_heap_typed_def, core_heap_header_def, core_heap_allocation_typed_def] >>
       decide_tac >> NO_TAC) >>
  rename1 `FLOOKUP heap.allocations (p,ArrayT ty len) = SOME n` >>
  `core_heap_slot_type env (ArrayT ty len) n i = SOME ty` by simp[core_heap_slot_type_def] >>
  qpat_x_assum `∀i item. _ ⇒ _ ∈ _` drule >> strip_tac >>
  `core_heap_slot_address p (ArrayT ty len) i = 32 * i + memory_data (ArrayT ty len) p` by
    (Cases_on `len` >> simp[core_heap_slot_address_def, memory_data_def] >> decide_tac) >>
  pop_assum (fn th => PURE_ONCE_REWRITE_TAC[GSYM th]) >>
  irule copy_memory_slot >> simp[]
QED

Theorem copy_part_calldata[local]:
  core_heap_typed env heap st ∧ copy_source env heap CalldataLoc src v ∧
  copy_part_at env heap src v ty i ∧ abi_object_leaves_ok env fuel ty ⇒
  copy_result_ok env heap st (copy_part_value env heap CalldataLoc ty) (source_part env ty v i st)
Proof
  strip_tac >> gvs[copy_source_def] >> Cases_on `src` >> gvs[copy_part_at_def, source_part_def] >>
  qmatch_goalsub_abbrev_tac `calldata_part env st.frame.call_data ty' data head` >>
  drule calldata_part_progress >> disch_then (qspecl_then [`data`,`head`,`st.frame.call_data`] mp_tac) >>
  Cases_on `calldata_part env st.frame.call_data ty' data head` >> simp[copy_error_ok_def] >>
  simp[calldata_part_typed_def, copy_part_value_def, copy_source_def] >>
  IF_CASES_TAC >> strip_tac >> gvs[copy_scalar_def] >>
  drule abi_structural_leaf >> strip_tac >>
  rename1 `scalar_has_type env read_ty scalar` >>
  TRY (drule copy_memory_scalar_shape >> simp[] >> NO_TAC) >>
  gen_tac >> disch_then SUBST_ALL_TAC >> Cases_on `read_ty` >>
  gvs[abi_scalar_type_def, scalar_has_type_def, elementary_scalar_has_type_def, AllCaseEqs()]
QED

Theorem copy_storage_read[local]:
  core_heap_typed env heap st ∧
  (is_stored_scalar_type ty ∨ (located_object_shape StorageLoc ty ∧ off = 0)) ⇒
  copy_result_ok env heap st (copy_part_value env heap StorageLoc ty)
    (case read_storage_reference env st.world ty
        (StorageReference PersistentStorage a s off ty l) of
       ValueOk x => (INL x,st) | ValueAbrupt c => (INR c,st))
Proof
  Cases_on `is_stored_scalar_type ty` >> simp[]
  >- (strip_tac >>
      `¬located_object_shape StorageLoc ty` by
        (Cases_on `ty` >> gvs[located_object_shape_def, byte_sequence_type_def]) >>
      simp[read_storage_reference_def, copy_part_value_def, copy_source_def] >>
      Cases_on `read_storage_word env (lookup_storage s (lookup_account a st.world.accounts).storage) off ty` >>
      simp[copy_error_ok_def, copy_part_value_def, copy_scalar_def] >>
      drule read_storage_word_encodable >> simp[]) >>
  rw[read_storage_reference_def, copy_part_value_def, copy_source_def] >> metis_tac[]
QED

Theorem copy_element_offset[local]:
  storage_element_location env data ty i = SOME (s,off) ∧ ¬is_stored_scalar_type ty ⇒ off = 0
Proof
  simp[storage_scalar_bytes] >> Cases_on `storage_bytes ty` >>
  simp[storage_element_location_def, AllCaseEqs(), PULL_EXISTS]
QED

Theorem copy_part_storage[local]:
  wf_core_environment env ∧ core_heap_typed env heap st ∧ copy_source env heap StorageLoc src v ∧
  storage_type_ok env src ∧ copy_part_at env heap src v ty i ∧
  (is_stored_scalar_type ty ∨ located_object_shape MemoryLoc ty) ⇒
  copy_result_ok env heap st (copy_part_value env heap StorageLoc ty) (source_part env ty v i st)
Proof
  let
    val array_case =
      rename1 `storage_type_ok env (ArrayT ty len)` >>
      drule copy_array_storage_type >> strip_tac >>
      `∃s off. storage_element_location env
          (SND (storage_array_data st.world.accounts addr slot (ArrayT ty len))) ty i = SOME (s,off)` by
        metis_tac[storage_type_ok_element_location, IS_SOME_EXISTS, PAIR] >>
      pop_assum strip_assume_tac >> simp[] >>
      irule copy_storage_read >> simp[] >> metis_tac[copy_memory_shape_locations, copy_element_offset]
    val struct_case =
      rename1 `storage_type_ok env (StructT id)` >>
      fs[storage_type_ok_def, IS_SOME_EXISTS] >> drule_all copy_layout >> strip_tac >> gvs[] >>
      rename1 `EL i fields = (f,ty)` >>
      `MEM (f,ty) fields` by metis_tac[EL_MEM] >>
      first_x_assum drule >> strip_tac >>
      `DROP i fields = EL i fields :: DROP (i + 1) fields` by metis_tac[DROP_EL_CONS, ADD1] >>
      simp[navigate_storage_field_def] >>
      irule copy_storage_read >> simp[] >>
      gvs[wf_core_state_variable_def, storage_scalar_bytes] >>
      Cases_on `storage_bytes m.state_type` >> gvs[] >> metis_tac[copy_memory_shape_locations]
  in
    strip_tac >> gvs[copy_source_def] >> Cases_on `src` >>
    gvs[copy_part_at_def, source_part_def] >| [array_case, struct_case, array_case, struct_case]
  end
QED

Theorem copy_part_progress[local]:
  wf_core_environment env ∧ core_heap_typed env heap st ∧ copy_source env heap loc src v ∧
  copy_part_at env heap src v ty i ∧
  (is_stored_scalar_type ty ∨ located_object_shape MemoryLoc ty) ∧
  (loc = StorageLoc ⇒ storage_type_ok env src) ∧
  (loc = CalldataLoc ⇒ abi_object_leaves_ok env fuel ty) ⇒
  copy_result_ok env heap st (copy_part_value env heap loc ty) (source_part env ty v i st)
Proof
  Cases_on `loc` >> simp[] >> metis_tac[copy_part_memory, copy_part_storage, copy_part_calldata]
QED

Theorem copy_store_word[local]:
  core_heap_typed env heap st ∧ is_stored_scalar_type ty ∧ copy_scalar env ty s ⇒
  copy_result_ok env heap st (λ_. T) (store_storage_word static env addr slot off ty s st)
Proof
  strip_tac >> fs[copy_scalar_def, storage_scalar_bytes] >>
  `∃written. write_storage_word env (lookup_storage slot (lookup_account addr st.world.accounts).storage)
                 off ty s = SOME written` by
    (irule write_storage_word_scalar >> fs[IS_SOME_EXISTS] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  Cases_on `static` >> simp[store_storage_word_def, write_storage_def, copy_error_ok_def]
QED

Theorem copy_scalar_from_storage[local]:
  copy_source env heap StorageLoc obj v ∧ core_heap_typed env heap st ∧
  wf_core_environment env ∧ storage_type_ok env src ∧ storage_type_ok env dst ∧
  is_stored_scalar_type dst ∧ implicitly_convertible src dst ⇒
  copy_result_ok env heap st (λ_. T)
    (store_scalar_elements static env addr data src dst v cache word i n st)
Proof
  strip_tac >> gvs[copy_source_def] >>
  rename1 `StorageReference PersistentStorage owner slot 0 obj l` >>
  `∃result world.
      store_scalar_elements static env addr data src dst
        (ReferenceValue (StorageReference PersistentStorage owner slot 0 obj l)) cache word i n st =
        (result,st with world := world) ∧
      (result = INL () ∨ result = INR AbortCompletion ∨
       result = INR (InvalidCompletion "bad storage read"))` by
    (irule store_scalar_elements_from_storage >> simp[]) >>
  gvs[copy_error_ok_def]
QED

Theorem copy_scalar_source_guard[local]:
  loc ≠ StorageLoc ∧ copy_source env heap loc obj v ⇒
  (case v of ReferenceValue (StorageReference _ _ _ _ _ _) =>
     (r : (runtime_value + source_completion) # source_state) | _ => s) = s
Proof
  Cases_on `loc` >> simp[copy_source_def, PULL_EXISTS] >> rw[] >> simp[]
QED

Theorem copy_scalar_from_memory_calldata[local]:
  ∀n i cache word st.
    loc ≠ StorageLoc ∧ wf_core_environment env ∧ core_heap_typed env heap st ∧
    copy_source env heap loc (ArrayT src len) v ∧
    is_stored_scalar_type src ∧ valid_type_shape src ∧
    storage_type_ok env dst ∧ is_stored_scalar_type dst ∧ implicitly_convertible src dst ∧
    (loc = CalldataLoc ⇒ abi_object_leaves_ok env fuel src) ∧
    (∀k. i ≤ k ∧ k < i + n ⇒ copy_part_at env heap (ArrayT src len) v src k) ⇒
    copy_result_ok env heap st (λ_. T)
      (store_scalar_elements static env addr data src dst v cache word i n st)
Proof
  completeInduct_on `n` >> rpt gen_tac >> strip_tac >>
  Cases_on `n = 0` >- simp[Once store_scalar_elements_def] >>
  `∃s off t off' r so r' so'.
     storage_element_location env data dst i = SOME (s,off) ∧
     storage_element_location env data dst (i+1) = SOME (t,off') ∧
     storage_element_location env 0w src i = SOME (r,so) ∧
     storage_element_location env 0w src (i+1) = SOME (r',so')` by
     metis_tac[copy_scalar_location, storage_type_ok_element_location, IS_SOME_EXISTS, PAIR] >>
  pop_assum strip_assume_tac >>
  drule_all copy_scalar_source_guard >> strip_tac >>
  simp[Once store_scalar_elements_def] >>
  `copy_result_ok env heap st (copy_part_value env heap loc src) (source_part env src v i st)` by
    (irule copy_part_progress >> simp[] >> conj_tac
     >- (qexists_tac `fuel` >> simp[]) >>
     qexists_tac `ArrayT src len` >> simp[]) >>
  Cases_on `source_part env src v i st` >> rename1 `_ = (res,mid)` >> Cases_on `res` >> gvs[] >>
  gvs[copy_part_value_def, copy_scalar_def] >>
  rename1 `source_part env src v i st = (INL (ScalarValue scalar),mid)` >>
  `∃y written. eval_conversion env src dst scalar = ScalarOk y ∧
     write_storage_word env word off dst y = SOME written` by
       (irule convert_storage_scalar_writable >> simp[]) >>
  pop_assum strip_assume_tac >> simp[] >>
  `core_heap_typed env heap mid` by metis_tac[copy_state_heap] >>
  `n - 1 < n` by decide_tac >>
  `∀k. i + 1 ≤ k ∧ k < i + 1 + (n - 1) ⇒ copy_part_at env heap (ArrayT src len) v src k` by
    (rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  Cases_on `static` >> gvs[] >> IF_CASES_TAC >> simp[copy_error_ok_def] >>
  qmatch_goalsub_abbrev_tac `store_scalar_elements _ _ _ _ _ _ _ _ _ (i + 1) (n - 1) advanced` >>
  irule copy_result_after >> qexists_tac `advanced` >> simp[Abbr `advanced`] >>
  qpat_x_assum `∀m. m < n ⇒ _` irule >> simp[]
QED

Theorem copy_bytes_replace[local]:
  copy_state_ok env heap st mid ⇒
  copy_result_ok env heap st (λ_. T)
    (case replace_storage_bytes mid.world.accounts addr slot bs F of
       INL accounts => (INL (),mid with world := mid.world with accounts := accounts)
     | INR c => (INR c,mid))
Proof
  strip_tac >> Cases_on `replace_storage_bytes mid.world.accounts addr slot bs F` >> simp[] >>
  drule replace_storage_bytes_progress >> strip_tac >> simp[copy_error_ok_def]
QED

Theorem copy_bytes_scalar[local]:
  core_heap_typed env heap st ⇒
  copy_result_ok env heap st (λ_. T)
    (copy_bytes_to_storage addr slot (ScalarValue (BytesValue bs)) from_calldata static st)
Proof
  strip_tac >> simp[copy_bytes_to_storage_def, LET_THM] >>
  IF_CASES_TAC >> simp[copy_error_ok_def] >>
  Cases_on `storage_byte_length st.world.accounts addr slot` >> simp[]
  >- (IF_CASES_TAC >> simp[copy_error_ok_def] >>
      irule copy_bytes_replace >> irule copy_state_scratch >> simp[]) >>
  drule storage_byte_length_panic >> simp[copy_error_ok_def]
QED

Theorem copy_memory_byte_header[local]:
  core_heap_typed env heap st ∧ byte_sequence_type ty ∧ core_heap_reference_ready env heap p ty ⇒
  copy_state_ok env heap st (SND (memory_load p st)) ∧
  (p = 96 ∧ FST (memory_load p st) = 0 ∨
   st.band.base + st.band.reserve ≤ p ∧ p + 32 < 2 ** 256)
Proof
  strip_tac >> `core_heap_header st` by fs[core_heap_typed_def] >>
  Cases_on `p = 96`
  >- (gvs[core_heap_header_def, memory_load_next] >> irule copy_state_touch >>
      simp[] >> irule memory_touch_outside_band >> simp[]) >>
  `∃n. FLOOKUP heap.allocations (p,BytesT) = SOME n` by
    (fs[core_heap_reference_ready_def, memory_allocation_type_def] >> gvs[]) >>
  drule_all core_heap_lookup_allocation >> strip_tac >>
  `st.band.base + st.band.reserve ≤ p ∧ p + 32 < 2 ** 256` by
    (fs[core_heap_allocation_typed_def, core_heap_header_def, core_heap_extent_def,
        byte_sequence_type_def] >> decide_tac) >>
  simp[memory_load_next] >> irule copy_state_touch >> simp[] >>
  irule memory_touch_outside_band >> simp[] >> (bossLib.gvs [])
QED

Theorem copy_bytes_memory[local]:
  core_heap_typed env heap st ∧ byte_sequence_type ty ∧ core_heap_reference_ready env heap p ty ⇒
  copy_result_ok env heap st (λ_. T)
    (copy_bytes_to_storage addr slot (ReferenceValue (MemoryReference p ty)) F static st)
Proof
  strip_tac >> drule_all copy_memory_byte_header >> strip_tac >>
  Cases_on `memory_load p st` >> rename1 `memory_load p st = (n,mid)` >> gvs[] >>
  simp[copy_bytes_to_storage_def, LET_THM] >> TRY IF_CASES_TAC >> simp[copy_error_ok_def] >>
  Cases_on `storage_byte_length mid.world.accounts addr slot` >> simp[] >>
  TRY (drule storage_byte_length_panic >> simp[copy_error_ok_def] >> NO_TAC) >>
  IF_CASES_TAC >> simp[copy_error_ok_def] >>
  qmatch_goalsub_abbrev_tac `scratch_write w mid` >>
  `copy_state_ok env heap mid (scratch_write w mid)` by
    (irule copy_state_scratch >> metis_tac[copy_state_heap]) >>
  qabbrev_tac `scratched = scratch_write w mid` >> gvs[] >>
  simp[memory_read_def] >> irule copy_bytes_replace >>
  `copy_state_ok env heap st scratched` by
    (irule copy_state_trans >> qexists_tac `mid` >> simp[]) >>
  irule copy_state_trans >> qexists_tac `scratched` >> simp[] >>
  qmatch_goalsub_abbrev_tac `memory_touch read_at read_count scratched` >>
  `(memory_touch read_at read_count scratched).band = scratched.band` by
    (irule memory_touch_outside_band >> fs[copy_state_ok_def, Abbr `read_at`, Abbr `read_count`] >> decide_tac) >>
  irule copy_state_touch >> fs[copy_state_ok_def]
QED

Theorem copy_bytes_progress[local]:
  core_heap_typed env heap st ∧ byte_sequence_type src ∧ byte_sequence_type dst ∧
  copy_source env heap loc src v ⇒
  copy_result_ok env heap st (λ_. T)
    (copy_byte_contents_mode static v (StorageReference PersistentStorage addr slot 0 dst layout) st)
Proof
  Cases_on `loc` >> simp[copy_source_def, PULL_EXISTS] >> rpt strip_tac >> gvs[] >>
  simp[copy_byte_contents_mode_def, byte_contents_def, LET_THM,
       copy_bytes_scalar, copy_bytes_memory] >>
  IF_CASES_TAC >> simp[] >>
  qmatch_goalsub_abbrev_tac `copy_storage_bytes accts input_ref output_ref static` >>
  Cases_on `copy_storage_bytes accts input_ref output_ref static` >> simp[]
  >- simp[copy_state_scratch_world] >>
  gvs[Abbr `input_ref`, Abbr `output_ref`, Abbr `accts`] >>
  drule_all copy_storage_bytes_progress >> strip_tac >> simp[copy_error_ok_def]
QED

Definition copy_element_pair_def:
  copy_element_pair loc e e' ⇔
    (is_stored_scalar_type e ∧ valid_type_shape e ∧
     is_stored_scalar_type e' ∧ valid_type_shape e' ∧ implicitly_convertible e e') ∨
    copy_convertible (loc,e) (StorageLoc,e')
End

Theorem copy_convertible_cases[local]:
  copy_convertible (loc,src) (StorageLoc,dst) ⇒
  (byte_sequence_type src ∧ dst = src) ∨
  (∃e len e' len'. src = ArrayT e len ∧ dst = ArrayT e' len' ∧ valid_array_length len ∧
    copy_element_pair loc e e') ∨
  ∃id. src = StructT id ∧ dst = src
Proof
  Cases_on `src` >> Cases_on `dst` >>
  simp[Once copy_convertible_def, byte_sequence_type_def, copy_element_pair_def]
QED

Theorem copy_convertible_source_shape:
  ∀src dst. copy_convertible (loc,src) (StorageLoc,dst) ⇒
    located_object_shape MemoryLoc src ∧ ¬is_stored_scalar_type src
Proof
  Induct >> rpt gen_tac >> disch_then (strip_assume_tac o MATCH_MP copy_convertible_cases) >>
  gvs[located_object_shape_def, byte_sequence_type_def, copy_element_pair_def] >> metis_tac[]
QED

Theorem copy_abi_array[local]:
  abi_object_leaves_ok env fuel (ArrayT ty len) ⇒ abi_object_leaves_ok env fuel ty
Proof
  simp[Once abi_object_leaves_ok_def]
QED

Theorem copy_abi_members[local]:
  ∀tys. abi_object_fields_ok env fuel tys ⇒ EVERY (abi_object_leaves_ok env fuel) tys
Proof
  Induct >> simp[Once abi_object_leaves_ok_def]
QED

Theorem copy_abi_struct[local]:
  abi_object_leaves_ok env fuel (StructT id) ∧ lookup_struct env id = SOME fields ⇒
  EVERY (abi_object_leaves_ok env fuel) (MAP SND fields)
Proof
  simp[Once abi_object_leaves_ok_def] >> strip_tac >> gvs[] >>
  drule copy_abi_members >> simp[EVERY_MEM] >> strip_tac >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >> metis_tac[cj 1 abi_object_leaves_mono, SUB_LESS_EQ]
QED

Definition copy_context_def:
  copy_context env ids ⇔ wf_core_environment env ∧
    ∀id. id ∈ ids ⇒ copy_struct_checked env ids id
End

Definition copy_type_pair_def:
  copy_type_pair env ids loc src dst ⇔
    (∀id. copy_struct_id src = SOME id ⇒ id ∈ ids) ∧
    (loc = StorageLoc ⇒ storage_type_ok env src) ∧
    (loc = CalldataLoc ⇒ abi_object_leaves_ok env (LENGTH env.type_declarations) src) ∧
    storage_type_ok env dst ∧ copy_convertible (loc,src) (StorageLoc,dst)
End

Definition copy_array_range_def:
  copy_array_range env heap src v ty i n ⇔
    ∀k. i ≤ k ∧ k < i + n ⇒ copy_part_at env heap src v ty k
End

Theorem copy_array_range_step[local]:
  n ≠ 0 ∧ copy_array_range env heap src v ty i n ⇒
  copy_part_at env heap src v ty i ∧ copy_array_range env heap src v ty (i + 1) (n - 1)
Proof
  rw[copy_array_range_def] >> first_x_assum irule >> decide_tac
QED

Definition copy_field_range_def:
  copy_field_range env heap sid v j fields ⇔
    ∀k. k < LENGTH fields ⇒ copy_part_at env heap (StructT sid) v (SND (EL k fields)) (j + k)
End

Theorem copy_field_range_step[local]:
  copy_field_range env heap sid v j ((f,ty)::fields) ⇒
  copy_part_at env heap (StructT sid) v ty j ∧
  copy_field_range env heap sid v (j + 1) fields
Proof
  rw[copy_field_range_def]
  >- (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  first_x_assum (qspec_then `SUC k` mp_tac) >> simp[] >>
  `j + SUC k = j + 1 + k` by decide_tac >> simp[]
QED

Definition copy_field_ok_def:
  copy_field_ok env ids loc field_layout (f,ty) ⇔
    copy_item ids ty ∧ (loc = CalldataLoc ⇒ abi_object_leaves_ok env (LENGTH env.type_declarations) ty) ∧
    ∃m. ALOOKUP (MAP (λm. (m.state_id,m)) field_layout) f = SOME m ∧
        m.state_type = ty ∧ wf_core_state_variable env m
End

Theorem copy_field_setup[local]:
  copy_context env ids ∧ sid ∈ ids ∧
  lookup_struct_layout env sid = SOME l ∧ lookup_struct env sid = SOME fields ∧
  (loc = CalldataLoc ⇒ abi_object_leaves_ok env (LENGTH env.type_declarations) (StructT sid)) ⇒
  EVERY (copy_field_ok env ids loc l.struct_fields) fields ∧
  copy_field_range env heap sid v 0 fields
Proof
  simp[copy_context_def] >> strip_tac >> drule_all copy_layout >> strip_tac >> gvs[] >>
  `copy_struct_checked env ids sid` by simp[] >>
  fs[copy_struct_checked_def] >> gvs[] >>
  conj_tac
  >- (`loc = CalldataLoc ⇒ EVERY (abi_object_leaves_ok env (LENGTH env.type_declarations)) (MAP SND fields)`
        by metis_tac[copy_abi_struct] >>
      gvs[copy_field_ok_def, EVERY_MEM, MEM_MAP, PULL_EXISTS, FORALL_PROD] >> metis_tac[SND]) >>
  rw[copy_field_range_def, copy_part_at_def] >>
  Cases_on `EL k fields` >> simp[]
QED

Theorem copy_field_case[local]:
  located_object_shape MemoryLoc ty ⇒ (case ty of MappingT _ _ => x | _ => y) = y
Proof
  Cases_on `ty` >> simp[located_object_shape_def, byte_sequence_type_def]
QED

Theorem copy_convertible_destination_shape[local]:
  copy_convertible (loc,src) (StorageLoc,dst) ⇒ ¬is_stored_scalar_type dst
Proof
  strip_tac >> drule copy_convertible_cases >> strip_tac >> gvs[byte_sequence_type_def]
QED

Theorem copy_scalar_elements_progress[local]:
  wf_core_environment env ∧ core_heap_typed env heap st ∧
  copy_source env heap loc (ArrayT src len) v ∧
  is_stored_scalar_type src ∧ valid_type_shape src ∧
  storage_type_ok env dst ∧ is_stored_scalar_type dst ∧ implicitly_convertible src dst ∧
  (loc = StorageLoc ⇒ storage_type_ok env src) ∧
  (loc = CalldataLoc ⇒ abi_object_leaves_ok env (LENGTH env.type_declarations) src) ∧
  copy_array_range env heap (ArrayT src len) v src i n ⇒
  copy_result_ok env heap st (λ_. T)
    (store_scalar_elements static env addr data src dst v cache word i n st)
Proof
  strip_tac >> Cases_on `loc` >> gvs[copy_array_range_def]
  >- (irule copy_scalar_from_storage >> simp[] >> qexists_tac `ArrayT src len` >> simp[])
  >> irule copy_scalar_from_memory_calldata >> simp[] >>
  qexistsl_tac [`LENGTH env.type_declarations`,`len`]
  >- (qexists_tac `MemoryLoc` >> simp[])
  >> qexists_tac `CalldataLoc` >> simp[]
QED

Theorem copy_shrink_error[local]:
  wf_core_environment env ∧ storage_type_ok env ty ∧
  shrink_storage_array_checked static env fuel accts addr data ty old n = INR (c,w) ⇒ copy_error_ok c
Proof
  strip_tac >>
  `storage_clear_result_ok (shrink_storage_array_checked static env fuel accts addr data ty old n)` by
    (irule (cj 4 storage_clear_progress) >> simp[]) >>
  gvs[storage_clear_result_ok_def] >> simp[copy_error_ok_def]
QED

Theorem copy_recursive_progress[local]:
  (∀static env fuel addr slot layout src dst v st.
    ∀heap ids loc. copy_context env ids ∧ core_heap_typed env heap st ∧
      copy_source env heap loc src v ∧ copy_type_pair env ids loc src dst ⇒
      copy_result_ok env heap st (λ_. T)
        (store_storage_value static env fuel addr slot layout src dst v st)) ∧
  (∀static env fuel addr data layout src dst v i n st.
    ∀heap ids loc len. copy_context env ids ∧ core_heap_typed env heap st ∧
      copy_source env heap loc (ArrayT src len) v ∧
      (loc = StorageLoc ⇒ storage_type_ok env (ArrayT src len)) ∧
      copy_type_pair env ids loc src dst ∧ copy_array_range env heap (ArrayT src len) v src i n ⇒
      copy_result_ok env heap st (λ_. T)
        (store_storage_elements static env fuel addr data layout src dst v i n st)) ∧
  (∀static env fuel addr slot layout field_layout fields v j st.
    ∀heap ids loc sid. copy_context env ids ∧ core_heap_typed env heap st ∧
      copy_source env heap loc (StructT sid) v ∧ (loc = StorageLoc ⇒ storage_type_ok env (StructT sid)) ∧
      EVERY (copy_field_ok env ids loc field_layout) fields ∧ copy_field_range env heap sid v j fields ⇒
      copy_result_ok env heap st (λ_. T)
        (store_storage_fields static env fuel addr slot layout field_layout fields v j st))
Proof
  ho_match_mp_tac store_storage_value_ind >> rpt conj_tac
  >- suspend "value"
  >- suspend "elements"
  >- simp[Once store_storage_value_def]
  >- suspend "fields"
QED

Resume copy_recursive_progress[value]:
  rpt strip_tac >> simp[Once store_storage_value_def] >>
  Cases_on `same_storage v addr slot` >> simp[] >>
  drule copy_source_guard >> simp[] >> strip_tac >>
  qpat_assum `copy_type_pair _ _ _ _ _` (strip_assume_tac o REWRITE_RULE[copy_type_pair_def]) >>
  drule copy_convertible_cases >> strip_tac >> gvs[]
  >- (irule copy_bytes_progress >> metis_tac[])
  >- suspend "array" >>
  `id ∈ ids` by fs[copy_struct_id_def] >>
  `∃l. lookup_struct_layout env id = SOME l` by fs[storage_type_ok_def, IS_SOME_EXISTS] >>
  pop_assum strip_assume_tac >>
  `∃fields. lookup_struct env id = SOME fields` by metis_tac[copy_layout, copy_context_def] >>
  pop_assum strip_assume_tac >> simp[byte_sequence_type_def] >>
  Cases_on `fuel = 0` >> simp[copy_error_ok_def] >>
  `EVERY (copy_field_ok env ids loc l.struct_fields) fields ∧
   copy_field_range env heap id v 0 fields` by (irule copy_field_setup >> simp[]) >>
  qpat_x_assum `∀fields l. _` (qspecl_then [`fields`,`l`] mp_tac) >>
  simp[byte_sequence_type_def] >>
  disch_then (qspecl_then [`heap`,`ids`,`loc`,`id`] mp_tac) >> simp[]
QED

Resume copy_recursive_progress[array]:
  `wf_core_environment env` by fs[copy_context_def] >>
  `storage_type_ok env e'` by metis_tac[copy_array_storage_type] >>
  drule_all copy_source_array_length >> strip_tac >>
  rename1 `source_length (ArrayT e len) v st = (INL n,mid)` >>
  simp[byte_sequence_type_def] >>
  qmatch_goalsub_abbrev_tac `if too_long then (INR (PanicCompletion 65),mid) else _` >>
  Cases_on `too_long` >- simp[copy_error_ok_def] >> simp[] >>
  Cases_on `storage_array_data mid.world.accounts addr slot (ArrayT e' len')` >>
  rename1 `storage_array_data _ _ _ _ = (old_length,data)` >> gvs[] >>
  Cases_on `static ∧ len' = NONE` >- simp[copy_error_ok_def] >> simp[] >>
  qmatch_goalsub_abbrev_tac `shrink_storage_array_checked static env fuel prior addr data e' old_length n` >>
  Cases_on `shrink_storage_array_checked static env fuel prior addr data e' old_length n` >> simp[]
  >~ [`shrink_storage_array_checked _ _ _ _ _ _ _ _ _ = INR err`] >- (
    rename1 `shrink_storage_array_checked _ _ _ _ _ _ _ _ _ = INR err` >>
    PairCases_on `err` >> simp[] >> drule_all copy_shrink_error >> simp[]) >>
  rename1 `shrink_storage_array_checked _ _ _ _ _ _ _ _ _ = INL cleared` >>
  PairCases_on `cleared` >> simp[] >>
  qmatch_goalsub_abbrev_tac `scratch_write w (mid with world := mid.world with accounts := cleared0)` >>
  qabbrev_tac `ready = scratch_write w (mid with world := mid.world with accounts := cleared0)` >>
  `core_heap_typed env heap mid` by metis_tac[copy_state_heap] >>
  `copy_state_ok env heap mid ready` by simp[Abbr `ready`, copy_state_scratch_world] >>
  `core_heap_typed env heap ready` by metis_tac[copy_state_heap] >>
  `copy_state_ok env heap st ready` by
    (irule copy_state_trans >> qexists_tac `mid` >> simp[]) >>
  `loc = StorageLoc ⇒ storage_type_ok env e` by metis_tac[copy_array_storage_type] >>
  `loc = CalldataLoc ⇒ abi_object_leaves_ok env (LENGTH env.type_declarations) e` by metis_tac[copy_abi_array] >>
  `copy_array_range env heap (ArrayT e len) v e 0 n` by simp[copy_array_range_def] >>
  Cases_on `is_stored_scalar_type e'` >> gvs[]
  >- (irule copy_result_after >> qexists_tac `ready` >> simp[] >>
      `is_stored_scalar_type e ∧ valid_type_shape e ∧ implicitly_convertible e e'` by
        (fs[copy_element_pair_def] >> metis_tac[copy_convertible_destination_shape]) >>
      irule copy_scalar_elements_progress >> simp[] >> qexistsl_tac [`len`,`loc`] >> simp[]) >>
  `copy_type_pair env ids loc e e'` by (fs[copy_type_pair_def, copy_element_pair_def] >> (simp[copy_struct_id_def])) >>
  irule copy_result_after >> qexists_tac `ready` >> simp[] >>
  qpat_x_assum `¬byte_sequence_type _ ⇒ _` mp_tac >> simp[byte_sequence_type_def] >>
  disch_then (qspecl_then [`heap`,`ids`,`loc`,`len`] mp_tac) >> simp[]
QED

Resume copy_recursive_progress[elements]:
  rpt strip_tac >> Cases_on `n = 0` >- simp[Once store_storage_value_def] >>
  drule_all copy_array_range_step >> strip_tac >>
  `located_object_shape MemoryLoc src ∧ ¬is_stored_scalar_type src` by
    (fs[copy_type_pair_def] >> metis_tac[copy_convertible_source_shape]) >>
  `∃slot off. storage_element_location env data dst i = SOME (slot,off)` by
    (fs[copy_type_pair_def] >> metis_tac[storage_type_ok_element_location, IS_SOME_EXISTS, PAIR]) >>
  pop_assum strip_assume_tac >>
  `copy_result_ok env heap st (copy_part_value env heap loc src) (source_part env src v i st)` by
    (irule copy_part_progress >> fs[copy_context_def, copy_type_pair_def] >> conj_tac
     >- (qexists_tac `LENGTH env.type_declarations` >> simp[]) >>
     qexists_tac `ArrayT src len` >> simp[]) >>
  simp[Once store_storage_value_def] >>
  Cases_on `source_part env src v i st` >> rename1 `_ = (res,mid)` >> Cases_on `res` >>
  gvs[copy_part_value_def] >>
  irule copy_result_after >> qexists_tac `mid` >> simp[] >>
  `core_heap_typed env heap mid` by metis_tac[copy_state_heap] >>
  `copy_result_ok env heap mid (λ_. T)
     (store_storage_value static env fuel addr slot layout src dst x mid)` by
    (qpat_x_assum `∀heap ids loc. _` (qspecl_then [`heap`,`ids`,`loc`] mp_tac) >> simp[]) >>
  Cases_on `store_storage_value static env fuel addr slot layout src dst x mid` >>
  rename1 `_ = (res,out)` >> Cases_on `res` >> gvs[] >>
  `core_heap_typed env heap out` by metis_tac[copy_state_heap] >>
  irule copy_result_after >> qexists_tac `out` >> simp[] >>
  qpat_x_assum `∀heap ids loc len. _` (qspecl_then [`heap`,`ids`,`loc`,`len`] mp_tac) >> simp[]
QED

Resume copy_recursive_progress[fields]:
  rpt strip_tac >> drule copy_field_range_step >> strip_tac >>
  qpat_x_assum `EVERY _ (_::_)` (strip_assume_tac o REWRITE_RULE [EVERY_DEF, copy_field_ok_def]) >>
  `storage_type_ok env src` by (fs[wf_core_state_variable_def] >> (metisTools.METIS_TAC [])) >>
  qpat_x_assum `_.state_type = src` kall_tac >>
  `wf_core_environment env` by fs[copy_context_def] >>
  `is_stored_scalar_type src ∨ located_object_shape MemoryLoc src` by
    (qpat_x_assum `copy_item ids src` mp_tac >> simp[copy_item_def]) >>
  `copy_result_ok env heap st (copy_part_value env heap loc src) (source_part env src v j st)` by
    (irule copy_part_progress >> simp[] >>
     conj_tac >- (qexists_tac `LENGTH env.type_declarations` >> simp[]) >>
     (metisTools.METIS_TAC [])) >>
  simp[Once store_storage_value_def, LET_THM] >>
  Cases_on `source_part env src v j st` >> rename1 `_ = (res,mid)` >> Cases_on `res` >> gvs[] >>
  qmatch_goalsub_abbrev_tac `case child_result of
      (INL u,step_state) => store_storage_fields static env fuel addr slot layout field_layout fields v (j + 1) step_state
    | (INR c,step_state) => (INR c,step_state)` >>
  `core_heap_typed env heap mid` by metis_tac[copy_state_heap] >>
  `copy_result_ok env heap mid (λ_. T) child_result` by
    (Cases_on `is_stored_scalar_type src` >> gvs[] >>
     TRY (qpat_assum `is_stored_scalar_type src` (K ALL_TAC) >>
          gvs[Abbr `child_result`, copy_part_value_def] >> irule copy_store_word >> simp[] >> NO_TAC) >>
     `located_object_shape MemoryLoc src` by fs[] >>
     `copy_type_pair env ids loc src src` by fs[copy_type_pair_def, copy_item_def, copy_reflexive_shape] >>
     gvs[Abbr `child_result`, copy_part_value_def, copy_field_case] >>
     Cases_on `src` >> gvs[located_object_shape_def, byte_sequence_type_def] >>
     qpat_x_assum `∀heap ids loc. _` (qspecl_then [`heap`,`ids`,`loc`] mp_tac) >> simp[]) >>
  PairCases_on `child_result` >> Cases_on `child_result0` >> gvs[] >>
  `copy_state_ok env heap st child_result1` by
    (irule copy_state_trans >> qexists_tac `mid` >> simp[]) >>
  `core_heap_typed env heap child_result1` by metis_tac[copy_state_heap] >>
  irule copy_result_after >> qexists_tac `child_result1` >> simp[] >>
  qpat_x_assum `∀heap ids loc sid. _` (qspecl_then [`heap`,`ids`,`loc`,`sid`] mp_tac) >> simp[]
QED

Finalise copy_recursive_progress[local]

Theorem copy_typed_reference[local]:
  value_has_type env (SingleType (LocatedT loc ty)) (ReferenceValue ref) ∧
  core_ready_reference env heap self ref ⇒
  copy_source env heap loc ty (ReferenceValue ref) ∧
  (loc = StorageLoc ⇒ storage_type_ok env ty) ∧
  (loc = CalldataLoc ⇒ abi_object_leaves_ok env (LENGTH env.type_declarations) ty)
Proof
  Cases_on `ref` >> Cases_on `loc` >>
  simp[value_has_type_def, core_ready_reference_def, copy_source_def,
       located_type_ok_def, located_layout_ok_def] >>
  TRY (rename1 `StorageReference backend _ _ off _ _` >>
       Cases_on `backend` >> Cases_on `off` >>
       simp[value_has_type_def, located_type_ok_def, located_layout_ok_def]) >>
  rw[] >> gvs[located_object_shape_def, byte_sequence_type_def]
QED

Theorem store_storage_value_progress:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  core_heap_typed env heap st ∧
  value_has_type env (SingleType (LocatedT loc src)) (ReferenceValue ref) ∧
  core_ready_reference env heap st.frame.self_address ref ∧
  memory_type_ok env (LENGTH env.type_declarations) [] src ∧
  storage_type_ok env dst ∧ copy_convertible (loc,src) (StorageLoc,dst) ⇒
  case store_storage_value static env fuel addr slot layout src dst (ReferenceValue ref) st of
    (INL (),next) =>
      core_heap_typed env heap next ∧ memory_preserves_heap_prefix st next ∧
      FST (memory_load 64 next) = FST (memory_load 64 st) ∧
      next.band = st.band ∧ next.frame = st.frame ∧ next.scopes = st.scopes ∧
      next.targets = st.targets ∧ next.immutables = st.immutables
  | (INR (InvalidCompletion reason),_) => reason = "bad storage read"
  | (INR AbortCompletion,_) => T
  | (INR (PanicCompletion _),_) => T
  | (INR (RevertCompletion _),_) => T
  | (INR FuelExhausted,_) => T
  | _ => F
Proof
  strip_tac >> drule_all copy_typed_reference >> strip_tac >>
  drule (cj 1 copy_struct_collect) >> simp[] >> strip_tac >>
  `copy_context env ids` by simp[copy_context_def] >>
  `copy_type_pair env ids loc src dst` by simp[copy_type_pair_def] >>
  qabbrev_tac `r = store_storage_value static env fuel addr slot layout src dst (ReferenceValue ref) st` >>
  `copy_result_ok env heap st (λ_. T) r` by
    (simp[Abbr `r`] >> irule (cj 1 copy_recursive_progress) >>
     simp[] >> qexistsl_tac [`ids`,`loc`] >> simp[]) >>
  PairCases_on `r` >> Cases_on `r0` >> gvs[copy_state_ok_def] >>
  Cases_on `y` >> gvs[copy_error_ok_def]
QED

Theorem copy_item_destination[local]:
  ∀src dst. copy_convertible (loc,src) (StorageLoc,dst) ∧
    (∀id. copy_struct_id src = SOME id ⇒ id ∈ ids) ⇒ copy_item ids dst
Proof
  Induct >> rpt gen_tac >> strip_tac >> drule copy_convertible_cases >>
  rpt strip_tac >> gvs[copy_item_def, copy_struct_id_def, copy_element_pair_def,
     located_object_shape_def, byte_sequence_type_def] >>
  qpat_assum `copy_convertible (loc,ArrayT _ _) _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [Once copy_convertible_def]) >>
  simp[]
  >- (Cases_on `e'` >> gvs[copy_struct_id_def, is_stored_scalar_type_def]) >>
  first_x_assum drule >> simp[] >> metis_tac[copy_convertible_destination_shape]
QED

Theorem copy_contains_destination[local]:
  ∀src dst. copy_convertible (loc,src) (StorageLoc,dst) ∧
    sol_type_size src ≤ sol_type_size needle ∧ type_contains env n needle src ⇒
    type_contains env n needle dst
Proof
  Induct >> rpt gen_tac >> strip_tac >> drule copy_convertible_cases >>
  rpt strip_tac >> gvs[byte_sequence_type_def, type_reachable_def, copy_element_pair_def] >>
  rename1 `copy_convertible (loc,ArrayT element len) (StorageLoc,ArrayT other len')` >>
  `element ≠ needle ∧ sol_type_size element ≤ sol_type_size needle` by
    (conj_tac >- (strip_tac >> gvs[sol_type_size_def] >> decide_tac) >>
     fs[sol_type_size_def] >> decide_tac) >>
  gvs[]
  >- (Cases_on `element` >> gvs[is_stored_scalar_type_def, type_reachable_def]) >>
  metis_tac[]
QED

Theorem copy_contains_aggregate[local]:
  copy_item ids ty ∧ type_contains env fuel needle ty ⇒
    (∃element len. ty = ArrayT element len) ∨ (∃id. ty = StructT id)
Proof
  Cases_on `ty` >>
  simp[copy_item_def, type_reachable_def, located_object_shape_def,
       is_stored_scalar_type_def, byte_sequence_type_def]
QED

Theorem copy_contains_progress[local]:
  (∀env fuel accounts addr needle ty slot vslot scratch ids.
    copy_context env ids ∧ copy_item ids ty ∧ storage_type_ok env ty ∧
    type_contains env (LENGTH env.type_declarations) needle needle ∧
    type_contains env (LENGTH env.type_declarations) needle ty ⇒
    case FST (storage_contains env fuel accounts addr needle ty slot vslot scratch) of
      INL _ => T | INR c => c = FuelExhausted) ∧
  (∀env fuel accounts addr needle ty data slots vslot n scratch ids.
    copy_context env ids ∧ copy_item ids ty ∧ storage_type_ok env ty ∧
    type_contains env (LENGTH env.type_declarations) needle needle ∧
    type_contains env (LENGTH env.type_declarations) needle ty ⇒
    case FST (storage_contains_elements env fuel accounts addr needle ty data slots vslot n scratch) of
      INL _ => T | INR c => c = FuelExhausted) ∧
  (∀env fuel accounts addr needle slot layout fields vslot scratch ids.
    copy_context env ids ∧ type_contains env (LENGTH env.type_declarations) needle needle ∧
    EVERY (copy_item ids o SND) fields ∧
    EVERY (λ(f,ty). storage_type_ok env ty ∧
      IS_SOME (ALOOKUP (MAP (λv. (v.state_id,v)) layout) f)) fields ⇒
    case FST (storage_contains_fields env fuel accounts addr needle slot layout fields vslot scratch) of
      INL _ => T | INR c => c = FuelExhausted)
Proof
  ho_match_mp_tac storage_contains_ind >> rpt conj_tac
  >- suspend "value"
  >- suspend "elements"
  >- simp[storage_contains_def]
  >- suspend "fields"
QED

Resume copy_contains_progress[value]:
  rpt strip_tac >> drule_all copy_contains_aggregate >> strip_tac >> gvs[]
  >- suspend "array"
  >- suspend "struct"
QED

Resume copy_contains_progress[array]:
  rename1 `storage_type_ok env (ArrayT element len)` >>
  simp[Once storage_contains_def, LET_THM] >>
  `storage_type_ok env element` by metis_tac[copy_array_storage_type] >>
  `IS_SOME (fixed_storage_slots env element)` by
    (Cases_on `element`
     >~ [`fixed_storage_slots _ (ArrayT _ _)`] >-
       (rename1 `ArrayT e length` >> Cases_on `length` >> fs[storage_type_ok_def] >>
        simp[Once fixed_storage_slots_def]) >>
     fs[storage_type_ok_def, Once fixed_storage_slots_def, storage_bytes_def,
        elementary_storage_type_ok_def, AllCaseEqs(), optionTheory.IS_SOME_MAP] >>
     Cases_on `f` >> fs[]) >>
  Cases_on `fixed_storage_slots env element` >> gvs[ELIM_UNCURRY] >>
  IF_CASES_TAC >> simp[] >>
  first_x_assum irule >> simp[PAIR, MULT_COMM] >> conj_tac
  >- (qexists_tac `ids` >> fs[copy_item_def, copy_struct_id_def, located_object_shape_def]) >>
  fs[copy_item_def, copy_struct_id_def, located_object_shape_def] >>
  metis_tac[type_reachable_def]
QED

Resume copy_contains_progress[struct]:
  rename1 `storage_type_ok env (StructT id)` >>
  `wf_core_environment env ∧ copy_struct_checked env ids id` by
    fs[copy_item_def, copy_struct_id_def, copy_context_def] >>
  fs[storage_type_ok_def, IS_SOME_EXISTS] >> drule_all copy_layout >> strip_tac >>
  fs[copy_struct_checked_def] >> gvs[] >>
  simp[Once storage_contains_def] >> IF_CASES_TAC >> simp[] >>
  IF_CASES_TAC >> simp[] >> first_x_assum irule >>
  fs[DE_MORGAN_THM, EVERY_MEM, FORALL_PROD, EVERY_MAP, combinTheory.o_DEF, wf_core_state_variable_def] >>
  conj_tac >- metis_tac[] >> qexists_tac `ids` >> metis_tac[]
QED

Resume copy_contains_progress[elements]:
  rpt strip_tac >> simp[Once storage_contains_def] >>
  IF_CASES_TAC >> simp[] >> IF_CASES_TAC >> simp[] >>
  qabbrev_tac `contained = storage_contains env fuel accounts addr needle ty data vslot scratch` >>
  `case FST contained of INL _ => T | INR c => c = FuelExhausted` by
    (simp[Abbr `contained`] >> first_x_assum irule >> simp[] >> qexists_tac `ids` >> simp[]) >>
  PairCases_on `contained` >> Cases_on `contained0` >> gvs[] >>
  Cases_on `x` >> gvs[] >> first_x_assum irule >>
  qexists_tac `ids` >> simp[]
QED

Resume copy_contains_progress[fields]:
  rpt strip_tac >>
  simp[Once storage_contains_def] >> IF_CASES_TAC >> gvs[]
  >- (first_x_assum irule >> qexists_tac `ids` >> simp[]) >>
  Cases_on `ALOOKUP (MAP (λv. (v.state_id,v)) layout) f` >> gvs[] >>
  rename1 `ALOOKUP _ f = SOME member` >>
  qabbrev_tac `contained = storage_contains env fuel accounts addr needle ty
                              (slot + member.state_slot) vslot scratch` >>
  `case FST contained of INL _ => T | INR c => c = FuelExhausted` by
    (simp[Abbr `contained`] >> first_x_assum irule >> simp[] >> qexists_tac `ids` >> simp[]) >>
  PairCases_on `contained` >> Cases_on `contained0` >> gvs[] >>
  rename1 `INL matching` >> Cases_on `matching` >> gvs[] >> first_x_assum irule >>
  qexists_tac `ids` >> simp[]
QED

Finalise copy_contains_progress[local]

Theorem copy_overlap_progress[local]:
  wf_core_environment env ∧ memory_type_ok env (LENGTH env.type_declarations) [] src ∧
  storage_type_ok env dst ∧ copy_convertible (loc,src) (StorageLoc,dst) ⇒
  case FST (storage_copy_overlap env fuel accounts guarded addr slot src dst v) of
    INL _ => T | INR c => c = FuelExhausted
Proof
  strip_tac >>
  Cases_on `v` >> simp[storage_copy_overlap_def] >>
  Cases_on `r` >> simp[storage_copy_overlap_def] >>
  rename1 `case backend of PersistentStorage => _ | TransientStorage => _` >>
  Cases_on `backend` >> simp[] >> rename1 `case offset of 0 => _ | SUC _ => _` >>
  Cases_on `offset` >> simp[storage_copy_overlap_def] >>
  IF_CASES_TAC >> gvs[] >>
  rename1 `type_contains env (LENGTH env.type_declarations) src src` >>
  drule (cj 1 copy_struct_collect) >> strip_tac >>
  `copy_context env ids` by simp[copy_context_def] >>
  `copy_item ids dst` by (irule copy_item_destination >> simp[] >> metis_tac[]) >>
  `type_contains env (LENGTH env.type_declarations) src dst` by
    (irule copy_contains_destination >> qexistsl_tac [`loc`,`src`] >> simp[]) >>
  irule (cj 1 copy_contains_progress) >> simp[] >> qexists_tac `ids` >> simp[]
QED

Theorem copy_convertible_memory_source[local]:
  ∀src dst. copy_convertible (loc,src) (StorageLoc,dst) ⇒
    copy_convertible (MemoryLoc,src) (StorageLoc,dst)
Proof
  Induct >> rpt gen_tac >> strip_tac >>
  drule copy_convertible_cases >> strip_tac >> gvs[byte_sequence_type_def] >>
  TRY (simp[Once copy_convertible_def, located_object_shape_def, byte_sequence_type_def] >> NO_TAC) >>
  drule copy_convertible_source_shape >> strip_tac >>
  qpat_x_assum `copy_convertible (loc,ArrayT _ _) _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [Once copy_convertible_def]) >>
  simp[Once copy_convertible_def] >> metis_tac[]
QED

Theorem copy_overlap_source[local]:
  FST (storage_copy_overlap env fuel accounts guarded addr slot src dst v) = INL (SOME s) ⇒
  ∃input layout. v = ReferenceValue (StorageReference PersistentStorage addr input 0 src layout)
Proof
  Cases_on `v` >> simp[storage_copy_overlap_def] >>
  Cases_on `r` >> simp[storage_copy_overlap_def] >>
  rename1 `case backend of PersistentStorage => _ | TransientStorage => _` >>
  Cases_on `backend` >> simp[] >> rename1 `case offset of 0 => _ | SUC _ => _` >>
  Cases_on `offset` >> simp[] >> IF_CASES_TAC >> gvs[]
QED

Theorem copy_state_load_free[local]:
  core_heap_typed env heap st ⇒ copy_state_ok env heap st (SND (memory_load 64 st))
Proof
  strip_tac >> simp[memory_load_next] >> irule copy_state_touch >>
  fs[core_heap_typed_def, core_heap_header_def, memory_touch_def, yulEvaluatorTheory.band_overlaps_def] >>
  decide_tac
QED

Theorem copy_overlap_write[local]:
  wf_core_environment env ∧ wf_core_function_ids env ∧ core_heap_typed env heap st ∧
  storage_type_ok env src ∧ declared_type_ok env src ∧
  memory_type_ok env (LENGTH env.type_declarations) [] src ∧
  storage_type_ok env dst ∧ copy_convertible (StorageLoc,src) (StorageLoc,dst) ∧
  (∀id fields. lookup_struct env id = SOME fields ⇒
     32 * LENGTH fields + 31 + 2 ** 64 ≤ 2 ** 256) ⇒
  case
    (case materialize_storage env fuel st.world.accounts addr s src st of
       INR (c,next) => (INR c,next)
     | INL (tmp,initialized) =>
         case store_storage_value static env fuel addr slot layout src dst tmp initialized of
           (INL _,next) => (INL (),memory_store 64 (FST (memory_load 64 st)) next)
         | r => r)
  of
    (INL (),next) => copy_state_ok env heap st next
  | (INR (InvalidCompletion reason),_) => storage_abi_boundary reason
  | (INR (PanicCompletion _),_) => T
  | (INR (RevertCompletion _),_) => T
  | (INR AbortCompletion,_) => T
  | (INR FuelExhausted,_) => T
  | _ => F
Proof
  strip_tac >> drule copy_convertible_source_shape >> strip_tac >>
  drule_all materialize_storage_layout_progress >>
  disch_then (qspecl_then [`s`,`fuel`,`addr`,`st.world.accounts`] mp_tac) >>
  Cases_on `materialize_storage env fuel st.world.accounts addr s src st` >> simp[]
  >- suspend "write" >>
  rename1 `materialize_storage _ _ _ _ _ _ _ = INR stopped` >> PairCases_on `stopped` >>
  Cases_on `stopped0` >> simp[]
QED

Resume copy_overlap_write[write]:
  rename1 `materialize_storage _ _ _ _ _ _ _ = INL copied` >> PairCases_on `copied` >>
  simp[] >> strip_tac >>
  `copy_source env heap1 MemoryLoc src copied0` by
    (fs[core_heap_slot_value_def, copy_source_def] >>
     Cases_on `src` >> gvs[located_object_shape_def, byte_sequence_type_def, is_value_type_def]) >>
  drule (cj 1 copy_struct_collect) >> strip_tac >>
  `copy_context env ids ∧ copy_type_pair env ids MemoryLoc src dst` by
    (simp[copy_context_def, copy_type_pair_def] >>
     metis_tac[copy_convertible_memory_source]) >>
  mp_tac (Q.SPECL [`static`,`env`,`fuel`,`addr`,`slot`,`layout`,`src`,`dst`,
           `copied0`,`copied1`,`heap1`,`ids`,`MemoryLoc`] (cj 1 copy_recursive_progress)) >>
  impl_tac >- metis_tac[] >>
  Cases_on `store_storage_value static env fuel addr slot layout src dst copied0 copied1` >>
  rename1 `store_storage_value _ _ _ _ _ _ _ _ _ _ = (res,written)` >>
  Cases_on `res` >> simp[copy_error_ok_def, storage_abi_boundary_def]
  >- suspend "restore" >>
  rename1 `INR c` >> Cases_on `c` >> simp[copy_error_ok_def, storage_abi_boundary_def]
QED

Resume copy_overlap_write[restore]:
  strip_tac >> fs[copy_state_ok_def] >>
  `memory_preserves_heap_prefix st written` by metis_tac[memory_preserves_heap_prefix_trans] >>
  `core_heap_header st ∧ core_heap_header written` by fs[core_heap_typed_def] >>
  drule_all finalize_scratch_allocation >> strip_tac >>
  `memory_store 64 (FST (memory_load 64 st)) written = next` by
    (fs[finalize_allocation_def, LET_THM, core_heap_header_def, arithmeticTheory.LESS_MOD] >>
     `FST (memory_load 64 st) < 2 ** 256` by decide_tac >>
     fs[arithmeticTheory.LESS_MOD]) >>
  simp[copy_state_ok_def] >>
  `core_heap_typed env heap next` by (irule core_heap_preserved_by_prefix >> simp[] >> metis_tac[]) >>
  `FST (memory_load 64 st) < 2 ** 256` by
    (irule LESS_TRANS >> qexists_tac `2 ** 64` >> fs[core_heap_header_def]) >>
  `FST (memory_load 64 next) = FST (memory_load 64 st)` by
    (qpat_x_assum `memory_store _ _ _ = next` (SUBST1_TAC o SYM) >>
     irule memory_store_load >> simp[]) >>
  fs[]
QED

Finalise copy_overlap_write[local]

Theorem copy_to_storage_progress:
  wf_core_environment env ∧ wf_core_function_ids env ∧ core_heap_typed env heap st ∧
  value_has_type env (SingleType (LocatedT loc src)) (ReferenceValue ref) ∧
  core_ready_reference env heap st.frame.self_address ref ∧
  memory_type_ok env (LENGTH env.type_declarations) [] src ∧
  storage_type_ok env dst ∧ copy_convertible (loc,src) (StorageLoc,dst) ∧
  (∀id fields. lookup_struct env id = SOME fields ⇒
     32 * LENGTH fields + 31 + 2 ** 64 ≤ 2 ** 256) ⇒
  case copy_to_storage env fuel guarded src (ReferenceValue ref)
    (StorageReference PersistentStorage addr slot 0 dst layout) static st of
    (INL (),next) => copy_state_ok env heap st next
  | (INR (InvalidCompletion reason),_) => storage_abi_boundary reason
  | (INR (PanicCompletion _),_) => T
  | (INR (RevertCompletion _),_) => T
  | (INR AbortCompletion,_) => T
  | (INR FuelExhausted,_) => T
  | _ => F
Proof
  strip_tac >> simp[copy_to_storage_def, LET_THM] >> IF_CASES_TAC >> simp[] >>
  qabbrev_tac `overlap =
    storage_copy_overlap env fuel st.world.accounts guarded addr slot src dst (ReferenceValue ref)` >>
  `case FST overlap of INL _ => T | INR c => c = FuelExhausted` by
    (simp[Abbr `overlap`] >> irule copy_overlap_progress >> simp[] >> qexists_tac `loc` >> simp[]) >>
  PairCases_on `overlap` >> simp[] >>
  qabbrev_tac `mid = scratch_write (if static then overlap1 else NONE) st` >>
  `copy_state_ok env heap st mid` by simp[Abbr `mid`, copy_state_scratch] >>
  `core_heap_typed env heap mid ∧ mid.frame = st.frame` by fs[copy_state_ok_def] >>
  Cases_on `overlap0` >> gvs[]
  >- (rename1 `storage_copy_overlap _ _ _ _ _ _ _ _ _ = (INL found,_)` >>
      Cases_on `found` >- suspend "disjoint" >> suspend "overlap")
QED

Resume copy_to_storage_progress[disjoint]:
  simp[] >>
  mp_tac (Q.INST [`static` |-> `static`, `fuel` |-> `fuel`, `st` |-> `mid`]
    store_storage_value_progress) >> simp[] >>
  Cases_on `store_storage_value static env fuel addr slot layout src dst (ReferenceValue ref) mid` >>
  rename1 `store_storage_value _ _ _ _ _ _ _ _ _ _ = (res,written)` >>
  Cases_on `res`
  >- (simp[] >> strip_tac >> irule copy_state_trans >> qexists_tac `mid` >> simp[copy_state_ok_def]) >>
  rename1 `INR c` >> Cases_on `c` >> simp[storage_abi_boundary_def]
QED

Resume copy_to_storage_progress[overlap]:
  rename1 `storage_copy_overlap _ _ _ _ _ _ _ _ _ = (INL (SOME s),_)` >>
  `∃input l. ref = StorageReference PersistentStorage addr input 0 src l` by
    (`FST (storage_copy_overlap env fuel st.world.accounts guarded addr slot src dst
         (ReferenceValue ref)) = INL (SOME s)` by fs[markerTheory.Abbrev_def] >>
     drule copy_overlap_source >> simp[]) >>
  `loc = StorageLoc ∧ storage_type_ok env src ∧ declared_type_ok env src` by
    (Cases_on `loc` >> gvs[value_has_type_def, located_type_ok_def, located_layout_ok_def, declared_type_ok_def]) >>
  gvs[] >>
  qabbrev_tac `loaded = SND (memory_load 64 mid)` >>
  `copy_state_ok env heap mid loaded` by simp[Abbr `loaded`, copy_state_load_free] >>
  `core_heap_typed env heap loaded ∧
   FST (memory_load 64 loaded) = FST (memory_load 64 mid)` by fs[copy_state_ok_def] >>
  simp[pairTheory.ELIM_UNCURRY] >>
  mp_tac (Q.INST [`st` |-> `loaded`] copy_overlap_write) >>
  simp[] >> suspend "finish"
QED

Resume copy_to_storage_progress[finish]:
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> strip_tac >>
  irule copy_state_trans >> qexists_tac `mid` >> simp[] >>
  irule copy_state_trans >> qexists_tac `loaded` >> simp[]
QED

Finalise copy_to_storage_progress
