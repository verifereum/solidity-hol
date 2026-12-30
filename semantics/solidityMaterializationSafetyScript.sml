Theory solidityMaterializationSafety
Ancestors
  solidityABISafety solidityMemorySafety solidityMemoryUpdate solidityABI solidityMemory
  solidityCoreWf solidityAST finite_map alist rich_list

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

Theorem materialize_value_typed:
  (∀env ty v st heap fuel.
     wf_core_environment env ∧ wf_core_function_ids env ∧
     abi_object_leaves_ok env fuel ty ∧ valid_type_shape ty ∧ declared_type_ok env ty ∧
     decoded_memory_typed env fuel ty v ∧ core_heap_typed env heap st ∧ ¬st.band.violated ⇒
     case materialize_value env ty v st of
       INR c => c = PanicCompletion 65
     | INL (value,next) =>
         ∃heap1. core_heap_typing_extends heap heap1 ∧
           core_heap_typed env heap1 next ∧ next.band = st.band ∧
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
       INR c => c = PanicCompletion 65
     | INL next =>
         ∃heap1. core_heap_typing_extends heap heap1 ∧
           core_heap_typed env heap1 next ∧ next.band = st.band ∧
           ∀j item. oEL j tys = SOME item ⇒
             core_heap_slot_address p ty (i + j) ∈ heap1.initialized_words)
Proof
  ho_match_mp_tac materialize_value_ind >> rpt conj_tac
  >- suspend "value"
  >- (simp[Once materialize_value_def, listTheory.oEL_def] >>
      rpt strip_tac >> qexists_tac `heap` >> simp[])
  >- suspend "words"
  >- simp[]
  >- simp[]
QED

Resume materialize_value_typed[words]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  pure_once_rewrite_tac[materialize_value_def] >>
  fs[Once abi_object_leaves_ok_def] >>
  qpat_x_assum `∀heap fuel. _` (qspecl_then [`heap`, `fuel`] mp_tac) >>
  simp[] >>
  Cases_on `materialize_value env ty v st` >> gvs[band_fail_def] >>
  rename1 `materialize_value _ _ _ _ = INL head_result` >>
  PairCases_on `head_result` >> gvs[] >> strip_tac >>
  rename1 `FLOOKUP heap.allocations (p,object_ty) = SOME length` >>
  `FLOOKUP heap1.allocations (p,object_ty) = SOME length` by
    fs[core_heap_typing_extends_def] >>
  `core_heap_slot_type env object_ty length i = SOME ty` by
    (first_x_assum (qspecl_then [`0`, `ty`] mp_tac) >>
     simp[listTheory.oEL_def]) >>
  drule_all core_heap_write_slot >> strip_tac >> simp[] >>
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
  simp[] >> BasicProvers.TOP_CASE_TAC >> gvs[] >> strip_tac >>
  rename1 `core_heap_typing_extends written final_heap` >>
  qexists_tac `final_heap` >> simp[] >> conj_tac
  >- (irule core_heap_typing_extends_trans >> qexists_tac `heap1` >> simp[] >>
      irule core_heap_typing_extends_trans >> qexists_tac `written` >> simp[]) >>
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
    INR c => c = PanicCompletion 65
  | INL (value,next) =>
      ∃heap1. core_heap_typing_extends heap heap1 ∧
        core_heap_typed env heap1 next ∧ next.band = st.band ∧
        core_heap_slot_value env heap1 ty value
Proof
  strip_tac >>
  drule new_byte_array_typed >> disch_then (qspec_then `bs` assume_tac) >>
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
  irule core_heap_allocate_extends >> metis_tac[]
QED

Resume materialize_value_typed[value]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `abi_scalar_type ty`
  >- (drule_all decoded_abi_typed_scalar >> strip_tac >> gvs[] >>
      drule_all materialize_scalar_typed >>
      disch_then (qspecl_then [`st`, `heap`] strip_assume_tac) >>
      simp[] >> qexists_tac `heap` >> simp[]) >>
  Cases_on `byte_sequence_type ty`
  >- (gvs[byte_sequence_type_def] >>
      fs[Once decoded_memory_typed_def, byte_sequence_type_def] >>
      irule materialize_bytes_typed >> simp[byte_sequence_type_def]) >>
  Cases_on `ty` >>
  gvs[Once abi_object_leaves_ok_def, byte_sequence_type_def, Once decoded_memory_typed_def] >>
  pure_once_rewrite_tac[materialize_value_def] >> gvs[LET_THM]
  >- suspend "array"
  >- suspend "struct"
QED

Resume materialize_value_typed[struct]:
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
  BasicProvers.TOP_CASE_TAC >> gvs[core_heap_slot_address_def] >> strip_tac >>
  rename1 `core_heap_typing_extends fresh_heap final_heap` >>
  qexists_tac `final_heap` >> simp[] >> conj_tac
  >- (irule core_heap_typing_extends_trans >> qexists_tac `fresh_heap` >> simp[]) >>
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

Resume materialize_value_typed[array]:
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
  BasicProvers.TOP_CASE_TAC >> gvs[] >> strip_tac >>
  rename1 `core_heap_typing_extends fresh_heap final_heap` >>
  qexists_tac `final_heap` >> simp[] >> conj_tac
  >- (irule core_heap_typing_extends_trans >> qexists_tac `fresh_heap` >> simp[]) >>
  simp[core_heap_slot_value_def, memory_object_type_def] >>
  irule core_heap_array_slots_ready >> simp[] >>
  fs[core_heap_typing_extends_def] >> metis_tac[]
QED

Finalise materialize_value_typed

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

Triviality located_memory_has_shape:
  located_object_shape MemoryLoc ty ⇒
  valid_type_shape ty ∧ outer_location_free ty ∧ memory_object_type ty ∧ ¬is_value_type ty
Proof
  Induct_on `ty` >>
  gvs[located_object_shape_def, valid_type_shape_def, outer_location_free_def,
      memory_object_type_def, byte_sequence_type_def, is_value_type_def] >>
  rpt strip_tac >> gvs[] >> Cases_on `ty` >>
  gvs[is_stored_scalar_type_def, outer_location_free_def]
QED

Triviality materialize_abi_argument:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  abi_type_ok env ty ∧ decoded_argument_typed env limit ty v ∧
  core_heap_typed env heap st ∧ ¬st.band.violated ⇒
  case (case ty of
          LocatedT MemoryLoc element => materialize_value env element v st
        | _ => INL (call_result_value st.frame.self_address ty v, st)) of
    INR c => c = PanicCompletion 65
  | INL (value,next) =>
      ∃heap1. core_heap_typing_extends heap heap1 ∧ core_heap_typed env heap1 next ∧
        next.band = st.band ∧ materialized_abi_argument env limit heap1 ty value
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

Resume materialize_abi_argument[calldata_argument]:
  fs[decoded_argument_typed_def] >> gvs[call_result_value_def] >>
  qexists_tac `heap` >>
  simp[materialized_abi_argument_def, value_has_type_def, decoded_argument_typed_def]
QED

Resume materialize_abi_argument[memory_argument]:
  `located_object_shape MemoryLoc element ∧ declared_type_ok env element` by
    fs[located_type_ok_def, located_layout_ok_def, declared_type_ok_def] >>
  imp_res_tac located_memory_has_shape >>
  fs[decoded_argument_typed_def] >>
  drule_all (CONJUNCT1 materialize_value_typed) >>
  Cases_on `materialize_value env element v st` >> simp[] >>
  rename1 `materialize_value _ _ _ _ = INL materialized` >> PairCases_on `materialized` >>
  simp[] >> strip_tac >>
  fs[core_heap_slot_value_def] >> gvs[] >>
  qexists_tac `heap1` >> simp[materialized_abi_argument_def, value_has_type_def]
QED

Finalise materialize_abi_argument

Theorem materialize_abi_arguments_typed:
  ∀tys vs st heap.
    wf_core_environment env ∧ wf_core_function_ids env ∧
    EVERY (abi_type_ok env) tys ∧ LIST_REL (decoded_argument_typed env limit) tys vs ∧
    core_heap_typed env heap st ∧ ¬st.band.violated ⇒
    case materialize_arguments env tys vs st of
      INR c => c = PanicCompletion 65
    | INL (values,next) =>
        ∃heap1. core_heap_typing_extends heap heap1 ∧ core_heap_typed env heap1 next ∧
          next.band = st.band ∧ LIST_REL (materialized_abi_argument env limit heap1) tys values
Proof
  Induct >> Cases_on `vs` >> simp[materialize_arguments_def]
  >- (rpt strip_tac >> qexists_tac `heap` >> simp[]) >>
  rpt strip_tac >>
  drule_all materialize_abi_argument >>
  BasicProvers.TOP_CASE_TAC >> gvs[band_fail_def] >>
  rename1 `_ = INL head_value` >> PairCases_on `head_value` >> gvs[] >>
  strip_tac >>
  last_x_assum (qspecl_then [`t`, `head_value1`, `heap1`] mp_tac) >>
  simp[] >> BasicProvers.TOP_CASE_TAC >> gvs[band_fail_def] >>
  rename1 `materialize_arguments _ _ _ _ = INL tail_values` >> PairCases_on `tail_values` >>
  simp[] >> strip_tac >>
  rename1 `core_heap_typing_extends heap1 final_heap` >>
  qexists_tac `final_heap` >> simp[] >> conj_tac
  >- (irule core_heap_typing_extends_trans >> qexists_tac `heap1` >> simp[]) >>
  drule_all (Q.SPECL [`[h]`, `[head_value0]`] materialized_abi_arguments_extend
    |> SIMP_RULE (srw_ss()) []) >> simp[]
QED
