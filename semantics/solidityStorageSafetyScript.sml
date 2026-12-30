Theory solidityStorageSafety
Ancestors
  solidityCoreWf solidityStorage solidityABI

(* A storage ABI encoder can stop because raw storage does not decode as a
 * scalar of the declared type, or because a sequence exceeds the model's
 * in-place encoding bound. A malformed byte-sequence header produces a panic. *)
Definition storage_abi_boundary_def:
  storage_abi_boundary reason ⇔
    reason = "bad storage read" ∨
    reason = "unsupported: a stored sequence of 2^64 or more elements encoded to memory"
End

Theorem storage_abi_read_scalar[local]:
  abi_scalar_type ty ∧ read_storage env accounts addr slot offset ty = SOME v ⇒
  IS_SOME (abi_value ty (ScalarValue v))
Proof
  Cases_on `ty` >> simp[abi_scalar_type_def] >>
  rpt strip_tac >>
  fs[read_storage_def, read_storage_word_def, AllCaseEqs()] >>
  gvs[scalar_of_number_def, stored_value_def, AllCaseEqs(), abi_value_def]
QED

Theorem storage_abi_leaf_shape[local]:
  abi_object_leaves_ok env fuel ty ⇒
  (is_stored_scalar_type ty ⇒ abi_scalar_type ty) ∧
  (¬is_stored_scalar_type ty ⇒ located_object_shape StorageLoc ty)
Proof
  Cases_on `ty` >>
  simp[Once abi_object_leaves_ok_def, located_object_shape_def,
       byte_sequence_type_def, abi_scalar_type_def]
QED

Theorem storage_abi_valid_width_bytes[local]:
  valid_int_width n ⇒ n DIV 8 ≠ 0 ∧ n DIV 8 ≤ 32
Proof
  simp[solidityASTTheory.valid_int_width_def, arithmeticTheory.DIV_EQ_0,
       arithmeticTheory.DIV_LE_X] >> decide_tac
QED

Theorem storage_bytes_bounds:
  storage_type_ok env ty ∧ storage_bytes ty = SOME b ⇒ b ≠ 0 ∧ b ≤ 32
Proof
  Cases_on `ty` >> simp[storage_type_ok_def, storage_bytes_def,
                        elementary_storage_type_ok_def] >>
  simp[solidityASTTheory.valid_fixed_bytes_width_def,
       solidityASTTheory.valid_fixed_point_def,
       GSYM arithmeticTheory.NOT_ZERO_LT_ZERO, storage_abi_valid_width_bytes] >>
  rpt strip_tac >> gvs[AllCaseEqs(), storage_abi_valid_width_bytes] >>
  decide_tac
QED

Theorem storage_type_ok_element_location:
  storage_type_ok env ty ⇒ IS_SOME (storage_element_location env data ty i)
Proof
  strip_tac >> simp[storage_element_location_def] >>
  Cases_on `storage_bytes ty` >-
    (simp[optionTheory.IS_SOME_MAP] >> Cases_on `ty` >>
     fs[storage_bytes_def, storage_type_ok_def, elementary_storage_type_ok_def,
        AllCaseEqs()] >>
     TRY (rename1 `ArrayT _ len` >> Cases_on `len`) >>
     fs[storage_type_ok_def] >>
     simp[Once fixed_storage_slots_def, optionTheory.IS_SOME_MAP]) >>
  drule_all storage_bytes_bounds >> simp[arithmeticTheory.NOT_LESS]
QED

Theorem storage_abi_field_lookups[local]:
  ALL_DISTINCT (MAP (λv. v.state_id) layout) ∧
  EVERY (λv. storage_type_ok env v.state_type) layout ⇒
  EVERY (λ(f, ty).
    case ALOOKUP (MAP (λv. (v.state_id, v)) layout) f of
      SOME v => v.state_type = ty ∧ storage_type_ok env ty
    | NONE => F) (MAP (λv. (v.state_id, v.state_type)) layout)
Proof
  simp[listTheory.EVERY_MEM, listTheory.MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  `ALOOKUP (MAP (λv. (v.state_id, v)) layout) v.state_id = SOME v` by
    (irule alistTheory.ALOOKUP_ALL_DISTINCT_MEM >>
     simp[listTheory.MAP_MAP_o, combinTheory.o_DEF, listTheory.MEM_MAP] >>
     metis_tac[]) >>
  simp[]
QED

Theorem storage_abi_struct_lookups[local]:
  wf_core_environment env ∧
  lookup_struct env id = SOME fields ∧ lookup_struct_layout env id = SOME layout ⇒
  EVERY (λ(f, ty).
    case ALOOKUP (MAP (λv. (v.state_id, v)) layout.struct_fields) f of
      SOME v => v.state_type = ty ∧ storage_type_ok env ty
    | NONE => F) fields
Proof
  rw[wf_core_environment_def, lookup_struct_layout_def] >>
  drule alistTheory.ALOOKUP_MEM >> strip_tac >>
  qpat_x_assum `EVERY _ env.struct_layouts` (mp_tac o REWRITE_RULE [listTheory.EVERY_MEM]) >>
  disch_then drule >> simp[wf_core_struct_layout_def] >>
  strip_tac >> gvs[] >>
  irule storage_abi_field_lookups >> gvs[listTheory.EVERY_MEM] >>
  rpt strip_tac >>
  first_x_assum drule >> simp[wf_core_state_variable_def]
QED

(* The invalid reason is independent of the successful and partial encodings. *)
Definition storage_abi_result_ok_def:
  storage_abi_result_ok r ⇔
    ∀reason p. r = INR (InvalidCompletion reason, p) ⇒ storage_abi_boundary reason
End

Theorem storage_abi_result_ok_cases[local]:
  storage_abi_result_ok (INL x) ∧
  (storage_abi_result_ok (INR (c, p)) ⇔
   ∀reason. c = InvalidCompletion reason ⇒ storage_abi_boundary reason)
Proof
  simp[storage_abi_result_ok_def]
QED

Theorem storage_abi_child_result_ok[local]:
  (if is_stored_scalar_type ty then
     ((case read_storage env accounts addr slot offset ty of
          NONE => INR (InvalidCompletion "bad storage read", PartialNone)
        | SOME v =>
            case abi_value ty (ScalarValue v) of
              NONE => INR (InvalidCompletion "bad ABI value", PartialNone)
            | SOME a => INL (a, enc (abi_type env 0 ty) a, [])), NONE)
   else storage_abi_value env fuel accounts addr slot ty) = (value,w) ⇒
  abi_object_leaves_ok env fuel ty ∧
  (¬is_stored_scalar_type ty ⇒ located_object_shape StorageLoc ty ⇒
     storage_abi_result_ok (FST (storage_abi_value env fuel accounts addr slot ty))) ⇒
  storage_abi_result_ok value
Proof
  Cases_on `is_stored_scalar_type ty` >> simp[] >> rpt strip_tac
  >- (`abi_scalar_type ty` by metis_tac[storage_abi_leaf_shape] >>
      Cases_on `read_storage env accounts addr slot offset ty` >>
      gvs[storage_abi_result_ok_cases, storage_abi_boundary_def] >>
      drule_all storage_abi_read_scalar >> strip_tac >>
      rename1 `read_storage _ _ _ _ _ _ = SOME v` >>
      Cases_on `abi_value ty (ScalarValue v)` >> gvs[storage_abi_result_ok_cases]) >>
  `located_object_shape StorageLoc ty` by metis_tac[storage_abi_leaf_shape] >>
  gvs[]
QED

Theorem storage_abi_encoder_result_ok[local]:
  (∀env fuel accounts addr slot ty.
     wf_core_environment env ∧ storage_type_ok env ty ∧
     located_object_shape StorageLoc ty ∧ abi_object_leaves_ok env fuel ty ⇒
     storage_abi_result_ok (FST (storage_abi_value env fuel accounts addr slot ty))) ∧
  (∀env fuel accounts addr data element i n.
     wf_core_environment env ∧ storage_type_ok env element ∧
     abi_object_leaves_ok env fuel element ⇒
     storage_abi_result_ok
       (FST (storage_abi_elements env fuel accounts addr data element i n))) ∧
  (∀env fuel accounts addr slot layout fields.
     wf_core_environment env ∧
     EVERY (λ(f, ty).
       case ALOOKUP (MAP (λv. (v.state_id, v)) layout) f of
         SOME v => v.state_type = ty ∧ storage_type_ok env ty
       | NONE => F) fields ∧
     abi_object_fields_ok env fuel (MAP SND fields) ⇒
     storage_abi_result_ok
       (FST (storage_abi_fields env fuel accounts addr slot layout fields)))
Proof
  ho_match_mp_tac storage_abi_value_ind >> rpt conj_tac
  >- suspend "value"
  >- suspend "elements"
  >- simp[Once storage_abi_value_def, storage_abi_result_ok_cases]
  >- suspend "fields"
QED

Resume storage_abi_encoder_result_ok[value]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  simp[Once storage_abi_value_def] >> IF_CASES_TAC
  >- (fs[byte_sequence_type_def] >> gvs[abi_value_def] >>
      simp[storage_byte_length_def, LET_THM] >>
      rpt (IF_CASES_TAC >> gvs[LET_THM, storage_abi_result_ok_cases,
                               storage_abi_boundary_def])) >>
  Cases_on `ty` >>
  gvs[byte_sequence_type_def, located_object_shape_def, Once abi_object_leaves_ok_def,
      abi_scalar_type_def]
  >- (rename1 `ArrayT element len` >>
      Cases_on `storage_array_data accounts addr slot (ArrayT element len)` >>
      gvs[] >>
      rename1 `storage_abi_elements _ _ _ _ data _ 0 n` >>
      Cases_on `2 ** 64 ≤ n` >> gvs[storage_abi_result_ok_cases, storage_abi_boundary_def] >>
      `storage_type_ok env element` by (Cases_on `len` >> fs[storage_type_ok_def]) >>
      `storage_abi_result_ok (FST (storage_abi_elements env fuel accounts addr data element 0 n))`
        by metis_tac[] >>
      Cases_on `storage_abi_elements env fuel accounts addr data element 0 n` >>
      gvs[LET_THM] >> rpt (BasicProvers.TOP_CASE_TAC >> gvs[storage_abi_result_ok_cases])) >>
  rename1 `lookup_struct env id` >>
  Cases_on `lookup_struct env id` >> gvs[] >>
  Cases_on `lookup_struct_layout env id` >> gvs[storage_type_ok_def] >>
  rename1 `storage_abi_fields env _ _ _ _ layout.struct_fields fields` >>
  `storage_abi_result_ok
     (FST (storage_abi_fields env (fuel - 1) accounts addr slot layout.struct_fields fields))`
    by metis_tac[storage_abi_struct_lookups] >>
  Cases_on `storage_abi_fields env (fuel - 1) accounts addr slot layout.struct_fields fields` >>
  gvs[] >> rpt (BasicProvers.TOP_CASE_TAC >> gvs[storage_abi_result_ok_cases])
QED

Resume storage_abi_encoder_result_ok[elements]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  simp[Once storage_abi_value_def] >> IF_CASES_TAC
  >- simp[storage_abi_result_ok_cases] >>
  `IS_SOME (storage_element_location env data element i)` by
    simp[storage_type_ok_element_location] >>
  Cases_on `storage_element_location env data element i` >> gvs[] >>
  BasicProvers.TOP_CASE_TAC >> gvs[] >>
  rpt (pairarg_tac >> gvs[]) >>
  `storage_abi_result_ok value` by (drule storage_abi_child_result_ok >> simp[]) >>
  Cases_on `value` >> gvs[] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[storage_abi_result_ok_cases])
QED

Resume storage_abi_encoder_result_ok[fields]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  simp[Once storage_abi_value_def] >>
  Cases_on `ALOOKUP (MAP (λv. (v.state_id, v)) layout) f` >>
  gvs[Once abi_object_leaves_ok_def] >>
  rpt (pairarg_tac >> gvs[]) >>
  `storage_abi_result_ok value` by (drule storage_abi_child_result_ok >> simp[]) >>
  Cases_on `value` >> gvs[] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[storage_abi_result_ok_cases])
QED

Finalise storage_abi_encoder_result_ok

Theorem storage_abi_encoding_progress:
  wf_core_environment env ⇒
  (∀fuel accounts addr slot ty reason partial.
     storage_type_ok env ty ∧ located_object_shape StorageLoc ty ∧
     abi_object_leaves_ok env fuel ty ∧
     FST (storage_abi_value env fuel accounts addr slot ty) =
       INR (InvalidCompletion reason, partial) ⇒
     storage_abi_boundary reason) ∧
  (∀fuel accounts addr data element i n reason done partial.
     storage_type_ok env element ∧ abi_object_leaves_ok env fuel element ∧
     FST (storage_abi_elements env fuel accounts addr data element i n) =
       INR (InvalidCompletion reason, done, partial) ⇒
     storage_abi_boundary reason) ∧
  (∀fuel accounts addr slot layout fields reason done partial.
     EVERY (λ(f, ty).
       case ALOOKUP (MAP (λv. (v.state_id, v)) layout) f of
         SOME v => v.state_type = ty ∧ storage_type_ok env ty
       | NONE => F) fields ∧
     abi_object_fields_ok env fuel (MAP SND fields) ∧
     FST (storage_abi_fields env fuel accounts addr slot layout fields) =
       INR (InvalidCompletion reason, done, partial) ⇒
     storage_abi_boundary reason)
Proof
  mp_tac storage_abi_encoder_result_ok >>
  simp[storage_abi_result_ok_def] >> metis_tac[]
QED

Theorem runtime_abi_storage_progress:
  wf_core_environment env ∧ abi_type_ok env (LocatedT loc ty) ∧
  value_has_type env (SingleType (LocatedT StorageLoc ty)) (ReferenceValue r) ∧
  FST (runtime_abi_value env reach st (LocatedT loc ty) (ReferenceValue r)) =
    INR (InvalidCompletion reason, partial) ⇒
  storage_abi_boundary reason
Proof
  strip_tac >>
  Cases_on `r` >>
  gvs[value_has_type_def] >>
  rename1 `StorageReference backend addr slot offset rty layout` >>
  Cases_on `backend` >> Cases_on `offset` >> gvs[value_has_type_def] >>
  Cases_on `loc` >>
  gvs[abi_type_ok_def, abi_scalar_type_def, located_type_ok_def,
      located_layout_ok_def, runtime_abi_value_def] >>
  Cases_on `storage_abi_value env (LENGTH env.type_declarations) st.world.accounts addr slot rty` >>
  gvs[] >> drule_then (mp_tac o CONJUNCT1) storage_abi_encoding_progress >>
  metis_tac[pairTheory.FST]
QED

Theorem read_storage_word_typed[local]:
  read_storage_word env word offset ty = SOME scalar ⇒
  scalar_has_type env ty scalar
Proof
  simp[read_storage_word_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem read_storage_reference_scalar_typed:
  storage_bytes ty = SOME b ⇒
  (∃s. read_storage_reference env world ty
         (StorageReference backend addr slot offset ty layout) = ValueOk (ScalarValue s) ∧
       scalar_has_type env ty s) ∨
  read_storage_reference env world ty
    (StorageReference backend addr slot offset ty layout) =
    ValueAbrupt (InvalidCompletion "bad storage read")
Proof
  strip_tac >>
  `¬located_object_shape StorageLoc ty` by
    (Cases_on `ty` >> gvs[storage_bytes_def, located_object_shape_def,
                         byte_sequence_type_def]) >>
  simp[read_storage_reference_def] >>
  BasicProvers.TOP_CASE_TAC >> simp[] >> metis_tac[read_storage_word_typed]
QED
