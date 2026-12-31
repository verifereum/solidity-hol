Theory solidityStorageSafety
Ancestors
  solidityCoreWf solidityStorage solidityABI solidityScalar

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

Theorem scalar_of_number_function_id:
  scalar_of_number env ty word = SOME (InternalFunctionValue (INL id)) ⇒
  IS_SOME (ALOOKUP env.function_ids id)
Proof
  Cases_on ‘ty’ >> simp[scalar_of_number_def, stored_value_def] >>
  rename1 ‘(case kind of InternalFn => _ | ExternalFn => _) = _’ >> Cases_on ‘kind’ >> simp[] >>
  Cases_on ‘FILTER (λ(_,n). n = word) env.function_ids’ >> simp[] >>
  Cases_on ‘h’ >> simp[] >> strip_tac >>
  ‘MEM (q,r) (FILTER (λ(_,n). n = word) env.function_ids)’ by simp[] >>
  fs[listTheory.MEM_FILTER, optionTheory.IS_SOME_EQ_NOT_NONE, alistTheory.ALOOKUP_FAILS] >> metis_tac[]
QED

Theorem read_storage_word_encodable:
  read_storage_word env word offset ty = SOME scalar ⇒
  scalar_has_type env ty scalar ∧
  (∀f. scalar = InternalFunctionValue (INL f) ⇒ IS_SOME (ALOOKUP env.function_ids f)) ∧
  ∀w. scalar = InternalFunctionValue (INR w) ⇒ w < 2 ** 64
Proof
  strip_tac >> conj_tac >- metis_tac[read_storage_word_typed] >> conj_tac
  >- (fs[read_storage_word_def, AllCaseEqs()] >> metis_tac[scalar_of_number_function_id]) >>
  rpt strip_tac >>
  gvs[read_storage_word_def, scalar_of_number_def, stored_value_def, AllCaseEqs(),
      storage_bytes_def, arithmeticTheory.MOD_LESS]
QED

Theorem read_storage_scalar_typed:
  read_storage env accounts addr slot offset ty = SOME scalar ⇒
  scalar_has_type env ty scalar ∧
  ∀f. scalar = InternalFunctionValue (INL f) ⇒ IS_SOME (ALOOKUP env.function_ids f)
Proof
  simp[read_storage_def] >> metis_tac[read_storage_word_encodable]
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

Theorem state_reference_typed:
  wf_core_environment env ∧ lookup_state_variable env x = SOME v ⇒
  ∃r. state_reference env addr x = SOME r ∧
    value_has_type env (ReferenceType v.state_type) (ReferenceValue r)
Proof
  Cases_on ‘x’ >> simp[state_reference_def] >>
  rw[wf_core_environment_def, lookup_state_variable_def] >>
  drule alistTheory.ALOOKUP_MEM >>
  qpat_x_assum ‘EVERY _ env.state_variables’
    (mp_tac o REWRITE_RULE [listTheory.EVERY_MEM]) >>
  rw[] >> res_tac >> gvs[wf_core_state_variable_def, value_has_type_def] >>
  Cases_on ‘storage_bytes v.state_type’ >> gvs[]
QED

Theorem navigate_storage_field_typed:
  wf_core_environment env ∧ storage_type_ok env (StructT id) ∧
  lookup_struct env id = SOME fields ∧ ALOOKUP fields member_id = SOME ty ⇒
  ∃r. navigate_storage_field env
         (StorageReference PersistentStorage addr slot 0 (StructT id) layout) member_id =
       ValueOk (ReferenceValue r) ∧
       value_has_type env (ReferenceType ty) (ReferenceValue r)
Proof
  rw[storage_type_ok_def, optionTheory.IS_SOME_EXISTS] >>
  rename1 ‘lookup_struct_layout env id = SOME specs’ >>
  drule_all storage_abi_struct_lookups >>
  ‘MEM (member_id,ty) fields’ by metis_tac[alistTheory.ALOOKUP_MEM] >>
  simp[listTheory.EVERY_MEM] >> disch_then drule >>
  Cases_on ‘ALOOKUP (MAP (λv. (v.state_id,v)) specs.struct_fields) member_id’ >>
  simp[] >> strip_tac >>
  ‘wf_core_struct_layout env specs’ by
    (fs[lookup_struct_layout_def, wf_core_environment_def] >>
     qpat_assum ‘ALOOKUP env.struct_layouts _ = SOME _’
       (assume_tac o MATCH_MP alistTheory.ALOOKUP_MEM) >>
     qpat_x_assum ‘EVERY _ env.struct_layouts’
       (mp_tac o REWRITE_RULE [listTheory.EVERY_MEM]) >>
     disch_then drule >> simp[]) >>
  gvs[navigate_storage_field_def, value_has_type_def, wf_core_struct_layout_def] >>
  rename1 ‘ALOOKUP (MAP _ specs.struct_fields) member_id = SOME v’ >>
  ‘MEM v specs.struct_fields’ by
    (qpat_assum ‘ALOOKUP (MAP _ specs.struct_fields) _ = SOME _’
       (mp_tac o MATCH_MP alistTheory.ALOOKUP_MEM) >>
     simp[listTheory.MEM_MAP] >> metis_tac[]) >>
  gvs[listTheory.EVERY_MEM] >> res_tac >> gvs[wf_core_state_variable_def] >>
  Cases_on ‘storage_bytes v.state_type’ >> gvs[]
QED

Theorem fixed_array_element_typed:
  storage_type_ok env ty ⇒
  (∃r. fixed_array_element env addr slot ty length layout i =
         ValueOk (ReferenceValue r) ∧
       value_has_type env (ReferenceType ty) (ReferenceValue r)) ∨
  fixed_array_element env addr slot ty length layout i =
    ValueAbrupt (PanicCompletion 50)
Proof
  strip_tac >> simp[fixed_array_element_def] >> IF_CASES_TAC >> simp[] >>
  ‘IS_SOME (storage_element_location env slot ty (Num i))’ by
    simp[storage_type_ok_element_location] >>
  Cases_on ‘storage_bytes ty’ >>
  gvs[storage_element_location_def]
  >- (Cases_on ‘fixed_storage_slots env ty’ >> gvs[value_has_type_def]) >>
  drule_all storage_bytes_bounds >> strip_tac >> gvs[value_has_type_def] >>
  rename1 ‘storage_bytes ty = SOME b’ >>
  ‘0 < b’ by decide_tac >>
  ‘1 ≤ 32 DIV b’ by simp[arithmeticTheory.X_LE_DIV] >>
  ‘0 < 32 DIV b’ by decide_tac >>
  ‘Num i MOD (32 DIV b) < 32 DIV b’ by simp[arithmeticTheory.MOD_LESS] >>
  ‘b * (32 DIV b) ≤ 32’ by
    (qspec_then ‘b’ mp_tac arithmeticTheory.DIVISION >>
     simp[] >> disch_then (qspec_then ‘32’ mp_tac) >>
     simp[arithmeticTheory.MULT_COMM] >> decide_tac) >>
  ‘b * (Num i MOD (32 DIV b) + 1) ≤ b * (32 DIV b)’ by
    (simp[arithmeticTheory.LE_MULT_LCANCEL] >> decide_tac) >>
  simp[arithmeticTheory.LEFT_ADD_DISTRIB] >> decide_tac
QED

Theorem mapping_key_bytes_scalar:
  is_stored_scalar_type ty ∧ ¬is_function_type ty ∧ storage_type_ok env ty ∧
  scalar_has_type env ty scalar ⇒
  ∃bs. mapping_key_bytes env ty scalar = SOME bs
Proof
  Cases_on ‘ty’ >> Cases_on ‘scalar’ >>
  simp[mapping_key_bytes_def, byte_sequence_type_def, scalar_has_type_def,
       elementary_scalar_has_type_def,
       stored_number_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem write_storage_word_scalar:
  storage_bytes ty = SOME b ∧ scalar_has_type env ty scalar ∧
  (∀f. scalar = InternalFunctionValue (INL f) ⇒
       IS_SOME (ALOOKUP env.function_ids f)) ⇒
  ∃next. write_storage_word env word offset ty scalar = SOME next
Proof
  Cases_on ‘ty’ >> Cases_on ‘scalar’ >>
  simp[write_storage_word_def, storage_bytes_def, scalar_has_type_def,
       elementary_scalar_has_type_def, scalar_number_def, stored_number_def,
       AllCaseEqs()] >>
  rpt strip_tac >> gvs[LET_THM] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[AllCaseEqs()]) >>
  rename1 ‘word_id = INR _’ >> Cases_on ‘word_id’ >>
  gvs[optionTheory.IS_SOME_EXISTS]
QED

Theorem navigate_storage_array_typed:
  storage_type_ok env element ⇒
  (∃r. navigate_storage env accounts
         (StorageReference PersistentStorage addr slot 0 (ArrayT element len) layout)
         (IntegerValue i) = ValueOk (ReferenceValue r) ∧
       value_has_type env (ReferenceType element) (ReferenceValue r)) ∨
  navigate_storage env accounts
    (StorageReference PersistentStorage addr slot 0 (ArrayT element len) layout)
    (IntegerValue i) = ValueAbrupt (PanicCompletion 50)
Proof
  Cases_on ‘len’ >> simp[navigate_storage_def, fixed_array_element_typed]
QED

Theorem navigate_storage_bytes_typed:
  (∃r. navigate_storage env accounts
         (StorageReference PersistentStorage addr slot 0 BytesT layout)
         (IntegerValue i) = ValueOk (ReferenceValue r) ∧
       value_has_type env (ReferenceType (FixedBytesT 1)) (ReferenceValue r)) ∨
  (∃code. navigate_storage env accounts
      (StorageReference PersistentStorage addr slot 0 BytesT layout)
      (IntegerValue i) = ValueAbrupt (PanicCompletion code))
Proof
  simp[navigate_storage_def, navigate_storage_byte_def] >>
  Cases_on ‘storage_byte_length accounts addr slot’
  >- (gvs[storage_byte_location_def, LET_THM] >>
      IF_CASES_TAC >> simp[] >> IF_CASES_TAC >>
      simp[value_has_type_def, storage_type_ok_def, elementary_storage_type_ok_def,
           solidityASTTheory.valid_fixed_bytes_width_def, storage_bytes_def] >>
      decide_tac) >>
  gvs[storage_byte_length_def, LET_THM] >> BasicProvers.TOP_CASE_TAC >> simp[]
QED

Theorem navigate_storage_mapping_typed:
  storage_type_ok env value ∧ mapping_key_bytes env key scalar = SOME bs ⇒
  ∃r. navigate_storage env accounts
         (StorageReference PersistentStorage addr slot 0 (MappingT key value) layout)
         scalar = ValueOk (ReferenceValue r) ∧
       value_has_type env (ReferenceType value) (ReferenceValue r)
Proof
  Cases_on ‘storage_bytes value’ >>
  simp[navigate_storage_def, value_has_type_def] >>
  strip_tac >> drule_all storage_bytes_bounds >> simp[]
QED

Theorem storage_byte_range_length:
  ∀accounts addr slot length n i. LENGTH (storage_byte_range accounts addr slot length i n) = n
Proof
  ntac 4 gen_tac >>
  Induct >> simp[storage_byte_range_def, pairTheory.ELIM_UNCURRY]
QED

Theorem storage_byte_contents_progress:
  byte_sequence_type ty ⇒
  case storage_byte_contents accounts (StorageReference PersistentStorage addr slot 0 ty layout) of
    INL bs => LENGTH bs < 2 ** 64
  | INR c => c = PanicCompletion 34 ∨
      c = InvalidCompletion "unsupported: a stored sequence of 2^64 or more elements encoded to memory"
Proof
  strip_tac >> simp[storage_byte_contents_def, storage_byte_length_def, LET_THM] >>
  rpt (IF_CASES_TAC >> gvs[storage_byte_range_length])
QED

Theorem fixed_array_element_in_bounds:
  storage_type_ok env ty ∧ i < length ⇒
  ∃data offset. fixed_array_element env addr slot ty length layout (&i) =
    ValueOk (ReferenceValue (StorageReference PersistentStorage addr data offset ty layout)) ∧
    value_has_type env (ReferenceType ty)
      (ReferenceValue (StorageReference PersistentStorage addr data offset ty layout))
Proof
  strip_tac >> drule fixed_array_element_typed >>
  disch_then (qspecl_then [‘slot’,‘length’,‘layout’,‘&i’,‘addr’] strip_assume_tac) >>
  gvs[fixed_array_element_def, AllCaseEqs(), pairTheory.ELIM_UNCURRY]
QED

Theorem write_storage_array_length:
  length < 2 ** 256 ⇒ ∃next. write_storage env accounts addr slot 0 (UintT 256)
    (IntegerValue (&length)) = SOME next
Proof
  strip_tac >> simp[write_storage_def, LET_THM] >>
  ‘∃w. write_storage_word env (lookup_storage slot (lookup_account addr accounts).storage)
        0 (UintT 256) (IntegerValue (&length)) = SOME w’ by
    (irule write_storage_word_scalar >>
     simp[storage_bytes_def, scalar_has_type_def, elementary_scalar_has_type_def, integer_in_range_def]) >>
  simp[]
QED

Theorem push_storage_bytes_typed:
  case push_storage_bytes clear_tail accounts addr slot of
    INL (next, data, offset) => value_has_type env (ReferenceType (FixedBytesT 1))
      (ReferenceValue (StorageReference PersistentStorage addr data offset (FixedBytesT 1) layout))
  | INR c => c = PanicCompletion 34 ∨ c = PanicCompletion 65
Proof
  simp[push_storage_bytes_def, LET_THM] >> Cases_on ‘storage_byte_length accounts addr slot’
  >- (simp[storage_byte_location_def] >> rpt (IF_CASES_TAC >> simp[]) >>
      simp[value_has_type_def, storage_type_ok_def, elementary_storage_type_ok_def,
           solidityASTTheory.valid_fixed_bytes_width_def, storage_bytes_def] >> decide_tac) >>
  gvs[storage_byte_length_def, LET_THM, AllCaseEqs()]
QED

Theorem pop_storage_bytes_progress:
  case pop_storage_bytes accounts addr slot of
    INL _ => T
  | INR c => c = PanicCompletion 34 ∨ c = PanicCompletion 49
Proof
  simp[pop_storage_bytes_def, LET_THM] >> Cases_on ‘storage_byte_length accounts addr slot’
  >- (simp[pairTheory.ELIM_UNCURRY] >> rpt (IF_CASES_TAC >> simp[])) >>
  gvs[storage_byte_length_def, LET_THM, AllCaseEqs()]
QED

Theorem storage_byte_length_panic:
  storage_byte_length accounts addr slot = INR c ⇒ c = PanicCompletion 34
Proof
  simp[storage_byte_length_def, LET_THM, AllCaseEqs()]
QED

Theorem replace_storage_bytes_progress:
  replace_storage_bytes accounts addr slot bs static = INR c ⇒
  c = PanicCompletion 34 ∨ c = PanicCompletion 65 ∨ c = AbortCompletion
Proof
  simp[replace_storage_bytes_def, LET_THM] >> IF_CASES_TAC >> simp[] >>
  Cases_on ‘storage_byte_length accounts addr slot’ >> gvs[]
  >- (IF_CASES_TAC >> simp[] >> IF_CASES_TAC >> simp[]) >>
  metis_tac[storage_byte_length_panic]
QED

Theorem copy_storage_bytes_progress:
  byte_sequence_type src ∧ byte_sequence_type dst ∧
  copy_storage_bytes accounts (StorageReference PersistentStorage addr a 0 src from_layout)
    (StorageReference PersistentStorage owner b 0 dst to_layout) static = INR c ⇒
  c = PanicCompletion 34 ∨ c = PanicCompletion 65 ∨ c = AbortCompletion
Proof
  strip_tac >> gvs[copy_storage_bytes_def, LET_THM, AllCaseEqs()] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> metis_tac[storage_byte_length_panic]
QED

Theorem navigate_storage_index_owner:
  navigate_storage env accounts (StorageReference PersistentStorage owner slot 0 ty layout) s =
    ValueOk (ReferenceValue ref) ⇒
  ∃a offset item. ref = StorageReference PersistentStorage owner a offset item layout
Proof
  Cases_on ‘ty’ >> simp[navigate_storage_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >>
       gvs[fixed_array_element_def, navigate_storage_byte_def, pairTheory.ELIM_UNCURRY, AllCaseEqs()]) >>
  rw[] >> metis_tac[]
QED

Theorem navigate_storage_field_owner:
  navigate_storage_field env (StorageReference PersistentStorage owner slot 0 (StructT id) layout) f =
    ValueOk (ReferenceValue ref) ⇒
  ∃a offset item. ref = StorageReference PersistentStorage owner a offset item layout
Proof
  simp[navigate_storage_field_def, AllCaseEqs()] >> rw[] >> metis_tac[]
QED

Theorem navigation_scratch_size:
  LENGTH (navigation_scratch env accounts r s) ≤ 64
Proof
  Cases_on ‘r’ >> simp[navigation_scratch_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[solidityScalarTheory.num_to_bytes_length]) >>
  gvs[mapping_key_bytes_def, AllCaseEqs(), solidityScalarTheory.num_to_bytes_length] >>
  rename1 ‘scalar_has_type env key (BytesValue bs)’ >>
  Cases_on ‘key’ >>
  gvs[scalar_has_type_def, elementary_scalar_has_type_def, storage_type_ok_def, elementary_storage_type_ok_def,
      solidityASTTheory.valid_fixed_bytes_width_def] >>
  decide_tac
QED

Theorem storage_abi_value_no_fuel:
  (∀env fuel accounts addr slot ty r w.
     storage_abi_value env fuel accounts addr slot ty = (r,w) ⇒
     ∀partial. r ≠ INR (FuelExhausted,partial)) ∧
  (∀env fuel accounts addr data element i n r w.
     storage_abi_elements env fuel accounts addr data element i n = (r,w) ⇒
     ∀done partial. r ≠ INR (FuelExhausted,done,partial)) ∧
  (∀env fuel accounts addr slot layout fields r w.
     storage_abi_fields env fuel accounts addr slot layout fields = (r,w) ⇒
     ∀done partial. r ≠ INR (FuelExhausted,done,partial))
Proof
  ho_match_mp_tac storage_abi_value_ind >> rpt conj_tac >> rpt gen_tac >>
  rpt (FIRST [gen_tac, disch_then strip_assume_tac]) >>
  qpat_x_assum ‘_ = (_, _)’ mp_tac >> simp[Once storage_abi_value_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM]) >>
  rw[] >> gvs[AllCaseEqs()]
  >~ [‘storage_byte_length accounts addr slot = INR _’] >-
    gvs[storage_byte_length_def, LET_THM, AllCaseEqs()] >>
  rpt (FIRST [pairarg_tac, BasicProvers.TOP_CASE_TAC] >> gvs[LET_THM]) >>
  rpt strip_tac >> gvs[AllCaseEqs()] >> metis_tac[]
QED

Definition storage_clear_result_ok_def:
  storage_clear_result_ok result ⇔
    case result of
      INL _ => T
    | INR (c, _) => c = AbortCompletion ∨ c = FuelExhausted ∨ ∃code. c = PanicCompletion code
End

Triviality storage_clear_field_layout:
  wf_core_environment env ∧ lookup_struct_layout env id = SOME layout ⇒
  ∃fields. lookup_struct env id = SOME fields ∧
    EVERY (λ(f,ty). ∃v.
      ALOOKUP (MAP (λv. (v.state_id,v)) layout.struct_fields) f = SOME v ∧
      storage_type_ok env ty ∧ (v.state_offset = 0 ∨ is_stored_scalar_type ty)) fields
Proof
  rw[wf_core_environment_def, lookup_struct_layout_def] >>
  drule alistTheory.ALOOKUP_MEM >> strip_tac >>
  qpat_x_assum ‘EVERY _ env.struct_layouts’ (mp_tac o REWRITE_RULE [listTheory.EVERY_MEM]) >>
  disch_then drule >> simp[wf_core_struct_layout_def] >> strip_tac >>
  ‘EVERY (λv. storage_type_ok env v.state_type) layout.struct_fields’ by
    (fs[listTheory.EVERY_MEM] >> rpt strip_tac >> first_x_assum drule >> simp[wf_core_state_variable_def]) >>
  drule_all storage_abi_field_lookups >> gvs[listTheory.EVERY_MEM, pairTheory.FORALL_PROD] >>
  rpt strip_tac >> first_x_assum drule >> strip_tac >> simp[] >>
  Cases_on ‘ALOOKUP (MAP (λv. (v.state_id,v)) layout.struct_fields) p_1’ >> gvs[] >>
  rename1 ‘ALOOKUP _ f = SOME v’ >>
  ‘MEM v layout.struct_fields’ by
    (drule alistTheory.ALOOKUP_MEM >> simp[listTheory.MEM_MAP] >> metis_tac[]) >>
  qpat_x_assum ‘∀x. MEM x layout.struct_fields ⇒ x.state_backend = _ ∧ _’ drule >>
  simp[wf_core_state_variable_def] >>
  Cases_on ‘v.state_type’ >> simp[storage_bytes_def] >> metis_tac[]
QED

Triviality storage_clear_array_location:
  storage_type_ok env ty ⇒
  ∃slot offset. storage_element_location env data ty i = SOME (slot,offset) ∧
    (offset = 0 ∨ is_stored_scalar_type ty)
Proof
  strip_tac >> Cases_on ‘storage_bytes ty’
  >- (drule storage_type_ok_element_location >>
      disch_then (qspecl_then [‘i’,‘data’] mp_tac) >>
      simp[storage_element_location_def] >> Cases_on ‘fixed_storage_slots env ty’ >> simp[]) >>
  drule_all storage_bytes_bounds >> strip_tac >>
  ‘is_stored_scalar_type ty’ by (Cases_on ‘ty’ >> fs[storage_bytes_def]) >>
  simp[storage_element_location_def] >> decide_tac
QED

Theorem storage_scalar_bytes:
  is_stored_scalar_type ty ⇔ IS_SOME (storage_bytes ty)
Proof
  Cases_on ‘ty’ >> simp[storage_bytes_def] >> Cases_on ‘f’ >> simp[]
QED

Triviality conversion_keeps_function_id:
  eval_conversion env src dst scalar = ScalarOk (InternalFunctionValue (INL id)) ⇒
  scalar = InternalFunctionValue (INL id)
Proof
  simp[eval_conversion_def] >> IF_CASES_TAC >> simp[] >>
  Cases_on ‘dst’ >>
  PURE_REWRITE_TAC[convert_scalar_def, pairTheory.ELIM_UNCURRY, solidityASTTheory.sol_type_case_def] >>
  simp_tac (bool_ss ++ DatatypeSimps.type_rewrites_ss
    [Type ‘:scalar’, Type ‘:scalar_outcome’]) [AllCaseEqs()] >>
  rpt strip_tac >> gvs[]
QED

Theorem convert_storage_scalar_writable:
  wf_core_environment env ∧ is_stored_scalar_type dst ∧ implicitly_convertible src dst ∧
  scalar_has_type env src scalar ∧
  (∀id. scalar = InternalFunctionValue (INL id) ⇒ IS_SOME (ALOOKUP env.function_ids id)) ⇒
  ∃value written. eval_conversion env src dst scalar = ScalarOk value ∧
    write_storage_word env word offset dst value = SOME written
Proof
  strip_tac >> drule_all implicit_conversion_succeeds >> strip_tac >>
  drule_all eval_conversion_canonical >> strip_tac >>
  ‘∃width. storage_bytes dst = SOME width’ by metis_tac[storage_scalar_bytes, optionTheory.IS_SOME_EXISTS] >>
  pop_assum strip_assume_tac >>
  ‘∀id. w = InternalFunctionValue (INL id) ⇒ IS_SOME (ALOOKUP env.function_ids id)’ by
    metis_tac[conversion_keeps_function_id] >>
  drule_all write_storage_word_scalar >> metis_tac[]
QED

Theorem store_scalar_elements_from_storage:
  ∀n i cache word st.
    wf_core_environment env ∧ storage_type_ok env src ∧ storage_type_ok env dst ∧
    is_stored_scalar_type dst ∧ implicitly_convertible src dst ⇒
    ∃result world.
      store_scalar_elements static env addr data src dst
        (ReferenceValue (StorageReference backend owner slot offset object layout))
        cache word i n st = (result, st with world := world) ∧
      (result = INL () ∨ result = INR AbortCompletion ∨
       result = INR (InvalidCompletion "bad storage read"))
Proof
  completeInduct_on ‘n’ >> rpt gen_tac >> strip_tac >>
  once_rewrite_tac[store_scalar_elements_def] >> Cases_on ‘n = 0’ >> simp[]
  >- (qexists_tac ‘st.world’ >> simp[]) >>
  ‘∀base j. IS_SOME (storage_element_location env base src j) ∧
             IS_SOME (storage_element_location env base dst j)’ by
    metis_tac[storage_type_ok_element_location] >>
  ‘∃s p next_s next_p r q next_r next_q.
     storage_element_location env data dst i = SOME (s,p) ∧
     storage_element_location env data dst (i + 1) = SOME (next_s,next_p) ∧
     storage_element_location env 0w src i = SOME (r,q) ∧
     storage_element_location env 0w src (i + 1) = SOME (next_r,next_q)’ by
    metis_tac[optionTheory.IS_SOME_EXISTS, pairTheory.PAIR] >>
  pop_assum strip_assume_tac >> simp[] >>
  Cases_on ‘read_storage_word env cache q src’ >> simp[]
  >- (qexists_tac ‘st.world’ >> simp[]) >>
  drule read_storage_word_encodable >> strip_tac >>
  rename1 ‘eval_conversion env src dst scalar’ >>
  mp_tac (Q.INST [‘offset’ |-> ‘p’, ‘scalar’ |-> ‘scalar’] convert_storage_scalar_writable) >>
  simp[] >> strip_tac >>
  simp[LET_THM] >>
  ‘n - 1 < n’ by decide_tac >>
  Cases_on ‘static’ >> IF_CASES_TAC >> simp[]
  >~ [‘∃world. st = st with world := world’] >- (qexists_tac ‘st.world’ >> simp[]) >>

  qmatch_goalsub_abbrev_tac
    ‘store_scalar_elements _ _ _ _ _ _ _ next_cache next_word (i + 1) (n - 1) next_state’ >>
  qpat_x_assum ‘∀m. m < n ⇒ _’ (qspec_then ‘n - 1’ mp_tac) >> simp[] >>
  disch_then (qspecl_then [‘i + 1’,‘next_cache’,‘next_word’,‘next_state’] strip_assume_tac) >>
  gvs[Abbr ‘next_state’] >> metis_tac[]
QED

Triviality storage_clear_next:
  ∀(first : ((160 word -> account_state) # 256 word option) +
             (source_completion # 256 word option))
    (next : (160 word -> account_state) -> ((160 word -> account_state) # 256 word option) +
             (source_completion # 256 word option)).
  storage_clear_result_ok first ∧
  (∀accounts scratch. first = INL (accounts,scratch) ⇒ storage_clear_result_ok (next accounts)) ⇒
  storage_clear_result_ok (case first of
    INL (accounts,scratch) =>
      (case next accounts of
         INL (out,last) => INL (out,later_scratch scratch last)
       | INR failure => INR failure)
  | INR failure => INR failure)
Proof
  rpt gen_tac >>
  Cases_on ‘first’
  >- (qmatch_goalsub_rename_tac ‘storage_clear_result_ok (INL prior)’ >>
      Cases_on ‘prior’ >> simp[storage_clear_result_ok_def] >> strip_tac >>
      qmatch_goalsub_rename_tac ‘next accounts’ >>
      Cases_on ‘next accounts’ >> gvs[] >>
      rename1 ‘next accounts = INL result’ >>
      Q.ISPEC_THEN ‘result’ FULL_STRUCT_CASES_TAC pairTheory.pair_CASES >> simp[]) >>
  simp[storage_clear_result_ok_def]
QED

Theorem storage_clear_progress:
  (∀static env fuel accounts addr slot offset ty.
    wf_core_environment env ∧ storage_type_ok env ty ∧ (offset = 0 ∨ is_stored_scalar_type ty) ⇒
    storage_clear_result_ok (clear_storage_value_checked static env fuel accounts addr slot offset ty)) ∧
  (∀static env fuel accounts addr data element i n.
    wf_core_environment env ∧ storage_type_ok env element ⇒
    storage_clear_result_ok (clear_storage_elements_checked static env fuel accounts addr data element i n)) ∧
  (∀static env fuel accounts addr slot layout fields.
    wf_core_environment env ∧
    EVERY (λ(f,ty). ∃v. ALOOKUP (MAP (λv. (v.state_id,v)) layout) f = SOME v ∧
      storage_type_ok env ty ∧ (v.state_offset = 0 ∨ is_stored_scalar_type ty)) fields ⇒
    storage_clear_result_ok (clear_storage_fields_checked static env fuel accounts addr slot layout fields)) ∧
  (∀static env fuel accounts addr data element old new.
    wf_core_environment env ∧ storage_type_ok env element ⇒
    storage_clear_result_ok (shrink_storage_array_checked static env fuel accounts addr data element old new))
Proof
  ho_match_mp_tac clear_storage_value_checked_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> disch_then (CONJUNCTS_THEN assume_tac) >>
      simp[Once clear_storage_value_checked_def] >>
      Cases_on ‘is_stored_scalar_type ty’ >> simp[]
      >- (Cases_on ‘storage_bytes ty’ >> gvs[storage_scalar_bytes, write_storage_def,
            write_storage_word_def, scalar_number_def, stored_number_def] >>
          Cases_on ‘static’ >> simp[storage_clear_result_ok_def]) >>
      ‘offset = 0’ by fs[] >> simp[] >> Cases_on ‘byte_sequence_type ty’ >> simp[]
      >- (simp[storage_byte_length_def] >> rpt (COND_CASES_TAC >> simp[storage_clear_result_ok_def])) >>
      Cases_on ‘ty’ >> gvs[storage_type_ok_def, elementary_storage_type_ok_def, byte_sequence_type_def, storage_clear_result_ok_def]
      >- (rename1 ‘storage_type_ok env (ArrayT element len)’ >>
          ‘storage_type_ok env element’ by (Cases_on ‘len’ >> fs[storage_type_ok_def]) >>
          Cases_on ‘static ∧ len = NONE’ >> simp[] >>
          Cases_on ‘mapping_base_type element’ >> simp[] >>
          Cases_on ‘storage_array_data accounts addr slot (ArrayT element len)’ >> gvs[] >>
          rename1 ‘storage_array_data _ _ _ _ = (length,data)’ >>
          Cases_on ‘shrink_storage_array_checked static env fuel
             (if len = NONE then set_storage_word accounts addr slot 0w else accounts)
             addr data element length 0’ >> gvs[] >>
          rename1 ‘shrink_storage_array_checked _ _ _ _ _ _ _ _ _ = INL pair’ >>
          Cases_on ‘pair’ >> simp[]) >>
      rename1 ‘lookup_struct_layout env id’ >>
      Cases_on ‘lookup_struct_layout env id’ >> gvs[] >>
      drule_all storage_clear_field_layout >> strip_tac >>
      simp[storage_clear_result_ok_def] >>
      Cases_on ‘fuel = 0’ >> simp[] >>
      first_x_assum irule >> simp[])
  >- (rpt gen_tac >> strip_tac >> strip_tac >>
      Cases_on ‘n = 0’ >- simp[Once clear_storage_value_checked_def, storage_clear_result_ok_def] >>
      ‘∃slot offset. storage_element_location env data element i = SOME (slot,offset) ∧
        (offset = 0 ∨ is_stored_scalar_type element)’ suffices_by
        (disch_then (Q.X_CHOOSE_THEN ‘slot’ (Q.X_CHOOSE_THEN ‘offset’ (CONJUNCTS_THEN assume_tac))) >>
         simp[Once clear_storage_value_checked_def] >>
         irule (BETA_RULE (Q.SPECL [‘first’,
           ‘λa. clear_storage_elements_checked static env fuel a addr data element (i + 1) (n − 1)’]
           storage_clear_next)) >> metis_tac[]) >>
      metis_tac[storage_clear_array_location])
  >- simp[Once clear_storage_value_checked_def, storage_clear_result_ok_def]
  >- (rpt gen_tac >> strip_tac >> strip_tac >>
      simp[Once clear_storage_value_checked_def] >> gvs[] >>
      irule (BETA_RULE (Q.SPECL [‘first’,
        ‘λa. clear_storage_fields_checked static env fuel a addr slot layout fields’]
        storage_clear_next)) >>
      Cases_on ‘is_stored_scalar_type ty’ >> Cases_on ‘static’ >>
      gvs[storage_clear_result_ok_def] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  Cases_on ‘old ≤ new’ >> simp[Once clear_storage_value_checked_def, storage_clear_result_ok_def] >>
  Cases_on ‘storage_bytes element’ >> simp[]
  >- (drule storage_type_ok_element_location >> simp[storage_element_location_def] >>
      Cases_on ‘fixed_storage_slots env element’ >> simp[] >>
      rpt (COND_CASES_TAC >> simp[storage_clear_result_ok_def]) >>
      gvs[arithmeticTheory.MULT_COMM, storage_clear_result_ok_def]) >>
  drule_all storage_bytes_bounds >> strip_tac >> simp[] >>
  rpt (COND_CASES_TAC >> simp[storage_clear_result_ok_def])
QED
