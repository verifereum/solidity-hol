Theory solidityCalldataSafety
Ancestors
  solidityABI solidityABISafety solidityMemory solidityCoreWf solidityAST contractABI

Definition calldata_part_typed_def:
  calldata_part_typed env ty v ⇔
    if is_stored_scalar_type ty then
      ∃s. v = ScalarValue s ∧ scalar_has_type env ty s
    else
      ∃pos n. v = ReferenceValue (CalldataReference pos n ty) ∧
        (if byte_sequence_type ty ∨ (case ty of ArrayT _ NONE => T | _ => F)
         then n < 2 ** 64 else n = calldata_length ty)
End

Triviality calldata_abi_scalar:
  abi_scalar_type ty ⇒ is_stored_scalar_type ty ∧ abi_type env fuel ty = abi_type env 0 ty
Proof
  Cases_on `ty` >>
  simp[abi_scalar_type_def, is_stored_scalar_type_def, Once abi_type_def] >>
  simp[Once abi_type_def]
QED

Triviality calldata_scalar_typed:
  abi_scalar_type ty ⇒
  case calldata_part env cd ty origin head of
    INR c => c = RevertCompletion []
  | INL v => calldata_part_typed env ty v
Proof
  strip_tac >>
  imp_res_tac (Q.INST [`fuel` |-> `LENGTH env.type_declarations`] calldata_abi_scalar) >>
  simp[calldata_part_def, LET_THM] >> IF_CASES_TAC >> gvs[] >>
  imp_res_tac (CONJUNCT1 dec_has_type) >>
  drule_all abi_runtime_scalar_typed >> strip_tac >> simp[] >>
  IF_CASES_TAC >> simp[] >>
  simp[calldata_part_typed_def] >>
  Cases_on `ty` >> gvs[]
QED

Triviality calldata_tail_length:
  case calldata_tail cd origin head stride of
    INR c => c = RevertCompletion []
  | INL (_,n) => n < 2 ** 64
Proof
  simp[calldata_tail_def, LET_THM] >>
  Cases_on `calldata_offset cd origin head 32` >> simp[] >>
  rpt (IF_CASES_TAC >> gvs[]) >> decide_tac
QED

Triviality calldata_tail_reference:
  case (case calldata_tail cd origin head stride of
          INL (pos,n) => INL (ReferenceValue (CalldataReference pos n ty))
        | INR c => INR c) of
    INR c => c = RevertCompletion []
  | INL v => ∃pos n. v = ReferenceValue (CalldataReference pos n ty) ∧ n < 2 ** 64
Proof
  mp_tac calldata_tail_length >>
  Cases_on `calldata_tail cd origin head stride` >> simp[] >>
  rename1 `calldata_tail _ _ _ _ = INL result` >> PairCases_on `result` >> simp[]
QED

Theorem calldata_part_progress:
  abi_object_leaves_ok env fuel ty ⇒
  case calldata_part env cd ty origin head of
    INR c => c = RevertCompletion []
  | INL v => calldata_part_typed env ty v
Proof
  strip_tac >> Cases_on `abi_scalar_type ty` >- simp[calldata_scalar_typed] >>
  Cases_on `ty` >>
  gvs[Once abi_object_leaves_ok_def, abi_scalar_type_def, is_stored_scalar_type_def,
      byte_sequence_type_def] >>
  TRY (rename1 `ArrayT element len` >> Cases_on `len`) >>
  simp[calldata_part_def, calldata_part_typed_def, LET_THM, byte_sequence_type_def,
       is_stored_scalar_type_def, calldata_length_def, contractABITheory.is_dynamic_def] >>
  rpt (IF_CASES_TAC >> gvs[contractABITheory.is_dynamic_def]) >>
  simp[SIMP_RULE (srw_ss()) [] calldata_tail_reference] >>
  BasicProvers.TOP_CASE_TAC >> gvs[AllCaseEqs()]
QED

Triviality calldata_scalar_encodable:
  abi_scalar_type ty ∧ scalar_has_type env ty s ⇒
  IS_SOME (value_abi_value env ty (ScalarValue s))
Proof
  Cases_on `ty` >>
  Cases_on `s` >>
  gvs[abi_scalar_type_def, is_stored_scalar_type_def, scalar_has_type_def,
      elementary_scalar_has_type_def, Once value_abi_value_def, abi_value_def] >>
  strip_tac >> gvs[abi_value_def]
QED

Triviality abi_structural_leaf:
  abi_object_leaves_ok env fuel ty ⇒ abi_scalar_type ty ∨ memory_object_type ty
Proof
  Cases_on `ty` >>
  simp[Once abi_object_leaves_ok_def, byte_sequence_type_def, memory_object_type_def]
QED

Triviality calldata_object_not_scalar:
  memory_object_type ty ⇒ ¬is_stored_scalar_type ty
Proof
  Cases_on `ty` >> simp[memory_object_type_def, is_stored_scalar_type_def]
QED

Theorem calldata_value_progress:
  (∀env fuel cd ty data length.
     abi_object_leaves_ok env fuel ty ∧ memory_object_type ty ⇒
     case calldata_value env fuel cd ty data length of
       INL v => IS_SOME (value_abi_value env ty v)
     | INR (c,_) => c = RevertCompletion []) ∧
  (∀env fuel cd ty data i n.
     abi_object_leaves_ok env fuel ty ⇒
     case calldata_values env fuel cd ty data i n of
       INL vs => IS_SOME (values_abi_value env ty vs)
     | INR (c,_,_,_) => c = RevertCompletion []) ∧
  (∀env fuel cd tys origin head.
     abi_object_fields_ok env fuel tys ⇒
     case calldata_fields env fuel cd tys origin head of
       INL vs => IS_SOME (fields_abi_value env tys vs)
     | INR (c,_,_,_) => c = RevertCompletion []) ∧
  (∀env fuel cd ty origin head.
     abi_object_leaves_ok env fuel ty ⇒
     case calldata_part_value env fuel cd ty origin head of
       INL v => IS_SOME (value_abi_value env ty v)
     | INR (c,_) => c = RevertCompletion [])
Proof
  ho_match_mp_tac calldata_value_ind >> rpt conj_tac
  >- suspend "value"
  >- suspend "values"
  >- simp[Once calldata_value_def, Once value_abi_value_def]
  >- suspend "fields"
  >- suspend "part"
QED

Resume calldata_value_progress[value]:
  rpt strip_tac >> Cases_on `ty` >> gvs[memory_object_type_def] >>
  pure_once_rewrite_tac[calldata_value_def] >>
  gvs[Once value_abi_value_def, abi_value_def, Once abi_object_leaves_ok_def] >>
  TRY (rename1 `lookup_struct env id` >> Cases_on `lookup_struct env id` >> gvs[]) >>
  gvs[Once value_abi_value_def, abi_value_def] >>
  FIRST
    [rename1 `calldata_values env fuel cd element data 0 length` >>
     Cases_on `calldata_values env fuel cd element data 0 length`,
     rename1 `lookup_struct env id = SOME fields` >>
     Cases_on `calldata_fields env (fuel - 1) cd (MAP SND fields) data data`] >>
  gvs[Once value_abi_value_def, optionTheory.IS_SOME_EXISTS] >>
  rename1 `_ = INR failure` >> PairCases_on `failure` >> gvs[]
QED

Resume calldata_value_progress[part]:
  rpt strip_tac >> pure_once_rewrite_tac[calldata_value_def] >>
  mp_tac calldata_part_progress >>
  Cases_on `calldata_part env cd ty origin head` >> gvs[] >>
  strip_tac >> fs[calldata_part_typed_def] >>
  qpat_x_assum `if is_stored_scalar_type ty then _ else _` mp_tac >>
  IF_CASES_TAC >> simp[] >> strip_tac >> gvs[] >>
  drule abi_structural_leaf >> strip_tac >>
  metis_tac[calldata_scalar_encodable, calldata_abi_scalar, calldata_object_not_scalar]
QED

Resume calldata_value_progress[values]:
  rpt strip_tac >> pure_once_rewrite_tac[calldata_value_def] >>
  IF_CASES_TAC >- simp[Once value_abi_value_def] >>
  Cases_on `calldata_part_value env fuel cd ty data (data + i * abi_stride env ty)` >> gvs[]
  >- suspend "array_tail" >>
  rename1 `_ = INR failure` >> PairCases_on `failure` >> gvs[]
QED

Resume calldata_value_progress[fields]:
  rpt strip_tac >> pure_once_rewrite_tac[calldata_value_def] >>
  fs[Once abi_object_leaves_ok_def] >>
  Cases_on `calldata_part_value env fuel cd ty origin head` >> gvs[]
  >- suspend "struct_tail" >>
  rename1 `_ = INR failure` >> PairCases_on `failure` >> gvs[]
QED

Resume calldata_value_progress[array_tail]:
  Cases_on `calldata_values env fuel cd ty data (i + 1) (n - 1)` >> gvs[]
  >- gvs[List.nth (CONJUNCTS value_abi_value_def, 2), optionTheory.IS_SOME_EXISTS] >>
  rename1 `calldata_values _ _ _ _ _ _ _ = INR failure` >> PairCases_on `failure` >>
  gvs[tree_part_def, LET_THM, optionTheory.IS_SOME_EXISTS]
QED

Resume calldata_value_progress[struct_tail]:
  Cases_on `calldata_fields env fuel cd tys origin (head + abi_stride env ty)` >> gvs[]
  >- gvs[List.nth (CONJUNCTS value_abi_value_def, 4), optionTheory.IS_SOME_EXISTS] >>
  rename1 `calldata_fields _ _ _ _ _ _ = INR failure` >> PairCases_on `failure` >>
  gvs[tree_part_def, LET_THM, optionTheory.IS_SOME_EXISTS]
QED

Finalise calldata_value_progress

Triviality field_position_lookup:
  ∀fields ty. ALOOKUP fields f = SOME ty ⇒ ∃k. field_position f fields = SOME (k,ty)
Proof
  Induct >> simp[field_position_def, alistTheory.ALOOKUP_def] >>
  Cases_on `h` >> simp[field_position_def, alistTheory.ALOOKUP_def] >>
  IF_CASES_TAC >> simp[] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >> simp[]
QED

Triviality abi_fields_lookup:
  ∀fields ty. abi_object_fields_ok env fuel (MAP SND fields) ∧ ALOOKUP fields f = SOME ty ⇒
    abi_object_leaves_ok env fuel ty
Proof
  Induct >> simp[alistTheory.ALOOKUP_def] >>
  Cases_on `h` >> simp[alistTheory.ALOOKUP_def, Once abi_object_leaves_ok_def] >>
  rw[] >> metis_tac[]
QED

Theorem calldata_struct_field_progress:
  lookup_struct env id = SOME fields ∧ abi_object_fields_ok env fuel (MAP SND fields) ∧
  ALOOKUP fields f = SOME ty ⇒
  case calldata_struct_field env cd id pos f of
    INR c => c = RevertCompletion []
  | INL v =>
      if is_stored_scalar_type ty then
        ∃head. v = ReferenceValue (CalldataReference head 0 ty)
      else calldata_part_typed env ty v
Proof
  strip_tac >> imp_res_tac field_position_lookup >> imp_res_tac abi_fields_lookup >>
  simp[calldata_struct_field_def, LET_THM] >> IF_CASES_TAC >> simp[] >>
  irule calldata_part_progress >> metis_tac[]
QED
