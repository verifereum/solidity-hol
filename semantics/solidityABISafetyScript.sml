Theory solidityABISafety
Ancestors
  solidityABI solidityCoreWf solidityAST solidityMemory solidityScalar
  yulEvaluator contractABI integer

Theorem abi_scalar_encodable:
  abi_scalar_type ty ∧ scalar_has_type env ty s ⇒
  IS_SOME (value_abi_value env ty (ScalarValue s))
Proof
  Cases_on ‘ty’ >> Cases_on ‘s’ >>
  gvs[abi_scalar_type_def, is_stored_scalar_type_def, scalar_has_type_def,
      elementary_scalar_has_type_def, Once value_abi_value_def, abi_value_def] >>
  strip_tac >> gvs[abi_value_def]
QED

Theorem abi_structural_leaf:
  abi_object_leaves_ok env fuel ty ⇒ abi_scalar_type ty ∨ memory_object_type ty
Proof
  Cases_on ‘ty’ >>
  simp[Once abi_object_leaves_ok_def, byte_sequence_type_def, memory_object_type_def]
QED

Triviality abi_signed_scalar_range:
  int_bits_bound i n ⇒ integer_in_range T n i
Proof
  Cases_on ‘i’ >>
  simp[int_bits_bound_def, integer_in_range_def, int_calculate, arithmeticTheory.PRE_SUB1] >>
  IF_CASES_TAC >> gvs[int_calculate] >> decide_tac
QED

Theorem abi_runtime_scalar_typed:
  abi_scalar_type ty ∧ has_type (abi_type env 0 ty) value ⇒
  ∃s. abi_runtime_value ty value = SOME (ScalarValue s) ∧
      ((∀id. ty ≠ EnumT id) ⇒ scalar_has_type env ty s)
Proof
  Cases_on ‘ty’ >> simp[abi_scalar_type_def, Once abi_type_def] >>
  Cases_on ‘value’ >>
  simp[abi_runtime_value_def,
       scalar_has_type_def, elementary_scalar_has_type_def] >>
  rpt strip_tac >>
  gvs[AllCaseEqs(), abi_runtime_value_def, scalar_has_type_def,
      listTheory.LENGTH_DROP, abi_signed_scalar_range] >>
  gvs[integer_in_range_def]
QED

(* Decoding produces a tree before its objects are laid out in memory. *)
Definition decoded_memory_typed_def:
  (decoded_memory_typed env (fuel : num) (ArrayT element len) v ⇔
    ∃vs. v = TupleValue vs ∧ LENGTH vs < 2 ** 64 ∧
         (∀n. len = SOME n ⇒ LENGTH vs = n) ∧
         decoded_memory_elements_typed env fuel element vs) ∧
  (decoded_memory_typed env fuel (StructT id) v ⇔
    if fuel = 0 then F else
      ∃fields vs. lookup_struct env id = SOME fields ∧ v = TupleValue vs ∧
        LENGTH vs < 2 ** 64 ∧
        decoded_memory_fields_typed env (fuel - 1) (MAP SND fields) vs) ∧
  (decoded_memory_typed env fuel ty v ⇔
    ∃s. v = ScalarValue s ∧
        if byte_sequence_type ty then ∃bs. s = BytesValue bs ∧ LENGTH bs < 2 ** 64
        else scalar_has_type env ty s) ∧
  (decoded_memory_elements_typed env fuel element [] ⇔ T) ∧
  (decoded_memory_elements_typed env fuel element (v :: vs) ⇔
    decoded_memory_typed env fuel element v ∧
    decoded_memory_elements_typed env fuel element vs) ∧
  (decoded_memory_fields_typed env fuel [] [] ⇔ T) ∧
  (decoded_memory_fields_typed env fuel (ty :: tys) (v :: vs) ⇔
    decoded_memory_typed env fuel ty v ∧
    decoded_memory_fields_typed env fuel tys vs) ∧
  (decoded_memory_fields_typed env fuel _ _ ⇔ F)
Termination
  WF_REL_TAC ‘inv_image ($< LEX $< LEX $<) (λx. case x of
    INL (_, fuel, ty, _) => (fuel, sol_type_size ty, 0)
  | INR (INL (_, fuel, ty, vs)) => (fuel, sol_type_size ty, LENGTH vs + 1)
  | INR (INR (_, fuel, tys, _)) => (fuel, list_size sol_type_size tys, 0))’ >>
  rw[solidityASTTheory.sol_type_size_def, listTheory.list_size_def]
End

Theorem decoded_memory_fields_list_rel:
  ∀tys vs. decoded_memory_fields_typed env fuel tys vs ⇔
    LIST_REL (decoded_memory_typed env fuel) tys vs
Proof
  Induct >> Cases_on `vs` >> simp[Once decoded_memory_typed_def]
QED

Theorem decoded_memory_elements_list_rel:
  ∀vs. decoded_memory_elements_typed env fuel ty vs ⇔
    LIST_REL (decoded_memory_typed env fuel) (REPLICATE (LENGTH vs) ty) vs
Proof
  Induct >> simp[Once decoded_memory_typed_def]
QED

Triviality input_bytes_length:
  LENGTH (input_bytes bs pos n) = n
Proof
  simp[input_bytes_def, LET_THM, listTheory.LENGTH_TAKE_EQ] >> decide_tac
QED

Definition decode_memory_result_typed_def:
  decode_memory_result_typed free value_typed result ⇔
    case result of
      INL (v, next, _) => free ≤ next ∧ value_typed v
    | INR c => c = RevertCompletion [] ∨ c = PanicCompletion 65 ∨
      c = InvalidCompletion "unsupported: reserved or out-of-range memory"
End

Triviality no_overlap_after_band:
  (reserved : source_band).base + reserved.reserve ≤ free ⇒
  ¬band_overlaps reserved.base reserved.reserve free width
Proof
  simp[band_overlaps_def]
QED

Triviality decode_memory_scalar_typed:
  ∀total. abi_scalar_type ty ⇒
  decode_memory_result_typed free (decoded_memory_typed env fuel ty)
    (decode_memory_value env fuel ty bs total bound pos free reserved reach)
Proof
  strip_tac >> pure_once_rewrite_tac[decode_memory_value_def] >>
  Cases_on `ty` >>
  gvs[abi_scalar_type_def, is_stored_scalar_type_def, byte_sequence_type_def, LET_THM] >>
  IF_CASES_TAC >> gvs[decode_memory_result_typed_def] >>
  imp_res_tac (CONJUNCT1 dec_has_type) >>
  drule (REWRITE_RULE [GSYM AND_IMP_INTRO]
    (PURE_ONCE_REWRITE_RULE [CONJ_COMM] abi_runtime_scalar_typed)) >>
  simp[abi_scalar_type_def, is_stored_scalar_type_def] >> strip_tac >>
  gvs[Once decoded_memory_typed_def, byte_sequence_type_def] >>
  IF_CASES_TAC >> gvs[]
QED

Theorem decode_memory_typed:
  (∀env fuel ty bs total bound pos free reserved reach.
     abi_object_leaves_ok env fuel ty ∧ total ≤ bound ∧
     96 ≤ free ∧ reserved.base + reserved.reserve ≤ free ⇒
     decode_memory_result_typed free (decoded_memory_typed env fuel ty)
       (decode_memory_value env fuel ty bs total bound pos free reserved reach)) ∧
  (∀env fuel element bs total bound data i n free reserved reach.
     abi_object_leaves_ok env fuel element ∧ total ≤ bound ∧
     96 ≤ free ∧ reserved.base + reserved.reserve ≤ free ⇒
     decode_memory_result_typed free
       (λvs. LENGTH vs = n ∧ decoded_memory_elements_typed env fuel element vs)
       (decode_memory_elements env fuel element bs total bound data i n free reserved reach)) ∧
  (∀env fuel tys bs total bound base src free reserved reach.
     abi_object_fields_ok env fuel tys ∧ total ≤ bound ∧
     96 ≤ free ∧ reserved.base + reserved.reserve ≤ free ⇒
     decode_memory_result_typed free (decoded_memory_fields_typed env fuel tys)
       (decode_memory_fields env fuel tys bs total bound base src free reserved reach)) ∧
  (∀env fuel ty bs total bound base src free reserved reach.
     abi_object_leaves_ok env fuel ty ∧ total ≤ bound ∧
     96 ≤ free ∧ reserved.base + reserved.reserve ≤ free ⇒
     decode_memory_result_typed free (decoded_memory_typed env fuel ty)
       (decode_memory_part env fuel ty bs total bound base src free reserved reach))
Proof
  ho_match_mp_tac decode_memory_value_ind >> rpt conj_tac
  >- suspend "value"
  >- suspend "elements"
  >- simp[Once decode_memory_value_def, decode_memory_result_typed_def,
          Once decoded_memory_typed_def]
  >- suspend "fields"
  >- suspend "part"
QED

Resume decode_memory_typed[part]:
  rpt strip_tac >> pure_once_rewrite_tac[decode_memory_value_def] >>
  simp[LET_THM] >> rpt (IF_CASES_TAC >> gvs[decode_memory_result_typed_def])
QED

Resume decode_memory_typed[fields]:
  rpt strip_tac >> pure_once_rewrite_tac[decode_memory_value_def] >>
  gvs[Once abi_object_leaves_ok_def] >>
  BasicProvers.TOP_CASE_TAC >> gvs[] >>
  gvs[decode_memory_result_typed_def] >>
  rename1 `decode_memory_part _ _ _ _ _ _ _ _ _ _ _ = INL head_step` >>
  PairCases_on `head_step` >> gvs[] >>
  `96 ≤ head_step1 ∧ reserved.base + reserved.reserve ≤ head_step1` by decide_tac >>
  gvs[] >>
  Cases_on `decode_memory_fields env fuel tys bs total' bound base'
    (src + abi_stride env ty) head_step1 reserved head_step2` >> gvs[] >>
  rename1 `decode_memory_fields _ _ _ _ _ _ _ _ _ _ _ = INL tail_step` >>
  PairCases_on `tail_step` >> gvs[Once decoded_memory_typed_def] >> decide_tac
QED

Resume decode_memory_typed[elements]:
  rpt strip_tac >> pure_once_rewrite_tac[decode_memory_value_def] >> IF_CASES_TAC
  >- simp[decode_memory_result_typed_def, Once decoded_memory_typed_def] >>
  BasicProvers.TOP_CASE_TAC >> gvs[] >>
  gvs[decode_memory_result_typed_def] >>
  rename1 `decode_memory_part _ _ _ _ _ _ _ _ _ _ _ = INL head_step` >>
  PairCases_on `head_step` >> gvs[] >>
  `96 ≤ head_step1 ∧ reserved.base + reserved.reserve ≤ head_step1` by decide_tac >>
  gvs[] >>
  Cases_on `decode_memory_elements env fuel element bs total' bound data (i + 1) (n − 1)
    head_step1 reserved head_step2` >> gvs[] >>
  rename1 `decode_memory_elements _ _ _ _ _ _ _ _ _ _ _ _ = INL tail_step` >>
  PairCases_on `tail_step` >> gvs[Once decoded_memory_typed_def] >> decide_tac
QED

Resume decode_memory_typed[value]:
  rpt strip_tac >> Cases_on `abi_scalar_type ty`
  >- simp[decode_memory_scalar_typed] >>
  `∀offset width. ¬band_overlaps reserved.base reserved.reserve (free + offset) width` by
    (rpt gen_tac >> irule no_overlap_after_band >> decide_tac) >>
  `∀width. ¬band_overlaps reserved.base reserved.reserve free width` by
    simp[no_overlap_after_band] >>
  Cases_on `ty` >>
  TRY (rename1 `abi_object_leaves_ok env fuel (ArrayT element array_len)` >>
       Cases_on `array_len`) >>
  TRY (rename1 `abi_object_leaves_ok env fuel (StructT struct_id)` >>
       Cases_on `lookup_struct env struct_id`) >>
  pure_once_rewrite_tac[decode_memory_value_def] >>
  gvs[byte_sequence_type_def, abi_scalar_type_def, is_stored_scalar_type_def,
      Once abi_object_leaves_ok_def, LET_THM, GSYM arithmeticTheory.ADD_ASSOC] >>
  rpt (IF_CASES_TAC >>
       gvs[decode_memory_result_typed_def, Once decoded_memory_typed_def,
           byte_sequence_type_def, input_bytes_length]) >>
  qmatch_goalsub_abbrev_tac
    `case child of INL (vs,next,reached) => INL (TupleValue vs,next,reached)
     | INR c => INR c` >>
  Cases_on `child` >> gvs[] >>
  rename1 `_ = INL child_values` >> PairCases_on `child_values` >>
  gvs[] >> fs[decoded_memory_fields_list_rel] >>
  imp_res_tac listTheory.LIST_REL_LENGTH >> fs[] >> decide_tac
QED

Finalise decode_memory_typed

Theorem copy_calldata_array_typed:
  located_type_ok env CalldataLoc ty ∧
  (∀item n. ty = ArrayT item (SOME n) ⇒ length = n) ∧
  96 ≤ free ∧ reserved.base + reserved.reserve ≤ free ⇒
  case copy_calldata_array env cd ty data length free reserved of
    INL v => decoded_memory_typed env (LENGTH env.type_declarations) ty v
  | INR c => c = RevertCompletion [] ∨ c = PanicCompletion 65 ∨
      c = InvalidCompletion "unsupported: reserved or out-of-range memory"
Proof
  strip_tac >>
  ‘∀width. ¬band_overlaps reserved.base reserved.reserve free width’ by
    simp[no_overlap_after_band] >>
  Cases_on ‘byte_sequence_type ty’
  >- (‘¬band_overlaps reserved.base reserved.reserve (free + 32 + length) 32’ by
        (irule no_overlap_after_band >> decide_tac) >>
      simp[copy_calldata_array_def, LET_THM] >>
      rpt (IF_CASES_TAC >> simp[]) >>
      ‘LENGTH (TAKE length (DROP data cd ++ REPLICATE length 0w)) = length’ by
        (simp[listTheory.LENGTH_TAKE_EQ] >> decide_tac) >>
      Cases_on ‘ty’ >> gvs[byte_sequence_type_def, Once decoded_memory_typed_def]) >>
  ‘abi_object_leaves_ok env (LENGTH env.type_declarations) ty ∧ located_object_shape CalldataLoc ty’ by
    fs[located_type_ok_def, located_layout_ok_def] >>
  ‘memory_object_type ty’ by
    (Cases_on ‘ty’ >> fs[located_object_shape_def, byte_sequence_type_def, memory_object_type_def]) >>
  Cases_on ‘ty’ >> fs[memory_object_type_def, byte_sequence_type_def, copy_calldata_array_def, LET_THM]
  >- (rename1 ‘abi_object_leaves_ok env _ (ArrayT item declared)’ >>
      qabbrev_tac ‘extent = (if declared = NONE then 32 else 0) + 32 * length’ >>
      ‘32 * length ≤ extent’ by (Cases_on ‘declared’ >> fs[markerTheory.Abbrev_def]) >>
      rpt (IF_CASES_TAC >> simp[]) >>
      ‘decode_memory_result_typed (free + extent)
        (λvs. LENGTH vs = length ∧ decoded_memory_elements_typed env (LENGTH env.type_declarations) item vs)
        (decode_memory_elements env (LENGTH env.type_declarations) item cd
          (LENGTH cd) (LENGTH cd) data 0 length (free + extent) reserved 0)’ by
        (irule (CONJUNCT1 (CONJUNCT2 decode_memory_typed)) >>
         fs[Once abi_object_leaves_ok_def] >> decide_tac) >>
      Cases_on ‘decode_memory_elements env (LENGTH env.type_declarations) item cd
        (LENGTH cd) (LENGTH cd) data 0 length (free + extent) reserved 0’ >>
      gvs[decode_memory_result_typed_def] >>
      rename1 ‘decode_memory_elements _ _ _ _ _ _ _ _ _ _ _ _ = INL result’ >>
      PairCases_on ‘result’ >> gvs[Once decoded_memory_typed_def] >>
      fs[markerTheory.Abbrev_def] >> decide_tac) >>
  rename1 ‘abi_object_leaves_ok env _ (StructT id)’ >>
  ‘decode_memory_result_typed free (decoded_memory_typed env (LENGTH env.type_declarations) (StructT id))
    (decode_memory_value env (LENGTH env.type_declarations) (StructT id) cd
      (LENGTH cd) (LENGTH cd) data free reserved 0)’ by (irule (CONJUNCT1 decode_memory_typed) >> simp[]) >>
  Cases_on ‘decode_memory_value env (LENGTH env.type_declarations) (StructT id) cd
    (LENGTH cd) (LENGTH cd) data free reserved 0’ >>
  gvs[decode_memory_result_typed_def] >>
  rename1 ‘decode_memory_value _ _ _ _ _ _ _ _ _ _ = INL result’ >>
  PairCases_on ‘result’ >> gvs[]
QED

Definition calldata_extent_def:
  calldata_extent env ty length =
    if byte_sequence_type ty then length else
    case ty of
      ArrayT element NONE => length * abi_stride env element
    | _ =>
        let a = abi_type env (LENGTH env.type_declarations) ty in
        if is_dynamic a then abi_head_size a else static_length a
End

Definition decoded_argument_typed_def:
  decoded_argument_typed env limit ty =
    case ty of
      LocatedT CalldataLoc element =>
        (λv. ∃data length. v = ReferenceValue (CalldataReference data length element) ∧
          data + calldata_extent env element length ≤ limit ∧
          (if byte_sequence_type element ∨ (case element of ArrayT _ NONE => T | _ => F)
           then length < 2 ** 64 else length = calldata_length element))
    | LocatedT MemoryLoc element =>
        decoded_memory_typed env (LENGTH env.type_declarations) element
    | _ => decoded_memory_typed env (LENGTH env.type_declarations) ty
End

Triviality abi_type_located:
  abi_type env fuel (LocatedT loc ty) = abi_type env fuel ty
Proof
  simp[Once abi_type_def]
QED

Theorem decode_abi_argument_typed:
  abi_type_ok env ty ∧ head + abi_stride env ty ≤ input_size ∧ input_size ≤ bound ∧
  96 ≤ free ∧ reserved.base + reserved.reserve ≤ free ⇒
  decode_memory_result_typed free (decoded_argument_typed env (input_base + input_size) ty)
    (decode_abi_argument env ty bs input_size bound head input_base free reserved reach)
Proof
  rpt strip_tac >> simp[decode_abi_argument_def] >> IF_CASES_TAC
  >- simp[decode_memory_result_typed_def] >>
  Cases_on `ty` >>
  gvs[abi_type_ok_def, abi_scalar_type_def, is_stored_scalar_type_def,
      decoded_argument_typed_def, decode_memory_scalar_typed] >>
  rename1 `LocatedT loc element` >> Cases_on `loc` >>
  gvs[abi_type_ok_def, abi_scalar_type_def, is_stored_scalar_type_def,
      decoded_argument_typed_def, CONJUNCT2 (CONJUNCT2 (CONJUNCT2 decode_memory_typed))] >>
  simp[LET_THM] >> IF_CASES_TAC
  >- (Cases_on `element` >>
      TRY (rename1 `located_type_ok _ CalldataLoc (ArrayT inner array_len)` >> Cases_on `array_len`) >>
      fs[abi_type_located, abi_stride_def, is_dynamic_def, byte_sequence_type_def,
         calldata_extent_def, calldata_length_def, decode_memory_result_typed_def, LET_THM] >>
      decide_tac) >>
  Cases_on `element` >>
  TRY (rename1 `located_type_ok _ CalldataLoc (ArrayT inner array_len)` >> Cases_on `array_len`) >>
  gvs[abi_type_located, abi_stride_def, byte_sequence_type_def, calldata_extent_def, calldata_length_def,
      LET_THM] >>
  rpt (IF_CASES_TAC >> gvs[decode_memory_result_typed_def]) >> decide_tac
QED

Triviality abi_head_lengths_cons:
  head_lengths (abi_types env (LENGTH env.type_declarations) (ty :: tys)) head =
  head_lengths (abi_types env (LENGTH env.type_declarations) tys) (head + abi_stride env ty)
Proof
  simp[Once abi_type_def, head_lengths_def, abi_stride_def, LET_THM]
QED

Triviality decode_memory_reach:
  (∀env fuel ty bs total bound pos free band reach.
     reach ≤ total ⇒
     ∀v next last. decode_memory_value env fuel ty bs total bound pos free band reach = INL (v,next,last) ⇒
       last ≤ total) ∧
  (∀env fuel ty bs total bound data i n free band reach.
     reach ≤ total ∧ data + (i + n) * abi_stride env ty ≤ total ⇒
     ∀vs next last. decode_memory_elements env fuel ty bs total bound data i n free band reach = INL (vs,next,last) ⇒
       last ≤ total) ∧
  (∀env fuel tys bs total bound base head free band reach.
     reach ≤ total ∧ head_lengths (abi_types env (LENGTH env.type_declarations) tys) head ≤ total ⇒
     ∀vs next last. decode_memory_fields env fuel tys bs total bound base head free band reach = INL (vs,next,last) ⇒
       last ≤ total) ∧
  (∀env fuel ty bs total bound base head free band reach.
     reach ≤ total ∧ head + abi_stride env ty ≤ total ⇒
     ∀v next last. decode_memory_part env fuel ty bs total bound base head free band reach = INL (v,next,last) ⇒
       last ≤ total)
Proof
  ho_match_mp_tac decode_memory_value_ind >> rpt conj_tac
  >- suspend "value"
  >- suspend "elements"
  >- simp[Once decode_memory_value_def]
  >- suspend "fields"
  >- suspend "part"
QED

Resume decode_memory_reach[value]:
  rpt strip_tac >>
  qpat_x_assum ‘decode_memory_value _ _ _ _ _ _ _ _ _ _ = INL _’ mp_tac >>
  once_rewrite_tac[decode_memory_value_def] >>
  Cases_on ‘ty’ >>
  TRY (rename1 ‘ArrayT elem len’ >> Cases_on ‘len’) >>
  PURE_REWRITE_TAC
    [solidityASTTheory.sol_type_case_def, byte_sequence_type_def,
     solidityASTTheory.sol_type_distinct, optionTheory.option_case_def,
     LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss
    [solidityASTTheory.sol_type_case_def, solidityASTTheory.sol_type_distinct,
     solidityASTTheory.sol_type_11, optionTheory.option_case_def, byte_sequence_type_def,
     LET_THM, pairTheory.UNCURRY, pairTheory.PAIR_EQ, pairTheory.FST, pairTheory.SND,
     arithmeticTheory.NOT_GREATER]) >>
  simp_tac bool_ss
    [AllCaseEqs(), sumTheory.sum_distinct, sumTheory.INL_11, pairTheory.PAIR_EQ,
     arithmeticTheory.NOT_GREATER] >>
  rpt strip_tac >>
  rpt (qpat_x_assum ‘MAX _ _ = last’ (SUBST1_TAC o SYM)) >>
  asm_simp_tac bool_ss [arithmeticTheory.MAX_LE] >>
  gvs[arithmeticTheory.MAX_LE] >>
  rpt (qpat_x_assum ‘(if _ then _ else _) = INL _’ mp_tac >>
       simp_tac bool_ss
         [AllCaseEqs(), sumTheory.sum_distinct, sumTheory.INL_11, pairTheory.PAIR_EQ,
          arithmeticTheory.NOT_GREATER] >>
       rpt strip_tac) >>
  gvs[arithmeticTheory.MAX_LE] >>
  res_tac >> fs[Once head_lengths_add, arithmeticTheory.MAX_LE]
QED

Resume decode_memory_reach[elements]:
  rpt strip_tac >>
  rename1 ‘last ≤ input_size’ >>
  qpat_x_assum ‘decode_memory_elements _ _ _ _ _ _ _ _ _ _ _ _ = INL _’ mp_tac >>
  simp[Once decode_memory_value_def] >> IF_CASES_TAC >> simp[] >>
  BasicProvers.TOP_CASE_TAC >> simp[] >>
  rename1 ‘decode_memory_part _ _ _ _ _ _ _ _ _ _ _ = INL out’ >>
  PairCases_on ‘out’ >>
  simp_tac bool_ss
    [pairTheory.UNCURRY, AllCaseEqs(), sumTheory.sum_distinct, sumTheory.INL_11,
     pairTheory.PAIR_EQ] >>
  rpt strip_tac >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [sumTheory.INL_11, pairTheory.PAIR_EQ]) >>
  ‘data + i * abi_stride env ty + abi_stride env ty ≤ input_size’ by
    (qpat_x_assum ‘data + (i + n) * _ ≤ input_size’ mp_tac >>
     ‘1 ≤ n’ by decide_tac >>
     ‘abi_stride env ty ≤ n * abi_stride env ty’ by
       (qsuff_tac ‘1 * abi_stride env ty ≤ n * abi_stride env ty’ >- simp[] >>
        simp[arithmeticTheory.LE_MULT_RCANCEL]) >>
     ONCE_REWRITE_TAC[arithmeticTheory.RIGHT_ADD_DISTRIB] >> decide_tac) >>
  ‘i + 1 + (n - 1) = i + n’ by decide_tac >>
  res_tac >> fs[pairTheory.FORALL_PROD]
QED

Resume decode_memory_reach[fields]:
  rpt strip_tac >>
  rename1 ‘last ≤ input_size’ >>
  qpat_x_assum ‘head_lengths _ _ ≤ input_size’ (assume_tac o REWRITE_RULE [abi_head_lengths_cons]) >>
  ‘head + abi_stride env ty ≤ input_size’ by
    (qpat_x_assum ‘head_lengths _ _ ≤ input_size’ mp_tac >>
     ONCE_REWRITE_TAC[head_lengths_add] >> decide_tac) >>
  qpat_x_assum ‘decode_memory_fields _ _ _ _ _ _ _ _ _ _ _ = INL _’ mp_tac >>
  simp[Once decode_memory_value_def] >> BasicProvers.TOP_CASE_TAC >> simp[] >>
  rename1 ‘decode_memory_part _ _ _ _ _ _ _ _ _ _ _ = INL out’ >>
  PairCases_on ‘out’ >>
  simp_tac bool_ss
    [pairTheory.UNCURRY, AllCaseEqs(), sumTheory.sum_distinct, sumTheory.INL_11,
     pairTheory.PAIR_EQ] >>
  rpt strip_tac >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [sumTheory.INL_11, pairTheory.PAIR_EQ]) >>
  res_tac >> fs[pairTheory.FORALL_PROD]
QED

Resume decode_memory_reach[part]:
  rpt strip_tac >>
  qpat_x_assum ‘decode_memory_part _ _ _ _ _ _ _ _ _ _ _ = INL _’ mp_tac >>
  simp[Once decode_memory_value_def, LET_THM] >>
  rpt (IF_CASES_TAC >> gvs[]) >> strip_tac >>
  first_x_assum irule >> gvs[abi_stride_def, LET_THM, arithmeticTheory.MAX_LE] >> metis_tac[]
QED

Finalise decode_memory_reach

Triviality decode_abi_argument_reach:
  reach ≤ input_size ∧ head + abi_stride env ty ≤ input_size ∧
  decode_abi_argument env ty bs input_size bound head input_base free reserved reach =
    INL (v,next,last) ⇒ last ≤ input_size
Proof
  simp[decode_abi_argument_def, LET_THM] >> IF_CASES_TAC >> simp[] >>
  Cases_on ‘ty’ >> simp[] >>
  rpt (strip_tac >> drule_all (cj 1 decode_memory_reach) >> simp[]) >>
  rename1 ‘abi_stride env (LocatedT loc element)’ >> Cases_on ‘loc’ >>
  simp[LET_THM, abi_stride_def, abi_type_located] >>
  rpt (strip_tac >> drule_all (cj 1 decode_memory_reach) >> simp[])
  >~ [‘decode_memory_part’] >-
    (strip_tac >> irule (cj 4 decode_memory_reach) >>
     gvs[abi_stride_def, LET_THM] >> metis_tac[]) >>
  rpt (IF_CASES_TAC >> simp[]) >> simp[arithmeticTheory.MAX_LE] >> decide_tac
QED

Triviality decode_abi_arguments_reach:
  ∀tys head free reach vs last.
    reach ≤ input_size ∧
    head_lengths (abi_types env (LENGTH env.type_declarations) tys) head ≤ input_size ∧
    decode_abi_arguments env tys bs input_size bound head input_base free reserved reach =
      INL (vs,last) ⇒ last ≤ input_size
Proof
  Induct >> simp[decode_abi_arguments_def, head_lengths_def, abi_head_lengths_cons] >>
  rpt gen_tac >> rpt BasicProvers.TOP_CASE_TAC >> gvs[] >> strip_tac >>
  ‘head + abi_stride env h ≤ input_size’ by
    (qpat_x_assum ‘head_lengths _ _ ≤ input_size’ mp_tac >>
     ONCE_REWRITE_TAC[head_lengths_add] >> decide_tac) >>
  drule_all decode_abi_argument_reach >> strip_tac >> gvs[] >> res_tac
QED

Theorem decode_input_reach:
  decode_input env tys bs input_size bound input_base free reserved = INL (vs,last) ⇒
  last ≤ input_size
Proof
  simp[decode_input_def] >> IF_CASES_TAC >> simp[] >> strip_tac >>
  irule decode_abi_arguments_reach >>
  metis_tac[arithmeticTheory.NOT_GREATER, arithmeticTheory.ZERO_LESS_EQ]
QED

Triviality decode_abi_arguments_typed:
  ∀tys head free reach.
    EVERY (abi_type_ok env) tys ∧
    head_lengths (abi_types env (LENGTH env.type_declarations) tys) head ≤ input_size ∧
    input_size ≤ bound ∧ 96 ≤ free ∧ reserved.base + reserved.reserve ≤ free ⇒
    case decode_abi_arguments env tys bs input_size bound head input_base free reserved reach of
      INL (vs, _) => LIST_REL (decoded_argument_typed env (input_base + input_size)) tys vs
    | INR c => c = RevertCompletion [] ∨ c = PanicCompletion 65 ∨
      c = InvalidCompletion "unsupported: reserved or out-of-range memory"
Proof
  Induct_on `tys` >> rpt gen_tac >> simp[abi_head_lengths_cons] >> strip_tac
  >- simp[decode_abi_arguments_def] >>
  `head + abi_stride env h ≤ input_size` by
    (qpat_x_assum `head_lengths _ _ ≤ input_size` mp_tac >>
     simp[Once head_lengths_add]) >>
  drule_all decode_abi_argument_typed >>
  disch_then (qspecl_then [`reach`, `input_base`, `bs`] assume_tac) >>
  pure_once_rewrite_tac[decode_abi_arguments_def] >>
  Cases_on `decode_abi_argument env h bs input_size bound head input_base free reserved reach` >>
  gvs[decode_memory_result_typed_def] >>
  rename1 `decode_abi_argument _ _ _ _ _ _ _ _ _ _ = INL arg` >>
  PairCases_on `arg` >> gvs[] >>
  `96 ≤ arg1 ∧ reserved.base + reserved.reserve ≤ arg1` by decide_tac >>
  first_x_assum drule_all >> disch_then (qspec_then `arg2` assume_tac) >>
  Cases_on `decode_abi_arguments env tys bs input_size bound (head + abi_stride env h)
    input_base arg1 reserved arg2` >> gvs[] >>
  rename1 `decode_abi_arguments _ _ _ _ _ _ _ _ _ _ = INL rest_values` >>
  PairCases_on `rest_values` >> gvs[]
QED

Theorem decode_input_typed:
  EVERY (abi_type_ok env) tys ∧ input_size ≤ bound ∧
  96 ≤ free ∧ reserved.base + reserved.reserve ≤ free ⇒
  case decode_input env tys bs input_size bound input_base free reserved of
    INL (vs, _) => LIST_REL (decoded_argument_typed env (input_base + input_size)) tys vs
  | INR c => c = RevertCompletion [] ∨ c = PanicCompletion 65 ∨
      c = InvalidCompletion "unsupported: reserved or out-of-range memory"
Proof
  rw[decode_input_def] >> irule decode_abi_arguments_typed >> simp[]
QED

Theorem decode_arguments_typed:
  EVERY (abi_type_ok env) tys ∧ 96 ≤ free ∧ reserved.base + reserved.reserve ≤ free ⇒
  case decode_arguments env tys bs input_base free reserved of
    INL vs => LIST_REL (decoded_argument_typed env (input_base + LENGTH bs)) tys vs
  | INR c => c = RevertCompletion [] ∨ c = PanicCompletion 65 ∨
      c = InvalidCompletion "unsupported: reserved or out-of-range memory"
Proof
  strip_tac >> simp[decode_arguments_def] >>
  mp_tac (Q.INST [`input_size` |-> `LENGTH (bs : 8 word list)`,
                  `bound` |-> `LENGTH (bs : 8 word list)`] decode_input_typed) >>
  simp[] >>
  Cases_on `decode_input env tys bs (LENGTH bs) (LENGTH bs) input_base free reserved` >> simp[] >>
  rename1 `decode_input _ _ _ _ _ _ _ _ = INL decoded` >> PairCases_on `decoded` >> simp[]
QED
