Theory solidityABISizeSafety
Ancestors
  contractABI solidityABI solidityCoreFlow solidityCoreWf solidityStorageSafety
  solidityStorage solidityAST arithmetic
Libs
  wordsLib

Triviality encoded_abi_parts_bound:
  ∀parts head tail.
    LENGTH (FST (encoded_abi_parts head tail parts)) +
    LENGTH (SND (encoded_abi_parts head tail parts)) ≤
    SUM (MAP (λp. LENGTH (SND p) + 32) parts)
Proof
  Induct >> simp[encoded_abi_parts_def] >>
  gen_tac >> PairCases_on ‘h’ >>
  simp[encoded_abi_parts_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  rpt gen_tac >> Cases_on ‘is_dynamic h0’ >>
  full_simp_tac (srw_ss() ++ wordsLib.SIZES_ss) [] >>
  qpat_assum ‘∀head tail. _’ (qspecl_then [‘head’,‘tail + LENGTH h1’] mp_tac) >>
  qpat_assum ‘∀head tail. _’ (qspecl_then [‘head’,‘tail’] mp_tac) >>
  decide_tac
QED

Theorem encoded_abi_tuple_bound:
  LENGTH (encoded_abi_tuple parts) ≤ SUM (MAP (λp. LENGTH (SND p) + 32) parts)
Proof
  simp[encoded_abi_tuple_def, LET_THM, pairTheory.ELIM_UNCURRY, encoded_abi_parts_bound]
QED

Theorem enc_tuple_length_bound:
  ∀types values head tail heads tails.
    LENGTH types = LENGTH values ⇒
    LENGTH (enc_tuple head tail types values heads tails) ≤
      SUM (MAP LENGTH heads) + SUM (MAP LENGTH tails) +
      SUM (MAP (λ(t,v). LENGTH (enc t v) + 32) (ZIP (types,values)))
Proof
  Induct >> Cases_on ‘values’ >>
  simp[Once enc_def, rich_listTheory.LENGTH_FLAT, listTheory.SUM_APPEND,
       listTheory.REV_REVERSE_LEM, listTheory.MAP_REVERSE, rich_listTheory.SUM_REVERSE,
       simpLib.Excl "enc_def"] >>
  rpt strip_tac >> rename1 ‘enc_tuple _ _ types vs _ _’ >>
  rename1 ‘is_dynamic part_ty’ >> Cases_on ‘is_dynamic part_ty’ >>
  full_simp_tac (srw_ss() ++ wordsLib.SIZES_ss) [] >>
  qmatch_goalsub_abbrev_tac ‘enc_tuple hl tl types vs hds tls’ >>
  first_x_assum (qspecl_then [‘vs’,‘hl’,‘tl’,‘hds’,‘tls’] mp_tac) >>
  simp[Abbr ‘hl’, Abbr ‘tl’, Abbr ‘hds’, Abbr ‘tls’] >> decide_tac
QED

Definition abi_tree_encoding_bounded_def:
  abi_tree_encoding_bounded env fuel ty v ⇔
    ∀a. value_abi_value env ty v = SOME a ⇒
      LENGTH (enc (abi_type env fuel ty) a) ≤ abi_encoded_size_bound env fuel ty
End

Triviality scalar_abi_size:
  abi_scalar_type ty ∧ scalar_has_type env ty v ∧ abi_value ty (ScalarValue v) = SOME a ⇒
  LENGTH (enc (abi_type env fuel ty) a) ≤ 32
Proof
  Cases_on ‘ty’ >> simp[abi_scalar_type_def] >> Cases_on ‘v’ >> strip_tac >>
  gvs[abi_scalar_type_def, scalar_has_type_def, elementary_scalar_has_type_def,
      abi_value_def, Once abi_type_def,
      AllCaseEqs(), listTheory.LENGTH_TAKE_EQ, solidityScalarTheory.num_to_bytes_length] >>
  rw[] >>
  decide_tac
QED

Theorem abi_tree_scalar_encoding_bounded:
  abi_scalar_type ty ∧ scalar_has_type env ty v ⇒
  abi_tree_encoding_bounded env fuel ty (ScalarValue v)
Proof
  simp[abi_tree_encoding_bounded_def] >> strip_tac >>
  Cases_on ‘ty’ >>
  gvs[abi_scalar_type_def, Once value_abi_value_def, Once abi_encoded_size_bound_def] >>
  rpt strip_tac >> irule scalar_abi_size >> simp[abi_scalar_type_def] >>
  metis_tac[]
QED

Theorem abi_tree_bytes_encoding_bounded:
  byte_sequence_type ty ∧ LENGTH bs < 2 ** 64 ⇒
  abi_tree_encoding_bounded env fuel ty (ScalarValue (BytesValue bs))
Proof
  simp[byte_sequence_type_def, abi_tree_encoding_bounded_def] >> strip_tac >>
  gvs[Once value_abi_value_def, abi_value_def, Once abi_type_def] >>
  simp[Once abi_encoded_size_bound_def, LET_THM] >>
  ‘ceil32 (LENGTH bs) ≤ LENGTH bs + 31’ by
    (simp[ceil32_def] >>
     qspec_then ‘LENGTH bs + 31’ mp_tac
       (SIMP_RULE (srw_ss()) [] (Q.SPEC ‘32’ arithmeticTheory.DIVISION)) >>
     simp[Once arithmeticTheory.MULT_COMM] >> decide_tac) >>
  full_simp_tac (srw_ss() ++ wordsLib.SIZES_ss) [] >> decide_tac
QED

Triviality abi_tree_field_encodings_bound:
  ∀tys vs parts.
    LIST_REL (abi_tree_encoding_bounded env fuel) tys vs ∧
    fields_abi_value env tys vs = SOME parts ⇒
    LENGTH (abi_types env fuel tys) = LENGTH parts ∧
    SUM (MAP (λ(t,v). LENGTH (enc t v) + 32) (ZIP (abi_types env fuel tys,parts))) ≤
      abi_encoded_tuple_bound env fuel tys
Proof
  Induct >> Cases_on ‘vs’ >>
  simp[Once value_abi_value_def, cj 2 abi_type_def, cj 3 abi_type_def,
       cj 2 abi_encoded_size_bound_def, cj 3 abi_encoded_size_bound_def] >>
  rpt strip_tac >> gvs[AllCaseEqs(), LET_THM] >>
  fs[abi_tree_encoding_bounded_def] >> res_tac >> gvs[] >> decide_tac
QED

Triviality values_abi_value_fields:
  ∀vs. values_abi_value env ty vs =
    fields_abi_value env (REPLICATE (LENGTH vs) ty) vs
Proof
  Induct >> simp (tl (CONJUNCTS value_abi_value_def))
QED

Triviality abi_types_replicate:
  ∀n. abi_types env fuel (REPLICATE n ty) = REPLICATE n (abi_type env fuel ty)
Proof
  Induct >> simp[cj 2 abi_type_def, cj 3 abi_type_def]
QED

Triviality abi_encoded_tuple_bound_replicate:
  ∀n. abi_encoded_tuple_bound env fuel (REPLICATE n ty) =
      n * (32 + abi_encoded_size_bound env fuel ty)
Proof
  Induct >> simp[cj 2 abi_encoded_size_bound_def, cj 3 abi_encoded_size_bound_def,
                 arithmeticTheory.MULT_CLAUSES]
QED

Theorem abi_tree_struct_encoding_bounded:
  lookup_struct env id = SOME fields ∧ fuel ≠ 0 ∧
  LIST_REL (abi_tree_encoding_bounded env (fuel - 1)) (MAP SND fields) vs ⇒
  abi_tree_encoding_bounded env fuel (StructT id) (TupleValue vs)
Proof
  strip_tac >> simp[abi_tree_encoding_bounded_def, Once value_abi_value_def] >>
  Cases_on ‘fields_abi_value env (MAP SND fields) vs’ >> gvs[] >>
  simp[Once abi_type_def, Once abi_encoded_size_bound_def, LET_THM] >>
  drule_all abi_tree_field_encodings_bound >> strip_tac >>
  irule arithmeticTheory.LESS_EQ_TRANS >>
  irule_at Any (SIMP_RULE (srw_ss()) [] (Q.SPECL [‘types’,‘values’,‘head’,‘tail’,‘[]’,‘[]’]
    enc_tuple_length_bound)) >>
  gvs[]
QED

Theorem abi_tree_array_encoding_bounded:
  EVERY (abi_tree_encoding_bounded env fuel ty) vs ∧
  (case len of NONE => LENGTH vs < 2 ** 64 | SOME n => LENGTH vs = n) ⇒
  abi_tree_encoding_bounded env fuel (ArrayT ty len) (TupleValue vs)
Proof
  strip_tac >> simp[abi_tree_encoding_bounded_def, Once value_abi_value_def] >>
  simp[values_abi_value_fields] >>
  Cases_on ‘fields_abi_value env (REPLICATE (LENGTH vs) ty) vs’ >> simp[] >>
  ‘LIST_REL (abi_tree_encoding_bounded env fuel) (REPLICATE (LENGTH vs) ty) vs’ by
    (qpat_x_assum ‘EVERY _ vs’ mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >> Induct_on ‘vs’ >> simp[]) >>
  drule_all abi_tree_field_encodings_bound >>
  simp[abi_types_replicate, abi_encoded_tuple_bound_replicate] >> strip_tac >>
  rename1 ‘fields_abi_value _ _ _ = SOME encoded’ >>
  Cases_on ‘len’ >>
  pure_once_rewrite_tac[abi_type_def, abi_encoded_size_bound_def] >>
  gvs[LET_THM] >>
  qmatch_goalsub_abbrev_tac ‘LENGTH (enc_tuple hl 0 ts encoded hs [])’ >>
  mp_tac (Q.SPECL [‘ts’,‘encoded’,‘hl’,‘0’,‘hs’,‘[]’] enc_tuple_length_bound) >>
  full_simp_tac (srw_ss() ++ wordsLib.SIZES_ss) [Abbr ‘ts’, Abbr ‘hl’, Abbr ‘hs’] >>
  strip_tac >> fs[] >>
  ‘LENGTH (encoded : abi_value list) * (abi_encoded_size_bound env fuel ty + 32) ≤
   2 ** 64 * (abi_encoded_size_bound env fuel ty + 32)’ by
    simp[arithmeticTheory.LE_MULT_RCANCEL] >>
  qpat_x_assum ‘LENGTH encoded * _ ≤ _’ (assume_tac o numLib.REDUCE_RULE) >> decide_tac
QED
Triviality storage_byte_data_bound:
  length < 2 ** 64 ⇒ LENGTH (storage_byte_data accounts addr slot length) ≤ 2 ** 64 + 32
Proof
  simp[storage_byte_data_def, storage_byte_range_length, listTheory.LENGTH_TAKE_EQ] >>
  IF_CASES_TAC >> simp[storage_byte_range_length] >>
  ‘32 * ((length + 31) DIV 32) ≤ length + 31’ by
    (qspec_then ‘length + 31’ mp_tac
       (SIMP_RULE (srw_ss()) [] (Q.SPEC ‘32’ arithmeticTheory.DIVISION)) >>
     simp[Once arithmeticTheory.MULT_COMM] >> decide_tac) >>
  decide_tac
QED

Triviality empty_storage_byte_data_length[simp]:
  LENGTH (storage_byte_data accounts addr slot 0) = 32
Proof
  simp[storage_byte_data_def, storage_byte_range_length, listTheory.LENGTH_TAKE_EQ]
QED

Triviality stored_scalar_abi_size:
  is_stored_scalar_type ty ∧ read_storage env accounts addr slot offset ty = SOME v ∧
  abi_value ty (ScalarValue v) = SOME a ⇒
  LENGTH (enc (abi_type env 0 ty) a) ≤ abi_encoded_size_bound env fuel ty
Proof
  strip_tac >> drule read_storage_scalar_typed >> strip_tac >>
  ‘abi_scalar_type ty’ by
    (Cases_on ‘ty’ >> gvs[abi_scalar_type_def, abi_value_def] >>
     Cases_on ‘v’ >> gvs[abi_value_def, AllCaseEqs()] >>
     Cases_on ‘f’ >> gvs[abi_value_def]) >>
  drule_all scalar_abi_size >> disch_then (qspec_then ‘0’ mp_tac) >>
  Cases_on ‘ty’ >> gvs[abi_scalar_type_def, Once abi_encoded_size_bound_def]
QED

Theorem abi_spill_bound:
  (∀src ty a. abi_spill src ty a ≤ 32) ∧
  (∀src tys vs n. parts_spill src tys vs = SOME n ⇒ n ≤ 32)
Proof
  ‘∀src n. padded_bytes_spill src n ≤ 32’ by
    (Cases >> rw[padded_bytes_spill_def] >>
     ‘n MOD 32 < 32’ by simp[] >> decide_tac) >>
  ho_match_mp_tac abi_spill_ind >>
  rw[abi_spill_def, later_spill_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[AllCaseEqs()]) >>
  Cases_on ‘parts_spill src tys vs’ >> gvs[] >>
  metis_tac[]
QED

Theorem last_spill_bound:
  EVERY (λ(_,bs). LENGTH bs ≤ 32) parts ⇒ LENGTH (last_spill parts) ≤ 32
Proof
  Induct_on ‘parts’ >> simp[last_spill_def] >>
  gen_tac >> PairCases_on ‘h’ >> rw[last_spill_def]
QED

Triviality storage_byte_encoding_size:
  byte_sequence_type ty ∧
  FST (storage_abi_value env fuel accounts addr slot ty) = INL (a, bs, sp) ⇒
  LENGTH bs ≤ abi_encoded_size_bound env fuel ty ∧ LENGTH sp ≤ 32
Proof
  simp[Once storage_abi_value_def] >> strip_tac >>
  gvs[byte_sequence_type_def, LET_THM, AllCaseEqs()] >>
  gvs[abi_value_def, LET_THM, AllCaseEqs(), Once abi_encoded_size_bound_def] >>
  Cases_on ‘storage_byte_length accounts addr slot’ >> gvs[] >>
  rename1 ‘storage_byte_length _ _ _ = INL length’ >>
  Cases_on ‘2 ** 64 ≤ length’ >> gvs[] >> Cases_on ‘length = 0’ >> gvs[] >>
  Cases_on ‘32 ≤ length’ >> gvs[] >>
  full_simp_tac (srw_ss() ++ wordsLib.SIZES_ss) [] >>
  ‘LENGTH (storage_byte_data accounts addr slot length) ≤ 2 ** 64 + 32’ by
    (irule storage_byte_data_bound >> gvs[]) >>
  fs[] >> decide_tac
QED

Theorem storage_abi_encoded_size:
  (∀env fuel accounts addr slot ty a bs sp.
    FST (storage_abi_value env fuel accounts addr slot ty) = INL (a, bs, sp) ⇒
    LENGTH bs ≤ abi_encoded_size_bound env fuel ty ∧ LENGTH sp ≤ 32) ∧
  (∀env fuel accounts addr data ty i n parts.
    FST (storage_abi_elements env fuel accounts addr data ty i n) = INL parts ⇒
    SUM (MAP (λ(a,bs,sp). LENGTH bs + 32) parts) ≤
      n * (32 + abi_encoded_size_bound env fuel ty) ∧
    EVERY (λ(a,bs,sp). LENGTH sp ≤ 32) parts) ∧
  (∀env fuel accounts addr slot layout fields parts.
    FST (storage_abi_fields env fuel accounts addr slot layout fields) = INL parts ⇒
    SUM (MAP (λ(a,(t,bs),sp). LENGTH bs + 32) parts) ≤
      abi_encoded_tuple_bound env fuel (MAP SND fields) ∧
    EVERY (λ(a,tbs,sp). LENGTH sp ≤ 32) parts)
Proof
  ho_match_mp_tac storage_abi_value_ind >> rpt conj_tac
  >- suspend "value"
  >- suspend "elements"
  >- simp[Once storage_abi_value_def, Once abi_encoded_size_bound_def]
  >- suspend "fields"
QED

Resume storage_abi_encoded_size[value]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  Cases_on ‘byte_sequence_type ty’ >- metis_tac[storage_byte_encoding_size] >>
  simp[Once storage_abi_value_def] >>
  Cases_on ‘ty’ >> gvs[byte_sequence_type_def] >>
  rpt (FIRST [pairarg_tac, BasicProvers.TOP_CASE_TAC] >> gvs[LET_THM]) >>
  rw[] >> gvs[AllCaseEqs()] >>
  pure_once_rewrite_tac[abi_encoded_size_bound_def] >> gvs[storage_array_data_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  FIRST [
    irule last_spill_bound >>
    gvs[listTheory.EVERY_MAP, combinTheory.o_DEF, pairTheory.ELIM_UNCURRY],
    qmatch_goalsub_abbrev_tac ‘LENGTH (encoded_abi_tuple bodies)’ >>
    mp_tac (Q.SPEC ‘bodies’ (GEN_ALL encoded_abi_tuple_bound)) >>
    fs[Abbr ‘bodies’, listTheory.MAP_MAP_o, combinTheory.o_DEF, pairTheory.ELIM_UNCURRY] >>
    strip_tac
  ] >>
  irule arithmeticTheory.LESS_EQ_TRANS >>
  qpat_assum ‘LENGTH _ ≤ SUM _’ (irule_at Any) >>
  gvs[] >>
  irule arithmeticTheory.LESS_EQ_TRANS >>
  qpat_assum ‘SUM _ ≤ _’ (irule_at Any) >>
  simp[arithmeticTheory.LE_MULT_RCANCEL]
QED

Resume storage_abi_encoded_size[elements]:
  rpt gen_tac >> strip_tac >> gen_tac >>
  simp[Once storage_abi_value_def] >> Cases_on ‘n = 0’ >> gvs[] >>
  Cases_on ‘storage_element_location env data ty i’ >> gvs[] >>
  BasicProvers.TOP_CASE_TAC >> gvs[LET_THM] >>
  rpt (FIRST [pairarg_tac, BasicProvers.TOP_CASE_TAC] >> gvs[LET_THM]) >>
  rw[] >> gvs[AllCaseEqs()]
  >~ [‘is_stored_scalar_type ty’] >-
    (‘LENGTH (enc (abi_type env 0 ty) a) ≤ abi_encoded_size_bound env fuel ty’ by
      metis_tac[stored_scalar_abi_size] >>
     ‘n = SUC (n - 1)’ by decide_tac >>
     pop_assum (fn th => CONV_TAC (RAND_CONV (LAND_CONV (REWR_CONV th)))) >>
     fs[arithmeticTheory.MULT_CLAUSES] >> decide_tac) >>
  PairCases_on ‘x’ >> gvs[] >>
  ‘n = SUC (n - 1)’ by decide_tac >>
  pop_assum (fn th => CONV_TAC (RAND_CONV (LAND_CONV (REWR_CONV th)))) >>
  fs[arithmeticTheory.MULT_CLAUSES] >> decide_tac
QED

Resume storage_abi_encoded_size[fields]:
  rpt gen_tac >> strip_tac >> gen_tac >>
  simp[Once storage_abi_value_def] >>
  Cases_on ‘ALOOKUP (MAP (λv. (v.state_id, v)) layout) f’ >> gvs[] >>
  rpt (FIRST [pairarg_tac, BasicProvers.TOP_CASE_TAC] >> gvs[LET_THM]) >>
  rw[] >> gvs[AllCaseEqs()]
  >~ [‘is_stored_scalar_type ty’] >-
    (‘LENGTH (enc (abi_type env 0 ty) q) ≤ abi_encoded_size_bound env fuel ty’ by
      metis_tac[stored_scalar_abi_size] >>
     pure_once_rewrite_tac[abi_encoded_size_bound_def] >> decide_tac) >>
  pure_once_rewrite_tac[abi_encoded_size_bound_def] >> decide_tac
QED

Finalise storage_abi_encoded_size

Triviality indexed_parts_defined:
  ∀ts vs. LIST_REL (λt v. ∀bs. IS_SOME (indexed_data t v bs)) ts vs ⇒
    ∀bs pos. IS_SOME (indexed_parts ts vs bs pos)
Proof
  Induct >> Cases_on ‘vs’ >>
  simp[Once (LIST_CONJ (tl (CONJUNCTS indexed_data_def))), LET_THM] >>
  rpt strip_tac >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[optionTheory.IS_SOME_EXISTS]) >>
  metis_tac[optionTheory.NOT_NONE_SOME]
QED

Triviality indexed_array_defined:
  EVERY (λv. ∀bs. IS_SOME (indexed_data t v bs)) vs ⇒
  ∀bs. IS_SOME (indexed_data (Array len t) (ListV vs) bs)
Proof
  ‘∀vs. EVERY (λv. ∀bs. IS_SOME (indexed_data t v bs)) vs ⇒
    LIST_REL (λa v. ∀bs. IS_SOME (indexed_data a v bs)) (REPLICATE (LENGTH vs) t) vs’ by
    (Induct >> simp[]) >>
  strip_tac >> simp[Once indexed_data_def] >> metis_tac[indexed_parts_defined]
QED

Triviality abi_scalar_value_is_leaf:
  ∀ty v vs. abi_value ty v ≠ SOME (ListV vs)
Proof
  Induct >> Cases_on ‘v’ >> gvs[abi_value_def] >>
  rpt strip_tac >>
  TRY (rename1 ‘ScalarValue scalar’ >> Cases_on ‘scalar’ >> gvs[abi_value_def]) >>
  rename1 ‘FunctionT fnkind _ _ _’ >> Cases_on ‘fnkind’ >> gvs[abi_value_def]
QED

Triviality abi_scalar_indexed_data_defined:
  abi_value ty v = SOME a ⇒ ∀t bs. IS_SOME (indexed_data t a bs)
Proof
  Cases_on ‘a’ >> simp[abi_scalar_value_is_leaf, Once indexed_data_def] >>
  rpt strip_tac >> IF_CASES_TAC >> simp[]
QED

Theorem value_abi_indexed_data_defined:
  (∀env ty v fuel a.
     abi_object_leaves_ok env fuel ty ∧ value_abi_value env ty v = SOME a ⇒
     ∀bs. IS_SOME (indexed_data (abi_type env fuel ty) a bs)) ∧
  (∀env ty vs fuel values.
     abi_object_leaves_ok env fuel ty ∧ values_abi_value env ty vs = SOME values ⇒
     EVERY (λa. ∀bs. IS_SOME (indexed_data (abi_type env fuel ty) a bs)) values) ∧
  (∀env tys vs fuel values.
     abi_object_fields_ok env fuel tys ∧ fields_abi_value env tys vs = SOME values ⇒
     LIST_REL (λt a. ∀bs. IS_SOME (indexed_data t a bs)) (abi_types env fuel tys) values)
Proof
  ho_match_mp_tac value_abi_value_ind >> rpt conj_tac
  >- suspend "value"
  >- simp[cj 2 value_abi_value_def]
  >- (simp[Once (cj 3 value_abi_value_def), AllCaseEqs()] >> rw[] >> simp[] >> metis_tac[])
  >- simp[cj 4 value_abi_value_def, cj 2 abi_type_def]
  >- (simp[Once (cj 5 value_abi_value_def), cj 3 abi_type_def, AllCaseEqs()] >> rw[] >>
      qpat_x_assum ‘abi_object_fields_ok _ _ (_::_)’
        (strip_assume_tac o SIMP_RULE (srw_ss()) [Once abi_object_leaves_ok_def]) >>
      simp[] >> metis_tac[])
  >- simp[cj 6 value_abi_value_def] >>
  simp[cj 7 value_abi_value_def]
QED

Resume value_abi_indexed_data_defined[value]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  Cases_on ‘ty’ >> Cases_on ‘v’ >>
  simp[Once value_abi_value_def, Once abi_object_leaves_ok_def, byte_sequence_type_def,
       AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  TRY (drule abi_scalar_indexed_data_defined >> simp[] >> NO_TAC)
  >- (simp[Once abi_type_def] >> irule indexed_array_defined >> metis_tac[]) >>
  simp[Once abi_type_def, Once indexed_data_def] >>
  irule indexed_parts_defined >> metis_tac[]
QED

Finalise value_abi_indexed_data_defined

Theorem storage_abi_indexed_data_defined:
  (∀env fuel accounts addr slot ty depth a body sp.
     abi_object_leaves_ok env depth ty ∧
     FST (storage_abi_value env fuel accounts addr slot ty) = INL (a, body, sp) ⇒
     ∀bs. IS_SOME (indexed_data (abi_type env depth ty) a bs)) ∧
  (∀env fuel accounts addr data ty i n depth parts.
     abi_object_leaves_ok env depth ty ∧
     FST (storage_abi_elements env fuel accounts addr data ty i n) = INL parts ⇒
     EVERY (λa. ∀bs. IS_SOME (indexed_data (abi_type env depth ty) a bs)) (MAP FST parts)) ∧
  (∀env fuel accounts addr slot layout fields depth parts.
     abi_object_fields_ok env depth (MAP SND fields) ∧
     FST (storage_abi_fields env fuel accounts addr slot layout fields) = INL parts ⇒
     LIST_REL (λt a. ∀bs. IS_SOME (indexed_data t a bs))
       (abi_types env depth (MAP SND fields)) (MAP FST parts))
Proof
  ho_match_mp_tac storage_abi_value_ind >> rpt conj_tac
  >- suspend "value"
  >- suspend "elements"
  >- simp[Once storage_abi_value_def, Once abi_type_def]
  >- suspend "fields"
QED

Resume storage_abi_indexed_data_defined[value]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  simp[Once storage_abi_value_def] >> Cases_on ‘byte_sequence_type ty’
  >- (Cases_on ‘storage_byte_length accounts addr slot’ >> gvs[LET_THM] >>
      rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> strip_tac >> gvs[] >>
      drule abi_scalar_indexed_data_defined >> simp[]) >>
  simp[] >> Cases_on ‘ty’ >> gvs[] >>
  pure_once_rewrite_tac[abi_object_leaves_ok_def] >>
  rpt (FIRST [pairarg_tac, BasicProvers.TOP_CASE_TAC] >> gvs[LET_THM]) >>
  rpt strip_tac >> gvs[AllCaseEqs()] >> simp[Once abi_type_def] >>
  FIRST [irule indexed_array_defined, simp[Once indexed_data_def] >> irule indexed_parts_defined] >>
  metis_tac[pairTheory.FST]
QED

Resume storage_abi_indexed_data_defined[elements]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  simp[Once storage_abi_value_def] >> Cases_on ‘n = 0’ >> gvs[] >>
  Cases_on ‘storage_element_location env data ty i’ >> gvs[] >>
  BasicProvers.TOP_CASE_TAC >> gvs[LET_THM] >>
  rpt (FIRST [pairarg_tac, BasicProvers.TOP_CASE_TAC] >> gvs[LET_THM]) >>
  rw[] >> gvs[AllCaseEqs()] >>
  TRY (drule abi_scalar_indexed_data_defined >> simp[] >> NO_TAC) >>
  PairCases_on ‘x’ >> gvs[] >> metis_tac[pairTheory.FST]
QED

Resume storage_abi_indexed_data_defined[fields]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  simp[Once storage_abi_value_def] >>
  Cases_on ‘ALOOKUP (MAP (λv. (v.state_id, v)) layout) f’ >> gvs[] >>
  rpt (FIRST [pairarg_tac, BasicProvers.TOP_CASE_TAC] >> gvs[LET_THM]) >>
  rw[] >> gvs[AllCaseEqs(), cj 3 abi_type_def] >>
  qpat_x_assum ‘abi_object_fields_ok _ _ (_::_)’
    (strip_assume_tac o SIMP_RULE (srw_ss()) [Once abi_object_leaves_ok_def]) >>
  TRY (drule abi_scalar_indexed_data_defined >> simp[] >> NO_TAC) >>
  metis_tac[pairTheory.FST]
QED

Finalise storage_abi_indexed_data_defined
