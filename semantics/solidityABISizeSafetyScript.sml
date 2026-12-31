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
