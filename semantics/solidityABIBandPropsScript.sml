Theory solidityABIBandProps
Ancestors
  arithmetic list solidityABI

Theorem input_bytes_prefix[local]:
  pos + n ≤ reach ∧ TAKE reach bs1 = TAKE reach bs2 ⇒
  input_bytes bs1 pos n = input_bytes bs2 pos n
Proof
  strip_tac >>
  ‘TAKE n (DROP pos bs1) = TAKE n (DROP pos bs2)’ suffices_by
    simp[input_bytes_def] >>
  ‘MIN (pos + n) reach = pos + n’ by (simp[arithmeticTheory.MIN_DEF] >> decide_tac) >>
  ‘TAKE (pos + n) bs1 = TAKE (pos + n) bs2’ by
    (qpat_x_assum ‘TAKE reach bs1 = _’
       (mp_tac o AP_TERM (Term ‘TAKE (pos + n) : word8 list -> word8 list’)) >>
     simp[listTheory.TAKE_TAKE_MIN]) >>
  pop_assum (mp_tac o AP_TERM (Term ‘DROP pos : word8 list -> word8 list’)) >>
  simp[listTheory.DROP_TAKE]
QED

Theorem input_word_prefix[local]:
  pos + 32 ≤ reach ∧ TAKE reach bs1 = TAKE reach bs2 ⇒
  input_word bs1 pos = input_word bs2 pos
Proof
  strip_tac >> drule_all input_bytes_prefix >> simp[input_word_def]
QED

Theorem input_word_prefix_rule[local]:
  TAKE reach bs = TAKE reach bs2 ⇒
  ∀pos. pos + 32 ≤ reach ⇒ input_word bs2 pos = input_word bs pos
Proof
  metis_tac[input_word_prefix]
QED

Theorem decode_memory_reach_monotone[local]:
  (∀env fuel ty bs total bound pos free band reach v next last.
     decode_memory_value env fuel ty bs total bound pos free band reach = INL (v, next, last) ⇒
     reach ≤ last) ∧
  (∀env fuel element bs total bound data i n free band reach vs next last.
     decode_memory_elements env fuel element bs total bound data i n free band reach =
       INL (vs, next, last) ⇒ reach ≤ last) ∧
  (∀env fuel tys bs total bound base src free band reach vs next last.
     decode_memory_fields env fuel tys bs total bound base src free band reach =
       INL (vs, next, last) ⇒ reach ≤ last) ∧
  (∀env fuel ty bs total bound base src free band reach v next last.
     decode_memory_part env fuel ty bs total bound base src free band reach =
       INL (v, next, last) ⇒ reach ≤ last)
Proof
  ho_match_mp_tac decode_memory_value_ind >> rpt strip_tac >>
  first_x_assum mp_tac >> once_rewrite_tac[decode_memory_value_def]
  >~ [‘byte_sequence_type ty’] >- (
    Cases_on ‘ty’ >>
    PURE_REWRITE_TAC
      [solidityASTTheory.sol_type_case_def, solidityCoreWfTheory.byte_sequence_type_def,
       solidityASTTheory.sol_type_distinct, LET_THM, pairTheory.UNCURRY] >>
    simp_tac bool_ss [] >>
    simp_tac bool_ss
      [AllCaseEqs(), sumTheory.sum_distinct, sumTheory.INL_11, pairTheory.PAIR_EQ,
       arithmeticTheory.MAX_LE, pairTheory.UNCURRY] >>
    rpt strip_tac >>
    rpt (qpat_x_assum ‘MAX _ _ = last’ (SUBST1_TAC o SYM)) >>
    simp_tac bool_ss [pairTheory.FST, pairTheory.SND, arithmeticTheory.MAX_LE, arithmeticTheory.LESS_EQ_REFL] >>
    RULE_ASSUM_TAC (SIMP_RULE bool_ss
      [solidityASTTheory.sol_type_case_def, solidityCoreWfTheory.byte_sequence_type_def,
       solidityASTTheory.sol_type_distinct, LET_THM, pairTheory.UNCURRY,
       pairTheory.PAIR_EQ, pairTheory.FST, pairTheory.SND]) >>
    rpt (qpat_x_assum ‘v' = (_, _, _)’ SUBST_ALL_TAC)
    >~ [‘decode_memory_elements env fuel s bs _ _ _ _ _ _ _ _ = INL _’] >-
      (Cases_on ‘o'’ >>
       fs[optionTheory.option_case_def, pairTheory.FST, pairTheory.SND,
          solidityASTTheory.sol_type_11] >>
       res_tac >> fs[arithmeticTheory.MAX_LE]) >>
    res_tac >> fs[]) >>
  simp[LET_THM] >>
  rpt BasicProvers.TOP_CASE_TAC >> gvs[pairTheory.FORALL_PROD] >>
  strip_tac >> gvs[] >> res_tac >> fs[arithmeticTheory.MAX_LE] >> decide_tac
QED

Theorem take_prefix_agrees[local]:
  n ≤ reach ∧ TAKE reach bs1 = TAKE reach bs2 ⇒ TAKE n bs1 = TAKE n bs2
Proof
  strip_tac >>
  ‘MIN n reach = n’ by (simp[MIN_DEF] >> decide_tac) >>
  qpat_x_assum ‘TAKE reach bs1 = _’
     (mp_tac o AP_TERM (Term ‘TAKE n : 'a list -> 'a list’)) >>
  simp[TAKE_TAKE_MIN]
QED

Theorem decode_memory_prefix[local]:
  (∀env fuel ty bs total bound pos free band reach v next last bs2.
     decode_memory_value env fuel ty bs total bound pos free band reach = INL (v, next, last) ∧
     TAKE last bs = TAKE last bs2 ⇒
     decode_memory_value env fuel ty bs2 total bound pos free band reach = INL (v, next, last)) ∧
  (∀env fuel element bs total bound data i n free band reach vs next last bs2.
     decode_memory_elements env fuel element bs total bound data i n free band reach =
       INL (vs, next, last) ∧ TAKE last bs = TAKE last bs2 ⇒
     decode_memory_elements env fuel element bs2 total bound data i n free band reach =
       INL (vs, next, last)) ∧
  (∀env fuel tys bs total bound base src free band reach vs next last bs2.
     decode_memory_fields env fuel tys bs total bound base src free band reach =
       INL (vs, next, last) ∧ TAKE last bs = TAKE last bs2 ⇒
     decode_memory_fields env fuel tys bs2 total bound base src free band reach =
       INL (vs, next, last)) ∧
  (∀env fuel ty bs total bound base src free band reach v next last bs2.
     decode_memory_part env fuel ty bs total bound base src free band reach =
       INL (v, next, last) ∧ TAKE last bs = TAKE last bs2 ⇒
     decode_memory_part env fuel ty bs2 total bound base src free band reach =
       INL (v, next, last))
Proof
  ho_match_mp_tac decode_memory_value_ind >> rpt strip_tac >>
  qpat_x_assum ‘_ = INL (_, _, _)’ mp_tac >> once_rewrite_tac[decode_memory_value_def]
  >~ [‘byte_sequence_type ty’] >- (
    Cases_on ‘ty’ >>
    PURE_REWRITE_TAC
      [solidityASTTheory.sol_type_case_def, solidityCoreWfTheory.byte_sequence_type_def,
       solidityASTTheory.sol_type_distinct, LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
    CONV_TAC (RATOR_CONV (RAND_CONV (SIMP_CONV bool_ss
      [AllCaseEqs(), sumTheory.sum_distinct, sumTheory.INL_11, pairTheory.PAIR_EQ,
       arithmeticTheory.MAX_LE, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND]))) >>
    rpt strip_tac >>
    rpt (qpat_x_assum ‘abi_runtime_value _ _ = SOME _’ (fn th =>
      ‘pos + 32 ≤ last’ by
        (qpat_x_assum ‘MAX reach (pos + 32) = last’ (SUBST1_TAC o SYM) >>
         simp[MAX_LE]) >>
      ‘input_bytes bs pos 32 = input_bytes bs2 pos 32’ by
        (irule input_bytes_prefix >> qexists_tac ‘last’ >> simp[]) >>
      qpat_x_assum ‘input_bytes bs pos 32 = input_bytes bs2 pos 32’ (SUBST1_TAC o SYM) >>
      asm_simp_tac bool_ss
        [th, sumTheory.INL_11, pairTheory.PAIR_EQ, pairTheory.UNCURRY,
         solidityCoreTheory.runtime_value_case_def] >>
      rpt (qpat_x_assum ‘ScalarValue _ = v’ (SUBST1_TAC o SYM)) >>
      simp_tac bool_ss
        [optionTheory.option_case_def, solidityCoreTheory.runtime_value_case_def])) >>
    rpt (qpat_x_assum ‘ScalarValue (BytesValue (input_bytes bs (pos + 32) (input_word bs pos))) = v’
      (fn th =>
        ‘pos + 32 + input_word bs pos ≤ last’ by
          (qpat_assum ‘MAX (MAX reach (pos + 32)) _ = last’ (SUBST1_TAC o SYM) >>
           simp[MAX_LE]) >>
        ‘pos + 32 ≤ last’ by decide_tac >>
        ‘input_word bs pos = input_word bs2 pos’ by
          (irule input_word_prefix >> qexists_tac ‘last’ >> simp[]) >>
        ‘input_bytes bs (pos + 32) (input_word bs pos) =
         input_bytes bs2 (pos + 32) (input_word bs pos)’ by
          (irule input_bytes_prefix >> qexists_tac ‘last’ >> simp[]) >>
        qpat_x_assum ‘free + _ = next’ (SUBST_ALL_TAC o SYM) >>
        qpat_x_assum ‘input_word bs pos = _’ (fn word_eq =>
        qpat_x_assum ‘input_bytes bs (pos + 32) _ = _’ (fn bytes_eq =>
        asm_simp_tac bool_ss
          [th, GSYM word_eq, GSYM bytes_eq, pairTheory.UNCURRY,
           pairTheory.FST, pairTheory.SND])))) >>
    RULE_ASSUM_TAC (SIMP_RULE bool_ss
      [solidityASTTheory.sol_type_case_def, solidityASTTheory.sol_type_distinct,
       solidityCoreWfTheory.byte_sequence_type_def, LET_THM, pairTheory.UNCURRY,
       pairTheory.PAIR_EQ, pairTheory.FST, pairTheory.SND]) >>
    rpt (qpat_x_assum ‘v' = (_, _, _)’ SUBST_ALL_TAC)
    >~ [‘decode_memory_elements env fuel s bs _ _ _ _ _ _ _ _ = INL _’] >-
      (Cases_on ‘o'’ >>
       fs[optionTheory.option_case_def, pairTheory.FST, pairTheory.SND,
          solidityASTTheory.sol_type_11]
       >> drule (cj 2 decode_memory_reach_monotone) >>
           simp[MAX_LE] >> strip_tac >>
           ‘input_word bs2 pos = input_word bs pos’ by
             (irule input_word_prefix >> qexists_tac ‘last’ >> simp[]) >>
           res_tac >> gvs[LET_THM, pairTheory.UNCURRY]) >>
    res_tac >> gvs[LET_THM, pairTheory.UNCURRY]) >>
  PURE_REWRITE_TAC[LET_THM, pairTheory.UNCURRY] >>
  CONV_TAC (RATOR_CONV (RAND_CONV (SIMP_CONV bool_ss
    [AllCaseEqs(), sumTheory.sum_distinct, sumTheory.INL_11, pairTheory.PAIR_EQ,
     pairTheory.FST, pairTheory.SND]))) >>
  rpt strip_tac >> gvs[pairTheory.FORALL_PROD]
  >~ [‘decode_memory_elements env fuel element bs2 _ _ _ _ _ _ _ _’] >-
    (qpat_x_assum ‘∀other. TAKE last bs2 = _ ⇒ decode_memory_elements _ _ _ _ _ _ _ _ _ _ _ _ = _’
       (qspec_then ‘bs2’ mp_tac) >> simp[] >> strip_tac >>
     ‘reach1 ≤ last’ by metis_tac[cj 2 decode_memory_reach_monotone] >>
     ‘TAKE reach1 bs = TAKE reach1 bs2’ by
       (irule take_prefix_agrees >> qexists_tac ‘last’ >> simp[]) >>
     res_tac >> gvs[])
  >~ [‘decode_memory_fields env fuel tys bs2 _ _ _ _ _ _ _’] >-
    (qpat_x_assum ‘∀other. TAKE last bs2 = _ ⇒ decode_memory_fields _ _ _ _ _ _ _ _ _ _ _ = _’
       (qspec_then ‘bs2’ mp_tac) >> simp[] >> strip_tac >>
     ‘reach1 ≤ last’ by metis_tac[cj 3 decode_memory_reach_monotone] >>
     ‘TAKE reach1 bs = TAKE reach1 bs2’ by
       (irule take_prefix_agrees >> qexists_tac ‘last’ >> simp[]) >>
     res_tac >> gvs[])
  >- (first_x_assum (qspec_then ‘bs2’ mp_tac) >> simp[] >> strip_tac >>
      ‘src + 32 ≤ last’ by
        (drule (cj 1 decode_memory_reach_monotone) >> simp[MAX_LE]) >>
      ‘input_word bs2 src = input_word bs src’ by
        (irule input_word_prefix >> qexists_tac ‘last’ >> simp[]) >>
      gvs[])
QED

Theorem decode_abi_argument_reach_monotone[local]:
  decode_abi_argument env ty bs total_bytes bound head input_base free frame_band reach = INL (v, next, last) ⇒
  reach ≤ last
Proof
  Cases_on ‘ty’ >>
  simp[decode_abi_argument_def, LET_THM, AllCaseEqs(),
       cj 1 decode_memory_reach_monotone] >>
  rpt BasicProvers.TOP_CASE_TAC >>
  gvs[solidityASTTheory.sol_type_case_def, LET_THM, MAX_LE, pairTheory.UNCURRY,
      AllCaseEqs(), cj 1 decode_memory_reach_monotone, cj 4 decode_memory_reach_monotone] >>
  rpt strip_tac >> gvs[MAX_LE] >>
  rpt (first_x_assum (mp_tac o MATCH_MP (cj 1 decode_memory_reach_monotone)) >> simp[]) >>
  rpt (first_x_assum (mp_tac o MATCH_MP (cj 4 decode_memory_reach_monotone)) >> simp[]) >>
  decide_tac
QED

Theorem decode_abi_argument_prefix[local]:
  decode_abi_argument env ty bs total_bytes bound head input_base free frame_band reach = INL (v, next, last) ∧
  TAKE last bs = TAKE last bs2 ⇒
  decode_abi_argument env ty bs2 total_bytes bound head input_base free frame_band reach = INL (v, next, last)
Proof
  Cases_on ‘ty’ >>
  simp[decode_abi_argument_def, LET_THM] >> rpt strip_tac >>
  rpt (drule_all (cj 1 decode_memory_prefix) >> simp[]) >>
  rpt BasicProvers.TOP_CASE_TAC >>
  gvs[solidityASTTheory.sol_type_case_def, LET_THM, pairTheory.UNCURRY] >>
  rpt (drule_all (cj 1 decode_memory_prefix) >> simp[]) >>
  rpt (drule_all (cj 4 decode_memory_prefix) >> simp[]) >>
  rpt (qpat_x_assum ‘(if _ then _ else _) = INL _’ mp_tac >>
       simp_tac bool_ss
         [AllCaseEqs(), sumTheory.sum_distinct, sumTheory.INL_11, pairTheory.PAIR_EQ] >>
       rpt strip_tac) >>
  gvs[] >>
  qpat_assum ‘TAKE _ bs = TAKE _ bs2’
    (fn th => gvs[MAX_LE, MATCH_MP input_word_prefix_rule th])
QED

Theorem decode_abi_arguments_reach_monotone[local]:
  ∀tys bs total_bytes bound head input_base free frame_band reach vs last.
    decode_abi_arguments env tys bs total_bytes bound head input_base free frame_band reach =
      INL (vs, last) ⇒ reach ≤ last
Proof
  Induct >> simp[decode_abi_arguments_def] >> rpt gen_tac >>
  rpt BasicProvers.TOP_CASE_TAC >> gvs[LET_THM, pairTheory.UNCURRY] >>
  rpt strip_tac >> gvs[] >>
  drule decode_abi_argument_reach_monotone >> strip_tac >>
  res_tac >> decide_tac
QED

Theorem decode_abi_arguments_prefix[local]:
  ∀tys bs total_bytes bound head input_base free frame_band reach vs last bs2.
    decode_abi_arguments env tys bs total_bytes bound head input_base free frame_band reach =
      INL (vs, last) ∧ TAKE last bs = TAKE last bs2 ⇒
    decode_abi_arguments env tys bs2 total_bytes bound head input_base free frame_band reach =
      INL (vs, last)
Proof
  Induct >> simp[decode_abi_arguments_def] >> rpt strip_tac >>
  qpat_x_assum ‘_ = INL (_, _)’ mp_tac >>
  CONV_TAC (RATOR_CONV (RAND_CONV (SIMP_CONV bool_ss
    [AllCaseEqs(), sumTheory.sum_distinct, sumTheory.INL_11, pairTheory.PAIR_EQ,
     pairTheory.FST, pairTheory.SND]))) >>
  rpt strip_tac >> gvs[pairTheory.FORALL_PROD] >>
  drule decode_abi_arguments_reach_monotone >> strip_tac >>
  ‘TAKE reach1 bs = TAKE reach1 bs2’ by
    (irule take_prefix_agrees >> qexists_tac ‘last’ >> simp[]) >>
  drule_all decode_abi_argument_prefix >> strip_tac >> res_tac >> simp[]
QED

Theorem decode_input_prefix:
  decode_input env tys bs total_bytes bound input_base free frame_band = INL (vs, reach) ∧
  TAKE reach bs = TAKE reach bs2 ⇒
  decode_input env tys bs2 total_bytes bound input_base free frame_band = INL (vs, reach)
Proof
  simp[decode_input_def, AllCaseEqs()] >> rpt strip_tac >>
  gvs[] >> drule_all decode_abi_arguments_prefix >> simp[]
QED
