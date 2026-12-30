Theory solidityMemorySafety
Ancestors
  solidityCoreSafety solidityCoreWf solidityAST solidityScalar solidityMemory
  solidityStorage integer arithmetic words byte list alist numposrep vfmTypes

Theorem memory_word_int_width[local]:
  valid_int_width n ⇒ 0 < n ∧ n ≤ 256 ∧ 8 * (n DIV 8) = n
Proof
  rw[valid_int_width_def] >>
  mp_tac (Q.SPECL [`3`, `n`] bitTheory.DIV_MULT_THM) >>
  simp[Once MULT_COMM]
QED

Theorem memory_word_num_lt[local]:
  0 ≤ i ⇒ (Num i < m ⇔ i < &m)
Proof
  strip_tac >> mp_tac (Q.INST [`x` |-> `i`, `y` |-> `&m`] NUM_LT) >> simp[]
QED

Theorem memory_word_unsigned_bits[local]:
  n ≤ 256 ∧ integer_in_range F n i ⇒
  stored_number 32 (IntegerValue i) = SOME (Num i) ∧
  Num i < 2 ** n ∧ Num i < 2 ** 256 ∧ &(Num i) = i
Proof
  strip_tac >> fs[integer_in_range_def] >>
  `2 ** n ≤ (2 : num) ** 256` by simp[EXP_BASE_LE_MONO] >>
  `i < &(2 ** 256)` by (irule INT_LTE_TRANS >> metis_tac[INT_LE]) >>
  `&(Num i) = i` by simp[] >>
  `wrap_integer F 256 i = i` by
    (irule wrap_integer_id >> fs[integer_in_range_def]) >>
  conj_tac
  >- fs[stored_number_def] >>
  fs[memory_word_num_lt]
QED

Theorem memory_word_mod_factor[local]:
  k ≠ 0 ∧ d ≠ 0 ⇒ (i % (k * d)) % d = i % d
Proof
  strip_tac >> `k * d ≠ (0 : int)` by simp[] >>
  drule INT_DIVISION >>
  disch_then (qspec_then `i` (mp_tac o AP_TERM ``\x:int. x % d`` o CONJUNCT1)) >>
  simp[INT_MUL_ASSOC, INT_MOD_ADD_MULTIPLES]
QED

Theorem memory_word_mod_power[local]:
  n ≤ m ⇒ (i % &(2 ** m)) % &(2 ** n) = i % &(2 ** n)
Proof
  strip_tac >>
  `2 ** m = (2 : num) ** (m - n) * 2 ** n` by
    (simp[GSYM EXP_ADD] >> AP_TERM_TAC >> decide_tac) >>
  qpat_x_assum `2 ** m = _` (once_rewrite_tac o single) >>
  pure_rewrite_tac[GSYM INT_MUL] >> irule memory_word_mod_factor >> simp[]
QED

Theorem memory_word_signed_bits[local]:
  valid_int_width n ∧ integer_in_range T n i ⇒
  ∃w. stored_number 32 (IntegerValue i) = SOME w ∧ w < 2 ** 256 ∧
      wrap_integer T n (&(w MOD 2 ** (8 * (n DIV 8)))) = i
Proof
  strip_tac >> drule memory_word_int_width >> strip_tac >>
  qabbrev_tac `z = wrap_integer F 256 i` >>
  `0 ≤ z ∧ z < &(2 ** 256)` by
    (`integer_in_range F 256 z` by simp[Abbr `z`, wrap_integer_in_range] >>
     fs[integer_in_range_def]) >>
  qexists_tac `Num z` >> conj_tac
  >- simp[stored_number_def, Abbr `z`] >>
  conj_tac
  >- fs[memory_word_num_lt] >>
  `&(Num z MOD 2 ** n) = z % &(2 ** n)` by
    (qspecl_then [`Num z`, `2 ** n`] mp_tac INT_MOD >>
     `&Num z = z` by simp[] >> asm_rewrite_tac[] >> simp[EQ_IMP_THM]) >>
  asm_rewrite_tac[] >>
  `z = i % &(2 ** 256)` by simp[wrap_integer_def, Abbr `z`] >>
  `z % &(2 ** n) = i % &(2 ** n)` by metis_tac[memory_word_mod_power] >>
  `wrap_integer T n (z % &(2 ** n)) = wrap_integer T n i` by
    simp[wrap_integer_def] >>
  simp[wrap_integer_id]
QED

Theorem memory_word_byte_split[local]:
  r < 256 ⇒ (n2w (q * 256 + r) : word8) = n2w r ∧
            (q * 256 + r) DIV 256 = q
Proof
  strip_tac >> conj_tac
  >- (pure_once_rewrite_tac[GSYM w2n_11] >>
      pure_rewrite_tac[w2n_n2w] >>
      `dimword (:8) = 256` by simp[dimword_def, dimindex_8] >>
      asm_rewrite_tac[] >> metis_tac[MOD_MULT, LESS_MOD]) >>
  metis_tac[DIV_MULT]
QED

Theorem memory_word_digits[local]:
  ∀bs q. bytes_of_num (LENGTH bs)
    (q * 256 ** LENGTH bs + l2n 256 (MAP w2n bs)) = bs
Proof
  Induct >> simp[bytes_of_num_def] >>
  qx_gen_tac `b` >> qx_gen_tac `q` >>
  `w2n b < 256` by
    (qspec_then `b` mp_tac w2n_lt >> simp[dimword_def, dimindex_8]) >>
  pure_rewrite_tac[EXP, l2n_def] >>
  `w2n b MOD 256 = w2n b` by simp[LESS_MOD] >>
  asm_rewrite_tac[] >>
  `q * (256 * 256 ** LENGTH bs) +
     (w2n b + 256 * l2n 256 (MAP w2n bs)) =
     (q * 256 ** LENGTH bs + l2n 256 (MAP w2n bs)) * 256 + w2n b` by
    gvs[] >>
  asm_rewrite_tac[] >>
  `∀q. (n2w (q * 256 + w2n b) : word8) = b ∧
       (q * 256 + w2n b) DIV 256 = q` by
    metis_tac[memory_word_byte_split, n2w_w2n] >>
  asm_rewrite_tac[]
QED

Theorem memory_word_byte_digits[local]:
  num_to_bytes (LENGTH bs) (q * 256 ** LENGTH bs + num_of_be_bytes bs) = bs
Proof
  simp[num_to_bytes_def, num_of_be_bytes_def] >>
  qspecl_then [`REVERSE bs`, `q`] mp_tac memory_word_digits >> simp[]
QED

Theorem memory_word_unsigned_narrow[local]:
  valid_int_width n ∧ integer_in_range F n i ⇒
  stored_number 32 (IntegerValue i) = SOME (Num i) ∧
  Num i < 2 ** 256 ∧ &(Num i MOD 2 ** (8 * (n DIV 8))) = i
Proof
  strip_tac >> drule memory_word_int_width >> strip_tac >>
  drule_all memory_word_unsigned_bits >> strip_tac >>
  asm_rewrite_tac[] >> simp[LESS_MOD]
QED

Theorem memory_word_address_bits[local]:
  w2n (a : address) < 2 ** 160
Proof
  qspec_then `a` mp_tac w2n_lt >>
  `dimword (:160) = 2 ** 160` by (EVAL_TAC >> wordsLib.WORD_DECIDE_TAC) >>
  simp[]
QED

(* Left-aligned fields fit in the whole word and division removes the padding. *)
Theorem memory_word_align[local]:
  a < (2 : num) ** k ⇒ ∀l.
    a * 2 ** l < 2 ** (k + l) ∧ (a * 2 ** l) DIV 2 ** l = a
Proof
  strip_tac >> gen_tac >> conj_tac
  >- (pure_rewrite_tac[EXP_ADD, LT_MULT_RCANCEL] >> simp[]) >>
  `0 < (2 : num) ** l` by simp[] >> metis_tac[DIV_MULT, ADD_CLAUSES]
QED

Theorem memory_word_fixed_bytes_bits[local]:
  LENGTH bs = k ∧ k ≤ 32 ⇒
  num_of_be_bytes bs * 2 ** (8 * (32 - k)) < 2 ** 256 ∧
  num_to_bytes k ((num_of_be_bytes bs * 2 ** (8 * (32 - k))) DIV
                   2 ** (8 * (32 - k))) = bs
Proof
  strip_tac >>
  `num_of_be_bytes bs < 2 ** (8 * k)` by
    (qspec_then `bs` mp_tac (GEN_ALL num_of_be_bytes_bound) >>
     simp[EXP_EXP_MULT]) >>
  drule memory_word_align >> disch_then (qspec_then `8 * (32 - k)` strip_assume_tac) >>
  `8 * k + 8 * (32 - k) = 256` by decide_tac >>
  `num_to_bytes k (num_of_be_bytes bs) = bs` by
    (mp_tac (Q.INST [`q` |-> `0`] memory_word_byte_digits) >> simp[]) >>
  fs[]
QED

Theorem memory_word_elementary_roundtrip[local]:
  valid_type_shape ty ∧ elementary_scalar_has_type ty s ⇒
  ∃w. memory_word env ty (ScalarValue s) = SOME w ∧
      w < 2 ** 256 ∧ word_value env ty w = INL (ScalarValue s)
Proof
  Cases_on `ty` >> Cases_on `s` >>
  fs[valid_type_shape_def, valid_fixed_point_def, elementary_scalar_has_type_def] >>
  rpt strip_tac
  >- (rename1 `BoolValue b` >> Cases_on `b` >>
      simp[memory_word_def, scalar_word_def, word_type_def, stored_number_def,
           word_value_def, memory_object_type_def])
  >- (drule_all memory_word_unsigned_narrow >> strip_tac >>
      qexists_tac `Num i` >>
      fs[memory_word_def, scalar_word_def, word_type_def, word_value_def,
         memory_object_type_def, storage_bytes_def, stored_value_def])
  >- (drule_all memory_word_signed_bits >> strip_tac >>
      qexists_tac `w` >>
      fs[memory_word_def, scalar_word_def, word_type_def, word_value_def,
         memory_object_type_def, storage_bytes_def, stored_value_def])
  >- (qmatch_goalsub_rename_tac `AddressValue addr` >> qexists_tac `w2n addr` >>
      qspec_then `addr` assume_tac (GEN_ALL memory_word_address_bits) >>
      simp[memory_word_def, scalar_word_def, word_type_def, stored_number_def,
           word_value_def, memory_object_type_def, storage_bytes_def,
           stored_value_def, LESS_MOD] >> gvs[])
  >- (fs[valid_fixed_bytes_width_def] >>
      drule_all memory_word_fixed_bytes_bits >> strip_tac >>
      fs[memory_word_def, scalar_word_def, word_type_def, stored_number_def,
         word_value_def, memory_object_type_def, stored_value_def]) >>
  drule_all memory_word_unsigned_narrow >> strip_tac >>
  qexists_tac `Num i` >>
  fs[memory_word_def, scalar_word_def, word_type_def, word_value_def,
     memory_object_type_def, storage_bytes_def, stored_value_def]
QED

Theorem memory_word_wf_declaration[local]:
  wf_core_environment env ∧ ALOOKUP env.type_declarations id = SOME decl ⇒
  wf_type_declaration env decl
Proof
  strip_tac >> drule ALOOKUP_MEM >> strip_tac >>
  fs[wf_core_environment_def] >>
  qpat_x_assum `EVERY _ env.type_declarations`
    (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then drule >> simp[]
QED

Theorem memory_word_enum_roundtrip[local]:
  wf_core_environment env ∧ scalar_has_type env (EnumT id) s ⇒
  ∃w. memory_word env (EnumT id) (ScalarValue s) = SOME w ∧
      w < 2 ** 256 ∧ word_value env (EnumT id) w = INL (ScalarValue s)
Proof
  rw[scalar_has_type_cases] >>
  `k ≤ 256` by
    (qpat_x_assum `lookup_enum env id = SOME k` mp_tac >>
     simp[lookup_enum_def, AllCaseEqs()] >> strip_tac >>
     drule_all memory_word_wf_declaration >> simp[wf_type_declaration_def]) >>
  `integer_in_range F 256 i` by
    (simp[integer_in_range_def] >>
     `(&k : int) ≤ 256` by simp[] >> intLib.ARITH_TAC) >>
  `256n ≤ 256` by simp[] >>
  drule_all memory_word_unsigned_bits >> strip_tac >>
  qexists_tac `Num i` >>
  fs[memory_word_def, scalar_word_def, word_type_def, word_value_def,
     memory_object_type_def, memory_word_num_lt]
QED

Theorem memory_word_same_word_type[local]:
  word_type env ty = word_type env u ⇒
  memory_word env ty v = memory_word env u v
Proof
  strip_tac >> Cases_on `v` >> simp[memory_word_def] >>
  Cases_on `s` >> simp[scalar_word_def]
QED

Theorem memory_word_user_value_codec[local]:
  lookup_user_value env id = SOME u ∧ is_elementary_type u ⇒
  word_type env (UserValueT id) = word_type env u ∧
  word_value env (UserValueT id) w = word_value env u w
Proof
  Cases_on `u` >> simp[] >> strip_tac >>
  simp[word_value_def, memory_object_type_def, word_type_def]
QED

Theorem memory_word_user_value_roundtrip[local]:
  wf_core_environment env ∧ scalar_has_type env (UserValueT id) s ⇒
  ∃w. memory_word env (UserValueT id) (ScalarValue s) = SOME w ∧
      w < 2 ** 256 ∧ word_value env (UserValueT id) w = INL (ScalarValue s)
Proof
  rw[scalar_has_type_cases] >>
  `is_elementary_type u ∧ valid_type_shape u` by
    (qpat_x_assum `lookup_user_value env id = SOME u` mp_tac >>
     simp[lookup_user_value_def, AllCaseEqs()] >> strip_tac >>
     drule_all memory_word_wf_declaration >> simp[wf_type_declaration_def]) >>
  drule_all memory_word_elementary_roundtrip >>
  disch_then (qspec_then `env` strip_assume_tac) >>
  drule_all memory_word_user_value_codec >>
  disch_then (qspec_then `w` strip_assume_tac) >>
  drule memory_word_same_word_type >>
  disch_then (qspec_then `ScalarValue s` assume_tac) >>
  qexists_tac `w` >> asm_rewrite_tac[] >> gvs[]
QED

Theorem memory_word_dispatch_absent[local]:
  ¬MEM w (MAP SND xs) ⇒ FILTER (λ(_, id). id = w) xs = []
Proof
  simp[FILTER_EQ_NIL, EVERY_MEM, MEM_MAP, pairTheory.FORALL_PROD] >>
  metis_tac[]
QED

Theorem memory_word_dispatch_hit[local]:
  ∀xs f w. ALL_DISTINCT (MAP SND xs) ∧ MEM (f,w) xs ⇒
    FILTER (λ(_, id). id = w) xs = [(f,w)]
Proof
  Induct >> simp[] >> Cases_on `h` >> simp[] >>
  rpt gen_tac >> strip_tac >> gvs[]
  >- simp[memory_word_dispatch_absent] >>
  `r ≠ w` by metis_tac[MEM_MAP, pairTheory.SND] >> simp[]
QED

Theorem memory_word_internal_roundtrip[local]:
  wf_core_function_ids env ∧
  scalar_has_type env (FunctionT InternalFn m ps rs) (InternalFunctionValue f) ∧
  (∀id. f = INL id ⇒ IS_SOME (ALOOKUP env.function_ids id)) ⇒
  ∃w. memory_word env (FunctionT InternalFn m ps rs)
        (ScalarValue (InternalFunctionValue f)) = SOME w ∧
      w < 2 ** 256 ∧ word_value env (FunctionT InternalFn m ps rs) w =
        INL (ScalarValue (InternalFunctionValue f))
Proof
  strip_tac >>
  `∀w. scalar_of_number env (FunctionT InternalFn m ps rs) w =
          SOME (InternalFunctionValue f) ⇒
        word_value env (FunctionT InternalFn m ps rs) w =
          INL (ScalarValue (InternalFunctionValue f))` by
    simp[word_value_def, memory_object_type_def] >>
  Cases_on `f` >> fs[]
  >- (qmatch_asmsub_rename_tac `ALOOKUP env.function_ids id` >>
      Cases_on `ALOOKUP env.function_ids id` >> fs[] >>
      drule_all wf_core_function_ids_lookup >> strip_tac >>
      drule ALOOKUP_MEM >> strip_tac >>
      `ALL_DISTINCT (MAP SND env.function_ids)` by fs[wf_core_function_ids_def] >>
      drule_all memory_word_dispatch_hit >> strip_tac >>
      rename1 `ALOOKUP env.function_ids id = SOME w` >>
      `w < 2 ** 256` by (fs[] >> decide_tac) >>
      qexists_tac `w` >>
      fs[memory_word_def, scalar_number_def] >>
      first_x_assum irule >> simp[scalar_of_number_def]) >>
  fs[scalar_has_type_def] >>
  qmatch_goalsub_rename_tac `InternalFunctionValue (INR w)` >>
  qexists_tac `w` >>
  fs[memory_word_def, scalar_number_def] >>
  first_x_assum irule >> simp[scalar_of_number_def, memory_word_dispatch_absent]
QED

Theorem memory_word_radix_bound[local]:
  (q : num) < b ∧ r < d ⇒ q * d + r < b * d
Proof
  strip_tac >> irule LESS_LESS_EQ_TRANS >> qexists_tac `(q + 1) * d` >>
  reverse conj_tac
  >- (pure_rewrite_tac[LE_MULT_RCANCEL] >> decide_tac) >>
  pure_rewrite_tac[RIGHT_ADD_DISTRIB, MULT_CLAUSES] >> decide_tac
QED

Theorem memory_word_external_roundtrip[local]:
  LENGTH sel = 4 ⇒
  ∃w. memory_word env (FunctionT ExternalFn m ps rs)
        (ScalarValue (ExternalFunctionValue a sel)) = SOME w ∧
      w < 2 ** 256 ∧ word_value env (FunctionT ExternalFn m ps rs) w =
        INL (ScalarValue (ExternalFunctionValue a sel))
Proof
  strip_tac >>
  qabbrev_tac `n = w2n a * 2 ** 32 + num_of_be_bytes sel` >>
  `num_of_be_bytes sel < 2 ** 32` by
    (qspec_then `sel` mp_tac (GEN_ALL num_of_be_bytes_bound) >> simp[]) >>
  `n < 2 ** 192` by
    (`w2n a < 2 ** 160` by simp[memory_word_address_bits] >>
     `n < 2 ** 160 * 2 ** 32` by
       (unabbrev_all_tac >> irule memory_word_radix_bound >> simp[]) >> fs[]) >>
  drule memory_word_align >> disch_then (qspec_then `64` strip_assume_tac) >>
  `n DIV 2 ** 32 = w2n a` by (unabbrev_all_tac >> metis_tac[DIV_MULT]) >>
  `num_to_bytes 4 n = sel` by
    (mp_tac (Q.INST [`q` |-> `w2n (a : address)`, `bs` |-> `sel`] memory_word_byte_digits) >>
     simp[Abbr `n`]) >>
  qexists_tac `n * 2 ** 64` >>
  fs[memory_word_def, scalar_number_def, word_value_def, memory_object_type_def,
     scalar_of_number_def, Abbr `n`]
QED

(* A typed scalar written to memory can be read back at its type. The
 * encoding premise for named internal functions is needed because naming a
 * procedure and assigning it a dispatch word are separate requirements. *)
Theorem scalar_memory_word_roundtrip:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  core_scalar_type env ty ∧ scalar_has_type env ty s ∧
  (∀f. s = InternalFunctionValue (INL f) ⇒ IS_SOME (ALOOKUP env.function_ids f)) ⇒
  ∃w. memory_word env ty (ScalarValue s) = SOME w ∧
      w < 2 ** 256 ∧ word_value env ty w = INL (ScalarValue s)
Proof
  strip_tac >> Cases_on `ty` >>
  fs[core_scalar_type_def, is_value_type_def, declared_type_ok_def] >>
  TRY (irule (SIMP_RULE (srw_ss()) [] memory_word_elementary_roundtrip) >>
       fs[scalar_has_type_def, valid_type_shape_def] >> NO_TAC)
  >- (irule (SIMP_RULE (srw_ss()) [] memory_word_enum_roundtrip) >> simp[])
  >- (irule (SIMP_RULE (srw_ss()) [] memory_word_user_value_roundtrip) >> simp[]) >>
  qmatch_goalsub_rename_tac `FunctionT kind m ps rs` >> Cases_on `kind`
  >- (Cases_on `s` >> fs[scalar_has_type_def] >>
      irule (SIMP_RULE (srw_ss()) [] memory_word_internal_roundtrip) >>
      fs[scalar_has_type_def]) >>
  Cases_on `s` >> fs[scalar_has_type_def] >>
  irule (SIMP_RULE (srw_ss()) [] memory_word_external_roundtrip) >> simp[]
QED
