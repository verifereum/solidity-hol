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
Theorem memory_word_roundtrip:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  is_value_type ty ∧ valid_type_shape ty ∧ declared_type_ok env ty ∧
  scalar_has_type env ty s ∧
  (∀f. s = InternalFunctionValue (INL f) ⇒ IS_SOME (ALOOKUP env.function_ids f)) ⇒
  ∃w. memory_word env ty (ScalarValue s) = SOME w ∧
      w < 2 ** 256 ∧ word_value env ty w = INL (ScalarValue s)
Proof
  strip_tac >> Cases_on `ty` >>
  fs[is_value_type_def, declared_type_ok_def] >>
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

Theorem scalar_memory_word_roundtrip:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  core_scalar_type env ty ∧ scalar_has_type env ty s ∧
  (∀f. s = InternalFunctionValue (INL f) ⇒ IS_SOME (ALOOKUP env.function_ids f)) ⇒
  ∃w. memory_word env ty (ScalarValue s) = SOME w ∧
      w < 2 ** 256 ∧ word_value env ty w = INL (ScalarValue s)
Proof
  simp[core_scalar_type_def] >> strip_tac >> drule_all memory_word_roundtrip >> simp[]
QED

Triviality bytes_of_num_value:
  ∀k x. x < 256 ** k ⇒ num_of_be_bytes (num_to_bytes k x) = x
Proof
  simp[num_of_be_bytes_def, num_to_bytes_def] >>
  Induct >- simp[bytes_of_num_def, l2n_def] >>
  rw[EXP] >>
  ‘x DIV 256 < 256 ** k’ by simp[DIV_LT_X] >>
  simp[bytes_of_num_def, l2n_def, w2n_n2w, dimword_8] >>
  qspec_then ‘256’ mp_tac DIVISION >> simp[] >>
  disch_then (qspec_then ‘x’ mp_tac) >> simp[ADD_COMM, MULT_COMM]
QED

Triviality mem_write_lookup_disjoint:
  ∀bs mem a x. (x < a ∨ a + LENGTH bs ≤ x) ⇒
    FLOOKUP (yul_mem_write mem a bs) x = FLOOKUP mem x
Proof
  Induct >> simp[yulEvaluatorTheory.yul_mem_write_def] >>
  rpt gen_tac >> disch_tac >>
  ‘x ≠ a’ by decide_tac >>
  first_x_assum (qspecl_then [‘mem |+ (a,h)’, ‘a + 1’, ‘x’] mp_tac) >>
  impl_tac >- decide_tac >> simp[finite_mapTheory.FLOOKUP_UPDATE]
QED

Triviality mem_read_write_same:
  ∀bs mem a. yul_mem_read (yul_mem_write mem a bs) a (LENGTH bs) = bs
Proof
  Induct >> simp[yulEvaluatorTheory.yul_mem_read_def, yulEvaluatorTheory.yul_mem_write_def] >>
  rpt gen_tac >>
  qspecl_then [‘bs’, ‘mem |+ (a,h)’, ‘a + 1’, ‘a’] mp_tac mem_write_lookup_disjoint >>
  simp[finite_mapTheory.FLOOKUP_UPDATE]
QED

Triviality mem_read_prefix:
  ∀n mem p m. n ≤ m ⇒ yul_mem_read mem p n = TAKE n (yul_mem_read mem p m)
Proof
  Induct >> Cases_on ‘m’ >> simp[yulEvaluatorTheory.yul_mem_read_def]
QED

Triviality mem_read_written_slice:
  ∀offset bs mem p n. offset + n ≤ LENGTH bs ⇒
    yul_mem_read (yul_mem_write mem p bs) (p + offset) n = TAKE n (DROP offset bs)
Proof
  Induct
  >- (simp[] >> rpt strip_tac >>
      mp_tac (Q.SPECL [‘n’,‘yul_mem_write mem p bs’,‘p’,‘LENGTH (bs : byte list)’] mem_read_prefix) >>
      simp[mem_read_write_same]) >>
  Cases_on ‘bs’ >> simp[yulEvaluatorTheory.yul_mem_write_def, arithmeticTheory.ADD_CLAUSES] >>
  rpt strip_tac >> simp[arithmeticTheory.ADD1] >>
  qpat_x_assum ‘∀bs mem p n. _’ (qspecl_then [‘t’,‘mem |+ (p,h)’,‘p + 1’,‘n’] mp_tac) >>
  impl_tac >- decide_tac >>
  ‘p + 1 + offset = offset + (p + 1)’ by decide_tac >> gvs[]
QED

Theorem memory_read_written_slice:
  p + offset < 2 ** 256 ∧ offset + n ≤ LENGTH bs ⇒
  FST (memory_read (p + offset) n (memory_write p bs st)) = TAKE n (DROP offset bs)
Proof
  strip_tac >> ‘p < 2 ** 256’ by decide_tac >>
  asm_simp_tac bool_ss [memory_read_def, memory_write_def, LET_THM, LESS_MOD,
    pairTheory.FST, combinTheory.K_THM, solidityStateTheory.source_state_accfupds, mem_read_written_slice]
QED

Theorem memory_store_load:
  w < 2 ** 256 ⇒ FST (memory_load a (memory_store a w st)) = w
Proof
  simp[memory_load_def, memory_store_def, memory_read_def, memory_write_def] >>
  ‘∀p. yul_mem_read (yul_mem_write st.memory p (num_to_bytes 32 w)) p 32 =
       num_to_bytes 32 w’ by
    (gen_tac >>
     qspecl_then [‘num_to_bytes 32 w’, ‘st.memory’, ‘p’] mp_tac mem_read_write_same >>
     simp[num_to_bytes_length]) >>
  simp[] >> strip_tac >> irule bytes_of_num_value >> simp[]
QED

Theorem scalar_memory_write_read:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  core_scalar_type env ty ∧ scalar_has_type env ty s ∧
  (∀f. s = InternalFunctionValue (INL f) ⇒ IS_SOME (ALOOKUP env.function_ids f)) ⇒
  ∃st'. write_memory_word env ty a (ScalarValue s) st = INL st' ∧
        FST (read_memory_word env ty a st') = INL (ScalarValue s)
Proof
  strip_tac >> drule_all scalar_memory_word_roundtrip >> strip_tac >>
  simp[write_memory_word_def, read_memory_word_def, LET_THM, pairTheory.ELIM_UNCURRY,
       memory_store_load]
QED

Triviality mem_read_write_disjoint:
  ∀n mem a b bs. (a + n ≤ b ∨ b + LENGTH bs ≤ a) ⇒
    yul_mem_read (yul_mem_write mem b bs) a n = yul_mem_read mem a n
Proof
  Induct >> simp[yulEvaluatorTheory.yul_mem_read_def] >>
  rpt gen_tac >> disch_tac >>
  ‘FLOOKUP (yul_mem_write mem b bs) a = FLOOKUP mem a’ by
    (irule mem_write_lookup_disjoint >> decide_tac) >> simp[] >>
  first_x_assum (qspecl_then [‘mem’, ‘a + 1’, ‘b’, ‘bs’] mp_tac) >>
  impl_tac >- decide_tac >> simp[]
QED

Theorem memory_read_write_disjoint:
  (a MOD 2 ** 256 + n ≤ b MOD 2 ** 256 ∨
   b MOD 2 ** 256 + LENGTH bs ≤ a MOD 2 ** 256) ⇒
  FST (memory_read a n (memory_write b bs st)) = FST (memory_read a n st)
Proof
  simp[memory_read_def, memory_write_def] >> strip_tac >>
  irule mem_read_write_disjoint >> decide_tac
QED

Theorem memory_load_store_disjoint:
  (a MOD 2 ** 256 + 32 ≤ b MOD 2 ** 256 ∨
   b MOD 2 ** 256 + 32 ≤ a MOD 2 ** 256) ⇒
  FST (memory_load a (memory_store b w st)) = FST (memory_load a st)
Proof
  strip_tac >>
  ‘FST (memory_read a 32 (memory_write b (num_to_bytes 32 w) st)) =
   FST (memory_read a 32 st)’ by (irule memory_read_write_disjoint >> gvs[num_to_bytes_length]) >>
  fs[memory_load_def, memory_read_def, memory_store_def]
QED

(* The allocator header is separate from the typed words in live objects. *)
Definition core_heap_header_def:
  core_heap_header (st : source_state) ⇔
    128 ≤ st.band.base ∧
    st.band.base + st.band.reserve ≤ FST (memory_load 64 st) ∧
    FST (memory_load 64 st) < 2 ** 64 ∧ FST (memory_load 96 st) = 0
End

Theorem finalize_allocation_heap_header:
  core_heap_header st ∧ p = FST (memory_load 64 st) ⇒
  (∃st'. finalize_allocation p bytes_needed st = INL st' ∧
         core_heap_header st' ∧ p ≤ FST (memory_load 64 st')) ∨
  finalize_allocation p bytes_needed st = INR (PanicCompletion 65)
Proof
  strip_tac >> qpat_x_assum ‘p = _’ SUBST_ALL_TAC >>
  PURE_REWRITE_TAC[finalize_allocation_def, LET_THM] >>
  qabbrev_tac ‘q = (FST (memory_load 64 st) +
                    (bytes_needed + 31) MOD 2 ** 256 DIV 32 * 32) MOD 2 ** 256’ >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >> IF_CASES_TAC >> simp[] >>
  ‘q < 2 ** 256’ by simp[Abbr ‘q’] >>
  ‘FST (memory_load 64 (memory_store 64 q st)) = q’ by simp[memory_store_load] >>
  ‘FST (memory_load 96 (memory_store 64 q st)) = FST (memory_load 96 st)’ by
    (irule memory_load_store_disjoint >> simp[]) >>
  gvs[core_heap_header_def, memory_store_def, memory_write_def, memory_touch_def] >>
  IF_CASES_TAC >> simp[] >> decide_tac
QED

Theorem memory_write_band_fields:
  (memory_write a bs st).band.base = st.band.base ∧
  (memory_write a bs st).band.reserve = st.band.reserve ∧
  ((memory_write a bs st).band.violated ⇔
     st.band.violated ∨ band_overlaps st.band.base st.band.reserve
       (a MOD 2 ** 256) (LENGTH bs) ∨
     ¬yul_memory_in_bounds (a MOD 2 ** 256) (LENGTH bs))
Proof
  simp[memory_write_def, memory_touch_def] >> rw[] >> gvs[]
QED

Theorem memory_write_heap_header:
  core_heap_header st ∧ (a MOD 2 ** 256 + LENGTH bs ≤ 64 ∨
                         128 ≤ a MOD 2 ** 256) ⇒
  core_heap_header (memory_write a bs st)
Proof
  simp[core_heap_header_def, memory_write_band_fields] >> disch_tac >>
  ‘∀p. p = 64 ∨ p = 96 ⇒
      FST (memory_read p 32 (memory_write a bs st)) = FST (memory_read p 32 st)’ by
    (rw[] >> irule memory_read_write_disjoint >> simp[] >> decide_tac) >>
  gvs[memory_load_def, memory_read_def]
QED

Theorem allocate_memory_heap_header:
  core_heap_header st ⇒
  (∃p st'. allocate_memory bytes_needed st = INL (p, st') ∧
           p = FST (memory_load 64 st) ∧ core_heap_header st' ∧
           p ≤ FST (memory_load 64 st')) ∨
  allocate_memory bytes_needed st = INR (PanicCompletion 65)
Proof
  strip_tac >>
  qabbrev_tac ‘p = FST (memory_load 64 st)’ >>
  qabbrev_tac ‘read_st = SND (memory_load 64 st)’ >>
  ‘core_heap_header read_st ∧ p = FST (memory_load 64 read_st)’ by
    (simp[Abbr ‘p’, Abbr ‘read_st’, core_heap_header_def,
          memory_load_def, memory_read_def, memory_touch_def] >>
     rpt (IF_CASES_TAC >> gvs[core_heap_header_def, memory_load_def, memory_read_def])) >>
  drule_all (Q.INST [‘st’ |-> ‘read_st’] finalize_allocation_heap_header) >>
  disch_then (qspec_then ‘bytes_needed’ strip_assume_tac) >>
  ‘memory_load 64 st = (p,read_st)’ by simp[Abbr ‘p’, Abbr ‘read_st’, pairTheory.PAIR] >>
  qpat_x_assum ‘p = FST (memory_load 64 read_st)’ (K ALL_TAC) >>
  simp[allocate_memory_def, LET_THM, pairTheory.UNCURRY]
QED

Theorem allocate_memory_span:
  core_heap_header st ∧ bytes_needed + 31 + 2 ** 64 ≤ 2 ** 256 ⇒
  case allocate_memory bytes_needed st of
    INL (p, next) =>
      p = FST (memory_load 64 st) ∧
      FST (memory_load 64 next) = p + (bytes_needed + 31) DIV 32 * 32 ∧
      core_heap_header next ∧ next.band = st.band ∧
      (∀a n. 128 ≤ a ∧ a + n ≤ p ⇒ FST (memory_read a n next) = FST (memory_read a n st))
  | INR c => c = PanicCompletion 65
Proof
  strip_tac >> drule allocate_memory_heap_header >>
  disch_then (qspec_then `bytes_needed` strip_assume_tac) >> simp[] >>
  rename1 `allocate_memory bytes_needed st = INL (p,next)` >>
  `128 ≤ st.band.base ∧ p < 2 ** 64` by fs[core_heap_header_def] >>
  qabbrev_tac `loaded = SND (memory_load 64 st)` >>
  `memory_load 64 st = (p,loaded)` by fs[Abbr `loaded`, pairTheory.PAIR] >>
  qpat_x_assum `p = FST (memory_load 64 st)` (K ALL_TAC) >>
  `loaded.band = st.band ∧ loaded.memory = st.memory` by
    simp[Abbr `loaded`, memory_load_def, memory_read_def, memory_touch_def,
         yulEvaluatorTheory.band_overlaps_def, yulEvaluatorTheory.yul_memory_in_bounds_def,
         arithmeticTheory.NOT_LESS] >>
  `bytes_needed + 31 < 2 ** 256` by decide_tac >>
  `p + (bytes_needed + 31) DIV 32 * 32 < 2 ** 256` by
    (mp_tac (Q.SPEC `32` arithmeticTheory.DIVISION) >> simp[] >>
     disch_then (qspec_then `bytes_needed + 31` mp_tac) >> fs[] >> decide_tac) >>
  qpat_x_assum `allocate_memory _ _ = INL _` mp_tac >>
  simp[allocate_memory_def, finalize_allocation_def, LET_THM, LESS_MOD] >>
  IF_CASES_TAC >> simp[] >> strip_tac >> gvs[memory_store_load] >>
  conj_tac
  >- (simp[memory_store_def, memory_write_def, memory_touch_def,
           yulEvaluatorTheory.band_overlaps_def, yulEvaluatorTheory.yul_memory_in_bounds_def,
           num_to_bytes_length,
           arithmeticTheory.NOT_LESS]) >>
  rpt strip_tac >>
  `a < 2 ** 256` by (simp[] >> decide_tac) >>
  `FST (memory_read a n (memory_write 64
        (num_to_bytes 32 (p + (bytes_needed + 31) DIV 32 * 32)) loaded)) =
   FST (memory_read a n loaded)` by
    (irule memory_read_write_disjoint >> simp[num_to_bytes_length, LESS_MOD] >> decide_tac) >>
  gvs[memory_read_def, memory_store_def, LESS_MOD]
QED

Datatype:
  core_heap_typing = <|
    allocations : (num # sol_type) |-> num;
    initialized_words : num set
  |>
End

(* Bytes and string conversions retain the allocation. *)
Definition memory_allocation_type_def:
  memory_allocation_type ty = if byte_sequence_type ty then BytesT else ty
End

Definition core_heap_extent_def:
  core_heap_extent ty (length : num) =
    if byte_sequence_type ty then 32 + length else
    32 * length + (case ty of ArrayT _ NONE => 32 | _ => 0)
End

Definition core_heap_slot_type_def:
  core_heap_slot_type env ty length i =
    if length ≤ i then NONE else
    case ty of
      ArrayT element _ => SOME element
    | StructT id => OPTION_BIND (lookup_struct env id) (λfields. OPTION_MAP SND (oEL i fields))
    | _ => NONE
End

Definition core_heap_slot_address_def:
  core_heap_slot_address (p : num) ty i =
    p + (case ty of ArrayT _ NONE => 32 | _ => 0) + 32 * i
End

Definition core_heap_reference_ready_def:
  core_heap_reference_ready env heap p ty ⇔
    (p = 96 ∧ (byte_sequence_type ty ∨ ∃element. ty = ArrayT element NONE)) ∨
    ∃length. FLOOKUP heap.allocations (p, memory_allocation_type ty) = SOME length ∧
      ∀i item. core_heap_slot_type env ty length i = SOME item ⇒
        core_heap_slot_address p ty i ∈ heap.initialized_words
End

Definition core_heap_word_typed_def:
  core_heap_word_typed env heap ty a st ⇔
    ∃v. FST (read_memory_word env ty a st) = INL v ∧
      case v of
        ScalarValue s => scalar_has_type env ty s
      | ReferenceValue (MemoryReference p rty) =>
          rty = ty ∧ core_heap_reference_ready env heap p ty
      | _ => F
End

Definition core_heap_allocation_typed_def:
  core_heap_allocation_typed env heap st p ty length ⇔
    memory_allocation_type ty = ty ∧ st.band.base + st.band.reserve ≤ p ∧
    p + core_heap_extent ty length ≤ FST (memory_load 64 st) ∧
    (case ty of
       ArrayT _ (SOME k) => length = k
     | ArrayT _ NONE => FST (memory_load p st) = length
     | StructT id => ∃fields. lookup_struct env id = SOME fields ∧ length = LENGTH fields
     | BytesT => FST (memory_load p st) = length ∧
                 (length ≠ 0 ⇒ p + 32 + length ≤ st.memory_size)
     | _ => F) ∧
    (∀i item. core_heap_slot_type env ty length i = SOME item ∧
       core_heap_slot_address p ty i ∈ heap.initialized_words ⇒
       core_heap_word_typed env heap item (core_heap_slot_address p ty i) st)
End

Definition core_heap_typed_def:
  core_heap_typed env heap st ⇔
    core_heap_header st ∧
    (∀p ty length. FLOOKUP heap.allocations (p,ty) = SOME length ⇒
      core_heap_allocation_typed env heap st p ty length) ∧
    (∀a. a ∈ heap.initialized_words ⇒
      ∃p ty length i item. FLOOKUP heap.allocations (p,ty) = SOME length ∧
        core_heap_slot_type env ty length i = SOME item ∧ a = core_heap_slot_address p ty i) ∧
    ∀p ty length q other_ty other_length.
      FLOOKUP heap.allocations (p,ty) = SOME length ∧
      FLOOKUP heap.allocations (q,other_ty) = SOME other_length ∧ (p,ty) ≠ (q,other_ty) ⇒
      core_heap_extent ty (length : num) = 0 ∨ core_heap_extent other_ty other_length = 0 ∨
      p + core_heap_extent ty length ≤ q ∨ q + core_heap_extent other_ty other_length ≤ p
End

Theorem core_heap_empty:
  core_heap_header st ⇒
  core_heap_typed env <|allocations := FEMPTY; initialized_words := {}|> st
Proof
  simp[core_heap_typed_def, finite_mapTheory.FLOOKUP_EMPTY]
QED

Theorem field_position_lookup:
  ∀fields ty. ALOOKUP fields f = SOME ty ⇒
    ∃i. field_position f fields = SOME (i,ty) ∧ i < LENGTH fields ∧ EL i fields = (f,ty)
Proof
  Induct >> simp[field_position_def, ALOOKUP_def] >>
  Cases_on `h` >> simp[field_position_def, ALOOKUP_def] >> IF_CASES_TAC >> simp[] >>
  rpt strip_tac >> gvs[GSYM arithmeticTheory.ADD1]
QED

Theorem core_heap_slot_span:
  core_heap_slot_type env ty length i = SOME item ⇒
  p ≤ core_heap_slot_address p ty i ∧
  core_heap_slot_address p ty i + 32 ≤ p + core_heap_extent ty length
Proof
  strip_tac >> Cases_on `ty` >>
  gvs[core_heap_slot_type_def, core_heap_slot_address_def, core_heap_extent_def,
      byte_sequence_type_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> decide_tac
QED

Theorem memory_reference_word_roundtrip:
  memory_object_type ty ⇒
  memory_word env ty (ReferenceValue (MemoryReference p ty)) = SOME p ∧
  word_value env ty p = INL (ReferenceValue (MemoryReference p ty))
Proof
  simp[memory_word_def, word_value_def]
QED

Definition memory_preserves_heap_prefix_def:
  memory_preserves_heap_prefix old next ⇔
    old.band.base = next.band.base ∧ old.band.reserve = next.band.reserve ∧
    old.memory_size ≤ next.memory_size ∧
    FST (memory_load 64 old) ≤ FST (memory_load 64 next) ∧
    ∀a n. 128 ≤ a ∧ a + n ≤ FST (memory_load 64 old) ⇒
      FST (memory_read a n next) = FST (memory_read a n old)
End

Theorem memory_preserves_heap_prefix_trans:
  memory_preserves_heap_prefix old mid ∧ memory_preserves_heap_prefix mid next ⇒
  memory_preserves_heap_prefix old next
Proof
  rw[memory_preserves_heap_prefix_def] >> fs[] >>
  TRY decide_tac >>
  ‘a + n ≤ FST (memory_load 64 mid)’ by decide_tac >> metis_tac[]
QED

Triviality memory_load_preserves_heap_prefix:
  memory_preserves_heap_prefix old next ∧
  128 ≤ a ∧ a + 32 ≤ FST (memory_load 64 old) ⇒
  FST (memory_load a next) = FST (memory_load a old)
Proof
  rw[memory_preserves_heap_prefix_def] >>
  last_x_assum (qspecl_then [`a`, `32`] mp_tac) >>
  simp[memory_load_def, LET_THM, pairTheory.ELIM_UNCURRY]
QED

Triviality core_heap_allocated_header_span:
  core_heap_allocation_typed env heap st p ty length ∧
  (byte_sequence_type ty ∨ ∃element. ty = ArrayT element NONE) ⇒
  p + 32 ≤ FST (memory_load 64 st)
Proof
  rw[core_heap_allocation_typed_def, core_heap_extent_def] >>
  gvs[byte_sequence_type_def] >> decide_tac
QED

Theorem core_heap_preserved_by_words:
  core_heap_typed env heap old ∧ core_heap_header next ∧
  old.band.base + old.band.reserve = next.band.base + next.band.reserve ∧
  old.memory_size ≤ next.memory_size ∧
  FST (memory_load 64 old) ≤ FST (memory_load 64 next) ∧
  (∀a. old.band.base + old.band.reserve ≤ a ∧ a + 32 ≤ FST (memory_load 64 old) ⇒
       FST (memory_load a next) = FST (memory_load a old)) ⇒
  core_heap_typed env heap next
Proof
  rw[core_heap_typed_def] >>
  `core_heap_allocation_typed env heap old p ty length` by metis_tac[] >>
  `old.band.base + old.band.reserve ≤ p` by fs[core_heap_allocation_typed_def] >>
  `byte_sequence_type ty ∨ (∃element. ty = ArrayT element NONE) ⇒
     FST (memory_load p next) = FST (memory_load p old)` by
    (strip_tac >> first_x_assum irule >> metis_tac[core_heap_allocated_header_span]) >>
  `∀i item. core_heap_slot_type env ty length i = SOME item ⇒
     FST (read_memory_word env item (core_heap_slot_address p ty i) next) =
     FST (read_memory_word env item (core_heap_slot_address p ty i) old)` by
    (rpt strip_tac >> drule core_heap_slot_span >>
     disch_then (qspec_then `p` strip_assume_tac) >>
     qpat_x_assum `∀a. _ ≤ a ∧ _ ⇒ _`
       (qspec_then `core_heap_slot_address p ty i` mp_tac) >>
     impl_tac >- (fs[core_heap_allocation_typed_def] >> decide_tac) >>
     simp[read_memory_word_def, LET_THM, pairTheory.ELIM_UNCURRY]) >>
  fs[core_heap_allocation_typed_def] >>
  conj_tac
  >- (Cases_on `ty` >> gvs[byte_sequence_type_def] >>
      rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> decide_tac) >>
  rw[core_heap_word_typed_def] >> metis_tac[core_heap_word_typed_def]
QED

Theorem core_heap_preserved_by_prefix:
  core_heap_typed env heap old ∧ core_heap_header next ∧
  memory_preserves_heap_prefix old next ⇒ core_heap_typed env heap next
Proof
  strip_tac >> irule core_heap_preserved_by_words >> simp[] >>
  qexists_tac `old` >> simp[] >>
  `old.band.base = next.band.base ∧ old.band.reserve = next.band.reserve ∧
   old.memory_size ≤ next.memory_size ∧
   FST (memory_load 64 old) ≤ FST (memory_load 64 next)` by
    fs[memory_preserves_heap_prefix_def] >>
  simp[] >>
  rw[] >> irule memory_load_preserves_heap_prefix >> simp[] >>
  fs[core_heap_typed_def, core_heap_header_def] >> decide_tac
QED

Theorem allocate_memory_preserves_heap_prefix:
  core_heap_header st ∧ bytes_needed + 31 + 2 ** 64 ≤ 2 ** 256 ∧
  allocate_memory bytes_needed st = INL (p,next) ⇒
  memory_preserves_heap_prefix st next
Proof
  strip_tac >> drule_all allocate_memory_span >>
  simp[] >> strip_tac >> fs[memory_preserves_heap_prefix_def] >>
  `st.memory_size ≤ (SND (memory_load 64 st)).memory_size` by
    simp[memory_load_def, memory_read_def, memory_touch_def, yulEvaluatorTheory.touched_size_def] >>
  `∀addr word st'. st'.memory_size ≤ (memory_store addr word st').memory_size` by
    simp[memory_store_def, memory_write_def, memory_touch_def, yulEvaluatorTheory.touched_size_def] >>
  qpat_x_assum `allocate_memory _ _ = INL _` mp_tac >>
  Cases_on `memory_load 64 st` >>
  gvs[allocate_memory_def, finalize_allocation_def, LET_THM] >>
  IF_CASES_TAC >> gvs[] >> metis_tac[LESS_EQ_TRANS]
QED

Definition core_heap_typing_extends_def:
  core_heap_typing_extends heap next ⇔
    (∀key length. FLOOKUP heap.allocations key = SOME length ⇒
                  FLOOKUP next.allocations key = SOME length) ∧
    heap.initialized_words ⊆ next.initialized_words
End

Theorem core_heap_typing_extends_refl[simp]:
  core_heap_typing_extends heap heap
Proof
  simp[core_heap_typing_extends_def]
QED

Theorem core_heap_typing_extends_trans:
  core_heap_typing_extends first second ∧ core_heap_typing_extends second third ⇒
  core_heap_typing_extends first third
Proof
  rw[core_heap_typing_extends_def] >> metis_tac[pred_setTheory.SUBSET_TRANS]
QED

Theorem core_heap_initialize_extends[simp]:
  core_heap_typing_extends heap
    (heap with initialized_words := a INSERT heap.initialized_words)
Proof
  simp[core_heap_typing_extends_def, pred_setTheory.SUBSET_DEF]
QED

Theorem core_heap_ready_extends:
  core_heap_typing_extends heap next ∧ core_heap_reference_ready env heap p ty ⇒
  core_heap_reference_ready env next p ty
Proof
  rw[core_heap_typing_extends_def, core_heap_reference_ready_def,
     pred_setTheory.SUBSET_DEF] >> metis_tac[]
QED

Theorem core_heap_word_extends:
  core_heap_typing_extends heap next ∧ core_heap_word_typed env heap ty a st ⇒
  core_heap_word_typed env next ty a st
Proof
  rw[core_heap_word_typed_def] >> qexists_tac `v` >> simp[] >>
  Cases_on `v` >> gvs[] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  metis_tac[core_heap_ready_extends]
QED

Triviality core_heap_allocation_extends:
  core_heap_typing_extends heap next ∧ heap.initialized_words = next.initialized_words ∧
  core_heap_allocation_typed env heap st p ty length ⇒
  core_heap_allocation_typed env next st p ty length
Proof
  rw[core_heap_allocation_typed_def] >> metis_tac[core_heap_word_extends]
QED

Theorem core_heap_register_allocation:
  core_heap_typed env heap st ∧ core_heap_allocation_typed env heap st p ty length ∧
  (∀n. FLOOKUP heap.allocations (p,ty) = SOME n ⇒ n = length) ∧
  (∀q qty n. FLOOKUP heap.allocations (q,qty) = SOME n ⇒ q + core_heap_extent qty n ≤ p) ⇒
  core_heap_typed env (heap with allocations := heap.allocations |+ ((p,ty),length)) st
Proof
  strip_tac >>
  qabbrev_tac `updated = heap with allocations := heap.allocations |+ ((p,ty),length)` >>
  `updated.initialized_words = heap.initialized_words` by simp[Abbr `updated`] >>
  `core_heap_typing_extends heap updated` by
    (simp[core_heap_typing_extends_def, Abbr `updated`, finite_mapTheory.FLOOKUP_UPDATE] >>
     Cases_on `key` >> simp[] >> metis_tac[]) >>
  fs[core_heap_typed_def] >> rpt conj_tac
  >- (rpt strip_tac >> irule core_heap_allocation_extends >> qexists_tac `heap` >> simp[] >>
      pop_assum mp_tac >> simp[Abbr `updated`, finite_mapTheory.FLOOKUP_UPDATE] >>
      IF_CASES_TAC >> gvs[] >> metis_tac[])
  >- (fs[core_heap_typing_extends_def] >> metis_tac[]) >>
  rpt gen_tac >> simp[Abbr `updated`, finite_mapTheory.FLOOKUP_UPDATE] >>
  rpt (IF_CASES_TAC >> gvs[]) >> metis_tac[]
QED

Theorem core_heap_initialized_span:
  core_heap_typed env heap st ∧ a ∈ heap.initialized_words ⇒
  128 ≤ a ∧ a + 32 ≤ FST (memory_load 64 st)
Proof
  rw[core_heap_typed_def] >>
  `∃p ty length i item. FLOOKUP heap.allocations (p,ty) = SOME length ∧
     core_heap_slot_type env ty length i = SOME item ∧ a = core_heap_slot_address p ty i`
     by metis_tac[] >>
  drule core_heap_slot_span >> disch_then (qspec_then `p` strip_assume_tac) >>
  `core_heap_allocation_typed env heap st p ty length` by metis_tac[] >>
  fs[core_heap_allocation_typed_def, core_heap_header_def] >> decide_tac
QED

Theorem core_heap_lookup_allocation:
  core_heap_typed env heap st ∧ FLOOKUP heap.allocations (p,ty) = SOME length ⇒
  core_heap_allocation_typed env heap st p ty length
Proof
  simp[core_heap_typed_def]
QED

Theorem core_heap_allocate_extends:
  core_heap_typed env heap st ∧ p = FST (memory_load 64 st) ∧
  (ty = BytesT ∨ (∃element. ty = ArrayT element NONE) ∨
   (∃element. ty = ArrayT element (SOME length)) ∨
   (∃id fields. ty = StructT id ∧ lookup_struct env id = SOME fields ∧
     length = LENGTH fields)) ⇒
  core_heap_typing_extends heap (heap with allocations := heap.allocations |+ ((p,ty),length))
Proof
  rpt strip_tac >>
  simp[core_heap_typing_extends_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  rpt strip_tac >> IF_CASES_TAC >> gvs[] >>
  drule_all core_heap_lookup_allocation >>
  simp[core_heap_allocation_typed_def, core_heap_extent_def, byte_sequence_type_def] >>
  decide_tac
QED

Theorem allocate_memory_shell_typed:
  core_heap_typed env heap st ∧ 32 * length + 31 + 2 ** 64 ≤ 2 ** 256 ∧
  ((∃element. ty = ArrayT element (SOME length)) ∨
   (∃id fields. ty = StructT id ∧ lookup_struct env id = SOME fields ∧ length = LENGTH fields)) ⇒
  case allocate_memory (32 * length) st of
    INL (p,next) =>
      p = FST (memory_load 64 st) ∧ next.band = st.band ∧
      core_heap_typed env (heap with allocations := heap.allocations |+ ((p,ty),length)) next
  | INR c => c = PanicCompletion 65
Proof
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) >>
  `core_heap_header st` by fs[core_heap_typed_def] >>
  drule_all (Q.INST [`bytes_needed` |-> `32 * length`] allocate_memory_span) >>
  Cases_on `allocate_memory (32 * length) st` >> simp[] >>
  rename1 `allocate_memory _ _ = INL allocation` >> PairCases_on `allocation` >>
  simp[] >> strip_tac >>
  `memory_preserves_heap_prefix st allocation1` by
    metis_tac[allocate_memory_preserves_heap_prefix] >>
  `core_heap_typed env heap allocation1` by
    (irule core_heap_preserved_by_prefix >> simp[] >> qexists_tac `st` >> simp[]) >>
  `∀q qty n. FLOOKUP heap.allocations (q,qty) = SOME n ⇒ q + core_heap_extent qty n ≤ allocation0`
    by (rpt strip_tac >>
        `core_heap_allocation_typed env heap st q qty n` by simp[core_heap_lookup_allocation] >>
        fs[core_heap_allocation_typed_def]) >>
  `∀n. FLOOKUP heap.allocations (allocation0,ty) = SOME n ⇒ n = length` by
    (rpt strip_tac >>
     `core_heap_allocation_typed env heap st allocation0 ty n` by simp[core_heap_lookup_allocation] >>
     qpat_x_assum `(∃element. _) ∨ _` strip_assume_tac >> gvs[core_heap_allocation_typed_def]) >>
  `allocation1.band.base + allocation1.band.reserve ≤ allocation0` by
    (qpat_x_assum `(allocation1 : source_state).band = st.band` SUBST1_TAC >>
     qpat_x_assum `allocation0 = FST (memory_load 64 st)` SUBST1_TAC >>
     qpat_x_assum `core_heap_header st` mp_tac >> simp_tac bool_ss [core_heap_header_def]) >>
  `∀i item. core_heap_slot_type env ty length i = SOME item ⇒
    core_heap_slot_address allocation0 ty i ∉ heap.initialized_words` by
    (rpt strip_tac >>
     imp_res_tac core_heap_initialized_span >>
     drule core_heap_slot_span >> disch_then (qspec_then `allocation0` strip_assume_tac) >>
     decide_tac) >>
  `core_heap_allocation_typed env heap allocation1 allocation0 ty length` by
    (qpat_x_assum `∀n. FLOOKUP heap.allocations _ = SOME n ⇒ n = length` (K ALL_TAC) >>
     qpat_x_assum `(∃element. _) ∨ _` strip_assume_tac >>
     simp[core_heap_allocation_typed_def, memory_allocation_type_def, core_heap_extent_def,
          byte_sequence_type_def] >> metis_tac[]) >>
  qpat_x_assum `allocation0 = FST (memory_load 64 st)` (SUBST_ALL_TAC o SYM) >>
  irule core_heap_register_allocation >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem empty_memory_reads:
  ∀n a. yul_mem_read FEMPTY a n = REPLICATE n 0w
Proof
  Induct >> simp[yulEvaluatorTheory.yul_mem_read_def]
QED

Theorem initial_memory_heap_header:
  st.memory = FEMPTY ∧ 128 ≤ st.band.base ∧
  st.band.base + st.band.reserve < 2 ** 64 ⇒
  core_heap_header (memory_store 64 (st.band.base + st.band.reserve) st)
Proof
  strip_tac >> qabbrev_tac ‘p = st.band.base + st.band.reserve’ >>
  ‘p < 2 ** 64’ by simp[Abbr ‘p’] >>
  ‘p < 2 ** 256’ by (fs[] >> decide_tac) >>
  simp[core_heap_header_def, memory_store_load] >>
  ‘FST (memory_load 96 (memory_store 64 p st)) = FST (memory_load 96 st)’ by
    (irule memory_load_store_disjoint >> simp[]) >>
  ‘FST (memory_load 96 st) = 0’ by
    (simp[memory_load_def, memory_read_def, empty_memory_reads] >> EVAL_TAC) >>
  ‘(memory_store 64 p st).band.base = st.band.base ∧
   (memory_store 64 p st).band.reserve = st.band.reserve’ by
    simp[memory_store_def, memory_write_band_fields] >>
  fs[Abbr ‘p’]
QED
