Theory solidityMemoryDefault
Ancestors arithmetic[qualified,ignore_grammar]
  solidityCoreFlow solidityCoreWf solidityAST solidityMemory solidityMemorySafety
  solidityMemoryUpdate solidityStorage solidityScalar solidityEvaluator solidityTypeSafety
  yulEvaluator byte integer finite_map rich_list numposrep vfmTypes vfmConstants

Overload zero_preserves_context[local] =
  ``λ(old : source_state) (next : source_state).
    next.frame = old.frame ∧ next.immutables = old.immutables ∧
    next.scopes = old.scopes ∧ next.targets = old.targets``

Theorem allocate_memory_preserves_context:
  allocate_memory bytes_needed st = INL (p,next) ⇒ zero_preserves_context st next
Proof
  simp[allocate_memory_def, memory_load_def, memory_read_def, memory_touch_def,
       finalize_allocation_def, memory_store_def, memory_write_def,
       pairTheory.ELIM_UNCURRY, LET_THM, AllCaseEqs()] >>
  rw[] >> simp[]
QED

Theorem allocate_byte_array_preserves_context:
  allocate_byte_array len st = INL (p,next) ⇒ zero_preserves_context st next
Proof
  simp[allocate_byte_array_def, AllCaseEqs()] >> rw[] >>
  drule allocate_memory_preserves_context >>
  simp[memory_store_def, memory_write_def, memory_touch_def]
QED

Theorem zero_value_preserves_context:
  (∀env fuel ty st p out. zero_value env fuel ty st = INL (p,out) ⇒
     zero_preserves_context st out) ∧
  (∀env fuel ty p n st out. zero_elements env fuel ty p n st = INL out ⇒
     zero_preserves_context st out) ∧
  (∀env fuel tys p st out. zero_words env fuel tys p st = INL out ⇒
     zero_preserves_context st out)
Proof
  ho_match_mp_tac zero_value_ind >>
  rpt strip_tac >> qpat_x_assum `_ = INL _` mp_tac >>
  simp[Once zero_value_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  rw[] >> imp_res_tac allocate_memory_preserves_context >>
  gvs[memory_store_def, memory_write_def, memory_touch_def] >> rpt IF_CASES_TAC >> gvs[]
QED

Triviality zero_bytes_value:
  ∀n. num_of_be_bytes (REPLICATE n 0w) = 0
Proof
  simp[num_of_be_bytes_def] >>
  Induct >> simp[l2n_def]
QED

Triviality zero_bytes_encoding:
  ∀n. num_to_bytes n 0 = REPLICATE n 0w
Proof
  simp[num_to_bytes_def] >>
  `∀n. bytes_of_num n 0 = REPLICATE n 0w` by (Induct >> simp[bytes_of_num_def]) >>
  simp[]
QED

Triviality yul_mem_write_append:
  ∀xs ys mem a. yul_mem_write mem a (xs ++ ys) =
    yul_mem_write (yul_mem_write mem a xs) (a + LENGTH xs) ys
Proof
  Induct >> simp[yul_mem_write_def] >> rpt gen_tac >>
  AP_THM_TAC >> AP_TERM_TAC >> decide_tac
QED

Triviality touched_size_adjacent:
  touched_size (touched_size z a k) (a + k) n = touched_size z a (k + n)
Proof
  rw[touched_size_def] >> gvs[word_size_def, arithmeticTheory.MAX_ASSOC,
    GSYM arithmeticTheory.ADD_ASSOC, arithmeticTheory.MAX_DEF] >>
  rpt (IF_CASES_TAC >> gvs[]) >>
  `(a + (k + 31)) DIV 32 ≤ (a + (k + (n + 31))) DIV 32` by
    (irule arithmeticTheory.DIV_LE_MONOTONE >> decide_tac) >>
  decide_tac
QED

Triviality memory_write_adjacent:
  st.band.base + st.band.reserve ≤ a ∧ a + LENGTH xs < 2 ** 256 ⇒
  memory_write a (xs ++ ys) st =
  memory_write (a + LENGTH xs) ys (memory_write a xs st)
Proof
  strip_tac >> `a < 2 ** 256` by decide_tac >>
  simp[memory_write_def, memory_touch_def, arithmeticTheory.LESS_MOD, band_overlaps_def,
       yul_mem_write_append, touched_size_adjacent] >>
  rpt (IF_CASES_TAC >> gvs[]) >>
  gvs[yul_memory_in_bounds_def] >> decide_tac
QED

Triviality memory_write_zero_words:
  st.band.base + st.band.reserve ≤ a ∧ a + 32 < 2 ** 256 ⇒
  memory_write a (REPLICATE (32 * SUC k) 0w) st =
  memory_write (a + 32) (REPLICATE (32 * k) 0w) (memory_store a 0 st)
Proof
  strip_tac >>
  `REPLICATE (32 * SUC k) (0w : 8 word) = REPLICATE 32 0w ++ REPLICATE (32 * k) 0w` by
    (`32 * SUC k = 32 + 32 * k` by decide_tac >> simp[REPLICATE_APPEND]) >>
  pop_assum SUBST1_TAC >> simp[memory_store_def, zero_bytes_encoding] >>
  irule (SIMP_RULE (srw_ss()) []
    (Q.INST [`xs` |-> `REPLICATE 32 (0w : 8 word)`] memory_write_adjacent)) >> fs[]
QED

Theorem core_memory_scalar_default:
  wf_core_environment env ∧ wf_core_function_ids env ∧ core_scalar_type env ty ⇒
  ∃s. memory_word env ty (ScalarValue s) = SOME 0 ∧
    word_value env ty 0 = INL (ScalarValue s) ∧ scalar_has_type env ty s
Proof
  strip_tac >> drule_all default_runtime_scalar_typed >> strip_tac >>
  `default_scalar env ty = SOME s` by
    (Cases_on `ty` >> fs[default_runtime_value_def, core_scalar_type_def, is_value_type_def]) >>
  `(∀f. s ≠ InternalFunctionValue (INL f)) ∧ memory_word env ty (ScalarValue s) = SOME 0` by
    (Cases_on `ty` >>
     fs[core_scalar_type_def, is_value_type_def, default_scalar_def, default_elementary_def] >>
     TRY (rename1 `FunctionT kind _ _ _` >> Cases_on `kind`) >>
     gvs[memory_word_def, scalar_word_def, word_type_def, stored_number_def, scalar_number_def,
         wrap_integer_def, LET_THM, zero_bytes_value] >>
     gvs[AllCaseEqs()] >>
     drule_all wf_core_environment_user_value >> strip_tac >>
     gvs[default_elementary_def, memory_word_def, scalar_word_def,
       word_type_def, stored_number_def, wrap_integer_def, LET_THM, zero_bytes_value]) >>
  `∀f. s = InternalFunctionValue (INL f) ⇒ IS_SOME (ALOOKUP env.function_ids f)` by simp[] >>
  drule_all scalar_memory_word_roundtrip >> gvs[] >> qexists_tac `s` >> simp[]
QED

Theorem core_heap_zero_scalar_slots:
  ∀k heap st i.
    wf_core_environment env ∧ wf_core_function_ids env ∧ core_scalar_type env item ∧
    core_heap_typed env heap st ∧ FLOOKUP heap.allocations (p,ty) = SOME length ∧
    (∀j. j < k ⇒ core_heap_slot_type env ty length (i + j) = SOME item) ⇒
      ∃heap1.
        core_heap_typing_extends heap heap1 ∧
        core_heap_typed env heap1
          (memory_write (core_heap_slot_address p ty i) (REPLICATE (32 * k) 0w) st) ∧
        (memory_write (core_heap_slot_address p ty i) (REPLICATE (32 * k) 0w) st).band = st.band ∧
        ∀j. j < k ⇒ core_heap_slot_address p ty (i + j) ∈ heap1.initialized_words
Proof
  Induct
  >- (simp[memory_write_def, memory_touch_def, yul_mem_write_def,
           band_overlaps_def, yul_memory_in_bounds_def, touched_size_def, arithmeticTheory.MAX_DEF] >>
      rpt strip_tac >> qexists_tac `heap` >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  `core_heap_slot_type env ty length i = SOME item` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `st.band.base + st.band.reserve ≤ core_heap_slot_address p ty i ∧
   core_heap_slot_address p ty i + 32 < 2 ** 256` by
    (drule_all core_heap_lookup_allocation >> strip_tac >>
     drule core_heap_slot_span >> disch_then (qspec_then `p` strip_assume_tac) >>
     fs[core_heap_typed_def, core_heap_header_def, core_heap_allocation_typed_def] >> decide_tac) >>
  drule_all memory_write_zero_words >> disch_then (qspec_then `k` SUBST1_TAC) >>
  qabbrev_tac `a = core_heap_slot_address p ty i` >>
  qabbrev_tac `head_heap = heap with initialized_words := a INSERT heap.initialized_words` >>
  `core_heap_typing_extends heap head_heap ∧ FLOOKUP head_heap.allocations (p,ty) = SOME length` by
    simp[Abbr `head_heap`] >>
  `core_heap_typed env head_heap (memory_store a 0 st)` by
    (simp_tac bool_ss [Abbr `a`, Abbr `head_heap`] >> irule core_heap_store_word >>
     simp[] >> drule_all core_memory_scalar_default >> strip_tac >>
     qexists_tac `ScalarValue s` >> simp[]) >>
  `(memory_store a 0 st).band = st.band` by
    (simp_tac bool_ss [Abbr `a`] >> irule core_heap_slot_store_band >> metis_tac[]) >>
  `a + 32 = core_heap_slot_address p ty (i + 1)` by
    (simp[Abbr `a`, core_heap_slot_address_def] >> decide_tac) >>
  last_x_assum (qspecl_then [`head_heap`, `memory_store a 0 st`, `i + 1`] mp_tac) >>
  simp[] >> strip_tac >> rename1 `core_heap_typing_extends head_heap final_heap` >>
  qexists_tac `final_heap` >> simp[] >> conj_tac
  >- (irule core_heap_typing_extends_trans >> qexists_tac `head_heap` >> simp[]) >>
  gen_tac >> Cases_on `j` >> simp[]
  >- fs[core_heap_typing_extends_def, pred_setTheory.SUBSET_DEF, Abbr `head_heap`] >>
  simp[arithmeticTheory.ADD1]
QED

Definition core_heap_word_value_def:
  core_heap_word_value env heap ty w ⇔
    w < 2 ** 256 ∧
    ∃v. word_value env ty w = INL v ∧
      case v of
        ScalarValue s => scalar_has_type env ty s
      | ReferenceValue (MemoryReference p rty) =>
          rty = ty ∧ core_heap_reference_ready env heap p ty
      | _ => F
End

Triviality core_heap_store_default:
  core_heap_typed env heap st ∧ FLOOKUP heap.allocations (p,ty) = SOME length ∧
  core_heap_slot_type env ty length i = SOME item ∧ core_heap_word_value env heap item w ⇒
  core_heap_typed env
    (heap with initialized_words := core_heap_slot_address p ty i INSERT heap.initialized_words)
    (memory_store (core_heap_slot_address p ty i) w st) ∧
  (memory_store (core_heap_slot_address p ty i) w st).band = st.band
Proof
  strip_tac >> conj_tac
  >- (irule core_heap_store_word >> fs[core_heap_word_value_def] >> metis_tac[]) >>
  irule core_heap_slot_store_band >> metis_tac[]
QED

Triviality core_scalar_not_memory_object:
  core_scalar_type env ty ⇒ ¬memory_object_type ty
Proof
  Cases_on `ty` >> simp[core_scalar_type_def, is_value_type_def, memory_object_type_def]
QED

Triviality core_default_non_object:
  core_memory_default_ok env fuel ty ∧ ¬memory_object_type ty ⇒
  core_scalar_type env ty
Proof
  Cases_on `ty` >> simp[memory_object_type_def, Once core_memory_default_ok_def,
    byte_sequence_type_def] >> rename1 `ArrayT _ len` >> Cases_on `len` >>
  simp[memory_object_type_def]
QED

Triviality core_heap_scalar_default_word:
  wf_core_environment env ∧ wf_core_function_ids env ∧ core_scalar_type env ty ⇒
  core_heap_word_value env heap ty 0
Proof
  strip_tac >> drule_all core_memory_scalar_default >> strip_tac >>
  simp[core_heap_word_value_def] >> qexists_tac `ScalarValue s` >> simp[]
QED

Theorem core_heap_ready_word_value:
  core_heap_typed env heap st ∧ memory_object_type ty ∧
  core_heap_reference_ready env heap p ty ⇒ core_heap_word_value env heap ty p
Proof
  strip_tac >> drule_all core_heap_ready_address >> strip_tac >>
  `p < 2 ** 256` by
    (irule arithmeticTheory.LESS_TRANS >> qexists_tac `2 ** 64` >> simp[]) >>
  simp[core_heap_word_value_def, word_value_def]
QED

Theorem core_heap_zero_slot_word:
  (byte_sequence_type ty ∨ (∃item. ty = ArrayT item NONE)) ⇒
  core_heap_word_value env heap ty 96
Proof
  simp[byte_sequence_type_def] >> strip_tac >>
  gvs[core_heap_word_value_def, word_value_def, memory_object_type_def,
      core_heap_reference_ready_def, byte_sequence_type_def]
QED

Theorem core_heap_extends_lookup:
  core_heap_typing_extends h h' ∧ FLOOKUP h.allocations key = SOME n ⇒
  FLOOKUP h'.allocations key = SOME n
Proof
  simp[core_heap_typing_extends_def] >> metis_tac[]
QED

Theorem core_heap_extends_initialized:
  core_heap_typing_extends h h' ∧ a ∈ h.initialized_words ⇒ a ∈ h'.initialized_words
Proof
  simp[core_heap_typing_extends_def, pred_setTheory.SUBSET_DEF] >> metis_tac[]
QED

Theorem core_heap_next_slot:
  core_heap_slot_address p ty i + 32 = core_heap_slot_address p ty (i + 1)
Proof
  simp[core_heap_slot_address_def] >> decide_tac
QED

Triviality core_heap_store_default_step:
  core_heap_typing_extends heap mid ∧ core_heap_typed env mid st ∧
  FLOOKUP heap.allocations (p,ty) = SOME length ∧
  core_heap_slot_type env ty length i = SOME item ∧ core_heap_word_value env mid item w ⇒
  ∃written. core_heap_typing_extends heap written ∧
    core_heap_typed env written (memory_store (core_heap_slot_address p ty i) w st) ∧
    (memory_store (core_heap_slot_address p ty i) w st).band = st.band ∧
    FLOOKUP written.allocations (p,ty) = SOME length ∧
    core_heap_slot_address p ty i ∈ written.initialized_words
Proof
  strip_tac >> drule_all core_heap_extends_lookup >> strip_tac >>
  drule_all core_heap_store_default >> strip_tac >>
  qexists_tac `mid with initialized_words := core_heap_slot_address p ty i INSERT mid.initialized_words` >>
  simp[] >> irule core_heap_typing_extends_trans >> qexists_tac `mid` >> simp[]
QED

Triviality core_heap_default_shell:
  core_heap_typed env heap st ∧
  32 * n + 31 + 2 ** 64 ≤ 2 ** 256 ∧
  ((∃item. ty = ArrayT item (SOME n)) ∨
   (∃id fields. ty = StructT id ∧ lookup_struct env id = SOME fields ∧ n = LENGTH fields)) ∧
  (∀p st1 shell.
     allocate_memory (32 * n) st = INL (p,st1) ∧
     core_heap_typed env shell st1 ∧
     FLOOKUP shell.allocations (p,ty) = SOME n ⇒
     case init p st1 of
       INR c => c = PanicCompletion 65 ∨ c = band_fail st1 (PanicCompletion 65)
     | INL next => ∃heap1. core_heap_typing_extends shell heap1 ∧
         core_heap_typed env heap1 next ∧ next.band = st1.band ∧
         ∀j item. core_heap_slot_type env ty n j = SOME item ⇒
           core_heap_slot_address p ty j ∈ heap1.initialized_words) ⇒
  case (case allocate_memory (32 * n) st of
          INR c => INR c
        | INL (p,st1) =>
          case init p st1 of INR c => INR c | INL next => INL (p,next)) of
    INR c => c = PanicCompletion 65 ∨ c = band_fail st (PanicCompletion 65)
  | INL (p,next) => ∃heap1. core_heap_typing_extends heap heap1 ∧
      core_heap_typed env heap1 next ∧ next.band = st.band ∧
      core_heap_word_value env heap1 ty p
Proof
  rpt (disch_then (CONJUNCTS_THEN2 ASSUME_TAC mp_tac)) >> disch_tac >>
  drule_all allocate_memory_shell_typed >>
  Cases_on `allocate_memory (32 * n) st` >> simp[DISJ_IMP_THM] >>
  rename1 `allocate_memory _ _ = INL res` >> PairCases_on `res` >> simp[] >> strip_tac >>
  qabbrev_tac `shell = heap with allocations := heap.allocations |+ ((res0,ty),n)` >>
  `core_heap_typing_extends heap shell` by
    (simp[Abbr `shell`] >> irule core_heap_allocate_extends >> metis_tac[]) >>
  `FLOOKUP shell.allocations (res0,ty) = SOME n` by simp[Abbr `shell`, FLOOKUP_UPDATE] >>
  qpat_x_assum `∀p st1 shell. _` (qspecl_then [`res0`,`res1`,`shell`] mp_tac) >>
  simp[] >> Cases_on `init (FST (memory_load 64 st)) res1` >>
  simp[band_fail_def, DISJ_IMP_THM] >> strip_tac >>
  rename1 `core_heap_typed env heap1 next` >>
  qexists_tac `heap1` >> simp[] >> conj_tac
  >- (irule core_heap_typing_extends_trans >> qexists_tac `shell` >> simp[]) >>
  irule core_heap_ready_word_value >>
  `(∃s. core_heap_typed env heap1 s)` by (qexists_tac `next` >> simp[]) >>
  `FLOOKUP heap1.allocations (FST (memory_load 64 st),ty) = SOME n` by
    metis_tac[core_heap_extends_lookup] >>
  qpat_x_assum `(∃item. _) ∨ _` strip_assume_tac >>
  gvs[memory_object_type_def, core_heap_reference_ready_def, memory_allocation_type_def,
      byte_sequence_type_def] >> metis_tac[]
QED

Theorem zero_value_progress:
  (∀env fuel ty st heap.
     wf_core_environment env ∧ wf_core_function_ids env ∧ core_memory_default_ok env fuel ty ∧
     core_heap_typed env heap st ⇒
     case zero_value env fuel ty st of
       INR c => c = PanicCompletion 65 ∨ c = band_fail st (PanicCompletion 65)
     | INL (w,next) =>
         ∃heap1. core_heap_typing_extends heap heap1 ∧ core_heap_typed env heap1 next ∧
           next.band = st.band ∧ core_heap_word_value env heap1 ty w) ∧
  (∀env fuel item a k st heap p ty length i.
     wf_core_environment env ∧ wf_core_function_ids env ∧ core_memory_default_ok env fuel item ∧
     core_heap_typed env heap st ∧
     FLOOKUP heap.allocations (p,ty) = SOME length ∧ a = core_heap_slot_address p ty i ∧
     (∀j. j < k ⇒ core_heap_slot_type env ty length (i + j) = SOME item) ⇒
     case zero_elements env fuel item a k st of
       INR c => c = PanicCompletion 65 ∨ c = band_fail st (PanicCompletion 65)
     | INL next =>
         ∃heap1. core_heap_typing_extends heap heap1 ∧ core_heap_typed env heap1 next ∧
           next.band = st.band ∧
           ∀j. j < k ⇒ core_heap_slot_address p ty (i + j) ∈ heap1.initialized_words) ∧
  (∀env fuel tys a st heap p ty length i.
     wf_core_environment env ∧ wf_core_function_ids env ∧ core_memory_default_fields_ok env fuel tys ∧
     core_heap_typed env heap st ∧
     FLOOKUP heap.allocations (p,ty) = SOME length ∧ a = core_heap_slot_address p ty i ∧
     (∀j item. oEL j tys = SOME item ⇒ core_heap_slot_type env ty length (i + j) = SOME item) ⇒
     case zero_words env fuel tys a st of
       INR c => c = PanicCompletion 65 ∨ c = band_fail st (PanicCompletion 65)
     | INL next =>
         ∃heap1. core_heap_typing_extends heap heap1 ∧ core_heap_typed env heap1 next ∧
           next.band = st.band ∧
           ∀j item. oEL j tys = SOME item ⇒
             core_heap_slot_address p ty (i + j) ∈ heap1.initialized_words)
Proof
  ho_match_mp_tac zero_value_ind >> rpt conj_tac
  >- suspend "value"
  >- suspend "elements"
  >- (simp[Once zero_value_def, listTheory.oEL_def] >> rpt strip_tac >> qexists_tac `heap` >> simp[])
  >- suspend "words"
QED

Resume zero_value_progress[value]:
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  Cases_on `core_scalar_type env ty`
  >- (`zero_value env fuel ty st = INL (0,st)` by
        (drule core_scalar_not_memory_object >> strip_tac >> Cases_on `ty` >>
         gvs[memory_object_type_def] >> simp[Once zero_value_def]) >>
      simp[] >> qexists_tac `heap` >> simp[core_heap_scalar_default_word]) >>
  Cases_on `ty` >> gvs[Once core_memory_default_ok_def, byte_sequence_type_def]
  >- (simp[Once zero_value_def] >> qexists_tac `heap` >>
      simp[core_heap_zero_slot_word, byte_sequence_type_def])
  >- (simp[Once zero_value_def] >> qexists_tac `heap` >>
      simp[core_heap_zero_slot_word, byte_sequence_type_def])
  >- suspend "array"
  >- suspend "struct"
QED

Resume zero_value_progress[array]:
  rename1 `ArrayT item len` >> Cases_on `len`
  >- (simp[Once zero_value_def] >> qexists_tac `heap` >>
      simp[core_heap_zero_slot_word, byte_sequence_type_def]) >>
  rename1 `ArrayT item (SOME n)` >>
  fs[Once core_memory_default_ok_def] >>
  pure_once_rewrite_tac[zero_value_def] >>
  simp_tac bool_ss [sol_type_case_def, optionTheory.option_case_def] >>
  irule (SIMP_RULE bool_ss [] (Q.INST [`init` |-> `λp s. zero_elements env fuel item p n s`]
    core_heap_default_shell)) >>
  simp[] >> rpt strip_tac >>
  qpat_x_assum `∀a s. allocate_memory _ _ = INL (a,s) ⇒ _` drule >>
  disch_then (qspecl_then [`shell`,`p`,`ArrayT item (SOME n)`,`n`,`0`] mp_tac) >>
  simp[core_heap_slot_address_def, core_heap_slot_type_def, AllCaseEqs(),
       arithmeticTheory.NOT_LESS_EQUAL]
QED

Resume zero_value_progress[struct]:
  rename1 `StructT id` >> Cases_on `lookup_struct env id` >> gvs[] >>
  rename1 `lookup_struct env id = SOME fields` >>
  pure_once_rewrite_tac[zero_value_def] >>
  simp_tac bool_ss [sol_type_case_def, optionTheory.option_case_def] >>
  simp[] >>
  irule (SIMP_RULE bool_ss [] (Q.INST [`init` |-> `λp s. zero_words env (fuel - 1) (MAP SND fields) p s`]
    core_heap_default_shell)) >>
  simp[] >> rpt strip_tac >>
  qpat_x_assum `∀a s. allocate_memory _ _ = INL (a,s) ⇒ _` drule >>
  disch_then (qspecl_then [`shell`,`p`,`StructT id`,`LENGTH fields`,`0`] mp_tac) >>
  simp[core_heap_slot_address_def, core_heap_slot_type_def, AllCaseEqs(),
       arithmeticTheory.NOT_LESS_EQUAL, listTheory.oEL_EQ_EL, listTheory.EL_MAP]
QED

Resume zero_value_progress[elements]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `k`
  >- (simp[Once zero_value_def] >> qexists_tac `heap` >> simp[]) >>
  pure_once_rewrite_tac[zero_value_def] >>
  Cases_on `memory_object_type item`
  >- suspend "element_cons"
  >> simp[] >>
  `core_scalar_type env item` by metis_tac[core_default_non_object] >>
  irule core_heap_zero_scalar_slots >> (metisTools.METIS_TAC [])
QED

Resume zero_value_progress[element_cons]:
  qpat_x_assum `_ ∧ memory_object_type item ⇒ ∀h. _` mp_tac >> simp[] >>
  disch_then (qspec_then `heap` mp_tac) >> simp[] >>
  Cases_on `zero_value env fuel item st` >> gvs[] >>
  TRY (qpat_x_assum `zero_value _ _ _ _ = INR _` (K ALL_TAC) >>
       Cases_on `st.band.violated` >> gvs[band_fail_def]) >>
  rename1 `zero_value _ _ _ _ = INL res` >> PairCases_on `res` >> gvs[] >> strip_tac >>
  `core_heap_slot_type env ty length i = SOME item` by
    (qpat_x_assum `∀j. j < SUC n ⇒ _` (qspec_then `0` mp_tac) >> simp[]) >>
  drule_all core_heap_store_default_step >> strip_tac >>
  `∀j. j < n ⇒ core_heap_slot_type env ty length (i + 1 + j) = SOME item` by
    (rpt strip_tac >> qpat_x_assum `∀j. j < SUC n ⇒ _` (qspec_then `SUC j` mp_tac) >>
     (simp [arithmeticTheory.ADD1])) >>
  qpat_x_assum `∀h p' ty' len i'. _`
    (qspecl_then [`written`,`p`,`ty`,`length`,`i + 1`] mp_tac) >>
  simp[core_heap_next_slot] >> BasicProvers.TOP_CASE_TAC >> gvs[band_fail_def] >> strip_tac >> gvs[] >>
  rename1 `core_heap_typing_extends written final_heap` >>
  qexists_tac `final_heap` >> simp[] >> conj_tac
  >- (irule core_heap_typing_extends_trans >> qexists_tac `written` >> simp[]) >>
  gen_tac >> Cases_on `j` >> simp[]
  >- metis_tac[core_heap_extends_initialized] >>
  simp[arithmeticTheory.ADD1]
QED

Resume zero_value_progress[words]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `FLOOKUP heap.allocations (p,object_ty) = SOME length` >>
  fs[Once core_memory_default_ok_def] >>
  pure_once_rewrite_tac[zero_value_def] >>
  qpat_x_assum `∀h. _ ⇒ case zero_value _ _ _ _ of _ => _ | _ => _`
    (qspec_then `heap` mp_tac) >> simp[] >>
  Cases_on `zero_value env fuel ty st` >> gvs[] >>
  TRY (qpat_x_assum `zero_value _ _ _ _ = INR _` (K ALL_TAC) >>
       Cases_on `st.band.violated` >> gvs[band_fail_def]) >>
  rename1 `zero_value _ _ _ _ = INL res` >> PairCases_on `res` >> gvs[] >> strip_tac >>
  `core_heap_slot_type env object_ty length i = SOME ty` by
    (qpat_x_assum `∀j item. oEL j (_ :: _) = SOME item ⇒ _`
       (qspecl_then [`0`,`ty`] mp_tac) >> simp[listTheory.oEL_def]) >>
  drule_all core_heap_store_default_step >> strip_tac >>
  `∀j item. oEL j tys = SOME item ⇒ core_heap_slot_type env object_ty length (i + 1 + j) = SOME item` by
    (rpt strip_tac >> qpat_x_assum `∀j item. oEL j (_ :: _) = SOME item ⇒ _`
       (qspecl_then [`SUC j`,`item`] mp_tac) >> simp[listTheory.oEL_def, arithmeticTheory.ADD1]) >>
  qpat_x_assum `∀h p' ty' len i'. _`
    (qspecl_then [`written`,`p`,`object_ty`,`length`,`i + 1`] mp_tac) >>
  simp[core_heap_next_slot] >> BasicProvers.TOP_CASE_TAC >> gvs[band_fail_def] >> strip_tac >> gvs[] >>
  rename1 `core_heap_typing_extends written final_heap` >>
  qexists_tac `final_heap` >> simp[] >> conj_tac
  >- (irule core_heap_typing_extends_trans >> qexists_tac `written` >> simp[]) >>
  gen_tac >> Cases_on `j` >> simp[listTheory.oEL_def]
  >- metis_tac[core_heap_extends_initialized] >>
  simp[arithmeticTheory.ADD1]
QED

Finalise zero_value_progress

Theorem zero_value_typed:
  (∀env fuel ty st heap.
     wf_core_environment env ∧ wf_core_function_ids env ∧ core_memory_default_ok env fuel ty ∧
     core_heap_typed env heap st ∧ ¬st.band.violated ⇒
     case zero_value env fuel ty st of
       INR c => c = PanicCompletion 65
     | INL (w,next) =>
         ∃heap1. core_heap_typing_extends heap heap1 ∧ core_heap_typed env heap1 next ∧
           next.band = st.band ∧ core_heap_word_value env heap1 ty w) ∧
  (∀env fuel item a k st heap p ty length i.
     wf_core_environment env ∧ wf_core_function_ids env ∧ core_memory_default_ok env fuel item ∧
     core_heap_typed env heap st ∧ ¬st.band.violated ∧
     FLOOKUP heap.allocations (p,ty) = SOME length ∧ a = core_heap_slot_address p ty i ∧
     (∀j. j < k ⇒ core_heap_slot_type env ty length (i + j) = SOME item) ⇒
     case zero_elements env fuel item a k st of
       INR c => c = PanicCompletion 65
     | INL next =>
         ∃heap1. core_heap_typing_extends heap heap1 ∧ core_heap_typed env heap1 next ∧
           next.band = st.band ∧
           ∀j. j < k ⇒ core_heap_slot_address p ty (i + j) ∈ heap1.initialized_words) ∧
  (∀env fuel tys a st heap p ty length i.
     wf_core_environment env ∧ wf_core_function_ids env ∧ core_memory_default_fields_ok env fuel tys ∧
     core_heap_typed env heap st ∧ ¬st.band.violated ∧
     FLOOKUP heap.allocations (p,ty) = SOME length ∧ a = core_heap_slot_address p ty i ∧
     (∀j item. oEL j tys = SOME item ⇒ core_heap_slot_type env ty length (i + j) = SOME item) ⇒
     case zero_words env fuel tys a st of
       INR c => c = PanicCompletion 65
     | INL next =>
         ∃heap1. core_heap_typing_extends heap heap1 ∧ core_heap_typed env heap1 next ∧
           next.band = st.band ∧
           ∀j item. oEL j tys = SOME item ⇒
             core_heap_slot_address p ty (i + j) ∈ heap1.initialized_words)
Proof
  rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (drule_all (CONJUNCT1 zero_value_progress) >>
      Cases_on `zero_value env fuel ty st` >> simp[band_fail_def])
  >- (drule_all (CONJUNCT1 (CONJUNCT2 zero_value_progress)) >>
      Cases_on `zero_elements env fuel item a k st` >> simp[band_fail_def]) >>
  drule_all (CONJUNCT2 (CONJUNCT2 zero_value_progress)) >>
  Cases_on `zero_words env fuel tys a st` >> simp[band_fail_def]
QED

Theorem new_dynamic_array_progress:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  core_memory_default_ok env (LENGTH env.type_declarations) item ∧
  core_heap_typed env heap st ⇒
  case new_memory_array env (ArrayT item NONE) len st of
    INR c => c = PanicCompletion 65 ∨ c = band_fail st (PanicCompletion 65)
  | INL (p,next) =>
      ∃more. core_heap_typing_extends heap more ∧ core_heap_typed env more next ∧
        core_heap_reference_ready env more p (ArrayT item NONE) ∧ next.band = st.band ∧
        zero_preserves_context st next
Proof
  strip_tac >> simp[new_memory_array_def] >> IF_CASES_TAC >> simp[] >>
  ‘len < 2 ** 64’ by fs[arithmeticTheory.NOT_LESS_EQUAL] >>
  ‘32 * len + 32 = 32 + 32 * len’ by decide_tac >>
  pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
  drule_all allocate_dynamic_array_shell_typed >>
  disch_then (qspec_then ‘item’ mp_tac) >>
  Cases_on ‘allocate_memory (32 + 32 * len) st’ >> simp[]
  >- (rename1 ‘allocate_memory _ _ = INL allocation’ >> PairCases_on ‘allocation’ >> simp[] >> strip_tac >>
      qabbrev_tac ‘shell = heap with allocations := heap.allocations |+ ((allocation0,ArrayT item NONE),len)’ >>
      qabbrev_tac ‘headed = memory_store allocation0 len allocation1’ >>
      ‘core_heap_typing_extends heap shell’ by
        (simp[Abbr ‘shell’] >> irule core_heap_allocate_extends >> simp[] >> metis_tac[]) >>
      ‘FLOOKUP shell.allocations (allocation0, ArrayT item NONE) = SOME len’ by
        simp[Abbr ‘shell’, FLOOKUP_UPDATE] >>
      mp_tac (Q.SPECL [‘env’,‘LENGTH env.type_declarations’,‘item’,‘allocation0 + 32’,
                       ‘len’,‘headed’,‘shell’,‘allocation0’,‘ArrayT item NONE’,‘len’,‘0’]
        (CONJUNCT1 (CONJUNCT2 zero_value_progress))) >>
      simp[core_heap_slot_type_def, core_heap_slot_address_def, arithmeticTheory.NOT_LESS_EQUAL] >>
      Cases_on ‘zero_elements env (LENGTH env.type_declarations) item (allocation0 + 32) len headed’ >>
      gvs[band_fail_def] >> strip_tac >> gvs[] >>
      rename1 ‘zero_elements _ _ _ _ _ _ = INL next’ >> qexists_tac ‘heap1’ >> simp[] >>
      conj_tac >- metis_tac[core_heap_typing_extends_trans] >>
      conj_tac
      >- (simp[core_heap_reference_ready_def, memory_allocation_type_def, byte_sequence_type_def,
               core_heap_slot_type_def, core_heap_slot_address_def, AllCaseEqs(),
               arithmeticTheory.NOT_LESS_EQUAL] >>
          disj2_tac >> qexists_tac ‘len’ >> simp[] >> metis_tac[core_heap_extends_lookup]) >>
      drule (CONJUNCT1 (CONJUNCT2 zero_value_preserves_context)) >> strip_tac >>
      drule allocate_memory_preserves_context >> strip_tac >>
      fs[Abbr ‘headed’, memory_store_def, memory_write_def, memory_touch_def]) >>
  simp[DISJ_IMP_THM]
QED

Theorem new_dynamic_array_typed:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  core_memory_default_ok env (LENGTH env.type_declarations) item ∧
  core_heap_typed env heap st ∧ ¬st.band.violated ⇒
  case new_memory_array env (ArrayT item NONE) len st of
    INR c => c = PanicCompletion 65
  | INL (p,next) =>
      ∃more. core_heap_typing_extends heap more ∧ core_heap_typed env more next ∧
        core_heap_reference_ready env more p (ArrayT item NONE) ∧ next.band = st.band ∧
        zero_preserves_context st next
Proof
  strip_tac >> drule_all new_dynamic_array_progress >>
  disch_then (qspec_then ‘len’ mp_tac) >>
  Cases_on ‘new_memory_array env (ArrayT item NONE) len st’ >> simp[band_fail_def]
QED
