Theory solidityImmutableSafety
Ancestors
  solidityAST solidityCore solidityCoreFlow solidityCoreSafety solidityCoreWf solidityEntry solidityEntrySafety
  solidityEvaluator solidityMemory solidityMemoryDefault solidityMemorySafety solidityMemoryUpdate
  solidityScalar solidityState solidityStorage solidityTypeSafety solidityFlowSafety
  solidityMemoryReadSafety solidityImmutableMemorySafety yulEvaluator

Definition core_immutable_value_typed_def:
  core_immutable_value_typed env ty s ⇔
    scalar_has_type env ty s ∧
    (∀f. s = InternalFunctionValue (INL f) ⇒ IS_SOME (ALOOKUP env.function_ids f))
End

Theorem core_immutable_value_ready:
  core_immutable_value_typed env ty s ⇔
  scalar_has_type env ty s ∧ core_ready_value env heap self (ScalarValue s)
Proof
  Cases_on ‘s’ >> simp[core_immutable_value_typed_def, core_ready_value_def] >>
  rename1 ‘InternalFunctionValue choice’ >> Cases_on ‘choice’ >>
  simp[core_immutable_value_typed_def, core_ready_value_def]
QED

Definition deployed_immutables_typed_def:
  deployed_immutables_typed env imm ⇔
    ∀x ty. ALOOKUP env.immutables x = SOME ty ⇒
      ∃s. (case FLOOKUP imm (ast_key x) of
              SOME held => SOME held
            | NONE => default_elementary ty) = SOME s ∧
           core_immutable_value_typed env ty s
End

Definition creation_immutables_typed_def:
  creation_immutables_typed env (st : source_state) ⇔
    IS_NONE st.immutables ∧ 128 + 32 * LENGTH env.immutables ≤ st.band.base ∧
    ∀i. i < LENGTH env.immutables ⇒
      ∃s. core_immutable_value_typed env (SND (EL i env.immutables)) s ∧
        word_value env (SND (EL i env.immutables)) (FST (memory_load (128 + 32 * i) st)) =
          INL (ScalarValue s) ∧
        memory_word env (SND (EL i env.immutables)) (ScalarValue s) =
          SOME (FST (memory_load (128 + 32 * i) st))
End

Theorem immutable_offset_lookup:
  ∀fields x. OPTION_MAP SND (immutable_offset x fields) = ALOOKUP fields x
Proof
  Induct >> simp[immutable_offset_def] >> Cases >>
  rw[immutable_offset_def] >> first_x_assum (qspec_then ‘x’ assume_tac) >>
  Cases_on ‘immutable_offset x fields’ >> gvs[pairTheory.ELIM_UNCURRY] >>
  rename1 ‘immutable_offset x fields = SOME p’ >> Cases_on ‘p’ >> fs[]
QED

Theorem immutable_offset_index:
  ∀fields x a ty.
    immutable_offset x fields = SOME (a,ty) ⇒
    ∃i. i < LENGTH fields ∧ EL i fields = (x,ty) ∧ a = 128 + 32 * i
Proof
  Induct >> simp[immutable_offset_def] >> Cases >>
  rw[immutable_offset_def, AllCaseEqs()]
  >- (qexists_tac ‘0’ >> simp[]) >>
  first_x_assum drule >> strip_tac >>
  qexists_tac ‘SUC i’ >> simp[] >> decide_tac
QED

Triviality core_immutable_default_value:
  wf_core_environment env ∧ wf_core_function_ids env ∧ core_scalar_type env ty ⇒
  ∃s. core_immutable_value_typed env ty s ∧
      word_value env ty 0 = INL (ScalarValue s) ∧ memory_word env ty (ScalarValue s) = SOME 0
Proof
  strip_tac >> drule_all core_memory_scalar_default >> strip_tac >>
  qexists_tac ‘s’ >> simp[core_immutable_value_typed_def] >>
  Cases_on ‘s’ >> gvs[core_atom_literal_ok_def] >>
  rename1 ‘InternalFunctionValue choice’ >> Cases_on ‘choice’ >>
  gvs[core_atom_literal_ok_def, memory_word_def, scalar_number_def] >>
  drule_all wf_core_function_ids_lookup >> simp[]
QED

Theorem creation_immutables_zero:
  wf_core_environment env ∧ wf_core_function_ids env ∧ IS_NONE st.immutables ∧
  128 + 32 * LENGTH env.immutables ≤ st.band.base ∧
  (∀i. i < LENGTH env.immutables ⇒ FST (memory_load (128 + 32 * i) st) = 0) ⇒
  creation_immutables_typed env st
Proof
  rw[creation_immutables_typed_def] >>
  irule core_immutable_default_value >>
  simp[] >>
  ‘EVERY (λ(_,ty). reference_scalar_type env ty) env.immutables’ by
    fs[wf_core_environment_def] >>
  pop_assum (mp_tac o Q.SPEC ‘i’ o REWRITE_RULE [listTheory.EVERY_EL]) >>
  Cases_on ‘EL i env.immutables’ >> simp[reference_scalar_type_def]
QED

Triviality allocate_memory_keeps_immutables:
  allocate_memory bytes st = INL (p,next) ⇒ next.immutables = st.immutables
Proof
  simp[allocate_memory_def, finalize_allocation_def, memory_load_def, memory_read_def,
       memory_store_def, memory_write_def, memory_touch_def, AllCaseEqs()] >> rw[] >> simp[]
QED

Theorem entry_memory_keeps_immutables:
  entry_memory copy st = INL next ⇒ next.immutables = st.immutables
Proof
  Cases_on ‘copy’ >> simp[entry_memory_def, AllCaseEqs()] >> strip_tac >>
  gvs[AllCaseEqs()] >>
  TRY (drule allocate_memory_keeps_immutables >> strip_tac) >>
  simp[memory_store_def, memory_write_def, memory_touch_def]
QED

Theorem entry_memory_immutable_word:
  st.memory = FEMPTY ∧ 128 ≤ a ∧ a + 32 ≤ st.band.base ∧
  st.band.base + st.band.reserve < 2 ** 64 ∧
  (∀bs. copy = SOME bs ⇒ LENGTH bs < 2 ** 64) ∧ entry_memory copy st = INL next ⇒
  FST (memory_load a next) = 0
Proof
  strip_tac >>
  qabbrev_tac ‘free = st.band.base + st.band.reserve’ >>
  ‘128 ≤ st.band.base ∧ a < 2 ** 256 ∧ free < 2 ** 256’ by
    (fs[Abbr ‘free’] >> decide_tac) >>
  ‘FST (memory_load a st) = 0’ by
    (simp[memory_load_def, memory_read_def, empty_memory_reads] >> EVAL_TAC >> simp[]) >>
  ‘FST (memory_load a (memory_store 64 free st)) = 0’ by
    (‘FST (memory_load a (memory_store 64 free st)) = FST (memory_load a st)’ suffices_by simp[] >>
     irule memory_load_store_disjoint >> simp[arithmeticTheory.LESS_MOD] >> decide_tac) >>
  ‘core_heap_header (memory_store 64 free st)’ by
    simp[Abbr ‘free’, initial_memory_heap_header] >>
  ‘st.band.base + st.band.reserve = free’ by simp[Abbr ‘free’] >>
  Cases_on ‘copy’ >> gvs[entry_memory_def] >>
  rename1 ‘LENGTH bs < _’ >>
  qabbrev_tac ‘initial = memory_store 64 (st.band.base + st.band.reserve) st’ >>
  ‘LENGTH bs + 31 + 2 ** 64 ≤ 2 ** 256’ by (fs[] >> decide_tac) >>
  drule_all (Q.INST [‘bytes_needed’ |-> ‘LENGTH (bs : 8 word list)’] allocate_memory_span) >>
  Cases_on ‘allocate_memory (LENGTH bs) initial’ >> gvs[] >>
  rename1 ‘allocate_memory _ _ = INL alloc’ >> PairCases_on ‘alloc’ >> gvs[] >>
  strip_tac >>
  ‘alloc0 = st.band.base + st.band.reserve’ by
    fs[Abbr ‘initial’, memory_store_load] >>
  ‘FST (memory_read a 32 (memory_write alloc0 bs alloc1)) = FST (memory_read a 32 alloc1)’ by
    (irule memory_read_write_disjoint >>
     ‘a < 2 ** 256 ∧ alloc0 < 2 ** 256’ by (fs[] >> decide_tac) >>
     simp[arithmeticTheory.LESS_MOD] >> decide_tac) >>
  ‘FST (memory_read a 32 alloc1) = FST (memory_read a 32 initial)’ by
    (first_x_assum irule >> decide_tac) >>
  qpat_assum ‘FST (memory_load a initial) = 0’ mp_tac >>
  gvs[memory_load_def, pairTheory.ELIM_UNCURRY]
QED

Theorem entry_memory_creation_immutables:
  wf_core_environment env ∧ wf_core_function_ids env ∧ IS_NONE st.immutables ∧
  st.memory = FEMPTY ∧ 128 + 32 * LENGTH env.immutables ≤ st.band.base ∧
  st.band.base + st.band.reserve < 2 ** 64 ∧
  (∀bs. copy = SOME bs ⇒ LENGTH bs < 2 ** 64) ∧ entry_memory copy st = INL next ⇒
  creation_immutables_typed env next
Proof
  strip_tac >>
  ‘128 ≤ st.band.base’ by decide_tac >>
  drule_all entry_memory_band >> strip_tac >>
  drule entry_memory_keeps_immutables >> strip_tac >>
  irule creation_immutables_zero >> fs[] >>
  rw[] >> irule entry_memory_immutable_word >> simp[] >>
  qexistsl_tac [‘copy’, ‘st’] >> simp[] >> decide_tac
QED

Theorem creation_immutables_preserved:
  creation_immutables_typed env old ∧ core_heap_header old ∧
  memory_preserves_heap_prefix old next ∧ next.immutables = old.immutables ⇒
  creation_immutables_typed env next
Proof
  rw[creation_immutables_typed_def, memory_preserves_heap_prefix_def] >>
  ‘128 + 32 * i + 32 ≤ FST (memory_load 64 old)’ by
    (fs[core_heap_header_def] >> decide_tac) >>
  ‘FST (memory_load (128 + 32 * i) next) = FST (memory_load (128 + 32 * i) old)’ by
    (simp[memory_load_def, pairTheory.ELIM_UNCURRY] >>
     AP_TERM_TAC >> first_x_assum irule >> decide_tac) >>
  qpat_x_assum ‘∀i. i < LENGTH env.immutables ⇒ _’ (drule_then strip_assume_tac) >>
  fs[] >> qexists_tac ‘s’ >> simp[]
QED

Theorem creation_immutables_preserved_by_words:
  creation_immutables_typed env old ∧ memory_preserves_immutable_words old next ⇒
  creation_immutables_typed env next
Proof
  rw[creation_immutables_typed_def, memory_preserves_immutable_words_def] >>
  ‘FST (memory_load (128 + 32 * i) next) = FST (memory_load (128 + 32 * i) old)’ by
    (first_x_assum irule >> decide_tac) >>
  simp[] >> first_x_assum drule >> simp[]
QED

Theorem creation_immutables_lookup:
  creation_immutables_typed env st ∧ immutable_offset x env.immutables = SOME (a,ty) ⇒
  ∃s. core_immutable_value_typed env ty s ∧
      word_value env ty (FST (memory_load a st)) = INL (ScalarValue s) ∧
      memory_word env ty (ScalarValue s) = SOME (FST (memory_load a st))
Proof
  strip_tac >> drule immutable_offset_index >> strip_tac >>
  gvs[creation_immutables_typed_def] >>
  first_x_assum (drule_then strip_assume_tac) >> gvs[]
QED

Triviality memory_immutables_typed:
  ∀fields a.
    (∀i. i < LENGTH fields ⇒
      ∃s. core_immutable_value_typed env (SND (EL i fields)) s ∧
        word_value env (SND (EL i fields)) (FST (memory_load (a + 32 * i) st)) =
          INL (ScalarValue s) ∧
        memory_word env (SND (EL i fields)) (ScalarValue s) =
          SOME (FST (memory_load (a + 32 * i) st))) ⇒
    ∃imm. memory_immutables env a fields st = SOME imm ∧
      ∀x ty. ALOOKUP fields x = SOME ty ⇒
        ∃s. FLOOKUP imm (ast_key x) = SOME s ∧ core_immutable_value_typed env ty s
Proof
  Induct >> simp[memory_immutables_def] >> Cases >>
  rpt gen_tac >> strip_tac >>
  qpat_assum ‘∀i. i < _ ⇒ _’ (qspec_then ‘0’ (strip_assume_tac o SIMP_RULE (srw_ss()) [])) >>
  qpat_x_assum ‘∀a. (∀i. _ ⇒ _) ⇒ ∃imm. _’ (qspec_then ‘a + 32’ mp_tac) >>
  impl_tac
  >- (rw[] >> qpat_x_assum ‘∀i. i < _ ⇒ _’ (qspec_then ‘SUC i’ mp_tac) >>
      ‘a + 32 * SUC i = a + 32 + 32 * i’ by decide_tac >> simp[]) >>
  strip_tac >>
  simp[memory_immutables_def, finite_mapTheory.FLOOKUP_UPDATE, ast_key_injective] >>
  rw[] >> gvs[]
QED

Theorem creation_immutables_snapshot:
  creation_immutables_typed env st ⇒
  ∃imm. memory_immutables env 128 env.immutables st = SOME imm ∧
        deployed_immutables_typed env imm
Proof
  rw[creation_immutables_typed_def] >>
  mp_tac (Q.SPECL [‘env.immutables’, ‘128’] memory_immutables_typed) >> simp[] >>
  strip_tac >>
  qexists_tac ‘imm’ >> simp[deployed_immutables_typed_def] >>
  rw[] >> first_x_assum (drule_then strip_assume_tac) >> simp[] >>
  qexists_tac ‘s’ >> simp[]
QED

Triviality immutable_offset_exists:
  ALOOKUP fields x = SOME ty ⇒ ∃a. immutable_offset x fields = SOME (a,ty)
Proof
  strip_tac >> mp_tac (Q.SPECL [‘fields’, ‘x’] immutable_offset_lookup) >>
  Cases_on ‘immutable_offset x fields’ >> simp[] >>
  rename1 ‘immutable_offset x fields = SOME p’ >> Cases_on ‘p’ >> simp[]
QED

Theorem eval_read_creation_immutable:
  eval_atom st.scopes atom = SOME (ReferenceValue (ImmutableReference x)) ∧
  ALOOKUP env.immutables x = SOME ty ∧ creation_immutables_typed env st ∧
  core_heap_typed env heap st ⇒
  ∃s next. eval_operation env st (ReadOperation ty atom) = INL (ScalarValue s,next) ∧
    core_immutable_value_typed env ty s ∧ creation_immutables_typed env next ∧
    core_heap_typed env heap next ∧ next.band = st.band ∧
    next.scopes = st.scopes ∧ next.targets = st.targets ∧ next.frame = st.frame
Proof
  strip_tac >> drule immutable_offset_exists >> strip_tac >>
  drule_all creation_immutables_lookup >> strip_tac >>
  drule immutable_offset_index >> strip_tac >>
  ‘a + 32 ≤ st.band.base ∧ a + 32 < 2 ** 64 ∧ a < 2 ** 256’ by
    (fs[creation_immutables_typed_def, core_heap_typed_def, core_heap_header_def] >> decide_tac) >>
  ‘(memory_touch a 32 st).band = st.band’ by
    (irule memory_touch_outside_band >> simp[yulEvaluatorTheory.yul_memory_in_bounds_def]) >>
  qexistsl_tac [‘s’, ‘memory_touch a 32 st’] >>
  simp[eval_operation_def, read_memory_word_def, memory_load_next, pairTheory.ELIM_UNCURRY,
       read_result_def, memory_touch_heap_typed] >>
  fs[creation_immutables_typed_def, memory_load_touch, memory_touch_def] >> rw[] >> fs[]
QED

Theorem eval_read_deployed_immutable:
  eval_atom st.scopes atom = SOME (ReferenceValue (ImmutableReference x)) ∧
  ALOOKUP env.immutables x = SOME ty ∧ st.immutables = SOME imm ∧
  deployed_immutables_typed env imm ⇒
  ∃s. eval_operation env st (ReadOperation ty atom) = INL (ScalarValue s,st) ∧
      core_immutable_value_typed env ty s
Proof
  rw[deployed_immutables_typed_def] >> first_x_assum (drule_then strip_assume_tac) >>
  qexists_tac ‘s’ >> Cases_on ‘FLOOKUP imm (ast_key x)’ >> gvs[eval_operation_def]
QED

Triviality core_immutable_word_roundtrip:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  ALOOKUP env.immutables x = SOME ty ∧ core_immutable_value_typed env ty s ⇒
  ∃w. memory_word env ty (ScalarValue s) = SOME w ∧ w < 2 ** 256 ∧
      word_value env ty w = INL (ScalarValue s)
Proof
  strip_tac >>
  irule scalar_memory_word_roundtrip >> simp[] >>
  fs[wf_core_environment_def, core_immutable_value_typed_def, listTheory.EVERY_MEM] >>
  sg ‘core_scalar_type env ty’
  >- (drule alistTheory.ALOOKUP_MEM >> strip_tac >>
      qpat_x_assum ‘∀e. MEM e env.immutables ⇒ _’ (drule_then mp_tac) >>
      simp[reference_scalar_type_def]) >>
  simp[]
QED

Triviality core_heap_store_immutable_word:
  core_heap_typed env heap st ∧ 128 ≤ a ∧ a + 32 ≤ st.band.base ⇒
  core_heap_typed env heap (memory_store a w st) ∧ (memory_store a w st).band = st.band
Proof
  strip_tac >>
  ‘core_heap_header st’ by fs[core_heap_typed_def] >>
  ‘a + 32 < 2 ** 64’ by (fs[core_heap_header_def] >> decide_tac) >>
  ‘a < 2 ** 256’ by (fs[core_heap_header_def] >> decide_tac) >>
  ‘(memory_store a w st).band = st.band’ by
    (simp[memory_store_def, memory_write_def] >>
     irule memory_touch_outside_band >>
     fs[solidityScalarTheory.num_to_bytes_length, yulEvaluatorTheory.yul_memory_in_bounds_def]) >>
  simp[] >> irule core_heap_preserved_by_words >>
  ‘core_heap_header (memory_store a w st)’ by
    (simp[memory_store_def] >> irule memory_write_heap_header >>
     simp[arithmeticTheory.LESS_MOD]) >>
  simp[] >> qexists_tac ‘st’ >> simp[] >>
  ‘FST (memory_load 64 (memory_store a w st)) = FST (memory_load 64 st)’ by
    (irule memory_load_store_disjoint >> simp[arithmeticTheory.LESS_MOD] >> decide_tac) >>
  ‘st.memory_size ≤ (memory_store a w st).memory_size’ by
    simp[memory_store_def, memory_write_def, memory_touch_def, touched_size_def] >>
  simp[] >> rpt strip_tac >> irule memory_load_store_disjoint >>
  rename1 ‘st.band.base + st.band.reserve ≤ read_addr’ >>
  ‘read_addr < 2 ** 256’ by (fs[core_heap_header_def] >> decide_tac) >>
  simp[arithmeticTheory.LESS_MOD] >> decide_tac
QED

Theorem write_creation_immutable:
  wf_core_environment env ∧ wf_core_function_ids env ∧
  FLOOKUP st.targets (ast_key target) = SOME (ValueTarget (ImmutableReference x)) ∧
  ALOOKUP env.immutables x = SOME ty ∧ core_immutable_value_typed env ty s ∧
  creation_immutables_typed env st ∧ core_heap_typed env heap st ⇒
  ∃next. write_target_value env target (ScalarValue s) st = SOME next ∧
    creation_immutables_typed env next ∧ core_heap_typed env heap next ∧
    next.band = st.band ∧ next.scopes = st.scopes ∧
    next.targets = st.targets ∧ next.frame = st.frame
Proof
  strip_tac >> drule immutable_offset_exists >> strip_tac >>
  drule_all core_immutable_word_roundtrip >> strip_tac >>
  drule immutable_offset_index >> strip_tac >>
  ‘128 ≤ a ∧ a + 32 ≤ st.band.base ∧ st.band.base < 2 ** 64’ by
    (fs[creation_immutables_typed_def, core_heap_typed_def, core_heap_header_def] >> decide_tac) >>
  qabbrev_tac ‘next = memory_store a w st’ >>
  ‘core_heap_typed env heap next ∧ next.band = st.band’ by
    (drule_all core_heap_store_immutable_word >> simp[Abbr ‘next’]) >>
  ‘next.scopes = st.scopes ∧ next.targets = st.targets ∧
   next.frame = st.frame ∧ next.immutables = st.immutables’ by
    simp[Abbr ‘next’, memory_store_def, memory_write_def, memory_touch_def] >>
  fs[creation_immutables_typed_def] >> qexists_tac ‘next’ >>
  simp[creation_immutables_typed_def, write_target_value_def, write_memory_word_def] >>
  conj_tac >- fs[Abbr ‘next’] >>
  rpt strip_tac >> rename1 ‘j < LENGTH env.immutables’ >>
  Cases_on ‘j = i’
  >- (‘FST (memory_load a next) = w’ by simp[Abbr ‘next’, memory_store_load] >>
      qexists_tac ‘s’ >> gvs[]) >>
  ‘FST (memory_load (128 + 32 * j) next) = FST (memory_load (128 + 32 * j) st)’ by
    (simp_tac bool_ss [Abbr ‘next’] >> irule memory_load_store_disjoint >>
     ‘32 * j + 128 < 2 ** 256 ∧ a < 2 ** 256’ by (simp[] >> decide_tac) >>
     simp[arithmeticTheory.LESS_MOD] >> decide_tac) >>
  qpat_x_assum ‘∀i. i < LENGTH env.immutables ⇒ _’ (drule_then strip_assume_tac) >>
  fs[] >> metis_tac[]
QED
