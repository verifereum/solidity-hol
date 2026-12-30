Theory solidityImmutableSafety
Ancestors
  solidityAST solidityCore solidityCoreFlow solidityCoreSafety solidityCoreWf solidityEntry solidityEntrySafety
  solidityEvaluator solidityMemory solidityMemoryDefault solidityMemorySafety solidityMemoryUpdate
  solidityScalar solidityState solidityStorage solidityTypeSafety yulEvaluator

Definition core_immutable_value_typed_def:
  core_immutable_value_typed env ty s ⇔
    scalar_has_type env ty s ∧ core_atom_function_word_ok env (ConstantAtom s)
End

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
  Cases_on ‘s’ >> gvs[core_atom_function_word_ok_def] >>
  rename1 ‘InternalFunctionValue choice’ >> Cases_on ‘choice’ >>
  gvs[core_atom_function_word_ok_def, memory_word_def, scalar_number_def] >>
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
