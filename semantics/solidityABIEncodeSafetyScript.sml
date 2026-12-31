Theory solidityABIEncodeSafety
Ancestors
  solidityABI solidityABISafety solidityAST solidityCalldataSafety solidityCore
  solidityCoreFlow solidityCoreWf solidityEvaluator solidityFlowSafety solidityMaterializationSafety
  solidityMemory solidityMemoryReadSafety solidityMemorySafety solidityMemoryUpdate solidityState
  solidityStorageSafety yulEvaluator

Theorem scratch_write_preserves_heap:
  core_heap_typed env heap st ⇒
  core_heap_typed env heap (scratch_write w st) ∧ (scratch_write w st).band = st.band ∧
  memory_preserves_heap_prefix st (scratch_write w st) ∧
  FST (memory_load 64 (scratch_write w st)) = FST (memory_load 64 st)
Proof
  Cases_on ‘w’ >> simp[scratch_write_def, memory_preserves_heap_prefix_def] >>
  strip_tac >>
  ‘core_heap_header st’ by fs[core_heap_typed_def] >>
  qabbrev_tac ‘bs = num_to_bytes 32 (w2n x)’ >>
  qabbrev_tac ‘next = memory_write 0 bs st’ >>
  ‘LENGTH bs = 32’ by simp[Abbr ‘bs’, solidityScalarTheory.num_to_bytes_length] >>
  ‘128 ≤ st.band.base ∧ FST (memory_load 64 st) < 2 ** 64’ by fs[core_heap_header_def] >>
  ‘next.band = st.band ∧ st.memory_size ≤ next.memory_size’ by
    (simp[Abbr ‘next’, memory_write_def, memory_touch_def,
          band_overlaps_def, touched_size_def] >> decide_tac) >>
  ‘core_heap_header next’ by
    (simp[Abbr ‘next’] >> irule memory_write_heap_header >> simp[]) >>
  ‘∀a n. 32 ≤ a ∧ a < 2 ** 256 ⇒ FST (memory_read a n next) = FST (memory_read a n st)’ by
    (rw[Abbr ‘next’] >> irule memory_read_write_disjoint >> simp[arithmeticTheory.LESS_MOD]) >>
  ‘FST (memory_load 64 next) = FST (memory_load 64 st)’ by
    simp[memory_load_def, pairTheory.ELIM_UNCURRY] >>
  ‘∀a n. 128 ≤ a ∧ a + n ≤ FST (memory_load 64 st) ⇒
         FST (memory_read a n next) = FST (memory_read a n st)’ by
    (rpt strip_tac >> first_assum irule >> fs[] >> decide_tac) >>
  ‘memory_preserves_heap_prefix st next’ by simp[memory_preserves_heap_prefix_def] >>
  simp[] >> irule core_heap_preserved_by_prefix >> simp[] >> qexists_tac ‘st’ >> simp[]
QED

Triviality runtime_abi_scalar_progress:
  IS_SOME (value_abi_value env (case ty of LocatedT _ item => item | _ => ty) (ScalarValue s)) ⇒
  ∃out. runtime_abi_value env reach st ty (ScalarValue s) = (INL out,reach,st)
Proof
  Cases_on ‘ty’ >> simp[runtime_abi_value_def, LET_THM, optionTheory.IS_SOME_EXISTS] >>
  rw[] >> simp[]
QED

Triviality runtime_abi_memory_progress:
  core_heap_typed env heap st ∧ core_heap_reference_ready env heap p ty ∧ memory_object_type ty ∧
  abi_object_leaves_ok env (LENGTH env.type_declarations) ty ∧ reach ≤ FST (memory_load 64 st) ⇒
  ∃out reach1 next.
    runtime_abi_value env reach st (LocatedT loc ty) (ReferenceValue (MemoryReference p ty)) =
      (INL out,reach1,next) ∧
    core_heap_typed env heap next ∧ next.band = st.band ∧
    FST (memory_load 64 next) = FST (memory_load 64 st) ∧ reach1 ≤ FST (memory_load 64 st)
Proof
  strip_tac >>
  qabbrev_tac ‘v = ReferenceValue (MemoryReference p ty)’ >>
  qabbrev_tac ‘fuel = LENGTH env.type_declarations’ >>
  ‘memory_abi_value_typed env heap ty v’ by simp[memory_abi_value_typed_def, Abbr ‘v’] >>
  drule_all (cj 1 memory_value_progress) >>
  disch_then (qspec_then ‘reach’ mp_tac) >>
  Cases_on ‘memory_value env fuel ty v reach st’ >>
  rename1 ‘memory_value _ _ _ _ _ _ = (result, fields)’ >>
  PairCases_on ‘fields’ >> simp[memory_abi_read_typed_def] >> strip_tac >>
  drule_all (cj 1 memory_value_reach) >> simp[] >> strip_tac >>
  ‘FST (memory_load 64 fields1) = FST (memory_load 64 st)’ by
    (mp_tac (Q.SPECL [‘env’, ‘fuel’, ‘ty’, ‘v’, ‘reach’, ‘st’] (cj 1 memory_value_free_pointer)) >>
     simp[]) >>
  gvs[optionTheory.IS_SOME_EXISTS] >>
  simp[runtime_abi_value_def, array_copy_value_def, LET_THM, Abbr ‘v’, Abbr ‘fuel’] >>
  fs[Abbr ‘v’, Abbr ‘fuel’]
QED

Theorem scratch_reach_bounded:
  core_heap_header st ∧ reach ≤ FST (memory_load 64 st) ⇒
  scratch_reach reach w ≤ FST (memory_load 64 st)
Proof
  Cases_on ‘w’ >> simp[scratch_reach_def, core_heap_header_def] >> decide_tac
QED

Triviality abi_input_object_type:
  loc ≠ StorageLoc ∧ located_type_ok env loc ty ⇒ memory_object_type ty
Proof
  Cases_on ‘loc’ >> Cases_on ‘ty’ >>
  fs[located_type_ok_def, located_layout_ok_def, located_object_shape_def,
     memory_object_type_def, byte_sequence_type_def]
QED

Definition abi_encoder_input_typed_def:
  abi_encoder_input_typed env heap ty v ⇔
    abi_type_ok env ty ∧
    case ty of
      LocatedT _ item =>
        (byte_sequence_type item ∧ ∃bs. v = ScalarValue (BytesValue bs)) ∨
        (∃p. v = ReferenceValue (MemoryReference p item) ∧
             located_type_ok env MemoryLoc item ∧ core_heap_reference_ready env heap p item) ∨
        (∃p n. v = ReferenceValue (CalldataReference p n item) ∧
               located_type_ok env CalldataLoc item) ∨
        (∃a slot layout. v = ReferenceValue (StorageReference PersistentStorage a slot 0 item layout) ∧
                         located_type_ok env StorageLoc item)
    | _ => ∃s. v = ScalarValue s ∧ scalar_has_type env ty s
End

Triviality abi_encoder_target_leaves:
  abi_type_ok env (LocatedT loc ty) ⇒ abi_object_leaves_ok env (LENGTH env.type_declarations) ty
Proof
  Cases_on ‘loc’ >>
  simp[abi_type_ok_def, abi_scalar_type_def, is_stored_scalar_type_def,
       located_type_ok_def, located_layout_ok_def]
QED

Theorem abi_encoder_scalar_input:
  abi_type_ok env ty ∧ scalar_has_type env ty s ⇒
  abi_encoder_input_typed env heap ty (ScalarValue s)
Proof
  Cases_on ‘ty’ >> simp[abi_encoder_input_typed_def] >> fs[scalar_has_type_def,
    elementary_scalar_has_type_def]
QED

Theorem abi_encoder_object_input:
  abi_type_ok env (LocatedT loc ty) ∧
  value_has_type env (SingleType (LocatedT actual ty)) v ∧
  core_ready_value env heap self v ⇒
  abi_encoder_input_typed env heap (LocatedT loc ty) v
Proof
  Cases_on ‘v’ >> simp[value_has_type_def, scalar_has_type_def, elementary_scalar_has_type_def] >>
  rename1 ‘ReferenceValue ref’ >> Cases_on ‘ref’ >> Cases_on ‘actual’ >>
  simp[value_has_type_def, core_ready_value_def, core_ready_reference_def, abi_encoder_input_typed_def] >>
  rpt strip_tac >> gvs[] >>
  TRY (rename1 ‘StorageReference backend addr slot offset rty layout’ >>
       Cases_on ‘backend’ >> Cases_on ‘offset’ >>
       gvs[value_has_type_def, abi_encoder_input_typed_def] >> NO_TAC) >>
  rename1 ‘located_type_ok env MemoryLoc item’ >>
  Cases_on ‘item = FixedBytesT 1’ >>
  gvs[located_type_ok_def, located_layout_ok_def, located_object_shape_def, byte_sequence_type_def]
QED

Triviality runtime_abi_calldata_progress:
  located_type_ok env CalldataLoc ty ⇒
  (∃out. runtime_abi_value env reach st (LocatedT loc ty) (ReferenceValue (CalldataReference p n ty)) =
     (INL out,reach,st)) ∨
  ∃partial. runtime_abi_value env reach st (LocatedT loc ty) (ReferenceValue (CalldataReference p n ty)) =
     (INR (RevertCompletion [],partial),reach,st)
Proof
  strip_tac >>
  ‘memory_object_type ty’ by (irule abi_input_object_type >> qexistsl_tac [‘env’, ‘CalldataLoc’] >> simp[]) >>
  ‘abi_object_leaves_ok env (LENGTH env.type_declarations) ty’ by
    fs[located_type_ok_def, located_layout_ok_def] >>
  drule_all (cj 1 calldata_value_progress) >>
  disch_then (qspecl_then [‘st.frame.call_data’, ‘p’, ‘n’] mp_tac) >>
  Cases_on ‘calldata_value env (LENGTH env.type_declarations) st.frame.call_data ty p n’ >>
  simp[runtime_abi_value_def, array_copy_value_def, LET_THM, AllCaseEqs()] >>
  simp[optionTheory.IS_SOME_EXISTS] >> rw[] >> gvs[] >>
  rename1 ‘calldata_value _ _ _ _ _ _ = INR failure’ >> Cases_on ‘failure’ >> gvs[]
QED

Theorem runtime_abi_value_progress:
  wf_core_environment env ∧ core_heap_typed env heap st ∧
  abi_encoder_input_typed env heap ty v ∧ reach ≤ FST (memory_load 64 st) ∧
  runtime_abi_value env reach st ty v = (res,reached,next) ⇒
  core_heap_typed env heap next ∧ next.band = st.band ∧
  FST (memory_load 64 next) = FST (memory_load 64 st) ∧ reached ≤ FST (memory_load 64 st) ∧
  ∀reason partial. res = INR (InvalidCompletion reason,partial) ⇒ storage_abi_boundary reason
Proof
  strip_tac >> Cases_on ‘ty’
  >~ [‘LocatedT loc item’] >-
    (fs[abi_encoder_input_typed_def] >> rpt (first_x_assum DISJ_CASES_TAC) >> gvs[]
     >- (sg ‘IS_SOME (value_abi_value env item (ScalarValue (BytesValue bs)))’
         >- (fs[byte_sequence_type_def] >> simp[Once value_abi_value_def, abi_value_def]) >>
         ‘∃out. runtime_abi_value env reach st (LocatedT loc item) (ScalarValue (BytesValue bs)) =
            (INL out,reach,st)’ by
           (irule runtime_abi_scalar_progress >> simp[]) >> gvs[])
     >- (‘memory_object_type item’ by (irule abi_input_object_type >> qexistsl_tac [‘env’, ‘MemoryLoc’] >> simp[]) >>
         drule abi_encoder_target_leaves >> strip_tac >>
         drule_all runtime_abi_memory_progress >> disch_then (qspec_then ‘loc’ strip_assume_tac) >> gvs[])
     >- (drule runtime_abi_calldata_progress >>
         disch_then (qspecl_then [‘st’, ‘reach’, ‘p’, ‘n’, ‘loc’] strip_assume_tac) >> gvs[]) >>
     ‘value_has_type env (SingleType (LocatedT StorageLoc item))
       (ReferenceValue (StorageReference PersistentStorage a slot 0 item layout))’ by simp[value_has_type_def] >>
     ‘∀reason partial. res = INR (InvalidCompletion reason,partial) ⇒ storage_abi_boundary reason’ by
       (rpt strip_tac >> irule runtime_abi_storage_progress >> simp[] >> metis_tac[pairTheory.FST]) >>
     ‘core_heap_header st’ by fs[core_heap_typed_def] >>
     qpat_x_assum ‘runtime_abi_value _ _ _ _ _ = _’ mp_tac >>
     simp[runtime_abi_value_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
     Cases_on ‘storage_abi_value env (LENGTH env.type_declarations) st.world.accounts a slot item’ >>
     rw[] >> drule scratch_write_preserves_heap >>
     disch_then (qspec_then ‘r’ strip_assume_tac) >> simp[scratch_reach_bounded]) >>
  gvs[abi_encoder_input_typed_def, abi_type_ok_def] >>
  drule_all abi_scalar_encodable >>
  disch_then (strip_assume_tac o REWRITE_RULE [optionTheory.IS_SOME_EXISTS]) >>
  gvs[runtime_abi_value_def, LET_THM]
QED

Theorem runtime_abi_values_progress:
  ∀tys vs st reach res reached next.
    wf_core_environment env ∧ core_heap_typed env heap st ∧
    LIST_REL (abi_encoder_input_typed env heap) tys vs ∧ reach ≤ FST (memory_load 64 st) ∧
    runtime_abi_values env reach st tys vs = (res,reached,next) ⇒
    core_heap_typed env heap next ∧ next.band = st.band ∧
    FST (memory_load 64 next) = FST (memory_load 64 st) ∧ reached ≤ FST (memory_load 64 st) ∧
    ∀reason done partial. res = INR (InvalidCompletion reason,done,partial) ⇒
      storage_abi_boundary reason
Proof
  Induct >> Cases_on ‘vs’ >> simp[Once runtime_abi_values_def] >>
  rpt gen_tac >> strip_tac >>
  rename1 ‘abi_encoder_input_typed env heap ty v’ >>
  Cases_on ‘runtime_abi_value env reach st ty v’ >>
  rename1 ‘runtime_abi_value _ _ _ _ _ = (head, trace)’ >> PairCases_on ‘trace’ >>
  drule_all runtime_abi_value_progress >> strip_tac >>
  Cases_on ‘head’ >> gvs[]
  >- (rename1 ‘runtime_abi_value _ _ _ _ _ = (INL encoded,reach1,mid)’ >>
      PairCases_on ‘encoded’ >> gvs[pairTheory.ELIM_UNCURRY] >>
      rename1 ‘LIST_REL (abi_encoder_input_typed env heap) tys tail’ >>
      Cases_on ‘runtime_abi_values env reach1 mid tys tail’ >>
      rename1 ‘runtime_abi_values _ _ _ _ _ = (rest, tail_trace)’ >>
      PairCases_on ‘tail_trace’ >> fs[] >>
      ‘reach1 ≤ FST (memory_load 64 mid)’ by simp[] >>
      first_x_assum drule_all >> strip_tac >> Cases_on ‘rest’ >> gvs[AllCaseEqs()] >>
      rpt strip_tac >> gvs[] >> metis_tac[]) >>
  rename1 ‘runtime_abi_value _ _ _ _ _ = (INR failure,_,_)’ >>
  Cases_on ‘failure’ >> gvs[]
QED

Theorem encoded_runtime_values_progress:
  wf_core_environment env ∧ core_heap_typed env heap st ∧
  LIST_REL (abi_encoder_input_typed env heap) tys vs ∧
  encoded_runtime_values env st tys vs = (res,next) ⇒
  core_heap_typed env heap next ∧ next.band = st.band ∧
  FST (memory_load 64 next) = FST (memory_load 64 st) ∧
  ∀reason writes. res = INR (InvalidCompletion reason,writes) ⇒ storage_abi_boundary reason
Proof
  strip_tac >>
  Cases_on ‘runtime_abi_values env 0 st tys vs’ >>
  rename1 ‘runtime_abi_values _ _ _ _ _ = (out,trace)’ >> PairCases_on ‘trace’ >>
  drule_all (SIMP_RULE (srw_ss()) [] (Q.INST [‘reach’ |-> ‘0’]
    (Q.SPECL [‘tys’, ‘vs’, ‘st’, ‘reach’, ‘out’, ‘trace0’, ‘trace1’] runtime_abi_values_progress))) >>
  strip_tac >>
  qpat_x_assum ‘encoded_runtime_values _ _ _ _ = _’ mp_tac >>
  simp[encoded_runtime_values_def, encoder_state_def, pairTheory.ELIM_UNCURRY] >>
  Cases_on ‘out’ >> rw[] >> gvs[AllCaseEqs()]
QED

Overload abi_read_context[local] =
  ``λ(st : source_state) (next : source_state).
      next.frame = st.frame ∧ next.scopes = st.scopes ∧ next.targets = st.targets ∧
      next.immutables = st.immutables``

Triviality scratch_write_context:
  abi_read_context st (scratch_write w st)
Proof
  Cases_on ‘w’ >> simp[scratch_write_def, memory_write_def, memory_touch_def]
QED

Triviality signature_selector_finish:
  core_heap_typed env heap st ∧ core_heap_typed env more copied ∧
  core_heap_reference_ready env more q StringT ∧ memory_preserves_heap_prefix st copied ∧
  copied.band = st.band ∧ abi_read_context st copied ⇒
  ∃bs touched next. memory_bytes q copied = (bs,touched) ∧
    finalize_allocation (FST (memory_load 64 st)) 0 touched = INL next ∧
    core_heap_typed env heap next ∧ next.band = st.band ∧ abi_read_context st next
Proof
  strip_tac >>
  drule_all (SIMP_RULE (srw_ss()) [byte_sequence_type_def]
    (Q.INST [‘ty’ |-> ‘StringT’] core_heap_memory_bytes)) >> strip_tac >>
  ‘memory_preserves_heap_prefix copied next’ by
    (mp_tac (Q.INST [‘p’ |-> ‘q’, ‘st’ |-> ‘copied’] memory_bytes_preserves_heap_prefix) >> simp[]) >>
  ‘memory_preserves_heap_prefix st next’ by metis_tac[memory_preserves_heap_prefix_trans] >>
  ‘core_heap_header st ∧ core_heap_header next’ by fs[core_heap_typed_def] >>
  drule_all finalize_scratch_allocation >> strip_tac >>
  rename1 ‘finalize_allocation _ _ _ = INL restored’ >>
  ‘abi_read_context copied next’ by
    (mp_tac (Q.INST [‘p’ |-> ‘q’, ‘st’ |-> ‘copied’] memory_argument_read_context) >> simp[]) >>
  qexistsl_tac [‘bs’, ‘next’, ‘restored’] >> simp[] >>
  irule core_heap_preserved_by_prefix >> simp[] >> metis_tac[]
QED

Theorem signature_selector_progress:
  core_heap_typed env heap st ∧
  ((∃p. r = MemoryReference p StringT ∧ core_heap_reference_ready env heap p StringT) ∨
   (∃p n. r = CalldataReference p n StringT) ∨
   (∃owner slot span. r = StorageReference PersistentStorage owner slot 0 StringT span)) ⇒
  case signature_selector env r st of
    INL (prefix,next) =>
      core_heap_typed env heap next ∧ next.band = st.band ∧ abi_read_context st next
  | INR (InvalidCompletion reason, _) => storage_abi_boundary reason ∨
      (st.band.violated ∧ reason = "unsupported: reserved memory")
  | INR (PanicCompletion _, _) => T
  | INR (RevertCompletion _, _) => T
  | INR (FuelExhausted, _) => T
  | INR _ => F
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  qabbrev_tac ‘initial = SND (memory_load 64 st)’ >>
  ‘initial.band = st.band ∧ core_heap_typed env heap initial ∧
   memory_preserves_heap_prefix st initial ∧ abi_read_context st initial’ by
    (simp[Abbr ‘initial’, memory_load_next, memory_touch_heap_typed, memory_touch_preserves_heap_prefix] >>
     ‘128 ≤ st.band.base’ by fs[core_heap_typed_def, core_heap_header_def] >>
     conj_tac >- (irule memory_touch_outside_band >> simp[]) >> simp[memory_touch_def]) >>
  qabbrev_tac ‘object = case r of MemoryReference _ _ => INL (ReferenceValue r,initial)
    | _ => copy_to_memory env (LENGTH env.type_declarations) (ReferenceValue r) initial’ >>
  ‘case object of
      INL (value,next) => ∃more. core_heap_typed env more next ∧
        core_heap_slot_value env more StringT value ∧ next.band = initial.band ∧
        memory_preserves_heap_prefix initial next ∧ abi_read_context initial next
    | INR (InvalidCompletion reason, _) => storage_abi_boundary reason ∨
        (initial.band.violated ∧ reason = "unsupported: reserved memory")
    | INR (PanicCompletion _, _) => T
    | INR (RevertCompletion _, _) => T
    | INR (FuelExhausted, _) => T
    | INR _ => F’ by
    (qpat_x_assum ‘(_ ∨ _ ∨ _)’ strip_assume_tac >> gvs[]
     >- (simp[Abbr ‘object’, memory_preserves_heap_prefix_def, core_heap_slot_value_def,
          memory_object_type_def, byte_sequence_type_def] >> metis_tac[])
     >- (rename1 ‘CalldataReference p n StringT’ >>
         drule (SIMP_RULE (srw_ss()) [byte_sequence_type_def]
           (Q.INST [‘ty’ |-> ‘StringT’] copy_calldata_bytes_preserves_prefix)) >>
         disch_then (qspecl_then [‘n’,‘LENGTH env.type_declarations’,‘p’] mp_tac) >>
         simp[Abbr ‘object’] >> rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
         simp[band_fail_def] >> rpt (IF_CASES_TAC >> gvs[]) >> metis_tac[]) >>
     rename1 ‘StorageReference PersistentStorage owner slot 0 StringT span’ >>
     drule (SIMP_RULE (srw_ss()) [byte_sequence_type_def]
       (Q.INST [‘ty’ |-> ‘StringT’] materialize_storage_bytes_preserves_prefix)) >>
     disch_then (qspecl_then [‘slot’,‘LENGTH env.type_declarations’,‘owner’,
       ‘initial.world.accounts’] mp_tac) >>
     simp[Abbr ‘object’, copy_to_memory_def] >> rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> metis_tac[]) >>
  qpat_x_assum ‘(∃p. r = MemoryReference p StringT ∧ _) ∨ _’ kall_tac >>
  PURE_REWRITE_TAC[signature_selector_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  qpat_assum ‘Abbrev (initial = _)’ (PURE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum ‘Abbrev (object = _)’ (PURE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  Cases_on ‘object’ >> gvs[]
  >- (PairCases_on ‘x’ >> fs[core_heap_slot_value_def, is_value_type_def] >>
      ‘memory_preserves_heap_prefix st x1’ by metis_tac[memory_preserves_heap_prefix_trans] >>
      drule_all signature_selector_finish >> strip_tac >> simp[]) >>
  PairCases_on ‘y’ >> Cases_on ‘y0’ >> fs[]
QED

Triviality array_copy_value_context:
  abi_read_context st (SND (SND (array_copy_value env reach st ty ref)))
Proof
  Cases_on ‘ref’ >> simp[array_copy_value_def, cj 1 memory_value_preserves_context] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  simp[scratch_write_context]
QED

Triviality runtime_abi_value_context:
  runtime_abi_value env reach st ty v = (res,last,next) ⇒ abi_read_context st next
Proof
  PURE_REWRITE_TAC[runtime_abi_value_def, LET_THM] >>
  qabbrev_tac ‘item = case ty of LocatedT _ elem => elem | elem => elem’ >>
  Cases_on ‘v’ >> simp[] >>
  TRY (rename1 ‘ReferenceValue ref’ >> Cases_on ‘ref’) >> simp[] >>
  rpt ((pairarg_tac ORELSE BasicProvers.TOP_CASE_TAC) >> gvs[]) >>
  rpt strip_tac >> gvs[] >>
  simp[scratch_write_context] >>
  qpat_x_assum ‘array_copy_value _ _ _ _ _ = _’ (mp_tac o AP_TERM
    (Term ‘λ(r : (runtime_value + source_completion # abi_partial) # num # source_state). SND (SND r)’)) >>
  simp[array_copy_value_context] >> metis_tac[array_copy_value_context]
QED

Triviality runtime_abi_values_context:
  ∀tys vs reach st res last next.
    runtime_abi_values env reach st tys vs = (res,last,next) ⇒ abi_read_context st next
Proof
  Induct >> Cases_on ‘vs’ >> simp[Once runtime_abi_values_def, LET_THM] >>
  rpt gen_tac >> rpt ((pairarg_tac ORELSE BasicProvers.TOP_CASE_TAC) >> gvs[]) >>
  strip_tac >> gvs[] >> imp_res_tac runtime_abi_value_context >> gvs[] >>
  res_tac >> fs[]
QED

Theorem encoded_runtime_values_preserves_context:
  encoded_runtime_values env st tys vs = (res,next) ⇒ abi_read_context st next
Proof
  simp[encoded_runtime_values_def, encoder_state_def, LET_THM] >>
  rpt ((pairarg_tac ORELSE BasicProvers.TOP_CASE_TAC) >> gvs[]) >>
  strip_tac >> gvs[] >> imp_res_tac runtime_abi_values_context >> simp[]
QED

Theorem core_flow_abi_atom_ready:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  abi_type_ok env ty ∧ wf_abi_atom env ctx ty atom ∧ core_flow_check_atoms env flow [atom] ⇒
  ∃v. eval_atom st.scopes atom = SOME v ∧ abi_encoder_input_typed env heap ty v
Proof
  strip_tac >> Cases_on ‘ty’
  >~ [‘abi_encoder_input_typed env heap (LocatedT loc item)’] >-
    (Cases_on ‘atom’
     >- (rename1 ‘wf_abi_atom env ctx (LocatedT loc item) (BoundAtom x)’ >>
         ‘∃actual. ALOOKUP ctx.bindings x = SOME (SingleType (LocatedT actual item))’ by
           (Cases_on ‘byte_sequence_type item’ >> Cases_on ‘ALOOKUP ctx.bindings x’ >> fs[wf_abi_atom_def] >>
            rename1 ‘ALOOKUP ctx.bindings x = SOME bound’ >> Cases_on ‘bound’ >> fs[] >>
            rename1 ‘ALOOKUP ctx.bindings x = SOME (SingleType bound)’ >>
            Cases_on ‘bound’ >> gvs[]) >>
         ‘wf_core_atom env ctx (SingleType (LocatedT actual item)) (BoundAtom x)’ by
           simp[wf_core_atom_def] >>
         drule_all core_flow_atom_ready >> strip_tac >>
         qexists_tac ‘v’ >> simp[] >> irule abi_encoder_object_input >> simp[] >>
         conj_tac
         >- (qexists_tac ‘actual’ >> Cases_on ‘v’ >> fs[core_runtime_value_type_def]) >>
         qexists_tac ‘st.frame.self_address’ >> simp[])
     >- (rename1 ‘wf_abi_atom env ctx (LocatedT loc item) (ConstantAtom s)’ >>
         Cases_on ‘s’ >> fs[wf_abi_atom_def] >> simp[eval_atom_def, abi_encoder_input_typed_def])) >>
  fs[wf_abi_atom_def] >> drule_all core_flow_atom_ready >> strip_tac >>
  qexists_tac ‘v’ >> simp[] >> Cases_on ‘v’ >>
  fs[core_runtime_value_type_def, value_has_type_def] >> irule abi_encoder_scalar_input >> simp[]
QED

Theorem core_flow_abi_atoms_ready:
  ∀tys atoms.
    core_flow_state_typed env heap ctx outer flow ghost st ∧ EVERY (abi_type_ok env) tys ∧
    LIST_REL (wf_abi_atom env ctx) tys atoms ∧ core_flow_check_atoms env flow atoms ⇒
    ∃vs. eval_atoms st.scopes atoms = SOME vs ∧ LIST_REL (abi_encoder_input_typed env heap) tys vs
Proof
  Induct >> Cases_on ‘atoms’ >>
  simp[eval_atoms_def, core_flow_check_atoms_def, core_flow_operands_ready_def] >>
  rpt strip_tac >>
  rename1 ‘core_atom_literal_ok env first’ >>
  rename1 ‘EVERY (core_atom_literal_ok env) rest’ >>
  ‘core_flow_check_atoms env flow [first] ∧ core_flow_check_atoms env flow rest’ by
    simp[core_flow_check_atoms_def, core_flow_operands_ready_def] >>
  first_x_assum drule_all >> strip_tac >> drule_all core_flow_abi_atom_ready >>
  strip_tac >> simp[]
QED

Triviality runtime_abi_value_no_fuel:
  wf_core_environment env ∧ core_heap_typed env heap st ∧
  abi_encoder_input_typed env heap ty v ∧ reach ≤ FST (memory_load 64 st) ⇒
  FST (runtime_abi_value env reach st ty v) ≠ INR (FuelExhausted,partial)
Proof
  strip_tac >> Cases_on ‘ty’
  >~ [‘abi_encoder_input_typed env heap (LocatedT loc item)’] >-
    (fs[abi_encoder_input_typed_def] >> rpt (first_x_assum DISJ_CASES_TAC) >> gvs[]
     >- (simp[runtime_abi_value_def, LET_THM] >> BasicProvers.TOP_CASE_TAC >> simp[])
     >- (‘memory_object_type item’ by
           (irule abi_input_object_type >> qexistsl_tac [‘env’, ‘MemoryLoc’] >> simp[]) >>
         drule abi_encoder_target_leaves >> strip_tac >>
         drule_all runtime_abi_memory_progress >>
         disch_then (qspec_then ‘loc’ strip_assume_tac) >> gvs[])
     >- (drule runtime_abi_calldata_progress >>
         disch_then (qspecl_then [‘st’, ‘reach’, ‘p’, ‘n’, ‘loc’] strip_assume_tac) >> gvs[]) >>
     simp[runtime_abi_value_def, LET_THM] >>
     Cases_on ‘storage_abi_value env (LENGTH env.type_declarations) st.world.accounts a slot item’ >>
     rename1 ‘storage_abi_value _ _ _ _ _ _ = (res,w)’ >>
     drule (cj 1 storage_abi_value_no_fuel) >> Cases_on ‘res’ >> gvs[] >>
     rename1 ‘storage_abi_value _ _ _ _ _ _ = (INR err,w)’ >> PairCases_on ‘err’ >>
     simp[]) >>
  gvs[abi_encoder_input_typed_def, runtime_abi_value_def, LET_THM] >>
  BasicProvers.TOP_CASE_TAC >> simp[]
QED

Triviality runtime_abi_values_no_fuel:
  ∀tys vs st reach partial done.
    wf_core_environment env ∧ core_heap_typed env heap st ∧
    LIST_REL (abi_encoder_input_typed env heap) tys vs ∧ reach ≤ FST (memory_load 64 st) ⇒
    FST (runtime_abi_values env reach st tys vs) ≠ INR (FuelExhausted,done,partial)
Proof
  Induct >> Cases_on ‘vs’ >> simp[Once runtime_abi_values_def] >>
  rpt gen_tac >> strip_tac >>
  rename1 ‘abi_encoder_input_typed env heap ty v’ >>
  Cases_on ‘runtime_abi_value env reach st ty v’ >>
  rename1 ‘runtime_abi_value _ _ _ _ _ = (head,trace)’ >> PairCases_on ‘trace’ >>
  drule_all runtime_abi_value_progress >> strip_tac >>
  ‘∀q. FST (runtime_abi_value env reach st ty v) ≠ INR (FuelExhausted,q)’ by
    (gen_tac >> irule runtime_abi_value_no_fuel >> simp[] >> qexists_tac ‘heap’ >> simp[]) >>
  Cases_on ‘head’ >> gvs[]
  >- (rename1 ‘runtime_abi_value _ _ _ _ _ = (INL encoded,reach1,mid)’ >>
      PairCases_on ‘encoded’ >> gvs[] >>
      rename1 ‘LIST_REL (abi_encoder_input_typed env heap) tys tail’ >>
      Cases_on ‘runtime_abi_values env reach1 mid tys tail’ >>
      rename1 ‘runtime_abi_values _ _ _ _ _ = (rest,tail_trace)’ >> PairCases_on ‘tail_trace’ >> fs[] >>
      ‘reach1 ≤ FST (memory_load 64 mid)’ by simp[] >>
      Cases_on ‘rest’ >> gvs[]
      >- (rename1 ‘runtime_abi_values _ _ _ _ _ = (INL ok,_,_)’ >> PairCases_on ‘ok’ >> simp[]) >>
      rename1 ‘runtime_abi_values _ _ _ _ _ = (INR err,_,_)’ >> PairCases_on ‘err’ >>
      first_x_assum (qspecl_then [‘tail’, ‘mid’, ‘reach1’, ‘err2’, ‘err1’] mp_tac) >> simp[]) >>
  rename1 ‘runtime_abi_value _ _ _ _ _ = (INR err,_,_)’ >> PairCases_on ‘err’ >> gvs[]
QED

Theorem encoded_runtime_values_no_fuel:
  wf_core_environment env ∧ core_heap_typed env heap st ∧
  LIST_REL (abi_encoder_input_typed env heap) tys vs ⇒
  FST (encoded_runtime_values env st tys vs) ≠ INR (FuelExhausted,writes)
Proof
  strip_tac >>
  ‘∀partial done. FST (runtime_abi_values env 0 st tys vs) ≠ INR (FuelExhausted,done,partial)’ by
    (rpt gen_tac >> irule runtime_abi_values_no_fuel >> simp[] >> qexists_tac ‘heap’ >> simp[]) >>
  simp[encoded_runtime_values_def, encoder_state_def, LET_THM] >>
  rpt (FIRST [pairarg_tac, BasicProvers.TOP_CASE_TAC] >> gvs[AllCaseEqs()])
QED
