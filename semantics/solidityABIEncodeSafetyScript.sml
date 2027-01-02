Theory solidityABIEncodeSafety
Ancestors
  solidityABI solidityABISafety solidityABISizeSafety solidityAST solidityCalldataSafety solidityCore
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
          band_overlaps_def, yul_memory_in_bounds_def, touched_size_def] >> decide_tac) >>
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

Definition abi_encoder_input_sized_def:
  abi_encoder_input_sized env heap self ty v ⇔
    abi_encoder_input_typed env heap ty v ∧ core_ready_value env heap self v ∧
    (∀loc item bs. ty = LocatedT loc item ∧ v = ScalarValue (BytesValue bs) ⇒
                   LENGTH bs < 2 ** 64)
End

Triviality runtime_abi_tree_size:
  abi_tree_encoding_bounded env fuel ty tree ∧
  value_abi_value env ty tree = SOME a ⇒
  LENGTH (enc (abi_type env fuel ty) a) ≤ abi_encoded_size_bound env fuel ty ∧
  abi_spill src (abi_type env fuel ty) a ≤ 32
Proof
  simp[abi_tree_encoding_bounded_def, cj 1 abi_spill_bound]
QED

Theorem runtime_abi_value_size:
  core_heap_typed env heap st ∧ abi_encoder_input_sized env heap self ty v ∧
  FST (runtime_abi_value env reach st ty v) = INL (a, bs, sp) ⇒
  LENGTH bs ≤ abi_encoded_size_bound env (LENGTH env.type_declarations) ty ∧ LENGTH sp ≤ 32
Proof
  strip_tac >> fs[abi_encoder_input_sized_def] >> Cases_on ‘ty’
  >~ [‘abi_encoder_input_typed env heap (LocatedT loc item)’] >-
    suspend "object" >>
  fs[abi_encoder_input_typed_def, abi_type_ok_def] >>
  drule_all abi_scalar_encodable >>
  disch_then (strip_assume_tac o REWRITE_RULE [optionTheory.IS_SOME_EXISTS]) >>
  gvs[runtime_abi_value_def, LET_THM] >>
  metis_tac[runtime_abi_tree_size, abi_tree_scalar_encoding_bounded]
QED

Resume runtime_abi_value_size[object]:
  fs[abi_encoder_input_typed_def] >> rpt (first_x_assum DISJ_CASES_TAC) >> gvs[]
  >- (qpat_x_assum ‘FST (runtime_abi_value _ _ _ _ _) = _’ mp_tac >>
      simp[runtime_abi_value_def, LET_THM, Once abi_encoded_size_bound_def] >>
      rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> strip_tac >> gvs[] >>
      irule runtime_abi_tree_size >> simp[] >>
      rename1 ‘value_abi_value env item (ScalarValue (BytesValue payload)) = SOME a’ >>
      qexists_tac ‘ScalarValue (BytesValue payload)’ >> simp[] >>
      irule abi_tree_bytes_encoding_bounded >> simp[])
  >- suspend "memory"
  >- suspend "calldata" >>
  qpat_x_assum ‘FST (runtime_abi_value _ _ _ _ _) = _’ mp_tac >>
  simp[runtime_abi_value_def, LET_THM, Once abi_encoded_size_bound_def] >>
  BasicProvers.TOP_CASE_TAC >>
  gvs[] >> strip_tac >>
  metis_tac[cj 1 storage_abi_encoded_size, pairTheory.FST]
QED

Resume runtime_abi_value_size[memory]:
  ‘memory_object_type item’ by
    (irule abi_input_object_type >> qexistsl_tac [‘env’,‘MemoryLoc’] >> simp[]) >>
  drule abi_encoder_target_leaves >> strip_tac >>
  qabbrev_tac ‘fuel = LENGTH env.type_declarations’ >>
  qabbrev_tac ‘ref = ReferenceValue (MemoryReference p item)’ >>
  ‘memory_abi_value_typed env heap item ref’ by simp[memory_abi_value_typed_def, Abbr ‘ref’] >>
  drule_all (cj 1 memory_value_encoding_progress) >>
  disch_then (qspec_then ‘reach’ mp_tac) >>
  Cases_on ‘memory_value env fuel item ref reach st’ >>
  rename1 ‘memory_value _ _ _ _ _ _ = (result, trace)’ >> PairCases_on ‘trace’ >>
  gvs[memory_abi_read_typed_def, Abbr ‘ref’] >> strip_tac >>
  qpat_x_assum ‘FST (runtime_abi_value _ _ _ _ _) = _’ mp_tac >>
  simp[runtime_abi_value_def, array_copy_value_def, LET_THM,
       Once abi_encoded_size_bound_def] >>
  fs[Abbr ‘fuel’] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> strip_tac >> gvs[] >>
  metis_tac[runtime_abi_tree_size]
QED

Resume runtime_abi_value_size[calldata]:
  ‘memory_object_type item’ by
    (irule abi_input_object_type >> qexistsl_tac [‘env’,‘CalldataLoc’] >> simp[]) >>
  drule abi_encoder_target_leaves >> strip_tac >>
  ‘(case item of ArrayT _ (SOME k) => n = k | StructT _ => T | _ => n < 2 ** 64)’ by
    (fs[core_ready_value_def, core_ready_reference_def] >>
     Cases_on ‘item’ >> gvs[] >> BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  qpat_x_assum ‘FST (runtime_abi_value _ _ _ _ _) = _’ mp_tac >>
  simp[runtime_abi_value_def, array_copy_value_def, LET_THM, Once abi_encoded_size_bound_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> strip_tac >> gvs[] >>
  drule_all (SIMP_RULE (srw_ss()) [] (cj 1 calldata_value_encoding_bound)) >> strip_tac >>
  metis_tac[runtime_abi_tree_size]
QED

Finalise runtime_abi_value_size

Theorem runtime_abi_values_size:
  ∀tys vs st reach parts spill reached next.
    wf_core_environment env ∧ core_heap_typed env heap st ∧
    LIST_REL (abi_encoder_input_sized env heap self) tys vs ∧
    reach ≤ FST (memory_load 64 st) ∧
    runtime_abi_values env reach st tys vs = (INL (parts,spill),reached,next) ⇒
    SUM (MAP (λ(t,bs). LENGTH bs + 32) parts) ≤
      abi_encoded_tuple_bound env (LENGTH env.type_declarations) tys ∧
    (∀sp. spill = SOME sp ⇒ LENGTH sp ≤ 32)
Proof
  Induct >> Cases_on ‘vs’ >>
  simp[Once runtime_abi_values_def, cj 2 abi_encoded_size_bound_def] >>
  rpt gen_tac >> strip_tac >>
  rename1 ‘abi_encoder_input_sized env heap self ty v’ >>
  Cases_on ‘runtime_abi_value env reach st ty v’ >>
  rename1 ‘runtime_abi_value _ _ _ _ _ = (first,trace)’ >> PairCases_on ‘trace’ >>
  ‘abi_encoder_input_typed env heap ty v’ by fs[abi_encoder_input_sized_def] >>
  drule_all runtime_abi_value_progress >> strip_tac >>
  Cases_on ‘first’ >> gvs[]
  >~ [‘runtime_abi_value _ _ _ _ _ = (INR failure,_,_)’] >-
    (PairCases_on ‘failure’ >> gvs[]) >>
  rename1 ‘runtime_abi_value _ _ _ _ _ = (INL encoded,reach1,mid)’ >>
  PairCases_on ‘encoded’ >> gvs[] >>
  ‘FST (runtime_abi_value env reach st ty v) = INL (encoded0,encoded1,encoded2)’ by simp[] >>
  drule_all runtime_abi_value_size >> strip_tac >>
  rename1 ‘LIST_REL (abi_encoder_input_sized env heap self) tys tail’ >>
  Cases_on ‘runtime_abi_values env reach1 mid tys tail’ >>
  rename1 ‘runtime_abi_values _ _ _ _ _ = (rest,trace)’ >> PairCases_on ‘trace’ >>
  Cases_on ‘rest’ >> gvs[]
  >~ [‘runtime_abi_values _ _ _ _ _ = (INR failure,_,_)’] >-
    (PairCases_on ‘failure’ >> gvs[]) >>
  rename1 ‘runtime_abi_values _ _ _ _ _ = (INL result,_,_)’ >> PairCases_on ‘result’ >> gvs[] >>
  ‘reach1 ≤ FST (memory_load 64 mid)’ by simp[] >>
  first_x_assum drule_all >> strip_tac >>
  conj_tac
  >- (pure_once_rewrite_tac[abi_encoded_size_bound_def] >> fs[] >> decide_tac) >>
  simp[later_spill_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  rw[] >> simp[]
QED

Theorem encoded_runtime_values_size:
  wf_core_environment env ∧ core_heap_typed env heap st ∧
  LIST_REL (abi_encoder_input_sized env heap self) tys vs ∧
  FST (encoded_runtime_values env st tys vs) = INL (data,spill) ⇒
  LENGTH data ≤ abi_encoded_tuple_bound env (LENGTH env.type_declarations) tys ∧
  LENGTH spill ≤ 32
Proof
  strip_tac >> fs[encoded_runtime_values_def, LET_THM] >>
  Cases_on ‘runtime_abi_values env 0 st tys vs’ >>
  rename1 ‘runtime_abi_values _ _ _ _ _ = (res,trace)’ >> PairCases_on ‘trace’ >>
  gvs[] >> Cases_on ‘encoder_state st trace0 trace1’ >> gvs[] >>
  Cases_on ‘res’ >> gvs[]
  >~ [‘runtime_abi_values _ _ _ _ _ = (INR failure,_,_)’] >-
    (PairCases_on ‘failure’ >> Cases_on ‘abi_read_failure failure0’ >> gvs[]) >>
  rename1 ‘runtime_abi_values _ _ _ _ _ = (INL result,reached,mid)’ >>
  PairCases_on ‘result’ >> gvs[] >>
  mp_tac (Q.SPECL [‘tys’,‘vs’,‘st’,‘0’,‘result0’,‘result1’,‘reached’,‘mid’]
    runtime_abi_values_size) >>
  simp[] >> strip_tac >> gvs[] >>
  conj_tac
  >- (irule arithmeticTheory.LESS_EQ_TRANS >> irule_at Any encoded_abi_tuple_bound >>
      gvs[pairTheory.ELIM_UNCURRY]) >>
  Cases_on ‘result1’ >> gvs[]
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
  abi_read_context st copied ⇒
  ∃bs touched next. memory_bytes q copied = (bs,touched) ∧
    finalize_allocation (FST (memory_load 64 st)) 0 touched = INL next ∧
    core_heap_typed env heap next ∧ next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧ abi_read_context st next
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
  ‘copied.band.base = st.band.base ∧ copied.band.reserve = st.band.reserve’ by
    (qpat_assum ‘memory_preserves_heap_prefix st copied’ mp_tac >>
     simp_tac bool_ss [memory_preserves_heap_prefix_def]) >>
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
      core_heap_typed env heap next ∧ next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧ abi_read_context st next
  | INR (InvalidCompletion reason, _) => storage_abi_boundary reason ∨
      reason = "unsupported: reserved or out-of-range memory"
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
     conj_tac >- (irule memory_touch_outside_band >> simp[yul_memory_in_bounds_def]) >> simp[memory_touch_def]) >>
  qabbrev_tac ‘object = case r of MemoryReference _ _ => INL (ReferenceValue r,initial)
    | _ => copy_to_memory env (LENGTH env.type_declarations) (ReferenceValue r) initial’ >>
  ‘case object of
      INL (value,next) => ∃more. core_heap_typed env more next ∧
        core_heap_slot_value env more StringT value ∧
        memory_preserves_heap_prefix initial next ∧ abi_read_context initial next
    | INR (InvalidCompletion reason, _) => storage_abi_boundary reason ∨
        reason = "unsupported: reserved or out-of-range memory"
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

Theorem runtime_abi_value_context:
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

Theorem runtime_abi_values_context:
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

Theorem core_flow_abi_atom_sized:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  abi_type_ok env ty ∧ wf_abi_atom env ctx ty atom ∧ core_flow_check_atoms env flow [atom] ⇒
  ∃v. eval_atom st.scopes atom = SOME v ∧
       abi_encoder_input_sized env heap st.frame.self_address ty v
Proof
  strip_tac >> Cases_on ‘ty’
  >~ [‘abi_encoder_input_sized env heap st.frame.self_address (LocatedT loc item)’] >-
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
         qexists_tac ‘v’ >> simp[abi_encoder_input_sized_def] >> conj_tac
         >- (irule abi_encoder_object_input >> simp[] >> conj_tac
             >- (qexists_tac ‘actual’ >> Cases_on ‘v’ >> fs[core_runtime_value_type_def]) >>
             qexists_tac ‘st.frame.self_address’ >> simp[]) >>
         rpt strip_tac >> gvs[core_runtime_value_type_def, value_has_type_def, scalar_has_type_def,
                             elementary_scalar_has_type_def])
     >- (rename1 ‘wf_abi_atom env ctx (LocatedT loc item) (ConstantAtom s)’ >>
         Cases_on ‘s’ >> fs[wf_abi_atom_def, core_flow_check_atoms_def, core_atom_literal_ok_def] >>
         simp[eval_atom_def, abi_encoder_input_sized_def, abi_encoder_input_typed_def, core_ready_value_def])) >>
  fs[wf_abi_atom_def] >> drule_all core_flow_atom_ready >> strip_tac >>
  qexists_tac ‘v’ >> simp[abi_encoder_input_sized_def] >> Cases_on ‘v’ >>
  fs[core_runtime_value_type_def, value_has_type_def] >> irule abi_encoder_scalar_input >> simp[]
QED

Theorem core_flow_abi_atoms_sized:
  ∀tys atoms.
    core_flow_state_typed env heap ctx outer flow ghost st ∧ EVERY (abi_type_ok env) tys ∧
    LIST_REL (wf_abi_atom env ctx) tys atoms ∧ core_flow_check_atoms env flow atoms ⇒
    ∃vs. eval_atoms st.scopes atoms = SOME vs ∧ LIST_REL (abi_encoder_input_sized env heap st.frame.self_address) tys vs
Proof
  Induct >> Cases_on ‘atoms’ >>
  simp[eval_atoms_def, core_flow_check_atoms_def, core_flow_operands_ready_def] >>
  rpt strip_tac >>
  rename1 ‘core_atom_literal_ok env first’ >>
  rename1 ‘EVERY (core_atom_literal_ok env) rest’ >>
  ‘core_flow_check_atoms env flow [first] ∧ core_flow_check_atoms env flow rest’ by
    simp[core_flow_check_atoms_def, core_flow_operands_ready_def] >>
  first_x_assum drule_all >> strip_tac >> drule_all core_flow_abi_atom_sized >>
  strip_tac >> simp[]
QED

Theorem core_flow_abi_atom_ready:
  core_flow_state_typed env heap ctx outer flow ghost st ∧
  abi_type_ok env ty ∧ wf_abi_atom env ctx ty atom ∧ core_flow_check_atoms env flow [atom] ⇒
  ∃v. eval_atom st.scopes atom = SOME v ∧ abi_encoder_input_typed env heap ty v
Proof
  strip_tac >> drule_all core_flow_abi_atom_sized >>
  metis_tac[abi_encoder_input_sized_def]
QED

Theorem core_flow_abi_atoms_ready:
  ∀tys atoms.
    core_flow_state_typed env heap ctx outer flow ghost st ∧ EVERY (abi_type_ok env) tys ∧
    LIST_REL (wf_abi_atom env ctx) tys atoms ∧ core_flow_check_atoms env flow atoms ⇒
    ∃vs. eval_atoms st.scopes atoms = SOME vs ∧ LIST_REL (abi_encoder_input_typed env heap) tys vs
Proof
  rpt strip_tac >> drule_all core_flow_abi_atoms_sized >> strip_tac >>
  qexists_tac ‘vs’ >> simp[] >>
  irule listTheory.LIST_REL_mono >>
  qpat_assum ‘LIST_REL (abi_encoder_input_sized _ _ _) _ _’ (irule_at Any) >>
  simp[abi_encoder_input_sized_def]
QED

Triviality packed_scalar_progress:
  abi_scalar_type ty ∧ value_has_type env (SingleType ty) v ⇒
  ∃bs. packed_value env reach st ty v = (INL bs,reach,st)
Proof
  Cases_on ‘ty’ >> Cases_on ‘v’ >>
  simp[abi_scalar_type_def, value_has_type_def] >> strip_tac >>
  rename1 ‘scalar_has_type env _ scalar’ >> Cases_on ‘scalar’ >>
  gvs[scalar_has_type_def, elementary_scalar_has_type_def, packed_value_def, storage_bytes_def,
      abi_value_def, LET_THM, AllCaseEqs()]
QED

Triviality packed_element_abi_leaves:
  ∀item. packed_element_type item ⇒
    abi_object_leaves_ok env fuel item ∧ ¬mapping_reachable env fuel item
Proof
  Induct >> simp[Once packed_element_type_def, Once abi_object_leaves_ok_def,
                mapping_reachable_def, abi_scalar_type_def] >>
  gen_tac >> rename1 ‘packed_element_type (ArrayT item len)’ >>
  Cases_on ‘len’ >> simp[packed_element_type_def, abi_scalar_type_def]
QED

Triviality packed_storage_element_memory:
  ∀item seen. packed_element_type item ∧ storage_type_ok env item ⇒
    memory_type_ok env fuel seen item ∧
    ((is_stored_scalar_type item ∧ valid_type_shape item) ∨ located_object_shape MemoryLoc item)
Proof
  Induct >> simp[Once packed_element_type_def, Once memory_type_ok_def, storage_type_ok_def,
                 abi_scalar_type_def, elementary_storage_type_ok_def, valid_type_shape_def,
                 located_object_shape_def] >>
  rpt gen_tac >> rename1 ‘packed_element_type (ArrayT item len)’ >>
  Cases_on ‘len’ >> simp[packed_element_type_def, abi_scalar_type_def, storage_type_ok_def,
     Once memory_type_ok_def, located_object_shape_def]
QED

Triviality packed_bytes_abi_type:
  byte_sequence_type item ⇒ abi_type_ok env (LocatedT MemoryLoc item)
Proof
  Cases_on ‘item’ >> simp[byte_sequence_type_def, abi_type_ok_def, abi_scalar_type_def,
    located_type_ok_def, located_layout_ok_def, located_object_shape_def, declared_type_ok_def,
    memory_type_ok_def, mapping_reachable_def] >>
  simp[Once abi_object_leaves_ok_def, byte_sequence_type_def]
QED

Triviality calldata_memory_object_shape:
  ∀ty. located_object_shape CalldataLoc ty ⇔ located_object_shape MemoryLoc ty
Proof
  Induct >> simp[located_object_shape_def]
QED

Triviality packed_array_abi_type:
  packed_element_type item ∧ valid_array_length len ∧ located_type_ok env actual (ArrayT item len) ⇒
  abi_type_ok env (LocatedT MemoryLoc (ArrayT item len))
Proof
  strip_tac >>
  ‘abi_object_leaves_ok env (LENGTH env.type_declarations) item ∧
   ¬mapping_reachable env (LENGTH env.type_declarations) item’ by
    metis_tac[packed_element_abi_leaves] >>
  Cases_on ‘actual’ >>
  gvs[abi_type_ok_def, abi_scalar_type_def, located_type_ok_def, located_layout_ok_def,
      declared_type_ok_def, located_object_shape_def, mapping_reachable_def,
      Once abi_object_leaves_ok_def] >>
  Cases_on ‘len’ >> fs[storage_type_ok_def, Once memory_type_ok_def] >>
  simp[Once abi_object_leaves_ok_def] >>
  metis_tac[packed_storage_element_memory, calldata_memory_object_shape]
QED

Overload packed_input_typed[local] =
  ``λenv heap ty v.
    packed_type ty ∧ (if abi_scalar_type ty then value_has_type env (SingleType ty) v
                      else abi_encoder_input_typed env heap ty v)``

Triviality packed_abi_atom_ready:
  core_flow_state_typed env heap ctx outer flow ghost st ∧ packed_type ty ∧
  wf_abi_atom env ctx ty atom ∧ core_flow_check_atoms env flow [atom] ⇒
  ∃v. eval_atom st.scopes atom = SOME v ∧ packed_input_typed env heap ty v
Proof
  strip_tac >> Cases_on ‘abi_scalar_type ty’
  >- (‘wf_core_atom env ctx (SingleType ty) atom’ by
        (Cases_on ‘ty’ >> fs[wf_abi_atom_def, abi_scalar_type_def]) >>
      drule_all core_flow_atom_ready >> strip_tac >>
      qexists_tac ‘v’ >> Cases_on ‘v’ >> Cases_on ‘ty’ >>
      fs[core_runtime_value_type_def, value_has_type_def, abi_scalar_type_def]) >>
  Cases_on ‘ty’ >> gvs[packed_type_def, abi_scalar_type_def] >>
  rename1 ‘wf_abi_atom env ctx (LocatedT loc item) atom’ >> Cases_on ‘loc’ >> gvs[] >>
  ‘abi_type_ok env (LocatedT MemoryLoc item)’ by
    (Cases_on ‘byte_sequence_type item’ >- simp[packed_bytes_abi_type] >>
     Cases_on ‘item’ >> gvs[] >>
     rename1 ‘abi_type_ok env (LocatedT MemoryLoc (ArrayT item len))’ >>
     ‘∃actual. located_type_ok env actual (ArrayT item len)’ by
       (Cases_on ‘atom’ >> gvs[wf_abi_atom_def, byte_sequence_type_def] >>
        rename1 ‘ALOOKUP ctx.bindings id’ >> Cases_on ‘ALOOKUP ctx.bindings id’ >> gvs[] >>
        rename1 ‘ALOOKUP _ _ = SOME ty’ >> Cases_on ‘ty’ >> gvs[] >>
        rename1 ‘ALOOKUP _ _ = SOME (SingleType object)’ >> Cases_on ‘object’ >> gvs[] >> metis_tac[]) >>
     metis_tac[packed_array_abi_type]) >>
  drule_all core_flow_abi_atom_ready >> strip_tac >>
  qexists_tac ‘v’ >> simp[packed_type_def, abi_scalar_type_def]
QED

Triviality packed_memory_bytes_progress:
  core_heap_typed env heap st ∧ byte_sequence_type item ∧
  core_heap_reference_ready env heap p item ∧ reach ≤ FST (memory_load 64 st) ∧
  memory_bytes p st = (bs,next) ⇒
  core_heap_typed env heap next ∧ next.band = st.band ∧
  FST (memory_load 64 next) = FST (memory_load 64 st) ∧ abi_read_context st next ∧
  touched_reach (touched_reach reach p 32) (p + 32) (LENGTH bs) ≤ FST (memory_load 64 st)
Proof
  strip_tac >> drule_all core_heap_memory_bytes >> strip_tac >> gvs[] >>
  ‘FST (memory_load 64 next) = FST (memory_load 64 st)’ by
    (sg ‘FST (memory_load 64 (SND (memory_bytes p st))) = FST (memory_load 64 st)’
     >- simp_tac (srw_ss()) [memory_bytes_def, memory_read_def, memory_load_next, LET_THM,
                           memory_load_touch, pairTheory.ELIM_UNCURRY] >>
     pop_assum mp_tac >> simp[]) >>
  drule_all core_heap_bytes_reach >>
  mp_tac (Q.INST [‘p’ |-> ‘p’, ‘st’ |-> ‘st’] memory_argument_read_context) >> fs[]
QED

Triviality packed_storage_bytes:
  byte_sequence_type item ⇒
  packed_value env reach st (LocatedT loc item)
    (ReferenceValue (StorageReference PersistentStorage a slot 0 item layout)) =
    case storage_byte_contents st.world.accounts (StorageReference PersistentStorage a slot 0 item layout) of
      INL bs => (INL bs, scratch_reach reach (long_bytes_scratch st.world.accounts a slot),
                 scratch_write (long_bytes_scratch st.world.accounts a slot) st)
    | INR c => (INR (c,[]),reach,st)
Proof
  Cases_on ‘item’ >> simp[byte_sequence_type_def, packed_value_def, byte_contents_def] >>
  qmatch_goalsub_abbrev_tac ‘storage_byte_contents accounts ref’ >>
  Cases_on ‘storage_byte_contents accounts ref’ >> simp[]
QED

Triviality packed_bytes_progress:
  core_heap_typed env heap st ∧ byte_sequence_type item ∧
  abi_encoder_input_typed env heap (LocatedT loc item) v ∧ reach ≤ FST (memory_load 64 st) ∧
  packed_value env reach st (LocatedT loc item) v = (res,reached,next) ⇒
  core_heap_typed env heap next ∧ next.band = st.band ∧
  FST (memory_load 64 next) = FST (memory_load 64 st) ∧ reached ≤ FST (memory_load 64 st) ∧
  abi_read_context st next ∧
  (∀reason ws. res = INR (InvalidCompletion reason,ws) ⇒ storage_abi_boundary reason)
Proof
  strip_tac >> fs[abi_encoder_input_typed_def] >> rpt (first_x_assum DISJ_CASES_TAC) >> gvs[]
  >- (Cases_on ‘item’ >> gvs[byte_sequence_type_def, packed_value_def])
  >- (Cases_on ‘item’ >> gvs[byte_sequence_type_def, packed_value_def, byte_contents_def] >>
      Cases_on ‘memory_bytes p st’ >> gvs[] >>
      metis_tac[packed_memory_bytes_progress, byte_sequence_type_def])
  >- (Cases_on ‘item’ >> gvs[byte_sequence_type_def, packed_value_def, byte_contents_def]) >>
  ‘core_heap_header st’ by fs[core_heap_typed_def] >>
  qpat_x_assum ‘packed_value _ _ _ _ _ = _’ mp_tac >>
  simp[packed_storage_bytes] >>
  Cases_on ‘storage_byte_contents st.world.accounts (StorageReference PersistentStorage a slot 0 item layout)’ >>
  simp[] >> strip_tac >> gvs[]
  >- (drule scratch_write_preserves_heap >>
      disch_then (qspec_then ‘long_bytes_scratch st.world.accounts a slot’ strip_assume_tac) >>
      simp[scratch_reach_bounded, scratch_write_context]) >>
  mp_tac (Q.INST [‘accounts’ |-> ‘(next : source_state).world.accounts’, ‘addr’ |-> ‘a’,
    ‘slot’ |-> ‘slot’, ‘ty’ |-> ‘item’, ‘layout’ |-> ‘layout’] storage_byte_contents_progress) >>
  simp[storage_abi_boundary_def] >> strip_tac >> gvs[]
QED

Triviality packed_value_progress:
  wf_core_environment env ∧ core_heap_typed env heap st ∧
  packed_input_typed env heap ty v ∧ reach ≤ FST (memory_load 64 st) ∧
  packed_value env reach st ty v = (res,reached,next) ⇒
  core_heap_typed env heap next ∧ next.band = st.band ∧
  FST (memory_load 64 next) = FST (memory_load 64 st) ∧ reached ≤ FST (memory_load 64 st) ∧
  abi_read_context st next ∧
  (∀reason ws. res = INR (InvalidCompletion reason,ws) ⇒
    storage_abi_boundary reason ∨ reason = "unsupported: a partial in-place encoding of a packed array")
Proof
  strip_tac >> Cases_on ‘abi_scalar_type ty’
  >- (fs[] >> drule_all packed_scalar_progress >>
      disch_then (qspecl_then [‘st’,‘reach’] strip_assume_tac) >> gvs[]) >>
  Cases_on ‘ty’ >> gvs[packed_type_def, abi_scalar_type_def] >>
  rename1 ‘packed_value env reach st (LocatedT loc item) v’ >> Cases_on ‘loc’ >> gvs[] >>
  Cases_on ‘byte_sequence_type item’
  >- (drule_all packed_bytes_progress >> metis_tac[]) >>
  Cases_on ‘item’ >> gvs[byte_sequence_type_def] >>
  rename1 ‘packed_element_type item’ >>
  rename1 ‘packed_value env reach st (LocatedT MemoryLoc (ArrayT item len)) v’ >>
  Cases_on ‘runtime_abi_value env reach st (LocatedT MemoryLoc (ArrayT item len)) v’ >>
  rename1 ‘runtime_abi_value _ _ _ _ _ = (out,trace)’ >> PairCases_on ‘trace’ >>
  drule_all runtime_abi_value_progress >> strip_tac >>
  drule runtime_abi_value_context >> strip_tac >>
  Cases_on ‘out’ >> gvs[packed_value_def]
  >- (PairCases_on ‘x’ >> gvs[]) >>
  rename1 ‘runtime_abi_value _ _ _ _ _ = (INR failure,_,_)’ >> PairCases_on ‘failure’ >>
  Cases_on ‘inplace_partial_writes (encoding_source v)
    (abi_type env (LENGTH env.type_declarations) (LocatedT MemoryLoc (ArrayT item len))) failure1’ >>
  gvs[] >> metis_tac[]
QED

Triviality packed_values_progress:
  ∀tys vs st reach res reached next.
    wf_core_environment env ∧ core_heap_typed env heap st ∧
    LIST_REL (packed_input_typed env heap) tys vs ∧ reach ≤ FST (memory_load 64 st) ∧
    packed_values env reach st tys vs = (res,reached,next) ⇒
    core_heap_typed env heap next ∧ next.band = st.band ∧
    FST (memory_load 64 next) = FST (memory_load 64 st) ∧ reached ≤ FST (memory_load 64 st) ∧
    abi_read_context st next ∧
    (∀reason ws. res = INR (InvalidCompletion reason,ws) ⇒
      storage_abi_boundary reason ∨ reason = "unsupported: a partial in-place encoding of a packed array")
Proof
  Induct >> Cases_on ‘vs’ >> simp[Once packed_values_def] >>
  rpt gen_tac >> strip_tac >>
  rename1 ‘packed_value env reach st ty v’ >>
  Cases_on ‘packed_value env reach st ty v’ >>
  rename1 ‘packed_value _ _ _ _ _ = (head,trace)’ >> PairCases_on ‘trace’ >>
  drule_all packed_value_progress >> strip_tac >> Cases_on ‘head’ >> gvs[] >>
  rename1 ‘packed_values env trace0 trace1 tys tail’ >>
  Cases_on ‘packed_values env trace0 trace1 tys tail’ >>
  rename1 ‘packed_values _ _ _ _ _ = (out,trace2)’ >> PairCases_on ‘trace2’ >>
  ‘trace0 ≤ FST (memory_load 64 trace1)’ by simp[] >>
  first_x_assum drule_all >> strip_tac >> Cases_on ‘out’ >>
  gvs[pairTheory.ELIM_UNCURRY, LET_THM]
  >- (rename1 ‘packed_values _ _ _ _ _ = (INL parts,_,_)’ >> PairCases_on ‘parts’ >> gvs[]) >>
  rename1 ‘packed_values _ _ _ _ _ = (INR failure,_,_)’ >> PairCases_on ‘failure’ >> gvs[]
QED

Triviality packed_atoms_ready:
  ∀tys args. core_flow_state_typed env heap ctx outer flow ghost st ∧
    EVERY packed_type tys ∧ LIST_REL (wf_abi_atom env ctx) tys args ∧
    core_flow_check_atoms env flow args ⇒
    ∃vs. eval_atoms st.scopes args = SOME vs ∧ LIST_REL (packed_input_typed env heap) tys vs
Proof
  Induct >> Cases_on ‘args’ >>
  simp[eval_atoms_def, core_flow_check_atoms_def, core_flow_operands_ready_def] >>
  rpt strip_tac >>
  rename1 ‘core_atom_literal_ok env first’ >>
  rename1 ‘EVERY (core_atom_literal_ok env) rest’ >>
  ‘core_flow_check_atoms env flow [first] ∧ core_flow_check_atoms env flow rest’ by
    simp[core_flow_check_atoms_def, core_flow_operands_ready_def] >>
  first_x_assum drule_all >> strip_tac >> drule_all packed_abi_atom_ready >>
  strip_tac >> simp[]
QED

Theorem checked_packed_encoding_progress:
  wf_core_environment env ∧ core_flow_state_typed env heap ctx outer flow ghost st ∧
  EVERY packed_type tys ∧ LIST_REL (wf_abi_atom env ctx) tys args ∧
  core_flow_check_atoms env flow args ⇒
  ∃vs res next. eval_atoms st.scopes args = SOME vs ∧ packed_encoding env st tys vs = (res,next) ∧
    core_heap_typed env heap next ∧ next.band = st.band ∧ abi_read_context st next ∧
    (∀reason ws. res = INR (InvalidCompletion reason,ws) ⇒
      storage_abi_boundary reason ∨ reason = "unsupported: a partial in-place encoding of a packed array")
Proof
  strip_tac >> drule_all packed_atoms_ready >> strip_tac >> qexists_tac ‘vs’ >> simp[] >>
  ‘core_heap_typed env heap st’ by fs[core_flow_state_typed_def] >>
  Cases_on ‘packed_values env 0 st tys vs’ >>
  rename1 ‘packed_values _ _ _ _ _ = (encoded,trace)’ >> PairCases_on ‘trace’ >>
  drule_all (SIMP_RULE (srw_ss()) [] (Q.SPEC ‘0’
    (Q.SPECL [‘tys’,‘vs’,‘st’] packed_values_progress))) >> strip_tac >>
  simp[packed_encoding_def, encoder_state_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  Cases_on ‘encoded’ >> gvs[] >> PairCases_on ‘y’ >> simp[] >> IF_CASES_TAC >> gvs[]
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

Theorem runtime_abi_indexed_data_defined:
  abi_encoder_input_typed env heap ty v ∧
  FST (runtime_abi_value env reach st ty v) = INL (a, encoded_body, spill) ⇒
  IS_SOME (indexed_data (abi_type env (LENGTH env.type_declarations) ty) a bs)
Proof
  strip_tac >>
  qabbrev_tac ‘item = case ty of LocatedT _ t => t | t => t’ >>
  ‘abi_object_leaves_ok env (LENGTH env.type_declarations) item’ by
    (Cases_on ‘ty’ >>
     fs[abi_encoder_input_typed_def, Abbr ‘item’, Once abi_object_leaves_ok_def] >>
     TRY (drule abi_encoder_target_leaves >> simp[] >> NO_TAC) >>
     fs[abi_type_ok_def, abi_scalar_type_def, is_stored_scalar_type_def]) >>
  ‘abi_type env (LENGTH env.type_declarations) ty = abi_type env (LENGTH env.type_declarations) item’ by
    (Cases_on ‘ty’ >> simp[Abbr ‘item’] >> simp[Once abi_type_def]) >>
  qpat_x_assum ‘FST (runtime_abi_value _ _ _ _ _) = _’ mp_tac >>
  simp[runtime_abi_value_def, LET_THM] >>
  qpat_assum ‘Abbrev (item = _)’ (PURE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  Cases_on ‘v’ >> simp[] >>
  TRY (rename1 ‘ReferenceValue ref’ >> Cases_on ‘ref’ >> gvs[]) >>
  rpt (FIRST [pairarg_tac, BasicProvers.TOP_CASE_TAC] >> gvs[LET_THM]) >>
  rpt strip_tac >> gvs[] >>
  metis_tac[cj 1 storage_abi_indexed_data_defined, cj 1 value_abi_indexed_data_defined, pairTheory.FST]
QED

Definition indexed_event_boundary_def:
  indexed_event_boundary reason ⇔
    storage_abi_boundary reason ∨
    reason = "unsupported: a partial in-place encoding of an indexed array or struct" ∨
    reason = "unsupported: an indexed stored array or struct ending in empty bytes"
End

Triviality event_part_progress:
  wf_core_environment env ∧ core_heap_typed env heap st ∧
  abi_encoder_input_typed env heap ty v ∧ reach ≤ FST (memory_load 64 st) ∧
  event_part env reach st ty v = (res,reached,next) ⇒
  core_heap_typed env heap next ∧ next.band = st.band ∧ abi_read_context st next ∧
  FST (memory_load 64 next) = FST (memory_load 64 st) ∧ reached ≤ FST (memory_load 64 st) ∧
  (∀reason writes. res = INR (InvalidCompletion reason,writes) ⇒ indexed_event_boundary reason)
Proof
  strip_tac >> Cases_on ‘runtime_abi_value env reach st ty v’ >>
  rename1 ‘runtime_abi_value _ _ _ _ _ = (encoded,trace)’ >> PairCases_on ‘trace’ >>
  drule_all runtime_abi_value_progress >> strip_tac >>
  drule runtime_abi_value_context >> strip_tac >>
  Cases_on ‘encoded’
  >- (rename1 ‘runtime_abi_value _ _ _ _ _ = (INL parts,_,_)’ >> PairCases_on ‘parts’ >>
      ‘IS_SOME (indexed_data (abi_type env (LENGTH env.type_declarations) ty) parts0 parts1)’ by
        (irule runtime_abi_indexed_data_defined >>
         qexistsl_tac [‘parts1’,‘heap’,‘reach’,‘parts2’,‘st’,‘v’] >> simp[]) >>
      qpat_x_assum ‘event_part _ _ _ _ _ = _’ mp_tac >> simp[event_part_def, LET_THM] >>
      Cases_on ‘abi_type env (LENGTH env.type_declarations) ty’ >> gvs[LET_THM] >>
      rpt (FIRST [pairarg_tac, BasicProvers.TOP_CASE_TAC] >> gvs[indexed_event_boundary_def]) >>
      rpt strip_tac >> gvs[] >> Cases_on ‘parts0’ >> gvs[]) >>
  rename1 ‘runtime_abi_value _ _ _ _ _ = (INR failure,_,_)’ >> PairCases_on ‘failure’ >>
  qpat_x_assum ‘event_part _ _ _ _ _ = _’ mp_tac >> simp[event_part_def, LET_THM] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[indexed_event_boundary_def]) >>
  rw[] >> fs[indexed_event_boundary_def]
QED

Triviality event_parts_progress:
  ∀args st reach res temps reached next.
    wf_core_environment env ∧ core_heap_typed env heap st ∧
    EVERY (λ(ty,v). abi_encoder_input_typed env heap ty v) args ∧
    reach ≤ FST (memory_load 64 st) ∧
    event_parts env reach st args = (res,temps,reached,next) ⇒
    core_heap_typed env heap next ∧ next.band = st.band ∧ abi_read_context st next ∧
    FST (memory_load 64 next) = FST (memory_load 64 st) ∧ reached ≤ FST (memory_load 64 st) ∧
    (∀reason writes. res = INR (InvalidCompletion reason,writes) ⇒ indexed_event_boundary reason)
Proof
  Induct >> simp[Once event_parts_def] >>
  gen_tac >> pairarg_tac >> simp[Once event_parts_def] >> rpt gen_tac >> strip_tac >>
  rename1 ‘abi_encoder_input_typed env heap ty v’ >>
  Cases_on ‘event_part env reach st ty v’ >>
  rename1 ‘event_part _ _ _ _ _ = (encoded,trace)’ >> PairCases_on ‘trace’ >>
  drule_all event_part_progress >> strip_tac >> Cases_on ‘encoded’ >>
  gvs[pairTheory.ELIM_UNCURRY, LET_THM]
  >- (rename1 ‘event_part _ _ _ _ _ = (INL part_pair,_,_)’ >> PairCases_on ‘part_pair’ >> gvs[LET_THM] >>
      Cases_on ‘event_parts env trace0 trace1 args’ >>
      rename1 ‘event_parts _ _ _ _ = (out,rest)’ >> PairCases_on ‘rest’ >>
      ‘trace0 ≤ FST (memory_load 64 trace1)’ by simp[] >>
      first_x_assum drule_all >> strip_tac >> Cases_on ‘out’ >> gvs[]) >>
  rename1 ‘event_part _ _ _ _ _ = (INR failure,_,_)’ >> PairCases_on ‘failure’ >> gvs[]
QED

Triviality write_at_each_typed:
  ∀temps st least next.
    core_heap_typed env heap st ∧ write_at_each temps st = (least,next) ⇒
    core_heap_typed env heap next ∧ next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧ abi_read_context st next ∧
    least = FST (memory_load 64 st) ∧ FST (memory_load 64 next) = least
Proof
  Induct >> simp[write_at_each_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  rpt gen_tac >> strip_tac >>
  qabbrev_tac ‘p = FST (memory_load 64 st)’ >>
  qabbrev_tac ‘touched = SND (memory_load 64 st)’ >>
  ‘core_heap_header st’ by fs[core_heap_typed_def] >>
  ‘core_heap_typed env heap touched ∧ touched.band = st.band ∧
   abi_read_context st touched ∧ FST (memory_load 64 touched) = p’ by
    (simp[Abbr ‘touched’, Abbr ‘p’, memory_load_next, memory_load_touch, memory_touch_heap_typed] >>
     conj_tac >- (irule memory_touch_outside_band >> fs[core_heap_header_def, yul_memory_in_bounds_def]) >>
     simp[memory_touch_def]) >>
  ‘p < 2 ** 256’ by (fs[Abbr ‘p’, core_heap_typed_def, core_heap_header_def] >> decide_tac) >>
  rename1 ‘memory_write p bytes touched’ >>
  ‘core_heap_typed env heap (memory_write p bytes touched) ∧
   FST (memory_load 64 (memory_write p bytes touched)) = p ∧
   (memory_write p bytes touched).band.base = st.band.base ∧
   (memory_write p bytes touched).band.reserve = st.band.reserve’ by
    (mp_tac (Q.INST [‘st’ |-> ‘touched’, ‘a’ |-> ‘p’, ‘bs’ |-> ‘bytes’] core_heap_write_above_free) >> simp[memory_write_band_fields]) >>
  Cases_on ‘write_at_each temps (memory_write p bytes touched)’ >>
  first_x_assum drule_all >> strip_tac >>
  gvs[pairTheory.ELIM_UNCURRY, arithmeticTheory.MIN_DEF, memory_write_def, memory_touch_def]
QED

Triviality event_state_typed:
  core_heap_typed env heap st ∧ core_heap_typed env heap seen ∧
  seen.band = st.band ∧ abi_read_context st seen ∧
  FST (memory_load 64 seen) = FST (memory_load 64 st) ∧ reach ≤ FST (memory_load 64 st) ⇒
  ∃next. event_state st temps reach seen = INL next ∧ core_heap_typed env heap next ∧
    next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧ abi_read_context st next ∧
    FST (memory_load 64 next) = FST (memory_load 64 st)
Proof
  strip_tac >> Cases_on ‘write_at_each temps seen’ >> drule_all write_at_each_typed >>
  strip_tac >> fs[event_state_def, encoder_state_def, LET_THM, arithmeticTheory.NOT_LESS]
QED

Theorem event_log_progress:
  wf_core_environment env ∧ core_heap_typed env heap st ∧
  EVERY (λ(ty,indexed,v). indexed ⇒ abi_encoder_input_typed env heap ty v) args ∧
  LIST_REL (abi_encoder_input_sized env heap self)
    (MAP FST (FILTER (λ(ty,indexed,v). ¬indexed) args))
    (MAP (SND o SND) (FILTER (λ(ty,indexed,v). ¬indexed) args)) ∧
  event_log env st logger topic args = (res,next) ⇒
  core_heap_typed env heap next ∧ next.band.base = st.band.base ∧ next.band.reserve = st.band.reserve ∧ abi_read_context st next ∧
  FST (memory_load 64 next) = FST (memory_load 64 st) ∧
  (∀reason writes. res = INR (InvalidCompletion reason,writes) ⇒ indexed_event_boundary reason) ∧
  (∀e spill. res = INL (e,spill) ⇒ LENGTH e.data ≤
    abi_encoded_tuple_bound env (LENGTH env.type_declarations)
      (MAP FST (FILTER (λ(ty,indexed,v). ¬indexed) args)))
Proof
  strip_tac >>
  qabbrev_tac ‘indexed_args = MAP (λ(ty,indexed,v). (ty,v))
    (FILTER (λ(ty,indexed,v). indexed) args)’ >>
  qabbrev_tac ‘data_args = FILTER (λ(ty,indexed,v). ¬indexed) args’ >>
  qabbrev_tac ‘tys = MAP FST data_args’ >>
  qabbrev_tac ‘vs = MAP (SND o SND) data_args’ >>
  ‘EVERY (λ(ty,v). abi_encoder_input_typed env heap ty v) indexed_args’ by
    (fs[Abbr ‘indexed_args’, listTheory.EVERY_MAP, listTheory.EVERY_MEM, listTheory.MEM_FILTER,
        pairTheory.ELIM_UNCURRY] >> rw[] >> first_x_assum drule >> simp[]) >>
  Cases_on ‘event_parts env 0 st indexed_args’ >>
  rename1 ‘event_parts _ _ _ _ = (parts,trace)’ >> PairCases_on ‘trace’ >>
  drule_all (SIMP_RULE (srw_ss()) [] (Q.SPEC ‘0’ (Q.SPECL [‘indexed_args’,‘st’] event_parts_progress))) >>
  strip_tac >>
  qpat_x_assum ‘event_log _ _ _ _ _ = _’ mp_tac >>
  simp_tac bool_ss [event_log_def, LET_THM] >>
  qpat_assum ‘Abbrev (indexed_args = _)’ (PURE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum ‘Abbrev (data_args = _)’ (PURE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum ‘Abbrev (tys = _)’ (PURE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum ‘Abbrev (vs = _)’ (PURE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  Cases_on ‘parts’ >> simp[]
  >- suspend "data"
  >- suspend "indexed_failure"
QED

Resume event_log_progress[data]:
  ‘LIST_REL (abi_encoder_input_typed env heap) tys vs’ by
    (irule listTheory.LIST_REL_mono >> qpat_assum ‘LIST_REL (abi_encoder_input_sized _ _ _) _ _’ (irule_at Any) >>
     simp[abi_encoder_input_sized_def]) >>
  Cases_on ‘runtime_abi_values env trace1 trace2 tys vs’ >>
  rename1 ‘runtime_abi_values _ _ _ _ _ = (encoded,read_trace)’ >> PairCases_on ‘read_trace’ >>
  ‘trace1 ≤ FST (memory_load 64 trace2)’ by simp[] >>
  drule_all runtime_abi_values_progress >> strip_tac >>
  drule runtime_abi_values_context >> strip_tac >>
  ‘read_trace1.band = st.band ∧ abi_read_context st read_trace1 ∧
   FST (memory_load 64 read_trace1) = FST (memory_load 64 st) ∧ read_trace0 ≤ FST (memory_load 64 st)’ by simp[] >>
  mp_tac (Q.INST [‘st’ |-> ‘st’, ‘seen’ |-> ‘read_trace1’, ‘reach’ |-> ‘read_trace0’,
    ‘temps’ |-> ‘trace0’] event_state_typed) >> impl_tac >- simp[] >>
  strip_tac >> Cases_on ‘encoded’ >> gvs[LET_THM]
  >- (rename1 ‘runtime_abi_values _ _ _ _ _ = (INL data_pair,_,_)’ >> PairCases_on ‘data_pair’ >>
      drule_all runtime_abi_values_size >> strip_tac >>
      simp[] >> strip_tac >> gvs[] >>
      irule arithmeticTheory.LESS_EQ_TRANS >>
      qexists_tac ‘SUM (MAP (λp. LENGTH (SND p) + 32) data_pair0)’ >>
      simp[encoded_abi_tuple_bound, GSYM pairTheory.ELIM_UNCURRY]) >>
  rename1 ‘runtime_abi_values _ _ _ _ _ = (INR failure,_,_)’ >> PairCases_on ‘failure’ >>
  simp[] >> IF_CASES_TAC >> rw[] >> gvs[indexed_event_boundary_def]
QED

Resume event_log_progress[indexed_failure]:
  rename1 ‘event_parts _ _ _ _ = (INR failure,_,_,_)’ >> PairCases_on ‘failure’ >>
  mp_tac (Q.INST [‘st’ |-> ‘st’, ‘seen’ |-> ‘trace2’, ‘reach’ |-> ‘trace1’,
    ‘temps’ |-> ‘trace0’] event_state_typed) >> impl_tac >- simp[] >>
  strip_tac >> simp[] >> IF_CASES_TAC >> rw[] >> gvs[]
QED

Finalise event_log_progress
