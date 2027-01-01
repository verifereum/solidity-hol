(* Compositional evaluator equations and fuel stability: a result that is not fuel-truncated
 * is unchanged by more fuel. The environment and state are universally
 * quantified, so the statements carry over unchanged once external answers are
 * supplied through them.
 *)
Theory solidityEvaluatorProps
Ancestors solidityState[qualified,ignore_grammar] sum[qualified,ignore_grammar] list[qualified,ignore_grammar] combin[qualified,ignore_grammar] solidityMemory[qualified,ignore_grammar] pair[qualified,ignore_grammar]
  solidityEvaluator yulEvaluatorProps solidityEVMBoundaryProps[qualified,ignore_grammar]

Theorem eval_builtin_account_words:
  eval_builtin st CodeLengthBuiltin [ScalarValue (AddressValue addr)] =
    INL (ScalarValue (IntegerValue (wrap_integer F 256
      (&(LENGTH (lookup_account addr st.world.accounts).code)))), st) ∧
  eval_builtin st BalanceBuiltin [ScalarValue (AddressValue addr)] =
    INL (ScalarValue (IntegerValue (wrap_integer F 256
      (&(lookup_account addr st.world.accounts).balance))), st)
Proof
  simp[eval_builtin_def]
QED

Theorem eval_builtin_account_uint256:
  (b = CodeLengthBuiltin ∨ b = BalanceBuiltin) ∧
  eval_builtin st b vs = INL (ScalarValue s, st1) ⇒
  scalar_has_type env (UintT 256) s
Proof
  rw[] >>
  gvs[eval_builtin_def, AllCaseEqs()] >>
  simp[solidityScalarTheory.scalar_has_type_cases,
      solidityScalarTheory.wrap_integer_in_range]
QED

Theorem eval_array_length_memory_out_of_range:
  eval_atom st.scopes a =
    SOME (ReferenceValue (MemoryReference p (ArrayT element (SOME n)))) ∧
  2 ** 256 ≤ n ⇒
  eval_operation env st (ArrayLengthOperation a) =
    INR (InvalidCompletion "array length out of range")
Proof
  rw[eval_operation_def, solidityMemoryTheory.memory_length_def] >>
  gvs[arithmeticTheory.NOT_LESS]
QED

Theorem eval_array_length_calldata_out_of_range:
  eval_atom st.scopes a = SOME (ReferenceValue (CalldataReference p n ty)) ∧
  2 ** 256 ≤ n ⇒
  eval_operation env st (ArrayLengthOperation a) =
    INR (InvalidCompletion "array length out of range")
Proof
  rw[eval_operation_def] >> gvs[arithmeticTheory.NOT_LESS]
QED

Theorem eval_array_length_bad_reference:
  (eval_atom st.scopes a = SOME (ReferenceValue (MemoryWordReference p ty)) ∨
   eval_atom st.scopes a = SOME (ReferenceValue (ImmutableReference x))) ⇒
  eval_operation env st (ArrayLengthOperation a) =
    INR (InvalidCompletion "bad byte sequence reference")
Proof
  rw[eval_operation_def] >> gvs[]
QED

Theorem storage_array_length_uint256[local]:
  storage_array_length accounts (StorageReference space addr slot offset ty layout) =
    ValueOk (ScalarValue s) ⇒ scalar_has_type env (UintT 256) s
Proof
  Cases_on ‘space’ >> Cases_on ‘offset’ >>
  Cases_on ‘ty’ >>
  gvs[solidityStorageTheory.storage_array_length_def,
      solidityCoreWfTheory.byte_sequence_type_def, AllCaseEqs()] >>
  gvs[solidityScalarTheory.scalar_has_type_cases,
      solidityCoreWfTheory.integer_in_range_def] >>
  qabbrev_tac ‘n = w2n (lookup_storage slot (lookup_account addr accounts).storage)’ >>
  ‘n < 2 ** 256’ by
    (simp[Abbr‘n’] >>
     qspec_then ‘lookup_storage slot (lookup_account addr accounts).storage’
       mp_tac wordsTheory.w2n_lt >>
     simp_tac (srw_ss() ++ wordsLib.SIZES_ss) [wordsTheory.dimword_def]) >>
  gvs[solidityStorageTheory.storage_byte_length_def, GSYM markerTheory.Abbrev_def,
      LET_THM, AllCaseEqs()] >>
  rw[] >> gvs[] >>
  ‘n DIV 2 ≤ n’ by simp[arithmeticTheory.DIV_LESS_EQ] >>
  ‘(n DIV 2) MOD 128 < 128’ by simp[arithmeticTheory.MOD_LESS] >>
  decide_tac
QED

Theorem eval_array_length_uint256:
  eval_operation env st (ArrayLengthOperation a) = INL (ScalarValue s, st1) ⇒
  scalar_has_type env (UintT 256) s
Proof
  Cases_on ‘eval_atom st.scopes a’ >> gvs[eval_operation_def] >>
  rename1 ‘SOME v’ >> Cases_on ‘v’ >> gvs[eval_operation_def] >>
  rename1 ‘ReferenceValue r’ >> Cases_on ‘r’ >> gvs[eval_operation_def]
  >~ [‘storage_array_length _ _’] >-
   (gvs[outcome_result_def, AllCaseEqs()] >>
    strip_tac >> imp_res_tac storage_array_length_uint256 >> simp[]) >>
  gvs[LET_THM, pairTheory.UNCURRY, AllCaseEqs(),
      solidityScalarTheory.scalar_has_type_cases,
      solidityCoreWfTheory.integer_in_range_def] >>
  rw[] >> gvs[]
QED

(* An inline assembly block runs the Yul evaluator with the same fuel. *)
Theorem eval_assembly_fuel_stable[local]:
  (eval_assembly n env code refs st gas).completion ≠ FuelExhausted ∧ n ≤ m ⇒
  eval_assembly m env code refs st gas = eval_assembly n env code refs st gas
Proof
  simp[eval_assembly_def] >> rw[] >>
  (Cases_on ‘assembly_inputs env st refs’ >> gvs[] >>
   rename1 ‘SOME p’ >> PairCases_on ‘p’ >> gvs[] >>
   qmatch_goalsub_abbrev_tac ‘run_yul m c m0’ >>
   Cases_on ‘(run_yul n c m0).completion = YulOutOfFuel’
   >- gvs[assembly_result_def, abrupt_result_def] >>
   ‘run_yul m c m0 = run_yul n c m0’ by metis_tac[run_yul_fuel_stable] >>
   simp[])
QED

Theorem pop_storage_array_fuel_stable[local]:
  (pop_storage_array n env x annotation a st gas).completion <> FuelExhausted /\
  n <= m ==>
  pop_storage_array m env x annotation a st gas =
  pop_storage_array n env x annotation a st gas
Proof
  simp[pop_storage_array_def] >> rpt strip_tac >>
  Cases_on ‘eval_atom st.scopes a’ >> gvs[] >>
  rename1 ‘SOME v’ >> Cases_on ‘v’ >> gvs[] >>
  rename1 ‘ReferenceValue ref’ >> Cases_on ‘ref’ >> gvs[] >>
  rename1 ‘StorageReference space addr slot offset ty layout’ >>
  Cases_on ‘ty’ >> gvs[] >>
  rename1 ‘ArrayT element bound’ >> Cases_on ‘bound’ >> gvs[] >>
  Cases_on ‘space’ >> gvs[] >> Cases_on ‘offset’ >> gvs[] >>
  IF_CASES_TAC >> gvs[] >>
  Cases_on ‘fixed_array_element env addr (mapping_slot [] slot) element
    (w2n (lookup_storage slot (lookup_account addr st.world.accounts).storage))
    layout (&(w2n (lookup_storage slot (lookup_account addr st.world.accounts).storage) - 1))’ >> gvs[] >>
  rename1 ‘ValueOk v’ >> Cases_on ‘v’ >> gvs[] >>
  rename1 ‘ReferenceValue ref’ >> Cases_on ‘ref’ >> gvs[] >>
  rename1 ‘StorageReference space ignored data offset ignored_ty ignored_layout’ >>
  Cases_on ‘space’ >> gvs[] >>
  Cases_on ‘clear_storage_value_checked st.frame.static_context env (n + LENGTH env.type_declarations)
    st.world.accounts addr data offset element = INR (FuelExhausted, NONE)’
  >- gvs[abrupt_result_def] >>
  ‘clear_storage_value_checked st.frame.static_context env (m + LENGTH env.type_declarations)
    st.world.accounts addr data offset element =
   clear_storage_value_checked st.frame.static_context env (n + LENGTH env.type_declarations)
    st.world.accounts addr data offset element’ by
    (irule (cj 1 solidityStorageTheory.clear_shrink_storage_fuel_stable) >> simp[]) >>
  simp[]
QED

Theorem reset_target_fuel_stable[local]:
  (reset_target n env t ty st gas).completion ≠ FuelExhausted ∧ n ≤ m ⇒
  reset_target m env t ty st gas = reset_target n env t ty st gas
Proof
  simp[reset_target_def] >> rpt strip_tac >>
  Cases_on ‘FLOOKUP st.targets (ast_key t)’ >> gvs[] >>
  rename1 ‘SOME target’ >> Cases_on ‘target’ >> gvs[] >>
  rename1 ‘ValueTarget ref’ >> Cases_on ‘ref’ >> gvs[] >>
  rename1 ‘StorageReference space addr slot offset stored_ty layout’ >>
  Cases_on ‘space’ >> gvs[] >>
  Cases_on ‘clear_storage_value_checked st.frame.static_context env (n + LENGTH env.type_declarations)
    st.world.accounts addr slot offset stored_ty = INR (FuelExhausted, NONE)’
  >- gvs[abrupt_result_def] >>
  ‘clear_storage_value_checked st.frame.static_context env (m + LENGTH env.type_declarations)
    st.world.accounts addr slot offset stored_ty =
   clear_storage_value_checked st.frame.static_context env (n + LENGTH env.type_declarations)
    st.world.accounts addr slot offset stored_ty’ by
    (irule (cj 1 solidityStorageTheory.clear_shrink_storage_fuel_stable) >> simp[]) >>
  simp[]
QED

(* Copies between storage and memory follow the data, whose nesting a
 * recursive struct leaves unbounded, so they take the evaluator's fuel. *)
Theorem materialize_storage_fuel_stable[local]:
  (∀env fuel accounts addr slot ty st m.
     (∀st'. materialize_storage env fuel accounts addr slot ty st ≠
            INR (FuelExhausted, st')) ∧ fuel ≤ m ⇒
     materialize_storage env m accounts addr slot ty st =
       materialize_storage env fuel accounts addr slot ty st) ∧
  (∀env fuel accounts addr data element i n q st m.
     (∀st'. materialize_storage_elements env fuel accounts addr data element i n q st ≠
            INR (FuelExhausted, st')) ∧ fuel ≤ m ⇒
     materialize_storage_elements env m accounts addr data element i n q st =
       materialize_storage_elements env fuel accounts addr data element i n q st) ∧
  (∀env fuel accounts addr slot layout fields q st m.
     (∀st'. materialize_storage_fields env fuel accounts addr slot layout fields q st ≠
            INR (FuelExhausted, st')) ∧ fuel ≤ m ⇒
     materialize_storage_fields env m accounts addr slot layout fields q st =
       materialize_storage_fields env fuel accounts addr slot layout fields q st)
Proof
  ho_match_mp_tac solidityABITheory.materialize_storage_ind >> rpt strip_tac >>
  qpat_x_assum ‘∀st'. _ ≠ INR (FuelExhausted, st')’ mp_tac
  >~ [‘materialize_storage env _ accounts addr slot ty st = _’] >-
   (Cases_on ‘byte_sequence_type ty’
    >- (once_rewrite_tac[solidityABITheory.materialize_storage_def] >> simp[]) >>
    Cases_on ‘ty’ >>
    once_rewrite_tac[solidityABITheory.materialize_storage_def] >> simp[LET_THM]
    >~ [‘ArrayT element l’] >-
     (Cases_on ‘storage_array_data accounts addr slot (ArrayT element l)’ >>
      simp[] >> BasicProvers.EVERY_CASE_TAC >> gvs[] >>
      rpt strip_tac >> gvs[] >>
      spose_not_then strip_assume_tac >> gvs[] >>
      rpt (first_x_assum (drule_at_then Any assume_tac)) >> gvs[]) >>
    BasicProvers.EVERY_CASE_TAC >> gvs[] >>
    rpt strip_tac >> gvs[] >>
    spose_not_then strip_assume_tac >> gvs[] >>
    rpt (first_x_assum (drule_at_then Any assume_tac)) >> gvs[])
  >~ [‘materialize_storage_elements env _ accounts addr data element i n q st = _’] >-
   (once_rewrite_tac[solidityABITheory.materialize_storage_def] >>
    Cases_on ‘n = 0’ >> simp[] >>
    Cases_on ‘storage_element_location env data element i’ >> simp[] >>
    rename1 ‘SOME loc’ >> PairCases_on ‘loc’ >> simp[LET_THM] >>
    Cases_on ‘is_stored_scalar_type element’ >> simp[] >>
    BasicProvers.EVERY_CASE_TAC >> gvs[] >>
    rpt strip_tac >> gvs[] >>
    spose_not_then strip_assume_tac >> gvs[] >>
    rpt (first_x_assum (drule_at_then Any assume_tac)) >> gvs[]) >>
  once_rewrite_tac[solidityABITheory.materialize_storage_def] >> simp[LET_THM] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[] >>
  rpt strip_tac >> gvs[] >>
  spose_not_then strip_assume_tac >> gvs[] >>
  rpt (first_x_assum (drule_at_then Any assume_tac)) >> gvs[]
QED

Theorem store_storage_value_fuel_stable[local]:
  (∀static env fuel addr slot layout src dst v st m.
     FST (store_storage_value static env fuel addr slot layout src dst v st) ≠
       INR FuelExhausted ∧ fuel ≤ m ⇒
     store_storage_value static env m addr slot layout src dst v st =
       store_storage_value static env fuel addr slot layout src dst v st) ∧
  (∀static env fuel addr data layout src dst v i n st m.
     FST (store_storage_elements static env fuel addr data layout src dst v i n st) ≠
       INR FuelExhausted ∧ fuel ≤ m ⇒
     store_storage_elements static env m addr data layout src dst v i n st =
       store_storage_elements static env fuel addr data layout src dst v i n st) ∧
  (∀static env fuel addr slot layout field_layout fields v j st m.
     FST (store_storage_fields static env fuel addr slot layout field_layout fields v j st) ≠
       INR FuelExhausted ∧ fuel ≤ m ⇒
     store_storage_fields static env m addr slot layout field_layout fields v j st =
       store_storage_fields static env fuel addr slot layout field_layout fields v j st)
Proof
  ho_match_mp_tac solidityABITheory.store_storage_value_ind >> rpt strip_tac >>
  qpat_x_assum ‘FST _ ≠ INR FuelExhausted’ mp_tac
  >~ [‘store_storage_value static env _ addr slot layout src dst v st = _’] >-
   (once_rewrite_tac[solidityABITheory.store_storage_value_def] >>
    Cases_on ‘same_storage v addr slot’ >> simp[] >>
    IF_CASES_TAC >> simp[] >>
    Cases_on ‘byte_sequence_type dst’ >> simp[] >>
    Cases_on ‘dst’ >> simp[] >> Cases_on ‘src’ >> simp[LET_THM] >>
    rpt BasicProvers.TOP_CASE_TAC >> gvs[] >>
    rpt strip_tac >> gvs[] >>
    spose_not_then strip_assume_tac >> gvs[] >>
    imp_res_tac (cj 4 solidityStorageTheory.clear_shrink_storage_fuel_stable) >> gvs[] >>
    rpt (first_x_assum (drule_at_then Any assume_tac)) >> gvs[])
  >~ [‘store_storage_elements static env _ addr data layout src dst v i n st = _’] >-
   (once_rewrite_tac[solidityABITheory.store_storage_value_def] >>
    Cases_on ‘n = 0’ >> simp[] >>
    rpt BasicProvers.TOP_CASE_TAC >> gvs[] >>
    rpt strip_tac >> gvs[] >>
    spose_not_then strip_assume_tac >> gvs[] >>
    imp_res_tac (cj 4 solidityStorageTheory.clear_shrink_storage_fuel_stable) >> gvs[] >>
    rpt (first_x_assum (drule_at_then Any assume_tac)) >> gvs[]) >>
  once_rewrite_tac[solidityABITheory.store_storage_value_def] >> simp[LET_THM] >>
  qmatch_goalsub_rename_tac ‘is_stored_scalar_type field_ty’ >>
  Cases_on ‘is_stored_scalar_type field_ty’ >> gvs[] >>
  rpt (BasicProvers.CASE_TAC >> gvs[]) >>
  rpt strip_tac >> gvs[] >>
  spose_not_then strip_assume_tac >> gvs[] >>
  rpt (first_x_assum (drule_at_then Any assume_tac)) >> gvs[]
QED

Theorem copy_to_memory_fuel_stable[local]:
  (∀st'. copy_to_memory env n v st ≠ INR (FuelExhausted, st')) ∧ n ≤ m ⇒
  copy_to_memory env m v st = copy_to_memory env n v st
Proof
  simp[copy_to_memory_def] >> BasicProvers.EVERY_CASE_TAC >> gvs[] >>
  rpt strip_tac >> irule (cj 1 materialize_storage_fuel_stable) >> simp[]
QED

Theorem storage_contains_fuel_stable[local]:
  (∀env fuel accounts addr src ty slot vslot scratch m.
     FST (storage_contains env fuel accounts addr src ty slot vslot scratch) ≠ INR FuelExhausted ∧
     fuel ≤ m ⇒
     storage_contains env m accounts addr src ty slot vslot scratch =
       storage_contains env fuel accounts addr src ty slot vslot scratch) ∧
  (∀env fuel accounts addr src element data slots vslot n scratch m.
     FST (storage_contains_elements env fuel accounts addr src element data slots vslot n scratch) ≠
       INR FuelExhausted ∧ fuel ≤ m ⇒
     storage_contains_elements env m accounts addr src element data slots vslot n scratch =
       storage_contains_elements env fuel accounts addr src element data slots vslot n scratch) ∧
  (∀env fuel accounts addr src slot layout fields vslot scratch m.
     FST (storage_contains_fields env fuel accounts addr src slot layout fields vslot scratch) ≠
       INR FuelExhausted ∧ fuel ≤ m ⇒
     storage_contains_fields env m accounts addr src slot layout fields vslot scratch =
       storage_contains_fields env fuel accounts addr src slot layout fields vslot scratch)
Proof
  ho_match_mp_tac solidityABITheory.storage_contains_ind >> rpt strip_tac >>
  qpat_x_assum ‘_ ≠ INR FuelExhausted’ mp_tac >>
  once_rewrite_tac[solidityABITheory.storage_contains_def] >>
  simp[LET_THM, pairTheory.UNCURRY] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[] >>
  rpt strip_tac >> gvs[] >>
  spose_not_then strip_assume_tac >> gvs[] >>
  rpt (first_x_assum (drule_at_then Any assume_tac)) >> gvs[]
QED

Theorem storage_copy_overlap_fuel_stable[local]:
  FST (storage_copy_overlap env n accounts guarded addr slot src ty v) ≠ INR FuelExhausted ∧
  n ≤ m ⇒
  storage_copy_overlap env m accounts guarded addr slot src ty v =
    storage_copy_overlap env n accounts guarded addr slot src ty v
Proof
  simp[solidityABITheory.storage_copy_overlap_def] >>
  BasicProvers.EVERY_CASE_TAC >> simp[] >>
  strip_tac >> irule (cj 1 storage_contains_fuel_stable) >> simp[]
QED

Theorem copy_to_storage_fuel_stable[local]:
  FST (copy_to_storage env n guarded src v dst static st) ≠ INR FuelExhausted ∧ n ≤ m ⇒
  copy_to_storage env m guarded src v dst static st =
  copy_to_storage env n guarded src v dst static st
Proof
  Cases_on ‘dst’ >> simp[solidityABITheory.copy_to_storage_def, LET_THM] >>
  qmatch_goalsub_rename_tac ‘case kind of PersistentStorage => _ | TransientStorage => _’ >>
  Cases_on ‘kind’ >> simp[] >>
  qmatch_goalsub_rename_tac ‘case off of 0 => _ | SUC k => _’ >> Cases_on ‘off’ >> simp[] >>
  qmatch_goalsub_abbrev_tac ‘if same then _ else _’ >> Cases_on ‘same’ >> simp[] >>
  rename1 ‘storage_copy_overlap env n st.world.accounts guarded addr slot src ty v’ >>
  Cases_on ‘storage_copy_overlap env n st.world.accounts guarded addr slot src ty v’ >>
  simp[LET_THM] >>
  ‘n ≤ m ∧ q ≠ INR FuelExhausted ⇒
   storage_copy_overlap env m st.world.accounts guarded addr slot src ty v = (q,r)’ by
    (strip_tac >>
     ‘FST (storage_copy_overlap env n st.world.accounts guarded addr slot src ty v) ≠
      INR FuelExhausted’ by simp[] >>
     drule_all storage_copy_overlap_fuel_stable >> simp[]) >>
  Cases_on ‘q’ >> simp[] >> strip_tac >> gvs[] >>
  Cases_on ‘x’ >> gvs[] >- (irule (cj 1 store_storage_value_fuel_stable) >> simp[]) >>
  qabbrev_tac ‘entry = scratch_write (if static then r else NONE) st’ >>
  Cases_on ‘memory_load 64 entry’ >> gvs[LET_THM] >>
  rename1 ‘materialize_storage env n mid.world.accounts addr source_slot src mid’ >>
  Cases_on ‘materialize_storage env n mid.world.accounts addr source_slot src mid’
  >- (PairCases_on ‘x’ >> gvs[LET_THM] >>
      ‘materialize_storage env m mid.world.accounts addr source_slot src mid =
       materialize_storage env n mid.world.accounts addr source_slot src mid’ by
        (irule (cj 1 materialize_storage_fuel_stable) >> simp[]) >>
      gvs[] >>
      drule_at_then Any assume_tac (cj 1 store_storage_value_fuel_stable) >>
      BasicProvers.EVERY_CASE_TAC >> gvs[]) >>
  PairCases_on ‘y’ >> gvs[LET_THM] >>
  ‘materialize_storage env m mid.world.accounts addr source_slot src mid =
   materialize_storage env n mid.world.accounts addr source_slot src mid’ by
    (irule (cj 1 materialize_storage_fuel_stable) >> simp[]) >>
  simp[]
QED

val unfold_simple_stmt_tac = PURE_ONCE_REWRITE_TAC [simple_stmt_def];
val reduce_simple_stmt_cases_tac = GEN_REWRITE_TAC
  (fn rewrite => TOP_DEPTH_CONV (FIRST_CONV [BETA_CONV, rewrite]))
  Rewrite.empty_rewrites
  [TypeBase.case_def_of “:core_stmt”, TypeBase.case_def_of “:core_operation”];

Theorem simple_stmt_fuel_stable[local]:
  (simple_stmt n env s st gas).completion <> FuelExhausted /\ n <= m ==>
  simple_stmt m env s st gas = simple_stmt n env s st gas
Proof
  Cases_on ‘s’ >> TRY (rename1 ‘DefineStmt x ty op’ >> Cases_on ‘op’)
  >~ [‘DefineStmt x ty (CopyToMemoryOperation a)’] >-
   (simp[simple_stmt_def] >> rpt strip_tac >>
    Cases_on ‘eval_atom st.scopes a’ >> gvs[] >>
    rename1 ‘copy_to_memory env (n + _) v st’ >>
    ‘copy_to_memory env (m + LENGTH env.type_declarations) v st =
     copy_to_memory env (n + LENGTH env.type_declarations) v st’
      suffices_by simp[] >>
    irule copy_to_memory_fuel_stable >> simp[] >> rpt strip_tac >>
    gvs[abrupt_result_def])
  >~ [‘CopyContentsStmt guarded sty _ a b’] >-
   (simp[simple_stmt_def] >> rpt strip_tac >>
    Cases_on ‘eval_atom st.scopes a’ >> gvs[] >>
    Cases_on ‘eval_atom st.scopes b’ >> gvs[] >>
    rename1 ‘eval_atom st.scopes b = SOME w’ >> Cases_on ‘w’ >> gvs[] >>
    Cases_on ‘sty’ >> gvs[] >> BasicProvers.TOP_CASE_TAC >> gvs[] >>
    qmatch_goalsub_abbrev_tac ‘copy_to_storage env (m + _) guarded cty src dst sc st’ >>
    ‘copy_to_storage env (m + LENGTH env.type_declarations) guarded cty src dst sc st =
     copy_to_storage env (n + LENGTH env.type_declarations) guarded cty src dst sc st’
      suffices_by simp[] >>
    irule copy_to_storage_fuel_stable >> simp[] >> strip_tac >>
    Cases_on ‘copy_to_storage env (n + LENGTH env.type_declarations) guarded cty src dst sc st’ >>
    gvs[abrupt_result_def]) >>
  unfold_simple_stmt_tac >>
  reduce_simple_stmt_cases_tac >>
  simp[pop_storage_array_fuel_stable, reset_target_fuel_stable]
QED

Theorem eval_fuel_stable[local]:
  (∀n env ss st gas m.
     (eval_block n env ss st gas).completion ≠ FuelExhausted ∧ n ≤ m ⇒
     eval_block m env ss st gas = eval_block n env ss st gas) ∧
  (∀n env s st gas m.
     (eval_stmt n env s st gas).completion ≠ FuelExhausted ∧ n ≤ m ⇒
     eval_stmt m env s st gas = eval_stmt n env s st gas) ∧
  (∀n env prelude c bd st gas m.
     (eval_loop n env prelude c bd st gas).completion ≠ FuelExhausted ∧
     n ≤ m ⇒
     eval_loop m env prelude c bd st gas =
     eval_loop n env prelude c bd st gas) ∧
  (∀n env f args st gas m.
     (invoke_source n env f args st gas).completion ≠ FuelExhausted ∧
     n ≤ m ⇒
     invoke_source m env f args st gas = invoke_source n env f args st gas)
Proof
  ho_match_mp_tac eval_block_ind >> rpt strip_tac >>
  qpat_x_assum ‘_.completion ≠ FuelExhausted’ mp_tac >>
  once_rewrite_tac[eval_block_def]
  (* The empty block, and statements without nested evaluation. *)
  >~ [‘normal_result st gas = normal_result st gas’] >- simp[]
  >>~- ([‘simple_stmt’], metis_tac[simple_stmt_fuel_stable])
  >~ [‘eval_assembly’] >- metis_tac[eval_assembly_fuel_stable]
  >~ [‘eval_stmt _ _ _ _ _’] >-
   (strip_tac >> first_x_assum (qspec_then ‘m’ assume_tac) >>
    rename1 ‘eval_stmt _ _ s _ _’ >>
    Cases_on ‘(eval_stmt n env s st gas).completion = NormalCompletion’ >>
    gvs[])
  >~ [‘panic_zero_function’] >-
   (strip_tac >>
    Cases_on ‘eval_atom st.scopes g’ >> gvs[] >>
    rename1 ‘eval_atom _ _ = SOME gv’ >> Cases_on ‘gv’ >> gvs[] >>
    rename1 ‘eval_atom _ _ = SOME (ScalarValue gs)’ >> Cases_on ‘gs’ >> gvs[] >>
    rename1 ‘eval_atom _ _ = SOME (ScalarValue (InternalFunctionValue go))’ >>
    Cases_on ‘go’ >> Cases_on ‘eval_atoms st.scopes atoms’ >> gvs[] >>
    rename1 ‘invoke_source _ _ f vs _ _’ >>
    Cases_on ‘st.immutables = NONE’ >>
    Cases_on ‘MEM f env.creation_function_ids’ >> gvs[] >>
    Cases_on ‘(invoke_source n env f vs st gas).completion = FuelExhausted’ >>
    gvs[bind_call_result_def])
  >~ [‘bind_call_result’] >-
   (strip_tac >> Cases_on ‘eval_atoms st.scopes atoms’ >> gvs[] >>
    rename1 ‘invoke_source _ _ f vs _ _’ >>
    Cases_on ‘(invoke_source n env f vs st gas).completion = FuelExhausted’ >>
    gvs[bind_call_result_def])
  >~ [‘loop_after_body’] >-
   (qpat_x_assum
      ‘∀m. (eval_block n env prelude _ _).completion ≠ _ ∧ _ ⇒ _’
      (qspec_then ‘m’ mp_tac) >>
    qabbrev_tac ‘r1 = eval_block n env prelude (push_scope st) gas’ >>
    Cases_on ‘r1.completion = FuelExhausted’
    >- gvs[LET_THM, pop_result_def] >>
    simp[] >> disch_then (fn th => simp[th, LET_THM]) >>
    Cases_on ‘r1.completion = NormalCompletion’ >> gvs[] >>
    Cases_on ‘branch_of r1.state c’ >> gvs[] >>
    rename1 ‘SOME b’ >> Cases_on ‘b’ >> gvs[] >>
    qabbrev_tac
      ‘r2 = eval_block n env bd r1.state r1.unused_gas_evidence’ >>
    Cases_on ‘r2.completion = FuelExhausted’
    >- gvs[pop_result_def, loop_after_body_def] >>
    gvs[] >>
    Cases_on ‘loop_after_body (pop_result r2).completion’ >> gvs[] >>
    Cases_on ‘n = 0’ >> gvs[])
  >~ [‘lookup_procedure’] >-
   (strip_tac >> Cases_on ‘n = 0’ >- gvs[abrupt_result_def] >>
    ‘m ≠ 0’ by decide_tac >> simp[] >>
    rename1 ‘lookup_procedure env f’ >>
    Cases_on ‘lookup_procedure env f’ >> gvs[] >>
    rename1 ‘lookup_procedure _ _ = SOME p’ >>
    Cases_on ‘entry_scope env p args’ >> gvs[] >>
    rename1 ‘entry_scope _ _ _ = SOME scope’ >>
    Cases_on ‘(eval_block (n - 1) env p.body (enter_procedure st scope)
                 gas).completion = FuelExhausted’ >>
    gvs[LET_THM, procedure_completion_def, abrupt_result_def])
  >~ [‘branch_of’] >-
   (strip_tac >> Cases_on ‘branch_of st c’ >> gvs[] >>
    rename1 ‘SOME b’ >> Cases_on ‘b’ >> gvs[pop_result_def])
  (* while statement *)
  >> strip_tac >> gvs[]
QED

Theorem eval_block_fuel_stable:
  eval_block n env ss st gas = r ∧ r.completion ≠ FuelExhausted ∧ n ≤ m ⇒
  eval_block m env ss st gas = r
Proof
  metis_tac[eval_fuel_stable]
QED

Theorem invoke_source_fuel_stable:
  invoke_source n env f args st gas = r ∧ r.completion ≠ FuelExhausted ∧
  n ≤ m ⇒
  invoke_source m env f args st gas = r
Proof
  metis_tac[eval_fuel_stable]
QED

(* The evaluator's equations with each intermediate result named by a
 * constant that unfolds only once that result is a record literal, so that
 * rewriting never duplicates an unevaluated eval_stmt. *)

Definition block_next_def:
  block_next n env ss (r : source_result) =
    if r.completion = NormalCompletion
    then eval_block n env ss r.state r.unused_gas_evidence
    else r
End

Definition call_finish_def:
  call_finish p st (r : source_result) =
    abrupt_result (procedure_completion p r) (restore_caller st r.state)
      r.unused_gas_evidence
End

Definition loop_body_def:
  loop_body n env prelude c bd (r2 : source_result) =
    case loop_after_body r2.completion of
      LoopExit => r2 with completion := NormalCompletion
    | LoopStop => r2
    | LoopNext =>
        if n = 0 then r2 with completion := FuelExhausted
        else eval_loop (n - 1) env prelude c bd r2.state
               r2.unused_gas_evidence
End

Definition loop_prelude_def:
  loop_prelude n env prelude c bd (r1 : source_result) =
    if r1.completion ≠ NormalCompletion then pop_result r1 else
    case branch_of r1.state c of
      NONE =>
        pop_result
          (r1 with completion := InvalidCompletion "non-boolean condition")
    | SOME b =>
        if ¬b then pop_result r1 else
        loop_body n env prelude c bd
          (pop_result (eval_block n env bd r1.state r1.unused_gas_evidence))
End

Theorem eval_block_cons:
  eval_block n env (stmt :: ss) st gas = block_next n env ss (eval_stmt n env stmt st gas)
Proof
  simp[Once eval_block_def, block_next_def]
QED

Theorem eval_loop_unfold:
  eval_loop n env prelude c bd st gas =
  loop_prelude n env prelude c bd (eval_block n env prelude (push_scope st) gas)
Proof
  simp[Once eval_block_def, loop_prelude_def, loop_body_def]
QED

Theorem invoke_source_unfold:
  invoke_source n env fid args st gas =
  if n = 0 then abrupt_result FuelExhausted st gas else
  case lookup_procedure env fid of
    NONE => abrupt_result (InvalidCompletion "unknown procedure") st gas
  | SOME p =>
      case entry_scope env p args of
        NONE => abrupt_result (InvalidCompletion "bad arguments") st gas
      | SOME scope =>
          call_finish p st
            (eval_block (n - 1) env p.body (enter_procedure st scope) gas)
Proof
  simp[Once eval_block_def, call_finish_def]
QED

Theorem result_literal_eqs:
  block_next n env ss <| completion := c; state := st'; unused_gas_evidence := g |> =
    (if c = NormalCompletion then eval_block n env ss st' g
     else <| completion := c; state := st'; unused_gas_evidence := g |>) ∧
  call_finish p st <| completion := c; state := st'; unused_gas_evidence := g |> =
    abrupt_result
      (procedure_completion p
         <| completion := c; state := st'; unused_gas_evidence := g |>)
      (restore_caller st st') g ∧
  loop_prelude n env prelude cnd bd
    <| completion := c; state := st'; unused_gas_evidence := g |> =
    (if c ≠ NormalCompletion
     then pop_result <| completion := c; state := st'; unused_gas_evidence := g |>
     else
       case branch_of st' cnd of
         NONE =>
           pop_result
             <| completion := InvalidCompletion "non-boolean condition";
                state := st'; unused_gas_evidence := g |>
       | SOME b =>
           if ¬b then
             pop_result <| completion := c; state := st'; unused_gas_evidence := g |>
           else
             loop_body n env prelude cnd bd
               (pop_result (eval_block n env bd st' g))) ∧
  loop_body n env prelude cnd bd
    <| completion := c; state := st'; unused_gas_evidence := g |> =
    (case loop_after_body c of
       LoopExit => <| completion := NormalCompletion; state := st';
                      unused_gas_evidence := g |>
     | LoopStop => <| completion := c; state := st'; unused_gas_evidence := g |>
     | LoopNext =>
         if n = 0 then
           <| completion := FuelExhausted; state := st'; unused_gas_evidence := g |>
         else eval_loop (n - 1) env prelude cnd bd st' g) ∧
  bind_call_result x ty
    <| completion := c; state := st'; unused_gas_evidence := g |> =
    (case c of
       ReturnCompletion vs =>
         normal_result (define_binding x ty (pack_results vs) st') g
     | _ => <| completion := c; state := st'; unused_gas_evidence := g |>) ∧
  pop_result <| completion := c; state := st'; unused_gas_evidence := g |> =
    <| completion := c; state := st' with scopes := pop_scopes st'.scopes;
       unused_gas_evidence := g |>
Proof
  rw[block_next_def, call_finish_def, loop_prelude_def, loop_body_def,
     bind_call_result_def, pop_result_def]
QED


(* Compose blocks without duplicating evaluation of the first block. All
 * completions propagate.
 *)
Theorem eval_block_append:
  eval_block n env (xs ++ ys) st gas =
  block_next n env ys (eval_block n env xs st gas)
Proof
  qid_spec_tac ‘gas’ >> qid_spec_tac ‘st’ >> Induct_on ‘xs’
  >- simp[eval_block_def, block_next_def, normal_result_def] >>
  rpt gen_tac >>
  Cases_on ‘(eval_stmt n env h st gas).completion = NormalCompletion’ >>
  simp[eval_block_cons, block_next_def]
QED

(* The call input and history are threaded through ordinary state operations. *)
Overload set_source_calls[local] =
  Term `λtape hist (st : source_state).
    st with <|call_outcomes := tape; call_trace := hist|>`

Overload erase_source_calls[local] = Term `set_source_calls NONE []`

Overload erase_source_result_calls[local] =
  Term `λ(r : source_result). r with state := erase_source_calls r.state`

Overload source_history_ok[local] =
  Term `EVERY (λsite. concrete_source_call site.caller site.caller_world site.request =
                 SOME site.outcome)`

Overload source_result_replays[local] =
  Term `λ(st : source_state) (r : source_result) (r' : source_result).
      r.state.frame = st.frame ∧
      (∃pre rest. r.state.call_trace = pre ++ st.call_trace ∧
                  r.state.call_outcomes = SOME rest) ∧
      (source_history_ok r.state.call_trace ∧
       (∀why. r.completion ≠ InvalidCompletion why) ∧
       st.frame.call_value < 2 ** 256 ⇒ r' = erase_source_result_calls r)`

Overload source_replays[local] =
  Term `λ(f : source_state -> source_result). ∀st tape.
      st.call_outcomes = SOME tape ⇒
      source_result_replays st (f st) (f (erase_source_calls st))`

Overload source_stable[local] =
  Term `λ(st : source_state) (out : source_state).
     out.frame = st.frame ∧ out.call_outcomes = st.call_outcomes ∧
     out.call_trace = st.call_trace`

(* A neutral operation may return a state together with other data, or only
   on certain branches.  The two relators are at the shape of its result. *)
Overload source_transport[local] =
  Term `λmap all f. ∀st tape hist.
       f (set_source_calls tape hist st) = map (set_source_calls tape hist) (f st) ∧
       all (source_stable st) (f st)`

Overload source_plain_transport[local] = Term `source_transport I I`
Overload source_pair_transport[local] =
  Term `source_transport (λf. I ## f) (λP z. P (SND z))`
Overload source_option_transport[local] =
  Term `source_transport OPTION_MAP (λP x. OPTREL (λs s'. P s') x x)`
Overload source_sum_transport[local] =
  Term `source_transport (λf. SUM_MAP f I)
    (λP x. sum_CASE x P (K T))`
Overload source_sum_pair_transport[local] =
  Term `source_transport (λf. SUM_MAP (I ## f) I)
    (λP x. sum_CASE x (P o SND) (K T))`

val transport_simps = SIMP_RULE bool_ss
  [combinTheory.I_THM, combinTheory.K_THM, combinTheory.o_THM];

Theorem memory_base_transport:
  source_plain_transport (memory_touch p n) ∧
  source_plain_transport (memory_write p bs) ∧
  source_pair_transport (memory_read p n)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> rpt conj_tac >>
  simp[solidityMemoryTheory.memory_touch_def, solidityMemoryTheory.memory_write_def,
       solidityMemoryTheory.memory_read_def, combinTheory.I_THM]
QED

Theorem memory_state_transport:
  source_plain_transport (memory_store p v) ∧
  source_plain_transport (copy_with_cleanup p bs) ∧
  source_pair_transport (memory_load p)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> rpt conj_tac >>
  simp[solidityMemoryTheory.memory_store_def, solidityMemoryTheory.copy_with_cleanup_def,
       solidityMemoryTheory.memory_load_def, combinTheory.I_THM] >>
  simp[solidityMemoryTheory.memory_read_def, transport_simps memory_base_transport, combinTheory.I_THM]
QED

Theorem completion_memory_transport:
  source_plain_transport (completion_memory c)
Proof
  Cases_on `c` >>
  simp[completion_memory_def, transport_simps memory_base_transport,
       combinTheory.I_THM]
QED

Overload source_sum_triple_transport[local] =
  Term `source_transport (λf. SUM_MAP (I ## (I ## f)) I)
    (λP x. sum_CASE x (P o SND o SND) (K T))`
Overload source_both_pair_transport[local] =
  Term `source_transport (λf. SUM_MAP (I ## f) (I ## f))
    (λP x. sum_CASE x (P o SND) (P o SND))`
Overload source_left_state_transport[local] =
  Term `source_transport (λf. SUM_MAP f (I ## f))
    (λP x. sum_CASE x P (P o SND))`

Triviality transport_sum_cases:
  sum_CASE r P Q ⇔ (∀x. r = INL x ⇒ P x) ∧ (∀y. r = INR y ⇒ Q y)
Proof
  Cases_on `r` >> simp[]
QED

Triviality transport_option_cases:
  OPTREL (λx y. P y) r r ⇔ ∀x. r = SOME x ⇒ P x
Proof
  Cases_on `r` >> simp[]
QED

val transport_basics = [combinTheory.I_THM, combinTheory.K_THM, combinTheory.o_THM,
                        pairTheory.PAIR_MAP, pairTheory.UNCURRY,
                        pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, LET_THM];
val memory_transport_simps = map transport_simps [memory_base_transport, memory_state_transport];
(* Split an input case before the case consuming its output. *)
fun transport_scrutinee stop w ctxt =
  let
    fun inspect t =
      case Lib.total (TypeBase.dest_case_of ctxt) t of
        SOME (_,inpt,_) => if Term.free_in inpt w then SOME inpt else NONE
      | NONE => NONE
    fun unmap t =
      case strip_comb t of
        (c,[_,_,s]) => if same_const c ``SUM_MAP`` then s else t
      | (c,[_,s]) => if same_const c ``OPTION_MAP`` then s else t
      | _ => t
    fun choose t =
      case Lib.total (find_term (Option.isSome o inspect)) t of
        NONE => NONE
      | SOME c =>
        let val next = unmap (valOf (inspect c)) in
          if stop next then SOME next
          else case choose next of NONE => SOME next | some => some
        end
  in choose w end;

fun transport_equation scrutinee tm =
  case Lib.total dest_eq tm of
    SOME (l,r) => if aconv l scrutinee then SOME (false,r)
                  else if aconv r scrutinee then SOME (true,l) else NONE
  | NONE => NONE;

fun split_transport_case scrutinee =
  let
    fun payload a =
      case transport_equation scrutinee a of
        SOME (_,r) =>
          (case strip_comb r of
             (_,[x]) => if is_var x andalso Lib.can pairSyntax.dest_prod (type_of x)
                        then SOME x else NONE
           | _ => NONE)
      | NONE => NONE
    fun split_payload (g as (asms,_)) ctxt =
      case List.mapPartial payload asms of
        x::_ => PairCases_on `^x` g ctxt
      | [] => ALL_TAC g ctxt
  in Cases_on `^scrutinee` >> split_payload end;

fun transport_case_until stop split_stop (g as (_,w)) ctxt =
  case transport_scrutinee stop w ctxt of
    SOME scrutinee =>
      if stop scrutinee andalso not split_stop then NO_TAC g ctxt
      else split_transport_case scrutinee g ctxt
  | NONE => NO_TAC g ctxt;

val transport_case_tac = transport_case_until (K false) false;

fun transport_start rules =
  CONV_TAC (DEPTH_CONV BETA_CONV) >> rpt gen_tac >>
  simp (transport_basics @ map transport_simps rules);

datatype transport_split = TransportCase | TransportIf | TransportGuard | TransportEqGuard;

fun find_transport_split stop (g as (_,w)) ctxt splits =
  let
    fun has_subterm p = Lib.can (find_term p) w
    fun conditional tm =
      case Lib.total dest_cond tm of
        SOME (b,_,_) => not (is_const b orelse is_cond b) andalso Term.free_in tm w
      | NONE => false
    fun eq_guard tm =
      case Lib.total (dest_eq o #1 o dest_conj) tm of
        SOME (l,_) => is_cond l
      | NONE => false
    fun select [] = NONE
      | select (TransportCase::rest) =
          (case transport_scrutinee stop w ctxt of
             SOME s => if stop s then NONE else SOME (SOME s,split_transport_case s)
           | NONE => select rest)
      | select (TransportIf::rest) =
          if has_subterm conditional then SOME (NONE,IF_CASES_TAC) else select rest
      | select (TransportGuard::rest) =
          if has_subterm is_cond then
            SOME (NONE,qmatch_goalsub_abbrev_tac `if guard then _ else _` >> Cases_on `guard`)
          else select rest
      | select (TransportEqGuard::rest) =
          if has_subterm eq_guard then
            SOME (NONE,qmatch_goalsub_abbrev_tac `(if guard then _ else _) = _ ∧ _` >> Cases_on `guard`)
          else select rest
  in select splits end;

(* Only the equation for the chosen case can establish branch stability.
   Match its head, constructor and arguments before applying any rule. *)
fun transport_step_with stop splits rules =
  let
    val thms = map transport_simps rules
    val normalize = [transport_sum_cases, transport_option_cases,
                     combinTheory.o_THM, combinTheory.K_THM]
    val facts = List.concat (map (BODY_CONJUNCTS o SIMP_RULE bool_ss normalize) thms)
    val branches = List.mapPartial (fn th =>
      case Lib.total (dest_imp o concl) th of
        SOME (premise,_) => if is_eq premise then SOME (premise,th) else NONE
      | NONE => NONE) facts
    fun establish scrutinee (g as (asms,_)) =
      let
        fun establish_from tm =
          case transport_equation scrutinee tm of
            NONE => ALL_TAC
          | SOME (rev,_) =>
            let
              val orient = if rev then SYM else I
              val eqn = if rev then let val (l,r) = dest_eq tm in mk_eq (r,l) end else tm
              val selected = List.filter (fn (p,_) => Lib.can (match_term p) eqn) branches
            in
              MAP_EVERY (fn (_,th) => qpat_assum `^tm` (fn eq =>
                strip_assume_tac (MATCH_MP th (orient eq)))) selected
            end
      in MAP_EVERY establish_from asms g end
    fun step (g as (_,w)) ctxt =
      case find_transport_split stop g ctxt splits of
        NONE => ALL_TAC g ctxt
      | SOME (scrutinee,split) =>
        (split >> (case scrutinee of NONE => ALL_TAC | SOME s => establish s) >>
         rule_assum_tac (SIMP_RULE bool_ss
           (normalize @ [pairTheory.PAIR_FST_SND_EQ, pairTheory.FST, pairTheory.SND])) >>
         gvs (transport_basics @ thms)) g ctxt
  in step end;

val transport_step = transport_step_with (K false) [TransportCase];
val transport_case_then_if = transport_step_with (K false) [TransportCase,TransportIf];
val transport_if_then_case = transport_step_with (K false) [TransportIf,TransportCase];

fun transport_tac rules =
  transport_start rules >> transport_step rules >> transport_step rules;

Triviality finalize_allocation_transport:
  source_sum_transport (finalize_allocation p n)
Proof
  transport_tac (memory_transport_simps @ [solidityMemoryTheory.finalize_allocation_def])
QED

Triviality memory_allocation_base_transport:
  source_sum_pair_transport (allocate_memory n)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> rpt gen_tac >>
  simp[solidityMemoryTheory.allocate_memory_def, pairTheory.UNCURRY, pairTheory.PAIR_MAP,
       transport_simps finalize_allocation_transport, transport_simps memory_state_transport] >>
  qmatch_goalsub_abbrev_tac `finalize_allocation p n st1` >>
  `source_stable st st1` by simp[Abbr `st1`, transport_simps memory_state_transport] >>
  `sum_CASE (finalize_allocation p n st1) (λs. source_stable st1 s) (K T)` by
     simp[transport_simps finalize_allocation_transport] >>
  Cases_on `finalize_allocation p n st1` >> gvs[combinTheory.I_THM, combinTheory.o_THM]
QED

Triviality byte_allocation_transport:
  source_sum_pair_transport (allocate_byte_array n)
Proof
  transport_tac (memory_transport_simps @ [memory_allocation_base_transport,
    solidityMemoryTheory.allocate_byte_array_def])
QED

Triviality memory_allocation_transport:
  source_sum_pair_transport (new_byte_array bs)
Proof
  transport_tac (memory_transport_simps @ [byte_allocation_transport,
    solidityMemoryTheory.new_byte_array_def])
QED

Triviality memory_word_transport:
  source_pair_transport (read_memory_word env ty p) ∧
  source_sum_transport (write_memory_word env ty p v) ∧
  source_pair_transport (memory_bytes p) ∧
  source_plain_transport (scratch_write offset)
Proof
  rpt conj_tac >>
  transport_tac (memory_transport_simps @ [solidityMemoryTheory.read_memory_word_def,
    solidityMemoryTheory.write_memory_word_def, solidityMemoryTheory.memory_bytes_def,
    solidityMemoryTheory.scratch_write_def])
QED

Triviality memory_index_base_transport:
  source_pair_transport (memory_length ty p) ∧
  source_sum_pair_transport (memory_byte_element p i)
Proof
  rpt conj_tac >>
  transport_tac (memory_transport_simps @ [solidityMemoryTheory.memory_length_def,
    solidityMemoryTheory.memory_byte_element_def, solidityMemoryTheory.band_fail_def])
QED

Theorem byte_contents_transport:
  source_sum_pair_transport (λst. byte_contents st ref)
Proof
  Cases_on `ref` >>~- ([`source_sum_pair_transport _`],
    transport_tac [memory_word_transport, memory_state_transport, solidityMemoryTheory.byte_contents_def])
QED

Triviality memory_index_transport:
  source_sum_triple_transport (memory_array_element ty p i) ∧
  source_sum_triple_transport (λst. decode_source st ref) ∧
  source_plain_transport (decode_reads ref reach)
Proof
  rpt conj_tac
  >- transport_tac [memory_index_base_transport, solidityMemoryTheory.memory_array_element_def,
      solidityMemoryTheory.band_fail_def]
  >- (Cases_on `ref` >>~- ([`source_sum_triple_transport _`],
      transport_tac [memory_base_transport, memory_state_transport, byte_contents_transport,
        solidityMemoryTheory.decode_source_def]))
  >> transport_tac [memory_base_transport, solidityMemoryTheory.decode_reads_def]
QED

val memory_call_rules = [memory_base_transport, memory_state_transport, finalize_allocation_transport,
  memory_allocation_base_transport, byte_allocation_transport, memory_allocation_transport,
  memory_word_transport, memory_index_base_transport, byte_contents_transport, memory_index_transport];

Triviality zero_value_transport:
  (∀env fuel ty. source_sum_pair_transport (zero_value env fuel ty)) ∧
  (∀env fuel ty p k. source_sum_transport (zero_elements env fuel ty p k)) ∧
  (∀env fuel tys p. source_sum_transport (zero_words env fuel tys p))
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  ho_match_mp_tac solidityMemoryTheory.zero_value_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt disch_tac >>
  once_rewrite_tac[solidityMemoryTheory.zero_value_def] >>
  transport_start memory_call_rules >>
  transport_step memory_call_rules >>
  transport_step memory_call_rules >>
  transport_step memory_call_rules >>
  transport_step memory_call_rules >>
  transport_step memory_call_rules >>
  transport_step memory_call_rules
  >> simp[solidityMemoryTheory.band_fail_def, transport_sum_cases]
QED

Triviality materialize_value_transport:
  (∀env ty v. source_sum_pair_transport (materialize_value env ty v)) ∧
  (∀env tys vs p. source_sum_transport (materialize_words env tys vs p))
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  ho_match_mp_tac solidityABITheory.materialize_value_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt disch_tac >>
  once_rewrite_tac[solidityABITheory.materialize_value_def] >>
  transport_start memory_call_rules >>
  transport_step memory_call_rules >>
  transport_step memory_call_rules >>
  transport_step memory_call_rules >>
  transport_step memory_call_rules >>
  transport_step memory_call_rules >>
  transport_step memory_call_rules >>
  simp[solidityMemoryTheory.band_fail_def, transport_sum_cases]
QED

Overload source_triple_transport[local] =
  Term `source_transport (λf. I ## (I ## f)) (λP z. P (SND (SND z)))`
Overload source_quad_transport[local] =
  Term `source_transport (λf. I ## (I ## (I ## f))) (λP z. P (SND (SND (SND z))))`

Triviality new_memory_array_transport:
  source_sum_pair_transport (new_memory_array env ty n)
Proof
  transport_start [zero_value_transport, memory_allocation_base_transport,
    memory_state_transport, solidityMemoryTheory.new_memory_array_def] >>
  transport_step [zero_value_transport, memory_allocation_base_transport, memory_state_transport, memory_base_transport] >>
  transport_step [zero_value_transport, memory_allocation_base_transport, memory_state_transport, memory_base_transport] >>
  transport_step [zero_value_transport, memory_allocation_base_transport, memory_state_transport, memory_base_transport] >>
  transport_step [zero_value_transport, memory_allocation_base_transport, memory_state_transport, memory_base_transport]
QED

Theorem materialize_arguments_transport:
  ∀env tys vs. source_sum_pair_transport (materialize_arguments env tys vs)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  ho_match_mp_tac solidityABITheory.materialize_arguments_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt disch_tac >>
  once_rewrite_tac[solidityABITheory.materialize_arguments_def] >>
  transport_start [materialize_value_transport, solidityMemoryTheory.band_fail_def] >>
  transport_step [materialize_value_transport, solidityMemoryTheory.band_fail_def] >>
  transport_step [materialize_value_transport, solidityMemoryTheory.band_fail_def] >>
  transport_step [materialize_value_transport, solidityMemoryTheory.band_fail_def] >>
  transport_step [materialize_value_transport, solidityMemoryTheory.band_fail_def] >>
  simp[transport_sum_cases]
QED

Theorem apply_writes_transport:
  ∀p ws. source_plain_transport (apply_writes p ws)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  ho_match_mp_tac solidityABITheory.apply_writes_ind >>
  simp[solidityABITheory.apply_writes_def, transport_simps memory_base_transport, combinTheory.I_THM]
QED

val memory_read_rules = [memory_word_transport, memory_index_base_transport,
                         solidityMemoryTheory.band_fail_def];

Triviality memory_value_transport:
  (∀env fuel ty v reach. source_triple_transport (memory_value env fuel ty v reach)) ∧
  (∀env fuel el p n reach. source_triple_transport (memory_elements env fuel el p n reach)) ∧
  (∀env fuel tys p reach. source_triple_transport (memory_fields env fuel tys p reach))
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  ho_match_mp_tac solidityABITheory.memory_value_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt disch_tac >>
  once_rewrite_tac[solidityABITheory.memory_value_def] >>
  transport_start memory_read_rules >>
  transport_step memory_read_rules >>
  transport_step memory_read_rules >>
  transport_step memory_read_rules >>
  transport_step memory_read_rules >>
  transport_step memory_read_rules >>
  transport_step memory_read_rules >>
  transport_step memory_read_rules >>
  transport_step memory_read_rules >>
  simp[pairTheory.PAIR_FST_SND_EQ]
QED

Triviality array_copy_value_transport:
  source_triple_transport (λst. array_copy_value env reach st ty ref)
Proof
  transport_start [solidityABITheory.array_copy_value_def, memory_value_transport, memory_word_transport] >>
  transport_step [memory_value_transport, memory_word_transport] >>
  transport_step [memory_value_transport, memory_word_transport] >>
  transport_step [memory_value_transport, memory_word_transport] >>
  transport_step [memory_value_transport, memory_word_transport] >>
  transport_step [memory_value_transport, memory_word_transport]
QED

Triviality runtime_abi_value_transport:
  source_triple_transport (λst. runtime_abi_value env reach st ty v)
Proof
  PURE_REWRITE_TAC [solidityABITheory.runtime_abi_value_def, LET_THM] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  qabbrev_tac `element = case ty of LocatedT _ t => t | t => t` >>
  transport_start [array_copy_value_transport, memory_word_transport] >>
  transport_step [array_copy_value_transport, memory_word_transport] >>
  transport_step [array_copy_value_transport, memory_word_transport] >>
  transport_step [array_copy_value_transport, memory_word_transport] >>
  transport_step [array_copy_value_transport, memory_word_transport] >>
  transport_step [array_copy_value_transport, memory_word_transport] >>
  transport_step [array_copy_value_transport, memory_word_transport] >>
  transport_step [array_copy_value_transport, memory_word_transport]
QED

Triviality runtime_abi_values_transport:
  ∀env reach tys vs. source_triple_transport (λst. runtime_abi_values env reach st tys vs)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> ntac 5 gen_tac >>
  map_every qid_spec_tac [`vs`,`tys`,`st`,`reach`,`env`] >>
  ho_match_mp_tac solidityABITheory.runtime_abi_values_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt disch_tac >>
  once_rewrite_tac[solidityABITheory.runtime_abi_values_def] >>
  transport_start [runtime_abi_value_transport] >>
  transport_step [runtime_abi_value_transport] >>
  transport_step [runtime_abi_value_transport] >>
  transport_step [runtime_abi_value_transport] >>
  transport_step [runtime_abi_value_transport] >>
  simp[pairTheory.PAIR_FST_SND_EQ]
QED

Triviality encoder_state_transport:
  encoder_state (set_source_calls tape hist st) reach (set_source_calls tape hist st1) =
    SUM_MAP (set_source_calls tape hist) I (encoder_state st reach st1) ∧
  sum_CASE (encoder_state st reach st1) (λs. source_stable st1 s) (K T)
Proof
  transport_tac [solidityABITheory.encoder_state_def, memory_state_transport]
QED

Theorem encoded_runtime_values_transport:
  source_pair_transport (λst. encoded_runtime_values env st tys vs)
Proof
  transport_start [solidityABITheory.encoded_runtime_values_def, runtime_abi_values_transport,
    encoder_state_transport] >>
  transport_step [runtime_abi_values_transport, encoder_state_transport] >>
  transport_step [runtime_abi_values_transport, encoder_state_transport] >>
  transport_step [runtime_abi_values_transport, encoder_state_transport] >>
  transport_step [runtime_abi_values_transport, encoder_state_transport] >>
  transport_step [runtime_abi_values_transport, encoder_state_transport]
QED

Overload source_result_transport[local] =
  Term `source_transport (λf (r : source_result). r with state := f r.state)
    (λP (r : source_result). P r.state)`

Overload selector_replays[local] =
  Term `∀kind target data value limit fr w tape hist r left hist'.
     select_source_call kind target data value limit fr w (SOME tape) hist =
       INL (r,left,hist') ⇒
     (∃rest site. left = SOME rest ∧ hist' = site::hist) ∧
     (source_history_ok hist' ⇒
      (∀fr' hist0.
         concrete_source_call fr' w (CallRequest kind target data value (SOME limit)) =
         concrete_source_call fr w (CallRequest kind target data value (SOME limit)) ⇒
         select_source_call kind target data value limit fr' w NONE hist0 =
           INL (r,NONE,hist0)) ∧
      (¬r.call_success ⇒
       r.call_accounts = w.accounts ∧ r.call_transient = w.transient ∧
       r.call_original = w.original ∧ r.call_logs = [] ∧ r.call_to_delete = []))`

Triviality source_result_transport_replays:
  source_result_transport f ⇒ source_replays f
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  simp[GSYM rich_listTheory.IS_SUFFIX_APPEND] >> metis_tac[]
QED

Triviality source_result_base_transport:
  source_result_transport (λst. normal_result st gas) ∧
  source_result_transport (λst. abrupt_result c st gas) ∧
  source_plain_transport (define_binding x ty v) ∧
  source_plain_transport (push_scope) ∧
  source_plain_transport (λst. enter_procedure st scope)
Proof
  Cases_on `c` >> CONV_TAC (DEPTH_CONV BETA_CONV) >>
  simp[normal_result_def, abrupt_result_def, completion_memory_def,
       define_binding_def, push_scope_def, enter_procedure_def,
       combinTheory.I_THM, transport_simps memory_base_transport]
QED

Triviality source_call_memory_transport:
  source_plain_transport (write_call_data p sel bs) ∧
  source_plain_transport (forward_revert data) ∧
  source_plain_transport (call_output p n data)
Proof
  rpt conj_tac >> transport_tac [write_call_data_def, forward_revert_def,
    call_output_def, memory_base_transport, memory_state_transport]
QED

Triviality materialize_revert_data_transport:
  source_sum_pair_transport (materialize_revert_data data)
Proof
  transport_tac [materialize_revert_data_def, byte_allocation_transport, memory_base_transport]
QED

Triviality source_selector_same_caller:
  selector_replays ∧
  select_source_call kind addr data value limit fr w (SOME tape) hist = INL (r,left,sites) ⇒
  (∃rest site. left = SOME rest ∧ sites = site::hist) ∧
  (source_history_ok sites ⇒
    select_source_call kind addr data value limit fr w NONE [] = INL (r,NONE,[]))
Proof
  strip_tac >> qpat_x_assum `∀kind target data value limit fr w tape hist r left hist'. _` drule >>
  simp[]
QED

Triviality abort_result_literal:
  abrupt_result AbortCompletion st gas =
  <|completion := AbortCompletion; state := st; unused_gas_evidence := gas|>
Proof
  simp[abrupt_result_def, completion_memory_def]
QED

Triviality invalid_result_literal:
  abrupt_result (InvalidCompletion why) st gas =
  <|completion := InvalidCompletion why; state := st; unused_gas_evidence := gas|>
Proof
  simp[abrupt_result_def, completion_memory_def]
QED

Triviality source_invalid_replays[simp]:
  st.call_outcomes = SOME tape ⇒
  source_result_replays st (abrupt_result (InvalidCompletion why) st gas) other
Proof
  simp[abrupt_result_def, completion_memory_def]
QED

fun is_source_selector tm = same_const (fst (strip_comb tm)) ``select_source_call``;
val reach_source_selector = transport_case_until is_source_selector false;
val split_source_selector = transport_case_until is_source_selector true;

Triviality call_transfer_replays:
  selector_replays ⇒ source_replays (λst. call_transfer rev x ty target value st gas)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_tac >> rpt gen_tac >> disch_tac >>
  simp[call_transfer_def] >>
  rpt (reach_source_selector >> gvs[abort_result_literal]) >>
  split_source_selector >> gs[abrupt_result_def, completion_memory_def] >>
  drule_all source_selector_same_caller >> strip_tac >>
  rename1 `_ = INL (outcome,_,_)` >>
  Cases_on `outcome.call_success` >> Cases_on `rev` >>
  gvs[normal_result_def, define_binding_def, transport_simps source_result_base_transport,
      transport_simps source_call_memory_transport, abrupt_result_def, completion_memory_def]
QED

val low_level_rules = [byte_contents_transport, materialize_revert_data_transport,
  source_result_base_transport, normal_result_def, abrupt_result_def, completion_memory_def];

Triviality packed_call_data_transport:
  source_sum_pair_transport (λst. packed_call_data st v)
Proof
  transport_start [packed_call_data_def, byte_contents_transport, memory_state_transport,
    memory_base_transport] >>
  transport_step [byte_contents_transport, memory_state_transport, memory_base_transport] >>
  transport_step [byte_contents_transport, memory_state_transport, memory_base_transport] >>
  transport_step [byte_contents_transport, memory_state_transport, memory_base_transport] >>
  transport_step [byte_contents_transport, memory_state_transport, memory_base_transport]
QED

Triviality low_level_operand_transport:
  source_sum_pair_transport (low_level_call_data kind value d)
Proof
  transport_start [low_level_call_data_def, packed_call_data_transport, byte_contents_transport] >>
  transport_step [packed_call_data_transport, byte_contents_transport] >>
  transport_step [packed_call_data_transport, byte_contents_transport] >>
  transport_if_then_case [memory_base_transport, byte_contents_transport]
QED

val low_level_operand_step = transport_step_with is_source_selector [TransportCase]
  [low_level_operand_transport, packed_call_data_transport, byte_contents_transport];

Triviality call_low_level_replays:
  selector_replays ⇒ source_replays (λst. call_low_level x ty kind target value g data st gas)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_tac >> rpt gen_tac >> disch_tac >>
  simp[call_low_level_def, LET_THM] >>
  low_level_operand_step >> low_level_operand_step >> low_level_operand_step >>
  low_level_operand_step >> low_level_operand_step >> low_level_operand_step >>
  low_level_operand_step >> low_level_operand_step >> low_level_operand_step >>
  low_level_operand_step >> low_level_operand_step >> low_level_operand_step >>
  gs[transport_simps source_result_base_transport, abort_result_literal] >>
  split_source_selector >> gvs (invalid_result_literal :: transport_basics) >>
  drule_all source_selector_same_caller >> strip_tac >> gvs[] >>
  rename1 `select_source_call _ _ _ _ _ _ mid.world (SOME _) _ = INL (answer,SOME _,_)` >>
  qabbrev_tac `after = mid with <|world := source_call_world mid.world answer;
    return_data := SOME answer.call_return; call_outcomes := SOME rest;
    call_trace := site::st.call_trace|>` >>
  `after.frame = st.frame ∧ after.call_outcomes = SOME rest ∧
   after.call_trace = site::st.call_trace` by simp[Abbr `after`] >>
  `mid with <|world := source_call_world mid.world answer;
      return_data := SOME answer.call_return; call_outcomes := NONE; call_trace := []|> =
   erase_source_calls after` by simp[Abbr `after`] >>
  `sum_CASE (materialize_revert_data answer.call_return after)
     ((λs. source_stable after s) o SND) (K T)` by
    pure_rewrite_tac[transport_simps materialize_revert_data_transport] >>
  Cases_on `materialize_revert_data answer.call_return after` >>
  gvs (transport_basics @ map transport_simps
    [materialize_revert_data_transport, source_result_base_transport])
QED

val external_call_base_rules = [memory_base_transport, memory_state_transport,
  encoded_runtime_values_transport, source_call_memory_transport, apply_writes_transport,
  source_result_base_transport];
(* Reduce the two operand matches before expanding the replay predicate. *)
val replay_operand_normalize =
  let val norm = SIMP_CONV (srw_ss())
    [pairTheory.UNCURRY, pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF]
  in CONV_TAC (RAND_CONV norm THENC RATOR_CONV (RAND_CONV norm)) end;
val replay_operand_cases = map TypeBase.case_def_of
  [``:α option``, ``:runtime_value``, ``:scalar``];
val high_operand_step =
  transport_case_tac >>
  GEN_REWRITE_TAC (fn rw => TOP_DEPTH_CONV (FIRST_CONV [BETA_CONV,rw]))
    Rewrite.empty_rewrites replay_operand_cases >>
  TRY (FIRST [
    qmatch_goalsub_rename_tac `(abrupt_result (InvalidCompletion _) _ _).state`,
    qmatch_goalsub_rename_tac `<|completion := InvalidCompletion _; state := _;
                                  unused_gas_evidence := _|>.state`] >>
       simp[invalid_result_literal]);
val high_prelude_step = transport_step_with is_source_selector [TransportCase] external_call_base_rules;

Triviality call_world_transport:
  source_plain_transport (λst. st with world := source_call_world st.world answer)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> simp[combinTheory.I_THM]
QED

val high_postlude_rules = [call_world_transport, finalize_allocation_transport,
  materialize_arguments_transport] @ external_call_base_rules;
val high_postlude_step = transport_step high_postlude_rules;

Overload external_return_state[local] = Term `λp dynamic answer st.
  if dynamic then
    memory_write p answer.call_return (st with world := source_call_world st.world answer)
  else st with world := source_call_world st.world answer`

Overload external_read_results[local] = Term `λcatching env x ty rets p size st gas.
  case finalize_allocation p size st of
    INR c => abrupt_result c st gas
  | INL st6 =>
    case decode_arguments env (MAP external_abi_type rets)
       (FST (memory_read p size st6)) 0 (FST (memory_load 64 st6)) st6.band of
      INR c => abrupt_result c st6 gas
    | INL rvs =>
      case materialize_arguments env rets rvs st6 of
        INR c => abrupt_result c st6 gas
      | INL v => normal_result (define_binding x ty
           (if catching then TupleValue (ScalarValue (BoolValue T)::
               (FST v ++ [ScalarValue (BytesValue [])])) else pack_results (FST v))
           (SND v)) gas`

Triviality external_read_results_transport:
  source_result_transport (λst. external_read_results catching env x ty rets p nbytes st gas)
Proof
  transport_start high_postlude_rules >>
  high_postlude_step >> high_postlude_step >> high_postlude_step >>
  high_postlude_step
QED

Overload external_return[local] = Term `λcatching env x ty rets p size dynamic answer st gas.
  if ¬answer.call_success then
    if ¬catching then
      abrupt_result (RevertCompletion answer.call_return) (forward_revert answer.call_return st) gas
    else
      (case default_call_results env rets of
         NONE => <|completion := InvalidCompletion "bad try return types";
                   state := st; unused_gas_evidence := gas|>
       | SOME defaults => normal_result (define_binding x ty
           (TupleValue (ScalarValue (BoolValue F)::
                        (defaults ++ [ScalarValue (BytesValue answer.call_return)]))) st) gas)
  else external_read_results catching env x ty rets p size
         (external_return_state p dynamic answer st) gas`

Triviality external_return_transport:
  source_result_transport (λst. external_return catching env x ty rets p nbytes dynamic answer st gas)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> rpt gen_tac >> Cases_on `answer.call_success`
  >- (`source_stable st (external_return_state p dynamic answer st) ∧
       external_return_state p dynamic answer (set_source_calls tape hist st) =
       set_source_calls tape hist (external_return_state p dynamic answer st)` by
        (CONV_TAC (DEPTH_CONV BETA_CONV) >> Cases_on `dynamic` >>
         pure_rewrite_tac (COND_CLAUSES :: map transport_simps
           [call_world_transport, memory_base_transport]) >> simp[]) >>
      pop_assum (strip_assume_tac o SIMP_RULE bool_ss []) >>
      pure_asm_rewrite_tac[COND_CLAUSES, NOT_CLAUSES,
        transport_simps external_read_results_transport] >> simp[]) >>
  Cases_on `catching` >> transport_start high_postlude_rules >> high_postlude_step
QED

Overload external_output[local] = Term `λcatching env x ty rets p nbytes dynamic out answer st gas.
  external_return catching env x ty rets p nbytes dynamic answer
    (call_output p out answer.call_return st) gas`

Triviality source_result_transport_compose:
  ∀f g. source_result_transport f ∧ source_plain_transport g ⇒
    source_result_transport (λst. f (g st))
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> simp[combinTheory.I_THM] >>
  rpt strip_tac >> metis_tac[]
QED

Triviality external_output_transport:
  ∀dynamic. source_result_transport (λst. external_output catching env x ty rets p nbytes dynamic out answer st gas)
Proof
  gen_tac >> qspecl_then [`λst. external_return catching env x ty rets p nbytes dynamic answer st gas`,
               `call_output p out answer.call_return`] mp_tac source_result_transport_compose >>
  pure_rewrite_tac[external_return_transport, source_call_memory_transport] >>
  simp[]
QED

Triviality call_external_mode_replays:
  selector_replays ⇒
  source_replays (λst. call_external_mode catching env x ty kind sel params rets
    target value g args st gas)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_tac >> rpt gen_tac >> disch_tac >>
  pure_once_rewrite_tac[call_external_mode_def] >>
  replay_operand_normalize >>
  high_operand_step >> high_operand_step >> high_operand_step >>
  high_operand_step >> high_operand_step >> high_operand_step >>
  high_operand_step >> high_operand_step >> high_operand_step >>
  high_operand_step >> high_operand_step >>
  simp[LET_THM] >>
  high_prelude_step >> high_prelude_step >> high_prelude_step >>
  `¬(rets = [] ∧ (lookup_account c st.world.accounts).code = [])` by metis_tac[] >>
  qabbrev_tac `p = FST (memory_load 64 st)` >>
  qabbrev_tac `st0 = SND (memory_load 64 st)` >>
  rename1 `eval_atoms st.scopes args = SOME argv` >>
  qabbrev_tac `encoded_pair = encoded_runtime_values env st0 params argv` >>
  PairCases_on `encoded_pair` >>
  rename1 `Abbrev ((packed,st1) = encoded_runtime_values _ _ _ _)` >>
  `source_stable st st0` by simp[Abbr `st0`, transport_simps memory_state_transport] >>
  `source_stable st0 st1` by
     (qpat_assum `Abbrev ((_,_) = encoded_runtime_values _ _ _ _)`
         (mp_tac o GSYM o REWRITE_RULE[markerTheory.Abbrev_def]) >>
      metis_tac[pairTheory.SND, transport_simps encoded_runtime_values_transport]) >>
  qpat_assum `¬(rets = [] ∧ _)` (fn th =>
    pure_rewrite_tac[th, COND_CLAUSES, pairTheory.FST, pairTheory.SND]) >>
  reverse (Cases_on `packed`)
  >- (rename1 `Abbrev ((INR failure,_) = _)` >> PairCases_on `failure` >>
      rename1 `Abbrev ((INR (completion,writes),_) = _)` >>
      Cases_on `abi_read_failure completion` >>
      gvs (map transport_simps external_call_base_rules)) >>
  rename1 `Abbrev ((INL payload,_) = _)` >> PairCases_on `payload` >>
  rename1 `Abbrev ((INL (calldata,spill),_) = _)` >>
  qabbrev_tac `forbidden = ((kind = ExternalStaticCall ∨ st.frame.static_context) ∧ i ≠ 0)` >>
  qabbrev_tac `prepared = memory_write (p + (LENGTH calldata + 4)) spill
    (write_call_data p l calldata st1)` >>
  Cases_on `forbidden` >> gs[invalid_result_literal]
  >- (Cases_on `kind = ExternalCall` >>
      simp[abort_result_literal, invalid_result_literal] >>
      simp (Abbr `prepared` :: map transport_simps external_call_base_rules)) >>
  split_source_selector >> gs[invalid_result_literal] >>
  drule_all source_selector_same_caller >> strip_tac >> gs[] >>
  rename1 `select_source_call _ _ _ _ _ _ prepared.world (SOME _) _ = INL (answer,SOME _,_)` >>
  `prepared.frame = st.frame` by simp (Abbr `prepared` :: map transport_simps external_call_base_rules) >>
  qabbrev_tac `sent = prepared with <|return_data := SOME answer.call_return;
      call_outcomes := SOME rest; call_trace := site::st.call_trace|>` >>
  `sent.frame = st.frame ∧ sent.call_outcomes = SOME rest ∧
    sent.call_trace = site::st.call_trace` by simp[Abbr `sent`] >>
  `prepared with <|return_data := SOME answer.call_return;
      call_outcomes := NONE; call_trace := []|> = erase_source_calls sent` by simp[Abbr `sent`] >>
  qabbrev_tac `return_abis = abi_types env (LENGTH env.type_declarations) (MAP external_abi_type rets)` >>
  qabbrev_tac `dynamic = EXISTS is_dynamic return_abis` >>
  Cases_on `dynamic` >> gs[] >>
  pure_rewrite_tac (map (transport_simps o C SPEC external_output_transport) [T,F]) >>
  simp[] >>
  strip_tac >>
  pure_rewrite_tac (map (transport_simps o C SPEC external_output_transport) [T,F]) >>
  simp[]
QED

Triviality call_create_replays:
  source_replays (λst. call_create catching env x ty code params value salt args st gas)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> rpt gen_tac >> disch_tac >>
  pure_once_rewrite_tac[call_create_def] >>
  replay_operand_normalize >>
  high_operand_step >> high_operand_step >> high_operand_step >> high_operand_step >>
  qmatch_goalsub_abbrev_tac `option_CASE salt_arg
    (abrupt_result (InvalidCompletion "bad creation operands") st gas) _` >>
  Cases_on `salt_arg` >> simp[invalid_result_literal] >>
  gvs (transport_basics @ map transport_simps external_call_base_rules) >>
  qabbrev_tac `p = FST (memory_load 64 st)` >>
  qabbrev_tac `st0 = SND (memory_load 64 st)` >>
  rename1 `eval_atoms st.scopes args = SOME argv` >>
  `source_stable st st0` by simp[Abbr `st0`, transport_simps memory_state_transport] >>
  qmatch_goalsub_abbrev_tac `if too_large then abrupt_result (PanicCompletion 65) st gas else _` >>
  Cases_on `too_large` >>
  gs (map transport_simps external_call_base_rules) >>
  reverse (Cases_on `FST (encoded_runtime_values env st0 params argv)`) >>
  gs (map transport_simps external_call_base_rules)
  >- (rename1 `_ = INR failed` >> PairCases_on `failed` >>
      rename1 `_ = INR (completion,writes)` >>
      Cases_on `abi_read_failure completion` >> gvs (map transport_simps external_call_base_rules)) >>
  Cases_on `st.frame.static_context` >>
  gs (abort_result_literal :: map transport_simps external_call_base_rules) >>
  transport_case_until (fn tm => same_const (fst (strip_comb tm)) ``select_source_create``) true >>
  gs[invalid_result_literal]
  >- (drule_then strip_assume_tac solidityEVMBoundaryPropsTheory.select_source_create_replay >>
      qmatch_asmsub_abbrev_tac `select_source_create _ _ _ _ _ prepared.world (SOME _) _` >>
      `prepared.frame = st.frame` by
        simp (Abbr `prepared` :: map transport_simps external_call_base_rules) >>
      rename1 `select_source_create _ _ _ _ _ _ (SOME _) _ = INL (created_addr,_,_,_,_)` >>
      Cases_on `created_addr` >> Cases_on `catching` >>
      gvs (map transport_simps external_call_base_rules) >>
      simp[normal_result_def, abrupt_result_def, define_binding_def, completion_memory_def,
           forward_revert_def, solidityMemoryTheory.memory_load_def, solidityMemoryTheory.memory_read_def] >>
      simp[solidityMemoryTheory.memory_write_def, solidityMemoryTheory.memory_touch_def]) >>
  IF_CASES_TAC >> gvs (invalid_result_literal :: map transport_simps external_call_base_rules)
QED

(* A later result can justify replay of an earlier one: every observation
   in the earlier history is retained in the later history. *)
Triviality source_replay_chain:
  source_result_replays st before before' ∧
  source_result_replays before.state after after' ∧
  (∀why. before.completion = InvalidCompletion why ⇒
         after.completion = InvalidCompletion why) ∧
  (before' = erase_source_result_calls before ⇒ final = after') ⇒
  source_result_replays st after final
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> strip_tac >>
  gvs[listTheory.EVERY_APPEND] >> rpt strip_tac >> metis_tac[]
QED

Triviality source_replay_wrap:
  source_result_replays st r r' ∧
  source_stable r.state out.state ∧
  (∀why. r.completion = InvalidCompletion why ⇒ out.completion = InvalidCompletion why) ∧
  (r' = erase_source_result_calls r ⇒ out' = erase_source_result_calls out) ⇒
  source_result_replays st out out'
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> strip_tac >> gvs[] >> metis_tac[]
QED

Triviality source_replay_postprocess:
  source_result_replays st r concrete ⇒
  source_result_replays st (pop_result r) (pop_result concrete) ∧
  source_result_replays st (bind_call_result x ty r) (bind_call_result x ty concrete) ∧
  source_result_replays st (call_finish p st r) (call_finish p (erase_source_calls st) concrete)
Proof
  disch_then (strip_assume_tac o CONV_RULE (DEPTH_CONV BETA_CONV)) >>
  conj_tac >-
   (irule source_replay_wrap >> qexistsl [`r`,`concrete`] >>
    gvs[pop_result_def]) >>
  conj_tac >-
   (irule source_replay_wrap >> qexistsl [`r`,`concrete`] >>
    Cases_on `r.completion` >>
    gvs[bind_call_result_def, transport_simps source_result_base_transport]) >>
  irule source_replay_wrap >> qexistsl [`r`,`concrete`] >>
  Cases_on `r.completion` >>
  gvs[call_finish_def, restore_caller_def, procedure_completion_def,
      transport_simps source_result_base_transport, abrupt_result_def, completion_memory_def] >>
  gvs[solidityMemoryTheory.memory_write_def, solidityMemoryTheory.memory_touch_def] >>
  Cases_on `read_returns r.state.scopes p.return_bindings` >> gvs[]
QED

Triviality branch_of_erase_calls[simp]:
  branch_of (erase_source_calls st) test = branch_of st test
Proof
  simp[branch_of_def]
QED

Triviality source_block_next_replay:
  source_result_replays st r concrete ∧
  (∀rest. r.completion = NormalCompletion ∧ r.state.call_outcomes = SOME rest ⇒
     source_result_replays r.state
       (eval_block n env ss r.state r.unused_gas_evidence)
       (eval_block n env ss (erase_source_calls r.state) r.unused_gas_evidence)) ⇒
  source_result_replays st (block_next n env ss r) (block_next n env ss concrete)
Proof
  Cases_on `r.completion = NormalCompletion` >> strip_tac
  >- (qpat_assum `r.completion = NormalCompletion` (fn th =>
        pure_rewrite_tac[block_next_def, th, REFL_CLAUSE, COND_CLAUSES]) >>
      irule source_replay_chain >>
      qexistsl [`eval_block n env ss (erase_source_calls r.state) r.unused_gas_evidence`,
                `r`,`concrete`] >>
      simp[] >>
      qpat_x_assum `∀rest. _` (qspec_then `rest` mp_tac) >> simp[]) >>
  irule source_replay_wrap >> qexistsl [`r`,`concrete`] >> simp[block_next_def]
QED

Triviality source_loop_body_replay:
  source_result_replays st r concrete ∧
  (∀rest. loop_after_body r.completion = LoopNext ∧ n ≠ 0 ∧
     r.state.call_outcomes = SOME rest ⇒
     source_result_replays r.state
       (eval_loop (n - 1) env prelude c bd r.state r.unused_gas_evidence)
       (eval_loop (n - 1) env prelude c bd (erase_source_calls r.state)
          r.unused_gas_evidence)) ⇒
  source_result_replays st (loop_body n env prelude c bd r)
    (loop_body n env prelude c bd concrete)
Proof
  Cases_on `loop_after_body r.completion` >> strip_tac
  >- (irule source_replay_wrap >> qexistsl [`r`,`concrete`] >>
      simp[loop_body_def] >> Cases_on `r.completion` >> gs[loop_after_body_def])
  >- (Cases_on `n = 0`
      >- (irule source_replay_wrap >> qexistsl [`r`,`concrete`] >>
          simp[loop_body_def] >> Cases_on `r.completion` >> gs[loop_after_body_def]) >>
      qpat_assum `loop_after_body r.completion = LoopNext` (fn th =>
        pure_rewrite_tac[loop_body_def, th, fetch "solidityEvaluator" "loop_step_case_def"]) >>
      pure_asm_rewrite_tac[COND_CLAUSES] >>
      irule source_replay_chain >>
      qexistsl [`eval_loop (n - 1) env prelude c bd (erase_source_calls r.state)
                  r.unused_gas_evidence`, `r`,`concrete`] >>
      simp[fetch "solidityEvaluator" "loop_step_case_def"] >>
      Cases_on `r.completion` >> gs[loop_after_body_def]) >>
  irule source_replay_wrap >> qexistsl [`r`,`concrete`] >> simp[loop_body_def]
QED

Triviality source_loop_prelude_replay:
  source_result_replays st r concrete ∧
  (∀rest. r.completion = NormalCompletion ∧ branch_of r.state c = SOME T ∧
     r.state.call_outcomes = SOME rest ⇒
     source_result_replays r.state
       (loop_body n env prelude c bd
         (pop_result (eval_block n env bd r.state r.unused_gas_evidence)))
       (loop_body n env prelude c bd
         (pop_result (eval_block n env bd (erase_source_calls r.state) r.unused_gas_evidence)))) ⇒
  source_result_replays st (loop_prelude n env prelude c bd r)
    (loop_prelude n env prelude c bd concrete)
Proof
  Cases_on `r.completion = NormalCompletion` >> strip_tac
  >- (Cases_on `branch_of r.state c`
      >- (irule source_replay_wrap >> qexistsl [`r`,`concrete`] >>
          simp[loop_prelude_def,pop_result_def]) >>
      rename1 `branch_of r.state c = SOME pick` >> Cases_on `pick`
      >- (pure_asm_rewrite_tac[loop_prelude_def, REFL_CLAUSE, boolTheory.NOT_CLAUSES,
                              COND_CLAUSES, optionTheory.option_case_def] >>
          CONV_TAC (DEPTH_CONV BETA_CONV) >>
          pure_rewrite_tac[boolTheory.NOT_CLAUSES,COND_CLAUSES] >>
          irule source_replay_chain >>
          qexistsl [`loop_body n env prelude c bd
                      (pop_result (eval_block n env bd (erase_source_calls r.state) r.unused_gas_evidence))`,
                    `r`,`concrete`] >> simp[]) >>
      irule source_replay_wrap >> qexistsl [`r`,`concrete`] >> simp[loop_prelude_def,pop_result_def]) >>
  irule source_replay_wrap >> qexistsl [`r`,`concrete`] >> simp[loop_prelude_def,pop_result_def]
QED

Triviality source_scope_call_erase:
  push_scope (erase_source_calls st) = erase_source_calls (push_scope st) ∧
  enter_procedure (erase_source_calls st) scope = erase_source_calls (enter_procedure st scope)
Proof
  simp[push_scope_def,enter_procedure_def,solidityStateTheory.source_state_fupdcanon]
QED

fun intro_source_replay_binders (g as (_, goal)) =
  if boolSyntax.is_forall goal then (gen_tac >> intro_source_replay_binders) g
  else if boolSyntax.is_imp goal then (disch_tac >> intro_source_replay_binders) g
  else all_tac g;

Triviality eval_source_control_replay:
  (∀n env stmt gas. source_replays (λst. simple_stmt n env stmt st gas)) ∧
  (∀n env code refs gas. source_replays (λst. eval_assembly n env code refs st gas)) ⇒
  (∀n env ss st gas tape. st.call_outcomes = SOME tape ⇒
    source_result_replays st (eval_block n env ss st gas)
      (eval_block n env ss (erase_source_calls st) gas)) ∧
  (∀n env stmt st gas tape. st.call_outcomes = SOME tape ⇒
    source_result_replays st (eval_stmt n env stmt st gas)
      (eval_stmt n env stmt (erase_source_calls st) gas)) ∧
  (∀n env prelude c bd st gas tape. st.call_outcomes = SOME tape ⇒
    source_result_replays st (eval_loop n env prelude c bd st gas)
      (eval_loop n env prelude c bd (erase_source_calls st) gas)) ∧
  (∀n env fid args st gas tape. st.call_outcomes = SOME tape ⇒
    source_result_replays st (invoke_source n env fid args st gas)
      (invoke_source n env fid args (erase_source_calls st) gas))
Proof
  strip_tac >> rule_assum_tac (CONV_RULE (DEPTH_CONV BETA_CONV)) >>
  ho_match_mp_tac eval_block_ind >>
  rpt conj_tac >> intro_source_replay_binders >>
  pure_once_rewrite_tac[eval_block_def] >>
  pure_rewrite_tac[LET_THM] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  pure_rewrite_tac[GSYM block_next_def, GSYM loop_body_def, GSYM loop_prelude_def, GSYM call_finish_def]
  >- simp[transport_simps source_result_base_transport]
  >>~- ([`source_result_replays _ (simple_stmt _ _ _ _ _) _ (* g *)`], first_assum irule >> metis_tac[])
  >>~- ([`source_result_replays _ (eval_assembly _ _ _ _ _ _) _ (* g *)`], first_assum irule >> metis_tac[])
  >>~- ([`source_result_replays _ (block_next _ _ _ _) _ (* g *)`],
       irule source_block_next_replay >>
       qpat_x_assum `(∀r. _) ∧ (∀t. _)` (strip_assume_tac o CONV_RULE (DEPTH_CONV BETA_CONV)) >>
       fs[] >> metis_tac[])
  >- (Cases_on `eval_atoms st.scopes atoms` >>
      pure_asm_rewrite_tac [optionTheory.option_case_def, solidityStateTheory.source_state_accfupds] >>
      pure_asm_rewrite_tac [optionTheory.option_case_def] >- simp[invalid_result_literal] >>
      CONV_TAC (DEPTH_CONV BETA_CONV) >>
      irule (DISCH_ALL (CONJUNCT1 (CONJUNCT2 (UNDISCH source_replay_postprocess)))) >>
      qpat_x_assum `∀args. _` mp_tac >> simp[] >> metis_tac[])
  >- (pure_rewrite_tac[solidityStateTheory.source_state_accfupds] >>
      replay_operand_normalize >>
      high_operand_step >> high_operand_step >> high_operand_step >>
      high_operand_step >> high_operand_step >>
      simp[transport_simps source_result_base_transport] >>
      qmatch_goalsub_abbrev_tac `if guard then abrupt_result (PanicCompletion _) st gas else _` >>
      Cases_on `guard` >> simp[transport_simps source_result_base_transport] >>
      rename1 `eval_atom st.scopes g = SOME (ScalarValue (InternalFunctionValue (INL target_id)))` >>
      `st.immutables = NONE ⇒ MEM target_id env.creation_function_ids` by gvs[markerTheory.Abbrev_def] >>
      qpat_x_assum `∀a b c d e f g. _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
      rename1 `eval_atoms st.scopes atoms = SOME argv` >>
      `source_result_replays st (invoke_source n env target_id argv st gas)
        (invoke_source n env target_id argv (erase_source_calls st) gas)` suffices_by
        (disch_then (mp_tac o CONJUNCT1 o CONJUNCT2 o MATCH_MP source_replay_postprocess) >> simp[]) >>
      qpat_x_assum `(_ ⇒ _) ⇒ _` mp_tac >> simp[])
  >- (pure_rewrite_tac[branch_of_erase_calls, transport_simps source_result_base_transport] >>
      Cases_on `branch_of st c` >>
      pure_asm_rewrite_tac[optionTheory.option_case_def] >- simp[invalid_result_literal] >>
      rename1 `branch_of st c = SOME pick` >> Cases_on `pick` >>
      replay_operand_normalize >>
      qpat_x_assum `(∀v. _) ∧ (∀v. _)` mp_tac >>
      simp[push_scope_def, pop_result_def])
  >- (first_assum irule >> metis_tac[])
  >- (pure_rewrite_tac[source_scope_call_erase] >> irule source_loop_prelude_replay >>
      qpat_x_assum `(∀a b c. _) ∧ _` (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
      conj_tac
      >- (gen_tac >> disch_then strip_assume_tac >> irule source_loop_body_replay >>
          conj_tac
          >- (gen_tac >> disch_then strip_assume_tac >>
              qpat_x_assum `_ ∧ _ ∧ _ ∧ _ ⇒ ∀t. _` mp_tac >> simp[]) >>
          qpat_x_assum `_ ∧ _ ⇒ ∀t. _ ⇒ (eval_block _ _ _ _ _).state.frame = _ ∧ _` mp_tac >>
          simp[pop_result_def]) >>
      qpat_x_assum `∀t. (push_scope st).call_outcomes = SOME t ⇒ _` (qspec_then `tape` mp_tac) >>
      simp[push_scope_def] >> metis_tac[])
  >- (Cases_on `n = 0` >> pure_asm_rewrite_tac[COND_CLAUSES] >-
      simp[transport_simps source_result_base_transport] >>
      Cases_on `lookup_procedure env fid` >>
      pure_asm_rewrite_tac[optionTheory.option_case_def] >- simp[invalid_result_literal] >>
      rename1 `lookup_procedure env fid = SOME proc` >>
      Cases_on `entry_scope env proc args` >>
      pure_asm_rewrite_tac[optionTheory.option_case_def] >- simp[invalid_result_literal] >>
      CONV_TAC (DEPTH_CONV BETA_CONV) >>
      pure_asm_rewrite_tac[optionTheory.option_case_def, source_scope_call_erase] >>
      CONV_TAC (DEPTH_CONV BETA_CONV) >>
      irule (DISCH_ALL (CONJUNCT2 (CONJUNCT2 (UNDISCH source_replay_postprocess)))) >>
      rename1 `entry_scope env proc args = SOME scope` >>
      qpat_x_assum `∀p scope. _` (qspecl_then [`proc`,`scope`] mp_tac) >>
      simp[enter_procedure_def] >> metis_tac[])
QED

Triviality source_operation_base_transport:
  source_sum_pair_transport (λst. outcome_result st r) ∧
  source_sum_pair_transport (navigate_result env ref value) ∧
  source_plain_transport (key_preimage_write bs slot) ∧
  source_sum_pair_transport (λst. eval_precompile st name addr touch pack input)
Proof
  rpt conj_tac >>
  transport_start [outcome_result_def,navigate_result_def,key_preimage_write_def,
      eval_precompile_def,memory_base_transport,memory_state_transport] >>
  transport_step [memory_base_transport,memory_state_transport] >>
  transport_step [memory_base_transport,memory_state_transport] >>
  fs[solidityMemoryTheory.memory_write_def, solidityMemoryTheory.memory_touch_def] >>
  IF_CASES_TAC >> gvs[]
QED

Triviality source_precompile_stable:
  source_stable outer st ⇒
  sum_CASE (eval_precompile st name addr touch pack input)
    ((λout. source_stable outer out) ∘ SND) (K T)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> strip_tac >>
  mp_tac (transport_simps (List.last (CONJUNCTS source_operation_base_transport))) >>
  pure_rewrite_tac[transport_sum_cases] >>
  simp[] >> disch_then (qspec_then `st` mp_tac) >> simp[]
QED

val builtin_transport_step = transport_step
  [packed_call_data_transport, source_operation_base_transport,
   memory_base_transport, memory_state_transport, byte_allocation_transport,
   byte_contents_transport, solidityCoreTheory.operand_cases_constant];

Triviality source_eval_builtin_transport:
  source_sum_pair_transport (λst. eval_builtin st b vs)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> rpt gen_tac >>
  Cases_on `b` >>
  pure_once_rewrite_tac[eval_builtin_def] >>
  GEN_REWRITE_TAC (fn rw => TOP_DEPTH_CONV (FIRST_CONV [BETA_CONV,rw]))
    Rewrite.empty_rewrites [solidityStateTheory.source_state_accfupds,LET_THM,pairTheory.UNCURRY,
      pairTheory.pair_CASE_UNCURRY,combinTheory.C_DEF,pairTheory.FST,pairTheory.SND,
      TypeBase.case_def_of ``:builtin_op``] >>
  pure_rewrite_tac[solidityCoreTheory.operand_cases_constant,combinTheory.K_THM,combinTheory.I_THM] >>
  simp[] >>
  builtin_transport_step >> builtin_transport_step >> builtin_transport_step >>
  builtin_transport_step >> builtin_transport_step >> builtin_transport_step >>
  builtin_transport_step >> builtin_transport_step >> builtin_transport_step >>
  builtin_transport_step >> builtin_transport_step >> builtin_transport_step >>
  builtin_transport_step >> builtin_transport_step >>
  irule source_precompile_stable >>
  simp[transport_simps memory_base_transport,transport_simps memory_state_transport]
QED

Triviality source_read_result_transport:
  source_pair_transport f ⇒ source_sum_pair_transport (λst. read_result (f st))
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> strip_tac >> rpt gen_tac >>
  simp[solidityMemoryTheory.read_result_def,pairTheory.pair_CASE_UNCURRY,
    combinTheory.C_DEF,combinTheory.I_THM,combinTheory.o_THM,pairTheory.PAIR_MAP] >>
  Cases_on `f st` >> rename1 `f st = (answer,out)` >>
  `source_stable st out` by (first_x_assum (qspecl_then [`st`,`tape`,`hist`] mp_tac) >> simp[]) >>
  Cases_on `answer` >>
  fs[solidityMemoryTheory.read_result_def,solidityMemoryTheory.band_fail_def,
     pairTheory.pair_CASE_UNCURRY,combinTheory.C_DEF,combinTheory.I_THM,combinTheory.o_THM,pairTheory.PAIR_MAP]
QED

Triviality source_read_word_transport:
  source_sum_pair_transport (λst. read_result (read_memory_word env ty p st))
Proof
  irule source_read_result_transport >> simp[transport_simps memory_word_transport]
QED

Triviality source_read_word_post_transport:
  read_result (FST (read_memory_word env ty p st),
               set_source_calls tape hist (SND (read_memory_word env ty p st))) =
  SUM_MAP (I ## set_source_calls tape hist) I (read_result (read_memory_word env ty p st))
Proof
  mp_tac (transport_simps source_read_word_transport) >>
  simp[transport_simps memory_word_transport,pairTheory.PAIR_MAP]
QED

Triviality source_read_word_stable:
  read_result (read_memory_word env ty p st) = INL value ⇒
  source_stable st (SND value)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  mp_tac (transport_simps source_read_word_transport) >>
  pure_rewrite_tac[transport_sum_cases] >> simp[] >>
  disch_then (qspec_then `st` mp_tac) >> simp[]
QED

val operation_read_rules = [source_operation_base_transport,source_read_word_transport,
  memory_index_transport,memory_index_base_transport,byte_contents_transport,
  memory_state_transport,memory_word_transport,solidityCoreTheory.operand_cases_constant];
val operation_transport_step = transport_step_with (K false)
  [TransportEqGuard,TransportCase,TransportIf] operation_read_rules;

Triviality source_eval_operation_transport:
  source_sum_pair_transport (λst. eval_operation env st opn)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> rpt gen_tac >>
  Cases_on `opn` >> pure_once_rewrite_tac[eval_operation_def] >>
  GEN_REWRITE_TAC (fn rw => TOP_DEPTH_CONV (FIRST_CONV [BETA_CONV,rw]))
    Rewrite.empty_rewrites [TypeBase.case_def_of ``:core_operation``] >>
  transport_start operation_read_rules >>
  operation_transport_step >> operation_transport_step >>
  operation_transport_step >> operation_transport_step >>
  operation_transport_step >> operation_transport_step >>
  operation_transport_step >> operation_transport_step >>
  operation_transport_step >> operation_transport_step >>
  operation_transport_step >> operation_transport_step >>
  operation_transport_step >> operation_transport_step THEN_LT
  Q.SELECT_GOALS_LT_THEN [`if _ then _ else _ (* sg *)`]
    (qmatch_goalsub_abbrev_tac `if guard then _ else _` >>
     Cases_on `guard` >> gvs[markerTheory.Abbrev_def] >>
     fs (map transport_simps operation_read_rules)) >>
  simp[source_read_word_post_transport] >>
  pure_rewrite_tac[transport_sum_cases] >>
  simp[combinTheory.K_THM,combinTheory.o_THM] >>
  intro_source_replay_binders >>
  fs[outcome_result_def,navigate_result_def,solidityMemoryTheory.read_result_def,
     pairTheory.pair_CASE_UNCURRY,combinTheory.C_DEF,CaseEqs["value_outcome","sum"]] >>
  gvs (map transport_simps (memory_base_transport :: operation_read_rules)) >>
  drule source_read_word_stable >> simp[]
QED

val storage_to_memory_rules = [memory_word_transport,memory_state_transport,memory_base_transport,
  finalize_allocation_transport,memory_allocation_base_transport];
val storage_to_memory_step = transport_case_then_if storage_to_memory_rules;

Triviality materialize_storage_transport:
  (∀env fuel accounts addr slot ty.
    source_both_pair_transport (materialize_storage env fuel accounts addr slot ty)) ∧
  (∀env fuel accounts addr data element i n p.
    source_left_state_transport (materialize_storage_elements env fuel accounts addr data element i n p)) ∧
  (∀env fuel accounts addr slot layout fields p.
    source_left_state_transport (materialize_storage_fields env fuel accounts addr slot layout fields p))
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  ho_match_mp_tac solidityABITheory.materialize_storage_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt disch_tac >>
  once_rewrite_tac[solidityABITheory.materialize_storage_def] >>
  transport_start storage_to_memory_rules >>
  storage_to_memory_step >> storage_to_memory_step >> storage_to_memory_step >>
  storage_to_memory_step >> storage_to_memory_step >> storage_to_memory_step >>
  storage_to_memory_step >> storage_to_memory_step >> storage_to_memory_step >>
  pure_rewrite_tac[transport_sum_cases] >>
  simp[combinTheory.o_THM] >> metis_tac[]
QED

Triviality copy_to_memory_transport:
  source_both_pair_transport (copy_to_memory env fuel v)
Proof
  transport_start [copy_to_memory_def,materialize_storage_transport,materialize_value_transport,memory_state_transport] >>
  transport_step [materialize_storage_transport,materialize_value_transport,memory_state_transport] >>
  transport_step [materialize_storage_transport,materialize_value_transport,memory_state_transport] >>
  transport_step [materialize_storage_transport,materialize_value_transport,memory_state_transport] >>
  transport_step [materialize_storage_transport,materialize_value_transport,memory_state_transport] >>
  transport_step [materialize_storage_transport,materialize_value_transport,memory_state_transport] >>
  transport_step [materialize_storage_transport,materialize_value_transport,memory_state_transport]
QED

Triviality storage_copy_inputs_transport:
  source_pair_transport (source_length ty v) ∧
  source_pair_transport (source_part env ty v i) ∧
  source_pair_transport (store_storage_word static env addr slot off ty x) ∧
  source_slot_word env ty v i (set_source_calls tape hist st) = source_slot_word env ty v i st
Proof
  rpt conj_tac
  >- (Cases_on `v` >>
      transport_start [solidityABITheory.source_length_def,memory_index_base_transport] >>
      storage_to_memory_step >> storage_to_memory_step >> storage_to_memory_step >>
      simp[transport_simps memory_index_base_transport])
  >- (Cases_on `v` >>
      transport_start [solidityABITheory.source_part_def,memory_word_transport] >>
      storage_to_memory_step >> storage_to_memory_step >> storage_to_memory_step >>
      storage_to_memory_step >> storage_to_memory_step >> storage_to_memory_step >>
      storage_to_memory_step >> storage_to_memory_step >> storage_to_memory_step)
  >- transport_tac [solidityABITheory.store_storage_word_def] >>
  simp[solidityABITheory.source_slot_word_def]
QED

val copy_bytes_rules = [storage_copy_inputs_transport, memory_state_transport,
  memory_base_transport,memory_word_transport,byte_contents_transport];
val copy_bytes_step = transport_case_then_if copy_bytes_rules;

Triviality copy_bytes_to_storage_transport:
  source_pair_transport (copy_bytes_to_storage addr slot v from_calldata static)
Proof
  Cases_on `v` >> transport_start (solidityMemoryTheory.copy_bytes_to_storage_def :: copy_bytes_rules) >>
  copy_bytes_step >> copy_bytes_step >> copy_bytes_step >>
  copy_bytes_step >> copy_bytes_step >> copy_bytes_step >>
  copy_bytes_step >> copy_bytes_step >> copy_bytes_step
QED

Triviality copy_byte_contents_mode_transport:
  source_pair_transport (copy_byte_contents_mode static v dst)
Proof
  Cases_on `dst` >> Cases_on `v` >> transport_start
    (solidityMemoryTheory.copy_byte_contents_mode_def :: copy_bytes_to_storage_transport :: copy_bytes_rules) >>
  rpt (CHANGED_TAC (transport_case_then_if
    (copy_bytes_to_storage_transport :: copy_bytes_rules))) >>
  qmatch_goalsub_abbrev_tac `if same then _ else _` >> Cases_on `same` >>
  gvs[markerTheory.Abbrev_def] >>
  copy_bytes_step >>
  rename1 `if IS_SOME (long_bytes_scratch st.world.accounts src_addr src_slot) then _ else _` >>
  Cases_on `IS_SOME (long_bytes_scratch st.world.accounts src_addr src_slot)` >>
  simp[solidityMemoryTheory.scratch_write_def, transport_simps memory_state_transport]
  >- simp[solidityMemoryTheory.memory_store_def, solidityMemoryTheory.memory_write_def,
          solidityMemoryTheory.memory_touch_def] >>
  rename1 `long_bytes_scratch st.world.accounts dst_addr dst_slot` >>
  Cases_on `long_bytes_scratch st.world.accounts dst_addr dst_slot` >>
  simp[solidityMemoryTheory.scratch_write_def,solidityMemoryTheory.memory_store_def,
       solidityMemoryTheory.memory_write_def,solidityMemoryTheory.memory_touch_def] >>
  gvs[] >> IF_CASES_TAC >> simp[]
QED

Triviality copy_byte_contents_transport:
  source_pair_transport (copy_byte_contents v dst)
Proof
  transport_tac [solidityMemoryTheory.copy_byte_contents_def, copy_byte_contents_mode_transport]
QED

val storage_pair_cases = GEN_REWRITE_TAC
  (fn rw => TOP_DEPTH_CONV (FIRST_CONV [BETA_CONV,rw])) Rewrite.empty_rewrites
  [pairTheory.pair_case_def,optionTheory.option_case_def,pairTheory.FST,pairTheory.SND];

Triviality set_source_calls_world:
  set_source_calls tape hist (st with world := w) =
  st with <|world := w; call_outcomes := tape; call_trace := hist|>
Proof
  simp[]
QED

Triviality store_scalar_elements_transport:
  ∀static env addr data src dst v cache word i n.
    source_pair_transport (store_scalar_elements static env addr data src dst v cache word i n)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  qid_spec_tac `n` >> completeInduct_on `n` >> rpt gen_tac >>
  once_rewrite_tac[solidityABITheory.store_scalar_elements_def] >>
  Cases_on `n = 0` >> pure_asm_rewrite_tac[COND_CLAUSES] >- simp transport_basics >>
  `n - 1 < n` by decide_tac >>
  qpat_x_assum `∀m. m < n ⇒ _` (qspec_then `n - 1` mp_tac) >>
  simp_tac bool_ss [] >> disch_tac >>
  Cases_on `storage_element_location env data dst i` >> storage_pair_cases
  >- simp transport_basics >>
  Cases_on `storage_element_location env data dst (i + 1)` >> storage_pair_cases
  >- (qpat_x_assum `storage_element_location env data dst i = SOME _`
       (fn th => PairCases_on `^(rand (rand (concl th)))`) >>
      storage_pair_cases >> simp transport_basics) >>
  qpat_assum `storage_element_location env data dst i = SOME _`
    (fn th => PairCases_on `^(rand (rand (concl th)))`) >>
  qpat_assum `storage_element_location env data dst (i + 1) = SOME _`
    (fn th => PairCases_on `^(rand (rand (concl th)))`) >>
  storage_pair_cases >>
  Cases_on `storage_element_location env 0w src i` >> storage_pair_cases
  >- simp transport_basics >>
  Cases_on `storage_element_location env 0w src (i + 1)` >> storage_pair_cases
  >- (qpat_assum `storage_element_location env 0w src i = SOME _`
       (fn th => PairCases_on `^(rand (rand (concl th)))`) >>
      storage_pair_cases >> simp transport_basics) >>
  qpat_assum `storage_element_location env 0w src i = SOME _`
    (fn th => PairCases_on `^(rand (rand (concl th)))`) >>
  qpat_assum `storage_element_location env 0w src (i + 1) = SOME _`
    (fn th => PairCases_on `^(rand (rand (concl th)))`) >>
  storage_pair_cases >>
  transport_start copy_bytes_rules >>
  copy_bytes_step >> copy_bytes_step >> copy_bytes_step >>
  copy_bytes_step >> copy_bytes_step >> copy_bytes_step >>
  copy_bytes_step >> copy_bytes_step >> copy_bytes_step >>
  copy_bytes_step >> copy_bytes_step >> copy_bytes_step >>
  simp_tac bool_ss [Once pairTheory.PAIR_FST_SND_EQ, pairTheory.FST, pairTheory.SND] >>
  pure_once_rewrite_tac[GSYM set_source_calls_world] >>
  qpat_assum `∀static env addr data src dst v cache word i st tape hist. _` (fn th =>
    simp_tac bool_ss [th])
QED

val store_storage_rules = [store_scalar_elements_transport,copy_byte_contents_transport,
  memory_allocation_transport] @ copy_bytes_rules;
val store_storage_step = transport_case_then_if store_storage_rules;
val storage_type_cases = GEN_REWRITE_TAC
  (fn rw => TOP_DEPTH_CONV (FIRST_CONV [BETA_CONV,rw])) Rewrite.empty_rewrites
  [pairTheory.pair_case_def,solidityASTTheory.sol_type_case_def];

Triviality store_storage_value_transport:
  (∀static env fuel addr slot layout src dst v.
    source_pair_transport (store_storage_value static env fuel addr slot layout src dst v)) ∧
  (∀static env fuel addr data layout src dst v i n.
    source_pair_transport (store_storage_elements static env fuel addr data layout src dst v i n)) ∧
  (∀static env fuel addr slot layout field_layout fields v j.
    source_pair_transport (store_storage_fields static env fuel addr slot layout field_layout fields v j))
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  ho_match_mp_tac solidityABITheory.store_storage_value_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt disch_tac >>
  pure_once_rewrite_tac[solidityABITheory.store_storage_value_def]
  >- suspend "value"
  >- suspend "elements"
  >- simp transport_basics
  >> suspend "fields"
QED

Resume store_storage_value_transport[value]:
  Cases_on `same_storage v addr slot` >> pure_asm_rewrite_tac[COND_CLAUSES]
  >- simp transport_basics >>
  qmatch_goalsub_abbrev_tac `if bad then (INR (InvalidCompletion "bad copy source"),_) else _` >>
  Cases_on `bad` >> pure_asm_rewrite_tac[COND_CLAUSES]
  >- simp transport_basics >>
  Cases_on `byte_sequence_type dst` >> pure_asm_rewrite_tac[COND_CLAUSES]
  >- simp[transport_simps copy_byte_contents_mode_transport] >>
  Cases_on `src` >> storage_type_cases >>
  simp_tac bool_ss (pairTheory.SND :: transport_basics) THEN_LT
  Q.SELECT_GOALS_LT_THEN [`sol_type_CASE _ (* sg *)`]
    (qmatch_goalsub_rename_tac `sol_type_CASE dst` >> Cases_on `dst` >> storage_type_cases) >>
  simp_tac bool_ss (pairTheory.SND :: transport_basics) >>
  rule_assum_tac (REWRITE_RULE [markerTheory.Abbrev_def]) >>
  rpt gen_tac THEN_LT
  Q.SELECT_GOALS_LT_THEN [`lookup_struct _ _ (* sg *)`]
    (qmatch_goalsub_rename_tac `lookup_struct env sid` >>
     Cases_on `lookup_struct env sid` >> storage_pair_cases >>
     Cases_on `lookup_struct_layout env sid` >> storage_pair_cases >>
     Cases_on `fuel = 0` >> pure_asm_rewrite_tac[COND_CLAUSES]) >>
  asm_simp_tac (srw_ss()) (transport_basics @ map transport_simps store_storage_rules) >>
  qmatch_goalsub_abbrev_tac `sum_CASE (FST len_result) _ _` >>
  `source_stable st (SND len_result)` by
    simp[Abbr `len_result`,transport_simps storage_copy_inputs_transport] >>
  Cases_on `len_result` >>
  rename1 `Abbrev ((status,st1) = _)` >>
  Cases_on `status` >> gvs[markerTheory.Abbrev_def,combinTheory.I_THM] >>
  qmatch_goalsub_abbrev_tac `if capacity then _ else _` >>
  Cases_on `capacity` >> pure_asm_rewrite_tac[COND_CLAUSES]
  >- simp[] >>
  rule_assum_tac (REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qmatch_goalsub_abbrev_tac
     `shrink_storage_array_checked _ _ _ _ _ (SND ary) _ (FST ary) _` >>
  Cases_on `ary` >> gvs[markerTheory.Abbrev_def] >>
  IF_CASES_TAC >> gvs[combinTheory.I_THM] >>
  qmatch_goalsub_abbrev_tac `sum_CASE shrunk _ _` >>
  Cases_on `shrunk` >> gvs[markerTheory.Abbrev_def]
  >- (qmatch_goalsub_rename_tac `FST (payload : (address -> account_state) # bytes32 option)` >>
      PairCases_on `payload` >> gvs[] >>
      IF_CASES_TAC >> gvs[combinTheory.I_THM] >>
      pure_once_rewrite_tac [GSYM set_source_calls_world] >>
      simp_tac bool_ss [transport_simps memory_word_transport] >>
      simp_tac bool_ss [transport_simps storage_copy_inputs_transport] >>
      asm_simp_tac bool_ss [transport_simps store_scalar_elements_transport,pairTheory.PAIR_MAP,
        combinTheory.I_THM] >>
      gvs[transport_simps memory_word_transport,transport_simps store_scalar_elements_transport]) >>
  rename1 `INR failure = _` >> PairCases_on `failure` >>
  pure_once_rewrite_tac[GSYM set_source_calls_world] >>
  simp[transport_simps memory_word_transport]
QED

Resume store_storage_value_transport[elements]:
  transport_start store_storage_rules >>
  store_storage_step >> store_storage_step >> store_storage_step >>
  store_storage_step >> store_storage_step >> store_storage_step >>
  simp_tac bool_ss [Once pairTheory.PAIR_FST_SND_EQ,pairTheory.FST,pairTheory.SND] >>
  asm_simp_tac bool_ss []
QED

Resume store_storage_value_transport[fields]:
  transport_start store_storage_rules >>
  qmatch_goalsub_abbrev_tac `option_CASE loc _ _` >> Cases_on `loc` >>
  gvs[markerTheory.Abbrev_def] >>
  qmatch_goalsub_abbrev_tac `sum_CASE (FST part_result) _ _` >>
  `source_stable st (SND part_result)` by
    simp[Abbr `part_result`,transport_simps storage_copy_inputs_transport] >>
  Cases_on `part_result` >> rename1 `Abbrev ((status,st1) = _)` >>
  Cases_on `status` >> gvs[markerTheory.Abbrev_def] >>
  qmatch_goalsub_rename_tac `runtime_value_CASE fv` >>
  (Cases_on `is_stored_scalar_type src` >> pure_asm_rewrite_tac[COND_CLAUSES] >|
    [Cases_on `fv`, Cases_on `src` >> storage_type_cases]) >>
  gvs[transport_simps storage_copy_inputs_transport] THEN_LT
  Q.SELECT_GOALS_LT_THEN [`sum_CASE (FST _) _ _ (* sg *)`]
    (qmatch_goalsub_abbrev_tac `sum_CASE (FST field_result) _ _` >>
     `source_stable st (SND field_result)` by
       simp[Abbr `field_result`,transport_simps storage_copy_inputs_transport] >>
     Cases_on `field_result` >> rename1 `Abbrev ((status,st2) = _)` >>
     Cases_on `status` >> gvs[markerTheory.Abbrev_def]) THEN_LT
  Q.SELECT_GOALS_LT_THEN [`(INR _,_) = _ (* a *)`]
    (qpat_x_assum `(INR _,_) = _` (assume_tac o SYM)) >>
  gvs[Once pairTheory.PAIR_FST_SND_EQ] >>
  simp[Once pairTheory.PAIR_FST_SND_EQ]
QED

Finalise store_storage_value_transport

val storage_copy_rules = [store_storage_value_transport,materialize_storage_transport,
  memory_state_transport,memory_base_transport,memory_word_transport];
val storage_copy_step = transport_case_then_if storage_copy_rules;

Triviality copy_to_storage_transport:
  source_pair_transport (copy_to_storage env fuel guarded src v dst static)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> rpt gen_tac >>
  Cases_on `dst` >> pure_once_rewrite_tac[solidityABITheory.copy_to_storage_def] >>
  GEN_REWRITE_TAC (fn rw => TOP_DEPTH_CONV (FIRST_CONV [BETA_CONV,rw])) Rewrite.empty_rewrites
    [TypeBase.case_def_of ``:reference``,pairTheory.pair_case_def] >>
  simp_tac (srw_ss()) transport_basics >>
  qmatch_goalsub_rename_tac `case kind of PersistentStorage => _ | TransientStorage => _` >>
  Cases_on `kind` >> simp[] >>
  qmatch_goalsub_rename_tac `case off of 0 => _ | SUC k => _` >> Cases_on `off` >> simp[] >>
  qmatch_goalsub_abbrev_tac `if same then _ else _` >> Cases_on `same` >> simp[] >>
  rename1 `storage_copy_overlap env fuel st.world.accounts guarded addr slot src ty v` >>
  Cases_on `storage_copy_overlap env fuel st.world.accounts guarded addr slot src ty v` >>
  Cases_on `q` >> simp[transport_simps memory_word_transport] >>
  Cases_on `x` >-
    simp[transport_simps store_storage_value_transport, transport_simps memory_word_transport,
         Once pairTheory.PAIR_FST_SND_EQ] >>
  simp[transport_simps memory_state_transport, transport_simps memory_word_transport] >>
  simp_tac (srw_ss()) [transport_simps materialize_storage_transport] >>
  storage_copy_step >> storage_copy_step >>
  simp[transport_simps store_storage_value_transport, Once pairTheory.PAIR_FST_SND_EQ] >>
  transport_case_tac >>
  simp[transport_simps store_storage_value_transport, transport_simps memory_state_transport]
QED

val target_write_rules = [source_result_base_transport, memory_word_transport,
  memory_base_transport, memory_state_transport, zero_value_transport];
val target_write_step = transport_case_then_if target_write_rules;

Triviality source_write_target_value_transport:
  source_option_transport (write_target_value env t v)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> rpt gen_tac >>
  Cases_on `FLOOKUP st.targets (ast_key t)` >>
  simp[write_target_value_def, pairTheory.UNCURRY] >>
  rename1 `FLOOKUP st.targets (ast_key t) = SOME tgt` >>
  Cases_on `tgt` >> simp[] >- target_write_step >>
  target_write_step >> target_write_step >>
  target_write_step >> target_write_step >>
  target_write_step >> target_write_step >>
  target_write_step >> target_write_step
QED

Triviality source_write_target_transport:
  source_option_transport (write_target env t a)
Proof
  transport_tac [write_target_def,source_write_target_value_transport]
QED

Triviality static_storage_write_calls[simp]:
  static_storage_write env t v (set_source_calls tape hist st) = static_storage_write env t v st
Proof
  simp[static_storage_write_def]
QED

Triviality source_reset_default_transport:
  source_result_transport (λst.
    case default_scalar env ty of
      NONE => abrupt_result (InvalidCompletion "bad reset type") st gas
    | SOME v =>
        (case write_target_value env t (ScalarValue v) st of
           SOME out => normal_result out gas
         | NONE => abrupt_result
            (if static_storage_write env t (ScalarValue v) st then AbortCompletion
             else InvalidCompletion "bad reset target") st gas))
Proof
  transport_tac (source_write_target_value_transport :: target_write_rules)
QED

Triviality source_reset_target_transport:
  source_result_transport (λst. reset_target n env t ty st gas)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> rpt gen_tac >>
  pure_once_rewrite_tac[reset_target_def] >>
  pure_rewrite_tac[LET_THM, solidityStateTheory.source_state_accfupds] >>
  Cases_on `FLOOKUP st.targets (ast_key t)` >>
  simp_tac bool_ss [optionTheory.option_case_def, transport_simps source_reset_default_transport] >>
  rename1 `FLOOKUP st.targets (ast_key t) = SOME tgt` >>
  Cases_on `tgt` >>
  simp_tac bool_ss [TypeBase.case_def_of ``:captured_target``, transport_simps source_reset_default_transport] >>
  rename1 `FLOOKUP st.targets (ast_key t) = SOME (ValueTarget ref)` >>
  Cases_on `ref` >>
  simp_tac bool_ss [TypeBase.case_def_of ``:reference``, transport_simps source_reset_default_transport] >>
  qmatch_goalsub_rename_tac `case kind of PersistentStorage => _ | TransientStorage => _` >>
  Cases_on `kind` >>
  simp_tac bool_ss [TypeBase.case_def_of (type_of ``PersistentStorage``), transport_simps source_reset_default_transport] >>
  Cases_on `st.frame.static_context` >> simp[transport_simps source_result_base_transport] >>
  target_write_step >>
  pure_once_rewrite_tac[GSYM set_source_calls_world] >>
  simp_tac bool_ss (map transport_simps target_write_rules)
QED

Triviality source_self_destruct_transport:
  source_result_transport (λst. self_destruct_stmt target st gas)
Proof
  transport_start (self_destruct_stmt_def :: target_write_rules) >>
  target_write_step >> target_write_step >>
  target_write_step >> target_write_step >>
  pure_once_rewrite_tac[GSYM set_source_calls_world] >>
  simp_tac bool_ss (map transport_simps target_write_rules)
QED

Triviality source_storage_array_transport:
  source_result_transport (λst. push_storage_array clear_tail env x ty a st gas) ∧
  source_result_transport (λst. pop_storage_array n env x ty a st gas)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> conj_tac >> rpt gen_tac >>
  pure_once_rewrite_tac[push_storage_array_def,pop_storage_array_def] >>
  pure_rewrite_tac[solidityStateTheory.source_state_accfupds] >>
  Cases_on `st.frame.static_context` >> pure_asm_rewrite_tac[COND_CLAUSES] >>
  simp_tac bool_ss [transport_simps source_result_base_transport] >>
  Cases_on `eval_atom st.scopes a` >>
  simp_tac bool_ss [optionTheory.option_case_def, transport_simps source_result_base_transport] >>
  rename1 `eval_atom st.scopes a = SOME v` >> Cases_on `v` >>
  simp_tac bool_ss [TypeBase.case_def_of ``:runtime_value``, transport_simps source_result_base_transport] >>
  rename1 `eval_atom st.scopes a = SOME (ReferenceValue ref)` >> Cases_on `ref` >>
  simp_tac bool_ss [TypeBase.case_def_of ``:reference``, transport_simps source_result_base_transport] >>
  qmatch_goalsub_rename_tac `case kind of PersistentStorage => _ | TransientStorage => _` >>
  Cases_on `kind` >>
  simp_tac bool_ss [TypeBase.case_def_of ``:storage_backend``, transport_simps source_result_base_transport] >>
  qmatch_goalsub_rename_tac `case off of 0 => _ | SUC k => _` >> Cases_on `off` >>
  simp_tac bool_ss [prim_recTheory.num_case_def, transport_simps source_result_base_transport] >>
  qmatch_goalsub_rename_tac `sol_type_CASE aty` >> Cases_on `aty` >>
  simp_tac bool_ss [TypeBase.case_def_of ``:sol_type``, transport_simps source_result_base_transport]
  >>~- ([`push_storage_bytes _ _ _ _`],
        target_write_step >> simp[LET_THM] >>
        target_write_step >> pure_once_rewrite_tac[GSYM set_source_calls_world] >>
        simp_tac bool_ss (map transport_simps target_write_rules))
  >>~- ([`pop_storage_bytes _ _ _`],
        target_write_step >> simp[LET_THM] >>
        pure_once_rewrite_tac[GSYM set_source_calls_world] >>
        simp_tac bool_ss (map transport_simps target_write_rules)) >>
  qmatch_goalsub_rename_tac `case dim of NONE => _ | SOME k => _` >>
  Cases_on `dim` >> simp_tac bool_ss [optionTheory.option_case_def,transport_simps source_result_base_transport] >>
  simp_tac bool_ss [LET_THM] >> IF_CASES_TAC >>
  simp_tac bool_ss [transport_simps source_result_base_transport] >>
  target_write_step >> target_write_step >> target_write_step >> target_write_step >>
  target_write_step >> target_write_step >> target_write_step >>
  target_write_step >> target_write_step >>
  pure_once_rewrite_tac[GSYM set_source_calls_world] >>
  simp_tac bool_ss (map transport_simps target_write_rules)
QED

val catch_decode_rules = finalize_allocation_transport :: target_write_rules;
val catch_decode_step = transport_case_then_if catch_decode_rules;

Triviality source_try_decode_error_transport:
  source_sum_pair_transport (try_decode_error kind flag data)
Proof
  Cases_on `kind` >> transport_start
    (try_decode_error_def :: solidityMemoryTheory.band_fail_def :: catch_decode_rules) >>
  Cases_on `flag ∧ 3 < LENGTH data` >> fs (map transport_simps catch_decode_rules) >>
  catch_decode_step >> catch_decode_step >> catch_decode_step >> catch_decode_step >>
  catch_decode_step >> catch_decode_step >>
  Cases_on `36 ≤ LENGTH data ∧ TAKE 4 data = [0x4ew;0x48w;0x7bw;0x71w]` >>
  pure_asm_rewrite_tac[COND_CLAUSES] >> simp (map transport_simps catch_decode_rules) >> gvs[]
QED

val signature_rules = copy_to_memory_transport :: catch_decode_rules;
val signature_step = transport_case_then_if signature_rules;

Triviality signature_selector_transport:
  source_both_pair_transport (signature_selector env r)
Proof
  Cases_on `r` >> transport_start (signature_selector_def :: signature_rules) >>
  signature_step >> signature_step >> signature_step >> signature_step >>
  signature_step >> signature_step >> signature_step
QED

Triviality encoding_selector_transport:
  source_both_pair_transport (encoding_selector env selector)
Proof
  Cases_on `selector` >> transport_start [encoding_selector_def,signature_selector_transport] >>
  transport_step [signature_selector_transport] >> transport_step [signature_selector_transport] >>
  transport_step [signature_selector_transport] >> IF_CASES_TAC >> simp[]
QED

Triviality allocate_encoding_transport:
  allocate_encoding x ty prefix bs spill (set_source_calls tape hist entry)
    (set_source_calls tape hist st) gas =
    (allocate_encoding x ty prefix bs spill entry st gas with state :=
       set_source_calls tape hist (allocate_encoding x ty prefix bs spill entry st gas).state) ∧
  (source_stable entry st ⇒ source_stable entry (allocate_encoding x ty prefix bs spill entry st gas).state)
Proof
  simp[allocate_encoding_def,LET_THM,pairTheory.UNCURRY,solidityMemoryTheory.band_fail_def] >>
  IF_CASES_TAC >> simp[transport_simps source_result_base_transport] >>
  simp (map transport_simps (source_call_memory_transport :: catch_decode_rules)) >>
  transport_step (source_call_memory_transport :: catch_decode_rules)
QED

val source_encode_rules = [allocate_encoding_transport,encoding_selector_transport,
  encoded_runtime_values_transport, apply_writes_transport] @ external_call_base_rules;
val source_encode_step = transport_case_then_if source_encode_rules;

Triviality source_abi_encode_transport:
  source_result_transport (λst. abi_encode env x ty selector tys args st gas)
Proof
  transport_start (abi_encode_def :: source_encode_rules) >>
  source_encode_step >> source_encode_step >> source_encode_step >>
  source_encode_step >> source_encode_step
QED

val packed_value_rules = [runtime_abi_value_transport, byte_contents_transport];
val packed_value_step = transport_case_then_if packed_value_rules;

Triviality packed_value_transport:
  source_triple_transport (λst. packed_value env reach st ty v)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> rpt gen_tac >>
  PURE_ONCE_REWRITE_TAC [solidityABITheory.packed_value_def] >>
  Cases_on `ty` >>
  GEN_REWRITE_TAC (fn rw => TOP_DEPTH_CONV (FIRST_CONV [BETA_CONV,rw]))
    Rewrite.empty_rewrites [TypeBase.case_def_of ``:sol_type``] >>
  transport_start packed_value_rules
  >~ [`sol_type_CASE`] >-
   (qmatch_goalsub_rename_tac `sol_type_CASE elem` >> Cases_on `elem` >>
    GEN_REWRITE_TAC (fn rw => TOP_DEPTH_CONV (FIRST_CONV [BETA_CONV,rw]))
      Rewrite.empty_rewrites [TypeBase.case_def_of ``:sol_type``]
    >~ [`packed_element_type _`] >-
     (IF_CASES_TAC >> simp[] >> packed_value_step >> packed_value_step >> packed_value_step) >>
    Cases_on `v` >> simp[] >> packed_value_step >> packed_value_step) >>
  packed_value_step >> packed_value_step >> packed_value_step
QED

Triviality packed_values_transport:
  ∀env reach tys vs. source_triple_transport (λst. packed_values env reach st tys vs)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> ntac 5 gen_tac >>
  map_every qid_spec_tac [`vs`,`tys`,`st`,`reach`,`env`] >>
  ho_match_mp_tac solidityABITheory.packed_values_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt disch_tac >>
  once_rewrite_tac[solidityABITheory.packed_values_def] >>
  transport_start [packed_value_transport] >>
  transport_step [packed_value_transport] >> transport_step [packed_value_transport] >>
  transport_step [packed_value_transport] >> transport_step [packed_value_transport] >>
  simp[pairTheory.PAIR_FST_SND_EQ]
QED

val packed_encode_rules = [packed_values_transport,encoder_state_transport];
val packed_encode_step = transport_case_then_if packed_encode_rules;

Triviality packed_encoding_transport:
  source_pair_transport (λst. packed_encoding env st tys vs)
Proof
  transport_start (solidityABITheory.packed_encoding_def :: packed_encode_rules) >>
  packed_encode_step >> packed_encode_step >> packed_encode_step >>
  packed_encode_step >> packed_encode_step
QED

Triviality source_abi_encode_packed_transport:
  source_result_transport (λst. abi_encode_packed env x ty tys args st gas)
Proof
  transport_start ([abi_encode_packed_def,packed_encoding_transport] @ source_encode_rules) >>
  transport_step (packed_encoding_transport :: source_encode_rules) >>
  transport_step (packed_encoding_transport :: source_encode_rules) >>
  transport_step (packed_encoding_transport :: source_encode_rules)
QED

Triviality write_at_each_transport:
  ∀temps. source_pair_transport (write_at_each temps)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> Induct >>
  simp_tac (srw_ss()) (solidityABITheory.write_at_each_def :: transport_basics @ memory_transport_simps) >>
  simp (Once pairTheory.PAIR_FST_SND_EQ :: memory_transport_simps)
QED

Triviality event_part_transport:
  source_triple_transport (λst. event_part env reach st ty v)
Proof
  transport_start [solidityABITheory.event_part_def,runtime_abi_value_transport] >>
  qmatch_goalsub_abbrev_tac `if composite then _ else _` >>
  Cases_on `composite` >> simp[] >>
  transport_step [runtime_abi_value_transport] >>
  transport_step [runtime_abi_value_transport] >>
  transport_step [runtime_abi_value_transport] >>
  transport_step [runtime_abi_value_transport] >>
  transport_step [runtime_abi_value_transport] >>
  transport_step [runtime_abi_value_transport] >>
  IF_CASES_TAC >> simp[transport_simps runtime_abi_value_transport] >>
  transport_step [runtime_abi_value_transport] >>
  transport_step [runtime_abi_value_transport]
QED

Overload source_quad_transport[local] =
  Term `source_transport (λf. I ## (I ## (I ## f))) (λP z. P (SND (SND (SND z))))`

Triviality event_parts_transport:
  ∀args env reach. source_quad_transport (λst. event_parts env reach st args)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> Induct
  >- simp[solidityABITheory.event_parts_def,combinTheory.I_THM] >>
  rpt gen_tac >> rename1 `event_parts env reach st (arg :: args)` >> PairCases_on `arg` >>
  transport_start [solidityABITheory.event_parts_def,event_part_transport] >>
  transport_step [event_part_transport] >> transport_step [event_part_transport] >>
  transport_step [event_part_transport] >> simp[Once pairTheory.PAIR_FST_SND_EQ]
QED

val event_state_rules = [encoder_state_transport,write_at_each_transport];
val event_state_step = transport_case_then_if event_state_rules;

Triviality event_state_transport:
  event_state (set_source_calls tape hist st) temps reach (set_source_calls tape hist st1) =
    SUM_MAP (set_source_calls tape hist) I (event_state st temps reach st1) ∧
  sum_CASE (event_state st temps reach st1) (λs. source_stable st1 s) (K T)
Proof
  transport_start (solidityABITheory.event_state_def :: event_state_rules) >>
  event_state_step >> event_state_step >> event_state_step
QED

val event_log_rules = [event_parts_transport,event_state_transport,runtime_abi_values_transport];
val event_log_step = transport_case_then_if event_log_rules;

Triviality event_log_transport:
  source_pair_transport (λst. event_log env st logger topic args)
Proof
  transport_start (solidityABITheory.event_log_def :: event_log_rules) >>
  event_log_step >> event_log_step >> event_log_step >> event_log_step >>
  event_log_step >> event_log_step >> event_log_step >> event_log_step
QED

val emit_rules = event_log_transport :: external_call_base_rules;
val emit_step = transport_case_then_if emit_rules;

Triviality emit_event_transport:
  source_result_transport (λst. emit_event env topic args st gas)
Proof
  transport_start (emit_event_def :: emit_rules) >>
  emit_step >> emit_step >> emit_step >> emit_step >>
  simp[normal_result_def,solidityMemoryTheory.memory_write_def]
QED

(* Normalize the statement's syntactic dispatcher before looking at state. *)
fun on_source_case case_const tac (g as (_,w)) ctxt =
  if Lib.can (find_term (same_const case_const)) w then tac g ctxt else ALL_TAC g ctxt;

val reduce_source_stmt =
  GEN_REWRITE_TAC (fn rw => RAND_CONV (TOP_DEPTH_CONV (FIRST_CONV [BETA_CONV,rw])))
    Rewrite.empty_rewrites
    [TypeBase.case_def_of ``:core_stmt``, TypeBase.case_def_of ``:core_operation``,
     TypeBase.case_def_of ``:navigation``, TypeBase.case_def_of ``:environment_field``];

val decode_statement_rules = [memory_index_transport,materialize_arguments_transport,
  source_result_base_transport,memory_state_transport];
val decode_statement_step = transport_step_with (K false) [TransportGuard,TransportCase]
  decode_statement_rules;

val decode_operand_step = transport_step decode_statement_rules;

val source_alloc_rules = [new_memory_array_transport,source_result_base_transport,
  memory_allocation_base_transport];

(* Reduce the operand and type cases before transporting the chosen allocator. *)
val source_alloc_stmt_tac =
  pure_rewrite_tac[solidityStateTheory.source_state_accfupds] >>
  transport_case_tac >> simp_tac bool_ss [optionTheory.option_case_def,transport_simps source_result_base_transport] >>
  transport_case_tac >> simp_tac bool_ss [TypeBase.case_def_of ``:runtime_value``,transport_simps source_result_base_transport] >>
  transport_case_tac >> simp_tac bool_ss [TypeBase.case_def_of ``:scalar``,transport_simps source_result_base_transport] >>
  IF_CASES_TAC >> simp_tac bool_ss [transport_simps source_result_base_transport] >>
  qmatch_goalsub_rename_tac `sol_type_CASE element` >> Cases_on `element` >>
  simp_tac bool_ss [TypeBase.case_def_of ``:sol_type``] >>
  transport_tac source_alloc_rules >>
  transport_case_then_if source_alloc_rules >>
  transport_step source_alloc_rules;

Triviality source_bind_value_transport:
  source_sum_pair_transport f ⇒ source_result_transport (λst.
    case f st of
      INL (v,s) => normal_result (define_binding x ty v s) gas
    | INR c => abrupt_result c st gas)
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_tac >> rpt gen_tac >>
  reverse (Cases_on `f st`) >-
    gvs[transport_simps source_result_base_transport, combinTheory.I_THM, combinTheory.o_THM] >>
  rename1 `f st = INL payload` >> PairCases_on `payload` >>
  first_x_assum (qspecl_then [`st`,`tape`,`hist`] mp_tac) >>
  gvs[transport_simps source_result_base_transport, combinTheory.I_THM, combinTheory.o_THM, pairTheory.PAIR_MAP]
QED

Triviality simple_stmt_call_replay:
  selector_replays ⇒ ∀n env stmt gas. source_replays (λst. simple_stmt n env stmt st gas)
Proof
  disch_tac >> ntac 4 gen_tac >> Cases_on `stmt` >>
  unfold_simple_stmt_tac >>
  reduce_source_stmt >>
  on_source_case ``core_operation_CASE``
    (qmatch_goalsub_rename_tac `core_operation_CASE oper` >> Cases_on `oper`) >>
  on_source_case ``navigation_CASE``
    (qmatch_goalsub_rename_tac `navigation_CASE nav` >> Cases_on `nav`) >>
  reduce_source_stmt
  >>~- ([`call_external_mode`], drule call_external_mode_replays >>
    disch_then (MATCH_ACCEPT_TAC o CONV_RULE (DEPTH_CONV BETA_CONV)))
  >~ [`call_low_level`] >- (drule call_low_level_replays >>
    disch_then (MATCH_ACCEPT_TAC o CONV_RULE (DEPTH_CONV BETA_CONV)))
  >~ [`call_transfer`] >- (drule call_transfer_replays >>
    disch_then (MATCH_ACCEPT_TAC o CONV_RULE (DEPTH_CONV BETA_CONV)))
  >>~- ([`call_create`], MATCH_ACCEPT_TAC (CONV_RULE (DEPTH_CONV BETA_CONV) call_create_replays)) >>
  on_source_case ``environment_field_CASE``
    (qmatch_goalsub_rename_tac `environment_field_CASE ef` >> Cases_on `ef` >> reduce_source_stmt) >>
  ho_match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) source_result_transport_replays)
  >>~- ([`eval_operation`],
     ho_match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) source_bind_value_transport) >>
     MATCH_ACCEPT_TAC (CONV_RULE (DEPTH_CONV BETA_CONV) source_eval_operation_transport)) >>
  qpat_x_assum `selector_replays` kall_tac >>
  simp_tac bool_ss (map transport_simps [source_result_base_transport,
    source_abi_encode_transport,source_abi_encode_packed_transport,source_reset_target_transport,
    source_self_destruct_transport,source_storage_array_transport,emit_event_transport]) >>
  rpt gen_tac
  >>~- ([`zero_value`], transport_tac [zero_value_transport,source_result_base_transport])
  >>~- ([`allocate_byte_array`], transport_tac
     [byte_allocation_transport,source_result_base_transport,memory_base_transport])
  >~ [`decode_source`] >-
    (transport_start decode_statement_rules >>
     decode_operand_step >> decode_operand_step >> decode_operand_step >>
     decode_statement_step >> decode_operand_step >> decode_statement_step >>
     decode_statement_step >> decode_statement_step >> decode_statement_step >> decode_operand_step)
  >~ [`new_memory_array`] >- source_alloc_stmt_tac >>
  pure_rewrite_tac[solidityStateTheory.source_state_accfupds]
  >~ [`copy_to_memory`] >- transport_tac [copy_to_memory_transport,source_result_base_transport]
  >~ [`eval_builtin`] >- transport_tac [source_eval_builtin_transport,source_result_base_transport]
  >~ [`try_decode_error`] >-
     (transport_tac [source_try_decode_error_transport,source_result_base_transport] >>
      transport_step [source_try_decode_error_transport,source_result_base_transport] >>
      transport_step [source_try_decode_error_transport,source_result_base_transport])
  >~ [`materialize_revert_data`] >-
     (transport_tac [materialize_revert_data_transport,source_result_base_transport] >>
      transport_step [materialize_revert_data_transport,source_result_base_transport] >>
      transport_step [materialize_revert_data_transport,source_result_base_transport]) >>
  simp[normal_result_def, solidityStateTheory.source_state_fupdcanon]
  >-
     (Cases_on `gas` >> simp[transport_simps source_result_base_transport] >>
      qmatch_goalsub_rename_tac `gas_observation_CASE obs` >>
      Cases_on `obs` >> simp[transport_simps source_result_base_transport] >> IF_CASES_TAC >>
      simp[transport_simps source_result_base_transport])
  >~ [`copy_to_storage`] >-
     (transport_step [source_result_base_transport] >>
      transport_step [source_result_base_transport] >>
      transport_step [source_result_base_transport] >>
      qmatch_goalsub_abbrev_tac `option_CASE (content_ty : sol_type option) _ _` >>
      Cases_on `content_ty` >> simp[] >>
      transport_tac [copy_to_storage_transport,copy_byte_contents_transport,source_result_base_transport,normal_result_def])
  >~ [`encoded_runtime_values`] >-
     (transport_tac external_call_base_rules >>
      transport_step external_call_base_rules >> transport_step external_call_base_rules >>
      transport_if_then_case external_call_base_rules >>
      transport_if_then_case external_call_base_rules)
  >~ [`write_target_value`] >-
    (transport_tac [source_write_target_value_transport, source_result_base_transport] >>
     transport_if_then_case [source_write_target_value_transport, source_result_base_transport] >>
     transport_step [source_write_target_value_transport, source_result_base_transport])
  >>~- ([`write_target`], transport_tac [source_write_target_transport,source_result_base_transport])
  >~ [`forward_revert`] >-
     (transport_tac [source_call_memory_transport,source_result_base_transport] >>
      transport_step [source_call_memory_transport,source_result_base_transport]) >>
  transport_step [source_result_base_transport] >> transport_step [source_result_base_transport] >>
  transport_step [source_result_base_transport] >> transport_step [source_result_base_transport] >>
  transport_step [source_result_base_transport] >> transport_step [source_result_base_transport] >>
  transport_step [source_result_base_transport] >>
  transport_if_then_case
    [source_result_base_transport,memory_index_transport,memory_index_base_transport] >>
  transport_step [source_result_base_transport,memory_index_transport,memory_index_base_transport] >>
  qpat_assum `set_source_calls _ _ _ = _`
    (mp_tac o AP_TERM ``λs : source_state. s.targets``) >> simp[]
QED

(* Replay the source evaluator once the call selector and the assembly bridge
 * agree on the observed calls.  The supplied history is retained even on
 * invalid completion; only the replay equation excludes that completion. *)
Theorem eval_source_call_replay_with_assembly[local]:
  selector_replays ∧
  (∀n env code refs gas. source_replays (λst. eval_assembly n env code refs st gas)) ⇒
  (∀n env ss st gas tape. st.call_outcomes = SOME tape ⇒
    source_result_replays st (eval_block n env ss st gas)
      (eval_block n env ss (erase_source_calls st) gas)) ∧
  (∀n env stmt st gas tape. st.call_outcomes = SOME tape ⇒
    source_result_replays st (eval_stmt n env stmt st gas)
      (eval_stmt n env stmt (erase_source_calls st) gas)) ∧
  (∀n env prelude c bd st gas tape. st.call_outcomes = SOME tape ⇒
    source_result_replays st (eval_loop n env prelude c bd st gas)
      (eval_loop n env prelude c bd (erase_source_calls st) gas)) ∧
  (∀n env fid args st gas tape. st.call_outcomes = SOME tape ⇒
    source_result_replays st (invoke_source n env fid args st gas)
      (invoke_source n env fid args (erase_source_calls st) gas))
Proof
  strip_tac >> irule eval_source_control_replay >>
  conj_tac >-
    (drule simple_stmt_call_replay >> CONV_TAC (DEPTH_CONV BETA_CONV) >>
     disch_then ACCEPT_TAC) >>
  FIRST_ASSUM ACCEPT_TAC
QED

Triviality yul_substitute_expr_checked:
  (∀sub e. assembly_expr_ok bad (yul_substitute_expr sub e) = assembly_expr_ok bad e ∧
           assembly_stmt_ok bad (YulExprStmt (yul_substitute_expr sub e)) =
             assembly_stmt_ok bad (YulExprStmt e)) ∧
  (∀sub es. LENGTH (yul_substitute_exprs sub es) = LENGTH es ∧
            assembly_exprs_ok bad (yul_substitute_exprs sub es) = assembly_exprs_ok bad es)
Proof
  ho_match_mp_tac yul_substitute_expr_ind >>
  simp[yul_substitute_expr_def, solidityCoreWfTheory.assembly_expr_ok_def,
       solidityCoreWfTheory.assembly_stmt_ok_def] >>
  rpt gen_tac >> Cases_on `ALOOKUP sub x` >>
  simp[solidityCoreWfTheory.assembly_expr_ok_def, solidityCoreWfTheory.assembly_stmt_ok_def]
QED

Triviality yul_substitute_stmt_checked:
  (∀sub s. assembly_stmt_ok bad (yul_substitute_stmt sub s) = assembly_stmt_ok bad s) ∧
  (∀sub ss. assembly_stmts_ok bad (yul_substitute_stmts sub ss) = assembly_stmts_ok bad ss) ∧
  (∀sub cs. assembly_cases_ok bad (yul_substitute_cases sub cs) = assembly_cases_ok bad cs)
Proof
  ho_match_mp_tac yul_substitute_stmt_ind >>
  simp[yul_substitute_stmt_def, solidityCoreWfTheory.assembly_stmt_ok_def,
       yul_substitute_expr_checked]
QED

Overload erase_assembly_calls[local] =
  Term `λ(m : yul_machine). m with <|call_input := NONE; call_trace := []|>`

Triviality assembly_inputs_erase_calls[simp]:
  assembly_inputs env (erase_source_calls st) refs = assembly_inputs env st refs
Proof
  Induct_on `refs` >> simp[assembly_inputs_def] >> Cases >>
  rename1 `(name,ref) :: refs` >>
  `assembly_reference_word env (erase_source_calls st) ref =
   assembly_reference_word env st ref` by
    (Cases_on `ref` >> simp[assembly_reference_word_def]) >>
  simp[assembly_inputs_def]
QED

Triviality assembly_machine_erase_calls:
  (assembly_machine (erase_source_calls st) scope with gas_observations := gas) =
  erase_assembly_calls (assembly_machine st scope with gas_observations := gas)
Proof
  simp[assembly_machine_def]
QED

(* Every assembly completion copies the Yul tape and trace; branches that
   write back state inspect only ordinary fields. *)
Triviality assembly_result_call_fields:
  (assembly_result env refs st r gas).state.frame = st.frame ∧
  (assembly_result env refs st r gas).state.call_trace = r.machine.call_trace ∧
  (assembly_result env refs st r gas).state.call_outcomes = OPTION_MAP SND r.machine.call_input ∧
  (∀why. r.completion = YulInvalid why ⇒
     (assembly_result env refs st r gas).completion = InvalidCompletion why) ∧
  assembly_result env refs (erase_source_calls st)
    (r with machine := erase_assembly_calls r.machine) gas =
  erase_source_result_calls (assembly_result env refs st r gas)
Proof
  Cases_on `r.completion` >>
  simp[assembly_result_def, assembly_band_def, assembly_return_data_def,
       assembly_world_def, abrupt_result_def, normal_result_def, completion_memory_def] >>
  Cases_on `assembly_write_back env st.frame.self_address refs st.scopes r.machine.scopes` >>
  gvs[abrupt_result_def, normal_result_def, completion_memory_def] >>
  IF_CASES_TAC >> simp[abrupt_result_def, normal_result_def, completion_memory_def]
QED

Triviality assembly_result_replays:
  (∃fr rest. r.machine.call_input = SOME (fr,rest)) ∧
  (∃pre. r.machine.call_trace = pre ++ st.call_trace) ∧
  (source_history_ok r.machine.call_trace ∧ (∀why. r.completion ≠ YulInvalid why) ∧
   st.frame.call_value < 2 ** 256 ⇒ s = r with machine := erase_assembly_calls r.machine) ⇒
  source_result_replays st (assembly_result env refs st r gas)
    (assembly_result env refs (erase_source_calls st) s gas)
Proof
  simp[assembly_result_call_fields] >> strip_tac >>
  conj_tac >- (qexistsl_tac [`pre`, `rest`] >> simp[]) >>
  strip_tac >>
  `∀why. r.completion ≠ YulInvalid why` by metis_tac[assembly_result_call_fields] >>
  `s = r with machine := erase_assembly_calls r.machine` by metis_tac[] >>
  simp[assembly_result_call_fields]
QED

val concrete_selector_replay_tac =
  CONV_TAC (DEPTH_CONV BETA_CONV) >> rpt gen_tac >> disch_tac >>
  drule_then ACCEPT_TAC solidityEVMBoundaryPropsTheory.select_source_call_replay

Triviality eval_assembly_call_replay:
  source_replays (λst. eval_assembly n env code refs st gas)
Proof
  simp[eval_assembly_def] >> rpt gen_tac >> strip_tac >>
  IF_CASES_TAC >- simp[abrupt_result_def, completion_memory_def] >>
  IF_CASES_TAC >- simp[abrupt_result_def, completion_memory_def] >>
  Cases_on `assembly_inputs env st refs` >- simp[abrupt_result_def, completion_memory_def] >>
  rename1 `SOME input` >> PairCases_on `input` >>
  rename1 `assembly_inputs _ _ _ = SOME (scope,literals)` >>
  simp[assembly_machine_erase_calls] >>
  irule (SIMP_RULE (srw_ss()) [] assembly_result_replays) >>
  qabbrev_tac `m = assembly_machine st scope with gas_observations := gas` >>
  qabbrev_tac `ss = yul_substitute_stmts literals code` >>
  `m.call_input = SOME (st.frame,tape) ∧ m.call_trace = st.call_trace` by
    simp[Abbr `m`, assembly_machine_def] >>
  qspecl_then [`n`,`ss`,`m`] mp_tac yulEvaluatorPropsTheory.run_yul_retains_calls >>
  disch_then (drule_then strip_assume_tac) >>
  simp[] >> strip_tac >>
  `erase_assembly_calls m = assembly_machine st scope with
     <|gas_observations := gas; call_input := NONE; call_trace := []|>` by simp[Abbr `m`] >>
  pop_assum (fn th => once_rewrite_tac[GSYM th]) >>
  qabbrev_tac `code_bad = if (lookup_account st.frame.code_address st.world.accounts).code = []
                           then [YCodeSize; YCodeCopy] else []` >>
  qabbrev_tac `bad = assembly_unsupported ++ code_bad` >>
  qpat_assum `m.call_input = SOME (st.frame,tape)`
    (mp_then (Pat `_.call_input = SOME (_,_)`)
      (qspecl_then [`ss`, `n`, `bad`] mp_tac)
      (Q.INST [`code` |-> `ss`] run_yul_checked_call_replay)) >>
  impl_tac
  >- (conj_tac >- concrete_selector_replay_tac >>
      conj_tac >- gvs[Abbr `ss`, yul_substitute_stmt_checked] >>
      asm_simp_tac (srw_ss() ++ wordsLib.SIZES_ss)
        [Abbr `m`, assembly_machine_def, wordsTheory.dimword_def, arithmeticTheory.LESS_MOD]) >>
  simp[]
QED

Theorem invoke_source_call_replay:
  source_replays (λst. invoke_source n env fid args st gas)
Proof
  mp_tac eval_source_call_replay_with_assembly >> impl_tac
  >- (conj_tac >- concrete_selector_replay_tac >>
      ntac 5 gen_tac >> ACCEPT_TAC eval_assembly_call_replay) >>
  simp[]
QED

Overload frame_world[local] =
  “λ(s : source_state). (s.frame, s.world)”

Triviality memory_frame_world[simp]:
  frame_world (SND (memory_load p st)) = frame_world st ∧
  frame_world (SND (memory_read p n st)) = frame_world st ∧
  frame_world (memory_touch p n st) = frame_world st ∧
  (scratch_write hash st).frame = st.frame
Proof
  Cases_on ‘hash’ >>
  simp[solidityMemoryTheory.memory_load_def, solidityMemoryTheory.memory_read_def,
       solidityMemoryTheory.memory_touch_def, solidityMemoryTheory.scratch_write_def,
       solidityMemoryTheory.memory_write_frame]
QED

val _ = augment_srw_ss [rewrites
  [REWRITE_RULE [pairTheory.PAIR_EQ] memory_frame_world,
   solidityMemoryTheory.memory_write_world, solidityMemoryTheory.memory_write_frame,
   solidityMemoryTheory.memory_store_frame_world, solidityMemoryTheory.scratch_write_world]];

Theorem abrupt_result_frame_world:
  (abrupt_result c st gas).state.frame = st.frame ∧
  (abrupt_result c st gas).state.world = st.world
Proof
  Cases_on ‘c’ >> simp[abrupt_result_def, completion_memory_def]
QED

Triviality result_frame_world[simp]:
  frame_world (normal_result st gas).state = frame_world st ∧
  frame_world (define_binding x ty v st) = frame_world st
Proof
  simp[normal_result_def, define_binding_def]
QED

val _ = augment_srw_ss [rewrites
  [REWRITE_RULE [pairTheory.PAIR_EQ] result_frame_world, abrupt_result_frame_world]];

Triviality allocation_finalized:
  finalize_allocation p n st = INL out ⇒ frame_world out = frame_world st
Proof
  simp[solidityMemoryTheory.finalize_allocation_def, LET_THM] >> COND_CASES_TAC >> simp[]
QED

Triviality memory_allocated:
  allocate_memory n st = INL (p,out) ⇒ frame_world out = frame_world st
Proof
  simp[solidityMemoryTheory.allocate_memory_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> strip_tac >>
  imp_res_tac allocation_finalized >> gvs[]
QED

Triviality byte_array_allocated:
  allocate_byte_array n st = INL (p,out) ⇒ frame_world out = frame_world st
Proof
  simp[solidityMemoryTheory.allocate_byte_array_def, LET_THM] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> strip_tac >>
  imp_res_tac memory_allocated >> gvs[]
QED

Triviality memory_allocation:
  (finalize_allocation p n st = INL out ⇒ frame_world out = frame_world st) ∧
  (allocate_memory n st = INL (p,out) ⇒ frame_world out = frame_world st) ∧
  (allocate_byte_array n st = INL (p,out) ⇒ frame_world out = frame_world st) ∧
  (new_byte_array bs st = INL (p,out) ⇒ frame_world out = frame_world st) ∧
  (write_memory_word env ty p v st = INL out ⇒ frame_world out = frame_world st)
Proof
  rpt conj_tac
  >- ACCEPT_TAC allocation_finalized
  >- ACCEPT_TAC memory_allocated
  >- ACCEPT_TAC byte_array_allocated
  >- (simp[solidityMemoryTheory.new_byte_array_def, solidityMemoryTheory.copy_with_cleanup_def] >>
      rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> strip_tac >>
      imp_res_tac byte_array_allocated >> gvs[]) >>
  simp[solidityMemoryTheory.write_memory_word_def] >> CASE_TAC >> simp[] >> strip_tac >> gvs[]
QED

Triviality zero_value_frame_world:
  (∀env fuel ty st p out. zero_value env fuel ty st = INL (p,out) ⇒
     frame_world out = frame_world st) ∧
  (∀env fuel ty p n st out. zero_elements env fuel ty p n st = INL out ⇒
     frame_world out = frame_world st) ∧
  (∀env fuel tys p st out. zero_words env fuel tys p st = INL out ⇒
     frame_world out = frame_world st)
Proof
  ho_match_mp_tac solidityMemoryTheory.zero_value_ind >>
  rpt strip_tac >>
  qpat_x_assum ‘_ = INL _’ mp_tac >>
  simp[Once solidityMemoryTheory.zero_value_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  rw[] >> imp_res_tac memory_allocation >> gvs[] >> rpt IF_CASES_TAC >> gvs[]
QED

Triviality new_memory_array_frame_world:
  new_memory_array env ty n st = INL (p,out) ⇒ frame_world out = frame_world st
Proof
  Cases_on ‘ty’ >> simp[solidityMemoryTheory.new_memory_array_def, LET_THM] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> strip_tac >>
  imp_res_tac memory_allocation >> imp_res_tac (cj 2 zero_value_frame_world) >> gvs[]
QED

Triviality materialize_frame_world:
  (∀env ty v s v1 s1. materialize_value env ty v s = INL (v1,s1) ⇒
    frame_world s1 = frame_world s) ∧
  (∀env tys vs p s s1. materialize_words env tys vs p s = INL s1 ⇒
    frame_world s1 = frame_world s)
Proof
  ho_match_mp_tac solidityABITheory.materialize_value_ind >>
  rpt strip_tac >> qpat_x_assum ‘_ = INL _’ mp_tac >>
  simp[Once solidityABITheory.materialize_value_def, LET_THM] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  rw[] >> imp_res_tac memory_allocation >> gvs[] >> rpt IF_CASES_TAC >> gvs[]
QED

Theorem materialize_arguments_frame_world:
  ∀tys vs st vs1 st1.
  materialize_arguments env tys vs st = INL (vs1,st1) ⇒
    st1.frame = st.frame ∧ st1.world = st.world
Proof
  Induct >> Cases_on ‘vs’ >> rw[solidityABITheory.materialize_arguments_def, AllCaseEqs()] >>
  imp_res_tac (CONJUNCT1 materialize_frame_world) >> first_x_assum drule >> strip_tac >> gvs[]
QED

fun split_inner_case (asl, goal) =
  let
    fun scrutinee tm = #2 (TypeBase.dest_case tm)
    fun local_case tm =
      case total scrutinee tm of
        SOME value => free_in value goal
      | NONE => false
    fun first_guard tm =
      if boolSyntax.is_cond tm then #1 (boolSyntax.dest_cond tm)
      else
        let val value = scrutinee tm in
          case total (find_term local_case) value of
            SOME inner => first_guard inner
          | NONE => value
        end
  in
    (Cases_on [ANTIQUOTE (first_guard (find_term local_case goal))] >>
      PURE_ASM_REWRITE_TAC []) (asl, goal)
  end

Triviality memory_reads:
  memory_load p st =
    (num_of_be_bytes (yul_mem_read st.memory (p MOD 2 ** 256) 32), memory_touch p 32 st) ∧
  memory_read p n st =
    (yul_mem_read st.memory (p MOD 2 ** 256) n, memory_touch p n st)
Proof
  simp[solidityMemoryTheory.memory_load_def, solidityMemoryTheory.memory_read_def]
QED

Triviality stored_copy_frame_world:
  (∀env fuel accounts addr slot ty st.
   (case materialize_storage env fuel accounts addr slot ty st of
      INL (_,out) => frame_world out | INR (_,out) => frame_world out) = frame_world st) ∧
  (∀env fuel accounts addr data ty i n p st.
   (case materialize_storage_elements env fuel accounts addr data ty i n p st of
      INL out => frame_world out | INR (_,out) => frame_world out) = frame_world st) ∧
  (∀env fuel accounts addr slot layout fields p st.
   (case materialize_storage_fields env fuel accounts addr slot layout fields p st of
      INL out => frame_world out | INR (_,out) => frame_world out) = frame_world st)
Proof
  ho_match_mp_tac solidityABITheory.materialize_storage_ind >>
  rpt conj_tac >> rpt gen_tac >> TRY strip_tac >>
  simp[Once solidityABITheory.materialize_storage_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  rpt ((pairarg_tac ORELSE split_inner_case) >> gvs[LET_THM, pairTheory.ELIM_UNCURRY]) >>
  imp_res_tac memory_allocation >>
  gvs[memory_reads]
QED

Triviality memory_copy_frame_world:
  (case copy_to_memory env fuel v st of
   INL (_,out) => frame_world out | INR (_,out) => frame_world out) = frame_world st
Proof
  Cases_on ‘v’ >> simp[copy_to_memory_def] >>
  Cases_on ‘r’ >> simp[copy_to_memory_def] >>
  rpt (split_inner_case >> gvs[stored_copy_frame_world]) >>
  imp_res_tac (cj 1 materialize_frame_world) >> gvs[]
QED

Triviality byte_contents_frame_world:
  byte_contents st ref = INL (bs,out) ⇒ frame_world out = frame_world st
Proof
  Cases_on ‘ref’ >>
  rw[solidityMemoryTheory.byte_contents_def, solidityMemoryTheory.memory_bytes_def,
     memory_reads, LET_THM, pairTheory.ELIM_UNCURRY, AllCaseEqs()] >>
  simp[]
QED

Triviality read_word_frame_world:
  read_result (read_memory_word env ty p st) = INL (v,out) ⇒
  frame_world out = frame_world st
Proof
  simp[solidityMemoryTheory.read_result_def, solidityMemoryTheory.read_memory_word_def, pairTheory.ELIM_UNCURRY] >>
  rpt (split_inner_case >> gvs[solidityMemoryTheory.read_result_def]) >>
  strip_tac >> gvs[]
QED

Triviality array_access_frame_world:
  (memory_array_element ty p i st = INL (q,el,out) ⇒ frame_world out = frame_world st) ∧
  (memory_byte_element p i st = INL (q,out) ⇒ frame_world out = frame_world st) ∧
  frame_world (SND (memory_length ty p st)) = frame_world st
Proof
  Cases_on ‘ty’ >>
  rw[solidityMemoryTheory.memory_array_element_def, solidityMemoryTheory.memory_byte_element_def, solidityMemoryTheory.memory_length_def,
     LET_THM, pairTheory.ELIM_UNCURRY, AllCaseEqs()] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[])
QED

Triviality navigation_frame_world:
  navigate_result env ref v st = INL (ans,out) ⇒ frame_world out = frame_world st
Proof
  rw[navigate_result_def, AllCaseEqs()] >> simp[]
QED

Triviality outcome_frame_world:
  outcome_result st r = INL (v,out) ⇒ frame_world out = frame_world st
Proof
  Cases_on ‘r’ >> simp[outcome_result_def]
QED

Triviality operation_frame_world:
  eval_operation env st op = INL (v,out) ⇒ frame_world out = frame_world st
Proof
  Cases_on ‘op’ >> simp[eval_operation_def, LET_THM, pairTheory.ELIM_UNCURRY]
  >>~- ([‘outcome_result _ _ = INL _ ⇒ _’],
        strip_tac >> drule outcome_frame_world >> simp[]) >>
  rpt (split_inner_case >> gvs[LET_THM, pairTheory.ELIM_UNCURRY]) >>
  rpt strip_tac >> gvs[] >>
  imp_res_tac read_word_frame_world >> imp_res_tac array_access_frame_world >>
  imp_res_tac byte_contents_frame_world >> imp_res_tac navigation_frame_world >>
  imp_res_tac outcome_frame_world >>
  gvs[key_preimage_write_def, LET_THM, pairTheory.ELIM_UNCURRY,
      REWRITE_RULE [pairTheory.PAIR_EQ] (cj 3 array_access_frame_world)]
QED

fun result_frame_observation n th =
  let
    val arg = genvar (type_of (rhs (concl th)))
    fun state 0 tm = tm
      | state k tm = state (k - 1) (pairSyntax.mk_snd tm)
  in BETA_RULE (AP_TERM (mk_abs (arg, “frame_world (^(state n arg))”)) th) end

Triviality memory_bytes_frame_world:
  frame_world (SND (memory_bytes p st)) = frame_world st
Proof
  simp[solidityMemoryTheory.memory_bytes_def, LET_THM, pairTheory.ELIM_UNCURRY]
QED

Triviality packed_call_data_frame_world:
  packed_call_data s v = INL (bs,t) ⇒ frame_world t = frame_world s
Proof
  Cases_on ‘v’ >> simp[packed_call_data_def, LET_THM, pairTheory.ELIM_UNCURRY]
  >- (Cases_on ‘s'’ >> rw[LET_THM, pairTheory.ELIM_UNCURRY] >>
      simp[memory_reads]) >>
  rename1 ‘byte_contents s refer’ >>
  Cases_on ‘byte_contents s refer’ >> simp[LET_THM, pairTheory.ELIM_UNCURRY] >>
  PairCases_on ‘x’ >> simp[] >>
  strip_tac >> gvs[] >> drule byte_contents_frame_world >>
  simp[memory_reads]
QED

Triviality materialize_revert_frame_world:
  materialize_revert_data bs s = INL (value,t) ⇒ frame_world t = frame_world s
Proof
  rw[materialize_revert_data_def, solidityMemoryTheory.allocate_byte_array_def, AllCaseEqs()] >>
  imp_res_tac (cj 2 memory_allocation) >>
  gvs[solidityMemoryTheory.memory_write_def, solidityMemoryTheory.memory_store_def, solidityMemoryTheory.memory_touch_def]
QED

Triviality memory_access_frame_world[simp]:
  frame_world (SND (read_memory_word env ty p s)) = frame_world s
Proof
  simp[solidityMemoryTheory.read_memory_word_def, pairTheory.ELIM_UNCURRY,
       REWRITE_RULE [pairTheory.PAIR_EQ] memory_frame_world]
QED

val _ = augment_srw_ss [rewrites (map (REWRITE_RULE [pairTheory.PAIR_EQ])
  [memory_access_frame_world, cj 3 array_access_frame_world])];

Triviality memory_value_frame_world:
  (∀env fuel ty v reach s. frame_world (SND (SND (memory_value env fuel ty v reach s))) = frame_world s) ∧
  (∀env fuel ty p n reach s. frame_world (SND (SND (memory_elements env fuel ty p n reach s))) = frame_world s) ∧
  (∀env fuel tys p reach s. frame_world (SND (SND (memory_fields env fuel tys p reach s))) = frame_world s)
Proof
  ho_match_mp_tac solidityABITheory.memory_value_ind >>
  rpt conj_tac >> rpt gen_tac >> TRY strip_tac >>
  PURE_ONCE_REWRITE_TAC [solidityABITheory.memory_value_def] >>
  simp[LET_THM, pairTheory.ELIM_UNCURRY] >>
  rpt (split_inner_case >> gvs[REWRITE_RULE [pairTheory.PAIR_EQ] memory_bytes_frame_world, LET_THM, pairTheory.ELIM_UNCURRY]) >>
  gvs[memory_reads, REWRITE_RULE [pairTheory.PAIR_EQ] memory_access_frame_world] >>
  rpt (qpat_x_assum ‘read_memory_word _ _ _ _ = _’ (mp_tac o result_frame_observation 1) >>
       simp[REWRITE_RULE [pairTheory.PAIR_EQ] memory_access_frame_world])
QED

Triviality array_copy_value_frame_world[simp]:
  frame_world (SND (SND (array_copy_value env reach s ty r))) = frame_world s
Proof
  Cases_on ‘r’ >> simp[solidityABITheory.array_copy_value_def, REWRITE_RULE [pairTheory.PAIR_EQ] memory_value_frame_world] >>
  rpt (CASE_TAC >> gvs[])
QED

val _ = augment_srw_ss [rewrites [REWRITE_RULE [pairTheory.PAIR_EQ] array_copy_value_frame_world]];

Triviality runtime_abi_value_frame_world[simp]:
  frame_world (SND (SND (runtime_abi_value env reach s ty v))) = frame_world s
Proof
  PURE_REWRITE_TAC [solidityABITheory.runtime_abi_value_def, LET_THM] >>
  qabbrev_tac ‘element = case ty of LocatedT _ t => t | t => t’ >>
  Cases_on ‘v’ >> simp[] >>
  TRY (rename1 ‘ReferenceValue r’ >> Cases_on ‘r’) >> simp[] >>
  rpt ((pairarg_tac ORELSE CASE_TAC) >> gvs[]) >>
  qpat_x_assum ‘array_copy_value _ _ _ _ _ = _’ (mp_tac o result_frame_observation 2) >> simp[]
QED

val _ = augment_srw_ss [rewrites [REWRITE_RULE [pairTheory.PAIR_EQ] runtime_abi_value_frame_world]];

Triviality runtime_abi_values_frame_world[simp]:
  ∀tys vs s reach. frame_world (SND (SND (runtime_abi_values env reach s tys vs))) = frame_world s
Proof
  Induct >> Cases_on ‘vs’ >> simp[solidityABITheory.runtime_abi_values_def, LET_THM] >>
  rpt strip_tac >> rpt ((pairarg_tac ORELSE CASE_TAC) >> gvs[]) >>
  qpat_x_assum ‘runtime_abi_value _ _ _ _ _ = _’ (mp_tac o result_frame_observation 2) >> simp[] >>
  metis_tac[pairTheory.SND]
QED

val _ = augment_srw_ss [rewrites [REWRITE_RULE [pairTheory.PAIR_EQ] runtime_abi_values_frame_world]];

Triviality encoded_runtime_values_frame_world[simp]:
  frame_world (SND (encoded_runtime_values env s tys vs)) = frame_world s
Proof
  simp[solidityABITheory.encoded_runtime_values_def, solidityABITheory.encoder_state_def, LET_THM] >>
  rpt ((pairarg_tac ORELSE CASE_TAC) >> gvs[]) >>
  qpat_x_assum ‘runtime_abi_values _ _ _ _ _ = _’ (mp_tac o result_frame_observation 2) >> simp[]
QED

val _ = augment_srw_ss [rewrites [REWRITE_RULE [pairTheory.PAIR_EQ] encoded_runtime_values_frame_world]];

Triviality signature_selector_frame_world:
  (case signature_selector env r s of INL (_,t) => frame_world t | INR (_,t) => frame_world t) = frame_world s
Proof
  simp[signature_selector_def, LET_THM] >>
  pairarg_tac >> gvs[] >>
  rename1 ‘memory_load 64 s = (p,s1)’ >>
  ‘frame_world s1 = frame_world s’ by metis_tac[REWRITE_RULE [pairTheory.PAIR_EQ] memory_frame_world, pairTheory.SND] >>
  ‘(case (case r of MemoryReference _ _ => INL (ReferenceValue r,s1)
           | _ => copy_to_memory env (LENGTH env.type_declarations) (ReferenceValue r) s1) of
      INL (_,t) => frame_world t | INR (_,t) => frame_world t) = frame_world s1’ by
    (Cases_on ‘r’ >> simp[memory_copy_frame_world]) >>
  rpt ((pairarg_tac ORELSE CASE_TAC) >> gvs[]) >>
  imp_res_tac (cj 1 memory_allocation) >> fs[] >>
  qpat_x_assum ‘memory_bytes _ _ = _’ (mp_tac o result_frame_observation 1) >>
  simp[REWRITE_RULE [pairTheory.PAIR_EQ] memory_bytes_frame_world] >> strip_tac >> gvs[]
QED

Triviality packed_value_frame_world:
  frame_world (SND (SND (packed_value env reach s ty v))) = frame_world s
Proof
  Cases_on ‘ty’ >> simp[solidityABITheory.packed_value_def, LET_THM] >>
  rpt ((pairarg_tac ORELSE BasicProvers.TOP_CASE_TAC) >> gvs[]) >>
  imp_res_tac byte_contents_frame_world >>
  rpt (qpat_x_assum ‘runtime_abi_value _ _ _ _ _ = _’ (mp_tac o result_frame_observation 2)) >>
  simp[] >> strip_tac >> gvs[]
QED

Triviality packed_values_frame_world:
  ∀tys vs reach s. frame_world (SND (SND (packed_values env reach s tys vs))) = frame_world s
Proof
  Induct >> Cases_on ‘vs’ >> simp[solidityABITheory.packed_values_def, LET_THM] >>
  rpt gen_tac >> rpt ((pairarg_tac ORELSE CASE_TAC) >> gvs[]) >>
  qpat_x_assum ‘packed_value _ _ _ _ _ = _’ (mp_tac o result_frame_observation 2) >>
  simp[REWRITE_RULE [pairTheory.PAIR_EQ] packed_value_frame_world] >>
  rpt (qpat_x_assum ‘packed_values _ _ _ _ _ = _’ (mp_tac o result_frame_observation 2)) >>
  rw[] >> gvs[]
QED

Triviality packed_encoding_frame_world:
  frame_world (SND (packed_encoding env s tys vs)) = frame_world s
Proof
  simp[solidityABITheory.packed_encoding_def, solidityABITheory.encoder_state_def, LET_THM] >>
  rpt ((pairarg_tac ORELSE CASE_TAC) >> gvs[]) >>
  qpat_x_assum ‘packed_values _ _ _ _ _ = _’ (mp_tac o result_frame_observation 2) >>
  simp[REWRITE_RULE [pairTheory.PAIR_EQ] packed_values_frame_world]
QED

Triviality decode_source_frame_world:
  decode_source s r = INL (bs,len,t) ⇒ frame_world t = frame_world s
Proof
  Cases_on ‘r’ >>
  rw[solidityMemoryTheory.decode_source_def, pairTheory.ELIM_UNCURRY, LET_THM, AllCaseEqs()] >>
  imp_res_tac byte_contents_frame_world >>
  fs[] >> metis_tac[REWRITE_RULE [pairTheory.PAIR_EQ] memory_frame_world, pairTheory.SND]
QED

Triviality decode_reads_frame_world[simp]:
  frame_world (decode_reads r reach s) = frame_world s
Proof
  Cases_on ‘r’ >> simp[solidityMemoryTheory.decode_reads_def, solidityMemoryTheory.memory_touch_def]
QED

val _ = augment_srw_ss [rewrites [REWRITE_RULE [pairTheory.PAIR_EQ] decode_reads_frame_world]];

Triviality catch_result_frame_world:
  try_decode_error kind write_selector data s = INL (value,t) ⇒ frame_world t = frame_world s
Proof
  Cases_on ‘kind’ >>
  simp[try_decode_error_def, LET_THM] >>
  rpt ((pairarg_tac ORELSE CASE_TAC) >> gvs[]) >>
  imp_res_tac (cj 1 memory_allocation) >> fs[] >>
  metis_tac[REWRITE_RULE [pairTheory.PAIR_EQ] memory_frame_world, pairTheory.SND,
            solidityMemoryTheory.memory_write_world, solidityMemoryTheory.memory_write_frame]
QED


Triviality precompile_frame_world:
  eval_precompile st name addr allow_empty decode input = INL (v,out) ⇒
  frame_world out = frame_world st
Proof
  rw[eval_precompile_def, AllCaseEqs()] >> simp[]
QED

Triviality builtin_result_frame_world:
  eval_builtin s b args = INL (v,t) ⇒ frame_world t = frame_world s
Proof
  rw[eval_builtin_def, AllCaseEqs(), LET_THM] >>
  imp_res_tac byte_contents_frame_world >> imp_res_tac packed_call_data_frame_world >>
  imp_res_tac (cj 3 memory_allocation) >> fs[memory_reads] >>
  rpt (pairarg_tac >> gvs[AllCaseEqs(), memory_reads]) >>
  imp_res_tac precompile_frame_world >>
  gvs[memory_reads, solidityMemoryTheory.memory_store_def]
QED

Theorem write_call_data_fields:
  (write_call_data p selector bs st).world = st.world ∧
  (write_call_data p selector bs st).frame = st.frame ∧
  (st.band.violated ⇒ (write_call_data p selector bs st).band.violated) ∧
  (write_call_data p selector bs st).call_outcomes = st.call_outcomes ∧
  (write_call_data p selector bs st).call_trace = st.call_trace
Proof
  simp[write_call_data_def, solidityMemoryTheory.memory_write_def,
       solidityMemoryTheory.memory_touch_def] >>
  rpt (COND_CASES_TAC >> gvs[])
QED

Theorem call_output_band_fields:
  (call_output p len bs st).band.base = st.band.base ∧
  (call_output p len bs st).band.reserve = st.band.reserve ∧
  (call_output p len bs st).world = st.world ∧
  (st.band.violated ⇒ (call_output p len bs st).band.violated)
Proof
  ‘∀a n s. (memory_touch a n s).band.base = s.band.base ∧
           (memory_touch a n s).band.reserve = s.band.reserve ∧
           (s.band.violated ⇒ (memory_touch a n s).band.violated)’ by
    (simp[solidityMemoryTheory.memory_touch_def] >> rw[] >> gvs[]) >>
  ‘∀a data s. (memory_write a data s).band.base = s.band.base ∧
              (memory_write a data s).band.reserve = s.band.reserve ∧
              (s.band.violated ⇒ (memory_write a data s).band.violated)’ by
    simp[solidityMemoryTheory.memory_write_def] >>
  simp[call_output_def, solidityMemoryTheory.memory_write_world,
       solidityMemoryTheory.memory_touch_def] >>
  rpt (COND_CASES_TAC >> gvs[])
QED

Triviality memory_call_helpers[simp]:
  (call_output p len data st).frame = st.frame ∧
  frame_world (forward_revert data st) = frame_world st
Proof
  simp[call_output_def, forward_revert_def] >> IF_CASES_TAC >> simp[]
QED

val _ = augment_srw_ss [rewrites
  [cj 1 write_call_data_fields, cj 2 write_call_data_fields, cj 3 call_output_band_fields,
   REWRITE_RULE [pairTheory.PAIR_EQ] memory_call_helpers]];

Triviality writes_frame_world[simp]:
  ∀p writes st. frame_world (apply_writes p writes st) = frame_world st
Proof
  gen_tac >> Induct >> simp[solidityABITheory.apply_writes_def] >>
  gen_tac >> PairCases_on ‘h’ >> simp[solidityABITheory.apply_writes_def] >>
  fs[]
QED

val _ = augment_srw_ss [rewrites [REWRITE_RULE [pairTheory.PAIR_EQ] writes_frame_world]];

Triviality write_target_static:
  st.frame.static_context ∧ write_target_value env t v st = SOME out ⇒
  frame_world out = frame_world st
Proof
  simp[write_target_value_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> strip_tac >>
  imp_res_tac (cj 5 memory_allocation) >> gvs[]
QED

Triviality write_atom_static:
  st.frame.static_context ∧ write_target env t a st = SOME out ⇒
  frame_world out = frame_world st
Proof
  rw[write_target_def, AllCaseEqs()] >> imp_res_tac write_target_static >> gvs[]
QED

Triviality reset_static:
  st.frame.static_context ⇒ frame_world (reset_target fuel env t ty st gas).state = frame_world st
Proof
  strip_tac >> simp[reset_target_def] >>
  rpt (split_inner_case >> gvs[]) >>
  imp_res_tac write_target_static >>
  imp_res_tac (SIMP_RULE bool_ss [] (Q.SPEC ‘T’ (cj 1 solidityStorageTheory.clear_storage_checked_static))) >> gvs[]
QED

Triviality copy_raw_bytes_static:
  frame_world (SND (copy_bytes_to_storage addr slot v from_calldata T st)) = frame_world st
Proof
  Cases_on ‘v’ >> simp[solidityMemoryTheory.copy_bytes_to_storage_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  rpt (split_inner_case >> gvs[pairTheory.ELIM_UNCURRY, memory_reads])
QED

Triviality storage_bytes_static:
  copy_storage_bytes accounts src dst T = INL accounts' ⇒ accounts' = accounts
Proof
  Cases_on ‘src’ >> Cases_on ‘dst’ >> simp[solidityStorageTheory.copy_storage_bytes_def] >>
  rpt (split_inner_case >> gvs[])
QED

Triviality copy_bytes_mode_static[simp]:
  frame_world (SND (copy_byte_contents_mode T v dst st)) = frame_world st
Proof
  Cases_on ‘dst’ >> simp[solidityMemoryTheory.copy_byte_contents_mode_def] >>
  rpt (split_inner_case >> gvs[REWRITE_RULE [pairTheory.PAIR_EQ] copy_raw_bytes_static]) >>
  imp_res_tac byte_contents_frame_world >> imp_res_tac storage_bytes_static >>
  gvs[REWRITE_RULE [pairTheory.PAIR_EQ] copy_raw_bytes_static]
QED

Triviality copy_bytes_static:
  st.frame.static_context ⇒ frame_world (SND (copy_byte_contents v dst st)) = frame_world st
Proof
  simp[solidityMemoryTheory.copy_byte_contents_def, REWRITE_RULE [pairTheory.PAIR_EQ] copy_bytes_mode_static]
QED

Triviality storage_copy_reads_frame_world:
  frame_world (SND (source_length ty v st)) = frame_world st ∧
  frame_world (SND (source_part env ty v i st)) = frame_world st
Proof
  conj_tac >>
  Cases_on ‘v’ >> simp[solidityABITheory.source_length_def, solidityABITheory.source_part_def] >>
  Cases_on ‘r’ >>
  simp[LET_THM, pairTheory.ELIM_UNCURRY,
       REWRITE_RULE [pairTheory.PAIR_EQ] (cj 3 array_access_frame_world)] >>
  rpt (split_inner_case >> gvs[])
QED

Triviality scalar_copy_static:
  ∀static env addr data src dst v cache word i n st.
    static ⇒
    frame_world (SND (store_scalar_elements static env addr data src dst v cache word i n st)) =
      frame_world st
Proof
  ho_match_mp_tac solidityABITheory.store_scalar_elements_ind >> rpt strip_tac >>
  ‘static = T’ by simp[] >> gvs[] >>
  once_rewrite_tac[solidityABITheory.store_scalar_elements_def] >>
  simp[LET_THM, pairTheory.ELIM_UNCURRY] >>
  rpt (split_inner_case >> gvs[]) >>
  rpt (qpat_x_assum ‘source_part _ _ _ _ _ = _’ (mp_tac o result_frame_observation 1)) >>
  simp[REWRITE_RULE [pairTheory.PAIR_EQ] storage_copy_reads_frame_world]
QED

Triviality store_storage_static:
  (∀static env fuel addr slot layout src dst v st.
     static ⇒
     frame_world (SND (store_storage_value static env fuel addr slot layout src dst v st)) =
       frame_world st) ∧
  (∀static env fuel addr data layout src dst v i n st.
     static ⇒
     frame_world (SND (store_storage_elements static env fuel addr data layout src dst v i n st)) =
       frame_world st) ∧
  (∀static env fuel addr slot layout field_layout fields v j st.
     static ⇒
     frame_world (SND (store_storage_fields static env fuel addr slot layout field_layout fields v j st)) =
       frame_world st)
Proof
  ho_match_mp_tac solidityABITheory.store_storage_value_ind >>
  rpt strip_tac >> ‘static = T’ by simp[] >> gvs[] >>
  once_rewrite_tac[solidityABITheory.store_storage_value_def] >>
  simp[LET_THM, pairTheory.ELIM_UNCURRY]
  >~ [‘same_storage v addr slot’] >-
   (Cases_on ‘same_storage v addr slot’ >> gvs[] >>
    IF_CASES_TAC >> gvs[] >>
    Cases_on ‘byte_sequence_type dst’ >>
    gvs[REWRITE_RULE [pairTheory.PAIR_EQ] copy_bytes_mode_static] >>
    Cases_on ‘src’ >> gvs[] >> Cases_on ‘dst’ >> gvs[]
    >~ [‘source_length’] >-
     (qmatch_goalsub_rename_tac ‘source_length src_ty v st’ >>
      Cases_on ‘source_length src_ty v st’ >> gvs[] >>
      rename1 ‘source_length _ _ _ = (len,mid)’ >> Cases_on ‘len’ >> gvs[] >>
      qpat_x_assum ‘source_length _ _ _ = _’ (mp_tac o result_frame_observation 1) >>
      simp[REWRITE_RULE [pairTheory.PAIR_EQ] storage_copy_reads_frame_world] >>
      strip_tac >>
      IF_CASES_TAC >> gvs[] >>
      rpt (split_inner_case >> gvs[]) >>
      imp_res_tac (SIMP_RULE bool_ss [] (Q.SPEC ‘T’ (cj 4 solidityStorageTheory.clear_storage_checked_static))) >>
      gvs[REWRITE_RULE [pairTheory.PAIR_EQ] (SIMP_RULE bool_ss [] (Q.SPEC ‘T’ scalar_copy_static))]) >>
    rpt (split_inner_case >> gvs[]))
  >~ [‘storage_element_location’] >-
   (Cases_on ‘n = 0’ >> gvs[] >>
    Cases_on ‘storage_element_location env data dst i’ >> gvs[] >>
    rpt (split_inner_case >> gvs[]) >>
    rpt (qpat_x_assum ‘source_part _ _ _ _ _ = _’ (mp_tac o result_frame_observation 1)) >>
    simp[REWRITE_RULE [pairTheory.PAIR_EQ] storage_copy_reads_frame_world]) >>
  rpt (split_inner_case >> gvs[solidityABITheory.store_storage_word_def]) >>
  rpt (qpat_x_assum ‘source_part _ _ _ _ _ = _’ (mp_tac o result_frame_observation 1)) >>
  simp[REWRITE_RULE [pairTheory.PAIR_EQ] storage_copy_reads_frame_world] >>
  rpt strip_tac >> gvs[]
QED

val static_store_frame_rewrites = REWRITE_RULE [pairTheory.PAIR_EQ]
  (SIMP_RULE bool_ss [] (Q.SPEC ‘T’ (cj 1 store_storage_static)));

Triviality copy_array_static:
  frame_world (SND (copy_to_storage env fuel overlap_guard ty v dst T st)) = frame_world st
Proof
  Cases_on ‘dst’ >> simp[solidityABITheory.copy_to_storage_def] >>
  rpt (split_inner_case >> gvs[static_store_frame_rewrites]) >>
  pairarg_tac >> gvs[] >>
  rpt (split_inner_case >> gvs[static_store_frame_rewrites]) >>
  pairarg_tac >> gvs[] >>
  rpt (split_inner_case >> gvs[static_store_frame_rewrites]) >>
  qpat_x_assum ‘materialize_storage _ _ _ _ _ _ _ = _’ (fn eq =>
    mp_tac (REWRITE_RULE [eq] (PART_MATCH (#2 o TypeBase.dest_case o lhs)
      (cj 1 stored_copy_frame_world) (lhs (concl eq))))) >>
  rpt (qpat_x_assum ‘store_storage_value _ _ _ _ _ _ _ _ _ _ = _’
    (mp_tac o result_frame_observation 1)) >>
  qpat_x_assum ‘memory_load 64 _ = _’ (mp_tac o result_frame_observation 1) >>
  simp[static_store_frame_rewrites] >> rpt strip_tac >> gvs[]
QED

Triviality allocate_encoding_frame_world:
  frame_world st = frame_world entry ⇒
  frame_world (allocate_encoding x ty prefix bs spill entry st gas).state = frame_world entry
Proof
  strip_tac >> simp[allocate_encoding_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  imp_res_tac (cj 1 memory_allocation) >> gvs[]
QED

Triviality encoding_selector_frame_world:
  (case encoding_selector env sel st of INL (_,out) => frame_world out
   | INR (_,out) => frame_world out) = frame_world st
Proof
  simp[encoding_selector_def] >>
  rpt (split_inner_case >> gvs[signature_selector_frame_world])
QED

Triviality abi_encode_frame_world:
  frame_world (abi_encode env x ty sel tys args st gas).state = frame_world st ∧
  frame_world (abi_encode_packed env x ty tys args st gas).state = frame_world st
Proof
  conj_tac >>
  simp[abi_encode_def, abi_encode_packed_def, LET_THM] >>
  rpt ((pairarg_tac ORELSE split_inner_case) >> gvs[]) >>
  rpt (qpat_x_assum ‘encoding_selector _ _ _ = _’ (fn eq =>
    mp_tac (REWRITE_RULE [eq] (PART_MATCH (#2 o TypeBase.dest_case o lhs) encoding_selector_frame_world (lhs (concl eq)))))) >>
  rpt (qpat_x_assum ‘encoded_runtime_values _ _ _ _ = _’ (mp_tac o result_frame_observation 1)) >>
  rpt (qpat_x_assum ‘packed_encoding _ _ _ _ = _’ (mp_tac o result_frame_observation 1)) >>
  rw[REWRITE_RULE [pairTheory.PAIR_EQ] packed_encoding_frame_world] >>
  gvs[REWRITE_RULE [pairTheory.PAIR_EQ] allocate_encoding_frame_world]
QED

Triviality static_call_world:
  fr.static_context ∧ value = 0 ∧
  select_source_call kind target data value limit fr w outcomes sites =
    INL (r,rest,sites') ⇒ source_call_world w r = w
Proof
  strip_tac >>
  drule solidityEVMBoundaryPropsTheory.select_source_call_static >> simp[]
QED

Triviality call_transfer_static:
  st.frame.static_context ⇒
  frame_world (call_transfer allow x ty target value st gas).state = frame_world st
Proof
  strip_tac >> simp[call_transfer_def, LET_THM] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  imp_res_tac static_call_world >> gvs[define_binding_def]
QED

Triviality low_level_call_data_frame_world:
  low_level_call_data kind value d st = INL (bs, out) ⇒ frame_world out = frame_world st
Proof
  Cases_on ‘d’ >> simp[low_level_call_data_def]
  >- (strip_tac >> drule packed_call_data_frame_world >> simp[])
  >- (Cases_on ‘r’ >> simp[] >>
      TRY (IF_CASES_TAC >> simp[]) >>
      strip_tac >> gvs[] >>
      FIRST [drule packed_call_data_frame_world, drule byte_contents_frame_world] >> simp[]) >>
  strip_tac >> drule packed_call_data_frame_world >> simp[]
QED

Triviality low_level_static_context:
  st.frame.static_context ⇒
  frame_world (call_low_level x ty kind target value g data st gas).state = frame_world st
Proof
  strip_tac >> simp[call_low_level_def, LET_THM] >>
  high_operand_step >> high_operand_step >> high_operand_step >>
  high_operand_step >> high_operand_step >> high_operand_step >>
  rpt (BasicProvers.CASE_TAC >> gvs[]) >>
  imp_res_tac low_level_call_data_frame_world >> gvs[] >>
  imp_res_tac static_call_world >> gvs[] >>
  imp_res_tac materialize_revert_frame_world >> gvs[]
QED

Triviality external_static_context:
  st.frame.static_context ⇒
  frame_world (call_external_mode catching env x ty kind selector params rets
                  target value g args st gas).state = frame_world st
Proof
  strip_tac >>
  simp[call_external_mode_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  TRY (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  TRY (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  TRY (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  TRY (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  TRY (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  rpt (qpat_x_assum ‘encoded_runtime_values _ _ _ _ = _’ (mp_tac o result_frame_observation 1)) >>
  rw[] >> gvs[] >>
  imp_res_tac static_call_world >> gvs[] >>
  imp_res_tac materialize_arguments_frame_world >> imp_res_tac allocation_finalized >> gvs[] >>
  rpt (IF_CASES_TAC >> gvs[])
QED

Triviality event_part_frame_world:
  frame_world (SND (SND (event_part env reach st ty v))) = frame_world st
Proof
  PURE_REWRITE_TAC [solidityABITheory.event_part_def, LET_THM] >>
  rpt ((pairarg_tac ORELSE CASE_TAC) >> gvs[]) >>
  qpat_x_assum ‘runtime_abi_value _ _ _ _ _ = _’ (mp_tac o result_frame_observation 2) >>
  simp[]
QED

Triviality event_parts_frame_world:
  ∀args reach st. frame_world (SND (SND (SND (event_parts env reach st args)))) = frame_world st
Proof
  Induct >> simp[solidityABITheory.event_parts_def] >>
  gen_tac >> PairCases_on ‘h’ >> simp[solidityABITheory.event_parts_def, LET_THM] >>
  rpt strip_tac >> rpt ((pairarg_tac ORELSE CASE_TAC) >> gvs[]) >>
  qpat_x_assum ‘event_part _ _ _ _ _ = _’ (mp_tac o result_frame_observation 2) >>
  simp[REWRITE_RULE [pairTheory.PAIR_EQ] event_part_frame_world] >>
  metis_tac[pairTheory.SND]
QED

Triviality write_at_each_frame_world:
  ∀temps st. frame_world (SND (write_at_each temps st)) = frame_world st
Proof
  Induct >> simp[solidityABITheory.write_at_each_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  rpt strip_tac >> gvs[]
QED

Triviality event_state_frame_world:
  event_state st temps reach input = INL out ⇒ frame_world out = frame_world input
Proof
  simp[solidityABITheory.event_state_def, solidityABITheory.encoder_state_def, LET_THM] >>
  rpt (CASE_TAC >> gvs[]) >> rpt (pairarg_tac >> gvs[]) >>
  rw[] >>
  qpat_x_assum ‘write_at_each _ _ = _’ (mp_tac o result_frame_observation 1) >>
  simp[REWRITE_RULE [pairTheory.PAIR_EQ] write_at_each_frame_world]
QED

Triviality event_log_frame_world:
  frame_world (SND (event_log env st logger topic args)) = frame_world st
Proof
  PURE_REWRITE_TAC [solidityABITheory.event_log_def, LET_THM] >>
  rpt ((pairarg_tac ORELSE CASE_TAC) >> gvs[]) >>
  imp_res_tac event_state_frame_world >>
  qpat_x_assum ‘event_parts _ _ _ _ = _’ (mp_tac o result_frame_observation 3) >>
  simp[REWRITE_RULE [pairTheory.PAIR_EQ] event_parts_frame_world] >>
  rpt (qpat_x_assum ‘runtime_abi_values _ _ _ _ _ = _’ (mp_tac o result_frame_observation 2)) >>
  rw[] >> gvs[]
QED

Triviality operation_result_static:
  frame_world (case eval_operation env st op of
      INL (v,out) => normal_result (define_binding x ty v out) gas
    | INR c => abrupt_result c st gas).state = frame_world st
Proof
  Cases_on ‘eval_operation env st op’ >> simp[] >>
  rename1 ‘INL result’ >> PairCases_on ‘result’ >> gvs[] >> imp_res_tac operation_frame_world >> gvs[]
QED

Triviality static_simple_stmt:
  st.frame.static_context ⇒ frame_world (simple_stmt n env cmd st gas).state = frame_world st
Proof
  strip_tac >> Cases_on ‘cmd’ >>
  TRY (rename1 ‘DefineStmt x ty op’ >> Cases_on ‘op’) >>
  PURE_ONCE_REWRITE_TAC [simple_stmt_def] >>
  PURE_REWRITE_TAC (map TypeBase.case_def_of
    [“:core_stmt”]) >> BETA_TAC >>
  PURE_REWRITE_TAC (map TypeBase.case_def_of
    [“:core_operation”, “:navigation”]) >> BETA_TAC >>
  TRY (MATCH_ACCEPT_TAC operation_result_static) >>
  ASM_SIMP_TAC std_ss [LET_THM, pairTheory.ELIM_UNCURRY,
    emit_event_def, call_create_def, self_destruct_stmt_def,
    push_storage_array_def, pop_storage_array_def]
  >>~- ([‘call_transfer _ _ _ _ _ _ _’],
        simp[REWRITE_RULE [pairTheory.PAIR_EQ] call_transfer_static])
  >>~- ([‘call_external_mode _ _ _ _ _ _ _ _ _ _ _ _ _ _’],
        simp[REWRITE_RULE [pairTheory.PAIR_EQ] external_static_context])
  >>~- ([‘call_low_level _ _ _ _ _ _ _ _ _’],
        simp[REWRITE_RULE [pairTheory.PAIR_EQ] low_level_static_context]) >>
  simp[reset_static, REWRITE_RULE [pairTheory.PAIR_EQ] abi_encode_frame_world] >>
  TRY (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  TRY (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  TRY (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  rpt ((pairarg_tac ORELSE BasicProvers.TOP_CASE_TAC) >> simp[LET_THM, pairTheory.ELIM_UNCURRY]) >>
  imp_res_tac write_atom_static >>
  imp_res_tac write_target_static >>
  imp_res_tac array_access_frame_world >> imp_res_tac builtin_result_frame_world >>
  imp_res_tac new_memory_array_frame_world >> imp_res_tac (cj 1 zero_value_frame_world) >>
  imp_res_tac memory_allocation >> imp_res_tac materialize_arguments_frame_world >>
  imp_res_tac decode_source_frame_world >>
  imp_res_tac materialize_revert_frame_world >> imp_res_tac catch_result_frame_world >>
  rpt (qpat_x_assum ‘copy_to_memory _ _ _ _ = _’ (fn eq =>
    mp_tac (REWRITE_RULE [eq] (PART_MATCH (#2 o TypeBase.dest_case o lhs)
      memory_copy_frame_world (lhs (concl eq)))))) >>
  gvs (copy_bytes_static :: map (SIMP_RULE std_ss [pairTheory.PAIR_EQ] o BETA_RULE)
    [call_transfer_static, external_static_context, low_level_static_context, reset_static]) >>
  rpt (qpat_x_assum ‘encoded_runtime_values _ _ _ _ = _’ (mp_tac o result_frame_observation 1)) >>
  rpt (qpat_x_assum ‘event_log _ _ _ _ _ = _’ (mp_tac o result_frame_observation 1)) >>
  rpt (qpat_x_assum ‘copy_byte_contents _ _ _ = _’ (mp_tac o result_frame_observation 1)) >>
  rpt (qpat_x_assum ‘copy_to_storage _ _ _ _ _ _ T _ = _’
    (mp_tac o result_frame_observation 1)) >>
  simp[REWRITE_RULE [pairTheory.PAIR_EQ] event_log_frame_world,
       REWRITE_RULE [pairTheory.PAIR_EQ] copy_bytes_static,
       REWRITE_RULE [pairTheory.PAIR_EQ] copy_array_static] >>
  rw[] >> gvs[] >>
  imp_res_tac operation_frame_world >> gvs[] >>
  rename1 ‘eval_atom _ _ = SOME v’ >> Cases_on ‘v’ >> gvs[] >>
  rpt (BasicProvers.FULL_CASE_TAC >> gvs[]) >>
  imp_res_tac memory_allocation >> imp_res_tac new_memory_array_frame_world >> gvs[]
QED


Triviality eval_assembly_static_world:
  st.frame.static_context ⇒
  (eval_assembly n env code refs st gas).state.frame = st.frame ∧
  (eval_assembly n env code refs st gas).state.world = st.world
Proof
  strip_tac >>
  simp[eval_assembly_def] >>
  rpt ((pairarg_tac ORELSE BasicProvers.TOP_CASE_TAC) >> gvs[]) >>
  rename1 ‘assembly_inputs env st refs = SOME (scope,literals)’ >>
  qmatch_goalsub_abbrev_tac ‘assembly_result env refs st result gas’ >>
  ‘assembly_world result.machine = st.world’ by
    (mp_tac (Q.INST [‘n’ |-> ‘n’, ‘m’ |-> ‘assembly_machine st scope with gas_observations := gas’,
       ‘code’ |-> ‘yul_substitute_stmts literals code’,
       ‘extra’ |-> ‘if (lookup_account st.frame.code_address st.world.accounts).code = []
                    then [YCodeSize; YCodeCopy] else []’] run_yul_static_frame_world) >>
     simp[Abbr ‘result’, assembly_world_def, assembly_machine_def,
          solidityStateTheory.source_world_component_equality, yul_substitute_stmt_checked]) >>
  Cases_on ‘result.completion’ >>
  simp[assembly_result_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[])
QED

Triviality source_evaluation_static:
  (∀n env ss st gas. st.frame.static_context ⇒
    frame_world (eval_block n env ss st gas).state = frame_world st) ∧
  (∀n env s st gas. st.frame.static_context ⇒
    frame_world (eval_stmt n env s st gas).state = frame_world st) ∧
  (∀n env pre c bd st gas. st.frame.static_context ⇒
    frame_world (eval_loop n env pre c bd st gas).state = frame_world st) ∧
  (∀n env fn_id vs st gas. st.frame.static_context ⇒
    frame_world (invoke_source n env fn_id vs st gas).state = frame_world st)
Proof
  ho_match_mp_tac eval_block_ind >>
  rpt conj_tac >> rpt gen_tac >> TRY strip_tac >>
  PURE_ONCE_REWRITE_TAC [eval_block_def] >>
  simp[LET_THM, pop_result_def, push_scope_def, restore_caller_def,
       pairTheory.ELIM_UNCURRY] >>
  ‘∀x ty r. frame_world (bind_call_result x ty r).state = frame_world r.state’ by
    (rpt gen_tac >> Cases_on ‘r.completion’ >>
     simp[bind_call_result_def]) >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[pop_result_def, push_scope_def, restore_caller_def, enter_procedure_def]) >>
  gvs[SIMP_RULE std_ss [pairTheory.PAIR_EQ] (BETA_RULE static_simple_stmt), eval_assembly_static_world] >>
  metis_tac[]
QED


Theorem invoke_source_static_preserves:
  st.frame.static_context ⇒
  (invoke_source n env fn_id vs st gas).state.frame = st.frame ∧
  (invoke_source n env fn_id vs st gas).state.world = st.world
Proof
  simp[REWRITE_RULE [pairTheory.PAIR_EQ] (cj 4 source_evaluation_static)]
QED
