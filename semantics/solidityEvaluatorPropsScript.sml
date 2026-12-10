(* Compositional evaluator equations and fuel stability: a result that is not fuel-truncated
 * is unchanged by more fuel. The environment and state are universally
 * quantified, so the statements carry over unchanged once external answers are
 * supplied through them.
 *)
Theory solidityEvaluatorProps
Ancestors
  solidityEvaluator yulEvaluatorProps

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
  Cases_on ‘st.frame.static_context’ >> gvs[] >>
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
  Cases_on ‘clear_storage_value env (n + LENGTH env.type_declarations)
    st.world.accounts addr data offset element = INR FuelExhausted’
  >- gvs[abrupt_result_def] >>
  ‘clear_storage_value env (m + LENGTH env.type_declarations)
    st.world.accounts addr data offset element =
   clear_storage_value env (n + LENGTH env.type_declarations)
    st.world.accounts addr data offset element’ by
    (irule (cj 1 solidityStorageTheory.clear_storage_fuel_stable) >> simp[]) >>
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
  Cases_on ‘st.frame.static_context’ >> gvs[] >>
  Cases_on ‘clear_storage_value env (n + LENGTH env.type_declarations)
    st.world.accounts addr slot offset stored_ty = INR FuelExhausted’
  >- gvs[abrupt_result_def] >>
  ‘clear_storage_value env (m + LENGTH env.type_declarations)
    st.world.accounts addr slot offset stored_ty =
   clear_storage_value env (n + LENGTH env.type_declarations)
    st.world.accounts addr slot offset stored_ty’ by
    (irule (cj 1 solidityStorageTheory.clear_storage_fuel_stable) >> simp[]) >>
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
  (∀env fuel addr slot layout src dst v st m.
     FST (store_storage_value env fuel addr slot layout src dst v st) ≠
       INR FuelExhausted ∧ fuel ≤ m ⇒
     store_storage_value env m addr slot layout src dst v st =
       store_storage_value env fuel addr slot layout src dst v st) ∧
  (∀env fuel addr data layout src dst v i n st m.
     FST (store_storage_elements env fuel addr data layout src dst v i n st) ≠
       INR FuelExhausted ∧ fuel ≤ m ⇒
     store_storage_elements env m addr data layout src dst v i n st =
       store_storage_elements env fuel addr data layout src dst v i n st) ∧
  (∀env fuel addr slot layout field_layout fields v j st m.
     FST (store_storage_fields env fuel addr slot layout field_layout fields v j st) ≠
       INR FuelExhausted ∧ fuel ≤ m ⇒
     store_storage_fields env m addr slot layout field_layout fields v j st =
       store_storage_fields env fuel addr slot layout field_layout fields v j st)
Proof
  ho_match_mp_tac solidityABITheory.store_storage_value_ind >> rpt strip_tac >>
  qpat_x_assum ‘FST _ ≠ INR FuelExhausted’ mp_tac
  >~ [‘store_storage_value env _ addr slot layout src dst v st = _’] >-
   (once_rewrite_tac[solidityABITheory.store_storage_value_def] >>
    Cases_on ‘same_storage v addr slot’ >> simp[] >>
    IF_CASES_TAC >> simp[] >>
    Cases_on ‘byte_sequence_type dst’ >> simp[] >>
    Cases_on ‘dst’ >> simp[] >> Cases_on ‘src’ >> simp[LET_THM] >>
    rpt BasicProvers.TOP_CASE_TAC >> gvs[] >>
    rpt strip_tac >> gvs[] >>
    spose_not_then strip_assume_tac >> gvs[] >>
    imp_res_tac solidityStorageTheory.shrink_storage_array_fuel_stable >> gvs[] >>
    rpt (first_x_assum (drule_at_then Any assume_tac)) >> gvs[])
  >~ [‘store_storage_elements env _ addr data layout src dst v i n st = _’] >-
   (once_rewrite_tac[solidityABITheory.store_storage_value_def] >>
    Cases_on ‘n = 0’ >> simp[] >>
    rpt BasicProvers.TOP_CASE_TAC >> gvs[] >>
    rpt strip_tac >> gvs[] >>
    spose_not_then strip_assume_tac >> gvs[] >>
    imp_res_tac solidityStorageTheory.shrink_storage_array_fuel_stable >> gvs[] >>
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
  (∀env fuel accounts addr src ty slot vslot m.
     storage_contains env fuel accounts addr src ty slot vslot ≠ INR FuelExhausted ∧
     fuel ≤ m ⇒
     storage_contains env m accounts addr src ty slot vslot =
       storage_contains env fuel accounts addr src ty slot vslot) ∧
  (∀env fuel accounts addr src element data slots vslot n m.
     storage_contains_elements env fuel accounts addr src element data slots vslot n ≠
       INR FuelExhausted ∧ fuel ≤ m ⇒
     storage_contains_elements env m accounts addr src element data slots vslot n =
       storage_contains_elements env fuel accounts addr src element data slots vslot n) ∧
  (∀env fuel accounts addr src slot layout fields vslot m.
     storage_contains_fields env fuel accounts addr src slot layout fields vslot ≠
       INR FuelExhausted ∧ fuel ≤ m ⇒
     storage_contains_fields env m accounts addr src slot layout fields vslot =
       storage_contains_fields env fuel accounts addr src slot layout fields vslot)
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

Theorem copy_to_storage_fuel_stable[local]:
  FST (copy_to_storage env n guarded src v dst static st) ≠ INR FuelExhausted ∧ n ≤ m ⇒
  copy_to_storage env m guarded src v dst static st =
  copy_to_storage env n guarded src v dst static st
Proof
  strip_tac >>
  drule_at_then Any assume_tac (cj 1 storage_contains_fuel_stable) >>
  drule_at_then Any assume_tac (cj 1 materialize_storage_fuel_stable) >>
  drule_at_then Any assume_tac (cj 1 store_storage_value_fuel_stable) >>
  gvs[solidityABITheory.copy_to_storage_def, pairTheory.UNCURRY] >> BasicProvers.EVERY_CASE_TAC >> gvs[]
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
 * completions, including invalid execution in a static frame, propagate.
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
