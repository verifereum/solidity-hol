Theory solidityTypeSafety
Ancestors
  solidityCoreWf solidityCoreSafety solidityScalar solidityEvaluator solidityEvaluatorProps

Definition core_bindings_typed_def:
  core_bindings_typed has_core_type ctx scopes ⇔
    ∀x ty. ALOOKUP ctx.bindings x = SOME ty ⇒
      ∃b. lookup_binding x scopes = SOME b ∧
          b.binding_type = ty ∧ has_core_type ty b.binding_value
End

Triviality ast_key_injective:
  ast_key x = ast_key y ⇔ x = y
Proof
  Cases_on ‘x’ >> Cases_on ‘y’ >> simp[ast_key_def]
QED

Theorem core_bindings_typed_define:
  core_bindings_typed has_core_type ctx st.scopes ∧ has_core_type ty v ⇒
  core_bindings_typed has_core_type (bind_core_id x ty ctx)
    (define_binding x ty v st).scopes
Proof
  rw[core_bindings_typed_def, bind_core_id_def, define_binding_def,
     alistTheory.ALOOKUP_def] >>
  Cases_on ‘st.scopes’ >>
  gvs[bind_local_def, ast_key_injective, lookup_binding_def,
      finite_mapTheory.FLOOKUP_UPDATE, AllCaseEqs()] >>
  metis_tac[]
QED

Theorem core_bindings_typed_push_scope:
  core_bindings_typed has_core_type ctx (push_scope st).scopes ⇔
  core_bindings_typed has_core_type ctx st.scopes
Proof
  simp[core_bindings_typed_def, push_scope_def, lookup_binding_def]
QED

Theorem eval_core_atom_typed:
  core_bindings_typed has_core_type ctx scopes ∧
  (∀scalar_ty s. scalar_has_type env scalar_ty s ⇒
                 has_core_type (SingleType scalar_ty) (ScalarValue s)) ∧
  wf_core_atom env ctx ty atom ⇒
    ∃v. eval_atom scopes atom = SOME v ∧ has_core_type ty v
Proof
  Cases_on ‘atom’ >> Cases_on ‘ty’ >>
  rw[wf_core_atom_def, eval_atom_def, core_bindings_typed_def] >>
  res_tac >> simp[]
QED

Theorem eval_core_atoms_typed:
  core_bindings_typed has_core_type ctx scopes ∧
  (∀scalar_ty s. scalar_has_type env scalar_ty s ⇒
                 has_core_type (SingleType scalar_ty) (ScalarValue s)) ∧
  wf_core_atoms env ctx tys atoms ⇒
    ∃vs. eval_atoms scopes atoms = SOME vs ∧ LIST_REL has_core_type tys vs
Proof
  qid_spec_tac ‘atoms’ >>
  Induct_on ‘tys’ >> Cases_on ‘atoms’ >>
  simp[wf_core_atoms_def, eval_atoms_def] >>
  gen_tac >> strip_tac >>
  rename1 ‘wf_core_atoms env ctx tys tail’ >>
  drule_all eval_core_atom_typed >> strip_tac >>
  qpat_x_assum ‘∀xs. _ ⇒ ∃vs. _’ (qspec_then ‘tail’ mp_tac) >>
  impl_tac >- simp[] >>
  strip_tac >> simp[]
QED

Triviality scalar_operator_signature_operand_types:
  core_scalar_type env ty ∧
  scalar_operator_signature oper ty = SOME (tys, result) ⇒
  EVERY (core_scalar_type env) tys
Proof
  ‘core_scalar_type env (UintT 256)’ by
    simp[core_scalar_type_def, solidityASTTheory.is_value_type_def,
         solidityASTTheory.valid_type_shape_def,
         solidityASTTheory.valid_int_width_def, function_type_ok_def,
         declared_type_ok_def] >>
  Cases_on ‘oper’ >>
  rw[scalar_operator_signature_def, AllCaseEqs()] >> gvs[]
QED

Triviality scalar_value_has_type:
  core_scalar_type env ty ∧ value_has_type env (SingleType ty) v ⇒
  ∃s. v = ScalarValue s ∧ scalar_has_type env ty s
Proof
  Cases_on ‘v’ >> simp[value_has_type_def] >>
  rename1 ‘ReferenceValue r’ >> Cases_on ‘r’ >> Cases_on ‘ty’ >>
  simp[value_has_type_def, core_scalar_type_def,
       solidityASTTheory.is_value_type_def]
QED

Triviality scalar_values_typed:
  EVERY (core_scalar_type env) tys ∧
  LIST_REL (value_has_type env) (MAP SingleType tys) vs ⇒
  ∃ss. scalar_values vs = SOME ss ∧ scalars_have_types env tys ss
Proof
  qid_spec_tac ‘vs’ >> Induct_on ‘tys’ >> Cases_on ‘vs’ >>
  simp[scalar_values_def, scalars_have_types_def] >>
  rpt strip_tac >>
  drule_all scalar_value_has_type >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  simp[scalar_values_def, scalars_have_types_def]
QED

Theorem eval_scalar_core_operation_typed:
  core_bindings_typed (value_has_type env) ctx scopes ∧
  wf_core_operation env ctx annotation (ScalarOperation ty mode oper atoms) ⇒
  (∃v. eval_pure_operation env scopes (ScalarOperation ty mode oper atoms) =
          ValueOk v ∧ value_has_type env annotation v) ∨
  (∃code. eval_pure_operation env scopes (ScalarOperation ty mode oper atoms) =
          ValueAbrupt (PanicCompletion code))
Proof
  Cases_on ‘scalar_operator_signature oper ty’ >>
  gvs[wf_core_operation_def] >> Cases_on ‘x’ >>
  rw[wf_core_operation_def] >> gvs[] >>
  drule_all scalar_operator_signature_operand_types >> strip_tac >>
  drule_then assume_tac
    (Q.INST [‘has_core_type’ |-> ‘value_has_type env’]
       eval_core_atoms_typed |> SIMP_RULE (srw_ss()) [value_has_type_def]) >>
  first_x_assum drule >> strip_tac >>
  drule_all scalar_values_typed >> strip_tac >>
  drule_all eval_scalar_operation_progress >>
  Cases_on ‘eval_scalar_operation env ty mode oper ss’ >>
  simp[eval_pure_operation_def, scalar_outcome_value_def, value_has_type_def] >>
  metis_tac[eval_scalar_operation_canonical]
QED

Theorem eval_stmt_scalar_definition_typed:
  core_bindings_typed (value_has_type env) ctx st.scopes ∧
  wf_core_stmt env ctx (DefineStmt x ty (ScalarOperation t mode oper atoms)) ⇒
  (∃v. eval_stmt n env (DefineStmt x ty (ScalarOperation t mode oper atoms))
          st gas = normal_result (define_binding x ty v st) gas ∧
       core_bindings_typed (value_has_type env) (bind_core_id x ty ctx)
          (define_binding x ty v st).scopes) ∨
  (∃code. eval_stmt n env (DefineStmt x ty (ScalarOperation t mode oper atoms))
           st gas = abrupt_result (PanicCompletion code) st gas)
Proof
  simp[wf_core_stmt_def, wf_core_stmts_def, check_core_stmts_def,
       optionTheory.IS_SOME_EXISTS, AllCaseEqs(), PULL_EXISTS] >>
  strip_tac >> drule_all eval_scalar_core_operation_typed >>
  strip_tac >>
  simp[eval_block_def, simple_stmt_def, eval_operation_def, outcome_result_def] >>
  metis_tac[core_bindings_typed_define]
QED

Theorem branch_of_typed:
  core_bindings_typed (value_has_type env) ctx st.scopes ∧
  wf_core_atom env ctx (SingleType BoolT) c ⇒
  ∃b. branch_of st c = SOME b
Proof
  disch_then strip_assume_tac >>
  drule_all (Q.INST [‘has_core_type’ |-> ‘value_has_type env’]
              eval_core_atom_typed |> SIMP_RULE (srw_ss()) [value_has_type_def]) >>
  strip_tac >>
  ‘core_scalar_type env BoolT’ by
    simp[core_scalar_type_def, solidityASTTheory.is_value_type_def,
         solidityASTTheory.valid_type_shape_def, function_type_ok_def,
         declared_type_ok_def] >>
  drule_all scalar_value_has_type >>
  rw[branch_of_def, scalar_has_type_cases] >> simp[]
QED

Theorem eval_stmt_return_typed:
  core_bindings_typed has_core_type ctx st.scopes ∧
  (∀ty s. scalar_has_type env ty s ⇒ has_core_type (SingleType ty) (ScalarValue s)) ∧
  wf_core_stmt env ctx (ReturnStmt atoms) ⇒
  ∃vs. eval_stmt n env (ReturnStmt atoms) st gas =
         abrupt_result (ReturnCompletion vs) st gas ∧
       LIST_REL has_core_type (MAP SingleType ctx.returns) vs
Proof
  simp[wf_core_stmt_def, wf_core_stmts_def, check_core_stmts_def,
       optionTheory.IS_SOME_EXISTS, AllCaseEqs(), PULL_EXISTS] >>
  strip_tac >> drule_all eval_core_atoms_typed >>
  rw[eval_block_def, simple_stmt_def] >> qexists_tac ‘vs’ >> simp[]
QED

Triviality values_have_types_list_rel:
  values_have_types env tys vs ⇔ LIST_REL (value_has_type env) tys vs
Proof
  qid_spec_tac ‘vs’ >> Induct_on ‘tys’ >> Cases_on ‘vs’ >>
  simp[value_has_type_def]
QED

Theorem pack_results_typed:
  LIST_REL (value_has_type env) (MAP SingleType tys) vs ⇒
  value_has_type env (call_result_type tys) (pack_results vs)
Proof
  Cases_on ‘tys’ >> Cases_on ‘vs’ >>
  simp[pack_results_def, value_has_type_def] >>
  rename1 ‘LIST_REL _ (MAP _ ts) rest’ >>
  Cases_on ‘ts’ >> Cases_on ‘rest’ >>
  simp[pack_results_def, value_has_type_def, values_have_types_list_rel]
QED

Theorem eval_tuple_operation_typed:
  core_bindings_typed (value_has_type env) ctx scopes ∧
  wf_core_operation env ctx ty (TupleOperation atoms) ⇒
  ∃v. eval_pure_operation env scopes (TupleOperation atoms) = ValueOk v ∧
      value_has_type env ty v
Proof
  Cases_on ‘ty’ >> simp[wf_core_operation_def] >>
  strip_tac >>
  drule_all (Q.INST [‘has_core_type’ |-> ‘value_has_type env’]
              eval_core_atoms_typed |> SIMP_RULE (srw_ss()) [value_has_type_def]) >>
  rw[eval_pure_operation_def] >> qexists_tac ‘TupleValue vs’ >>
  simp[value_has_type_def, values_have_types_list_rel]
QED

Theorem eval_tuple_component_operation_typed:
  core_bindings_typed (value_has_type env) ctx scopes ∧
  wf_core_operation env ctx ty (TupleComponentOperation i a) ⇒
  ∃v. eval_pure_operation env scopes (TupleComponentOperation i a) = ValueOk v ∧
      value_has_type env ty v
Proof
  Cases_on ‘a’ >> simp[wf_core_operation_def] >>
  rename1 ‘BoundAtom x’ >>
  Cases_on ‘ALOOKUP ctx.bindings x’ >> simp[] >>
  rename1 ‘ALOOKUP ctx.bindings x = SOME bty’ >>
  Cases_on ‘bty’ >> rw[] >>
  fs[core_bindings_typed_def] >> first_x_assum drule >> strip_tac >>
  Cases_on ‘b.binding_value’ >>
  gvs[value_has_type_def, values_have_types_list_rel] >>
  imp_res_tac listTheory.LIST_REL_LENGTH >>
  simp[eval_pure_operation_def, eval_atom_def, listTheory.oEL_THM] >>
  fs[listTheory.LIST_REL_EL_EQN]
QED

Triviality lookup_binding_after_update:
  ∀scopes.
    lookup_binding x scopes = SOME b ⇒
    ∃scopes'. update_binding x v scopes = SOME scopes' ∧
      ∀y. lookup_binding y scopes' =
            if x = y then SOME (b with binding_value := v)
            else lookup_binding y scopes
Proof
  Induct >> simp[lookup_binding_def, update_binding_def] >>
  gen_tac >> Cases_on ‘FLOOKUP h (ast_key x)’ >>
  rw[lookup_binding_def, update_binding_def]
  >- (first_x_assum drule >> strip_tac >>
      qexists_tac ‘h :: scopes'’ >> simp[lookup_binding_def] >>
      rw[] >> BasicProvers.EVERY_CASE_TAC >> simp[])
  >- rw[finite_mapTheory.FLOOKUP_UPDATE, ast_key_injective]
QED

Theorem core_bindings_typed_update:
  core_bindings_typed has_core_type ctx scopes ∧
  ALOOKUP ctx.bindings x = SOME ty ∧ has_core_type ty v ⇒
  ∃scopes'. update_binding x v scopes = SOME scopes' ∧
            core_bindings_typed has_core_type ctx scopes'
Proof
  rw[core_bindings_typed_def] >>
  first_assum drule >> strip_tac >>
  drule lookup_binding_after_update >>
  disch_then (qspec_then ‘v’ strip_assume_tac) >>
  qexists_tac ‘scopes'’ >> simp[] >>
  rpt strip_tac >> Cases_on ‘x = x'’ >> gvs[] >>
  first_x_assum (qspecl_then [‘x'’, ‘ty'’] mp_tac) >> simp[]
QED

Triviality bind_parameters_typed:
  ∀params args.
    LIST_REL has_core_type (MAP (λ(_, ty). SingleType ty) params) args ⇒
    ∃scope. bind_parameters params args = SOME scope ∧
      ∀x ty. ALOOKUP params x = SOME ty ⇒
        ∃v. FLOOKUP scope (ast_key x) = SOME (single_binding ty v) ∧
            has_core_type (SingleType ty) v
Proof
  Induct >- (Cases_on ‘args’ >> simp[bind_parameters_def]) >>
  gen_tac >> rename1 ‘param :: params’ >> Cases_on ‘param’ >>
  Cases_on ‘args’ >> rw[bind_parameters_def] >>
  rename1 ‘bind_parameters params tail’ >>
  first_x_assum (qspec_then ‘tail’ mp_tac) >> simp[] >>
  strip_tac >>
  simp[alistTheory.ALOOKUP_def, finite_mapTheory.FLOOKUP_UPDATE,
       ast_key_injective] >>
  rw[] >> gvs[single_binding_def]
QED

Triviality bind_defaults_typed:
  ∀rs.
    EVERY (λ(_, ty). ∃v. default_runtime_value env ty = SOME v ∧
                         has_core_type (SingleType ty) v) rs ⇒
    ∃scope. bind_defaults env rs = SOME scope ∧
      ∀x ty. ALOOKUP rs x = SOME ty ⇒
        ∃v. FLOOKUP scope (ast_key x) = SOME (single_binding ty v) ∧
            has_core_type (SingleType ty) v
Proof
  Induct >> simp[bind_defaults_def] >>
  gen_tac >> rename1 ‘ret :: rs’ >> Cases_on ‘ret’ >>
  rw[bind_defaults_def] >>
  first_x_assum drule >> strip_tac >>
  simp[alistTheory.ALOOKUP_def, finite_mapTheory.FLOOKUP_UPDATE,
       ast_key_injective] >>
  rw[] >> gvs[single_binding_def]
QED

Triviality bind_parameters_lookup_none:
  ∀params args scope x.
    bind_parameters params args = SOME scope ∧ ALOOKUP params x = NONE ⇒
    FLOOKUP scope (ast_key x) = NONE
Proof
  Induct >- (Cases_on ‘args’ >> rw[bind_parameters_def]) >>
  gen_tac >> rename1 ‘param :: params’ >> Cases_on ‘param’ >>
  Cases_on ‘args’ >>
  simp[bind_parameters_def] >>
  rw[alistTheory.ALOOKUP_def, AllCaseEqs(),
     finite_mapTheory.FLOOKUP_UPDATE, ast_key_injective] >>
  gvs[finite_mapTheory.FLOOKUP_UPDATE, ast_key_injective] >> first_x_assum drule_all >> simp[]
QED

Theorem entry_scope_typed:
  LIST_REL has_core_type (MAP (λ(_, ty). SingleType ty) p.parameters) args ∧
  EVERY (λ(_, ty). ∃v. default_runtime_value env ty = SOME v ∧
                       has_core_type (SingleType ty) v) p.return_bindings ⇒
  ∃scope. entry_scope env p args = SOME scope ∧
          core_bindings_typed has_core_type (procedure_check_context p) [scope]
Proof
  strip_tac >> drule bind_parameters_typed >> strip_tac >>
  drule bind_defaults_typed >> strip_tac >>
  simp[entry_scope_def, core_bindings_typed_def, procedure_check_context_def] >>
  simp[listTheory.MAP_MAP_o, combinTheory.o_DEF, pairTheory.LAMBDA_PROD,
       listTheory.MAP_APPEND, alistTheory.ALOOKUP_APPEND] >>
  simp[alistTheory.ALOOKUP_MAP, lookup_binding_def, finite_mapTheory.FLOOKUP_FUNION] >>
  rpt gen_tac >>
  Cases_on ‘ALOOKUP p.parameters x’ >> simp[]
  >- (drule_all bind_parameters_lookup_none >> strip_tac >>
      strip_tac >> first_x_assum drule >>
      rw[single_binding_def] >> simp[])
  >- (strip_tac >> first_x_assum drule >>
      rw[single_binding_def] >> simp[])
QED

Triviality lookup_enum_positive:
  wf_core_environment env ∧ lookup_enum env id = SOME n ⇒ 0 < n
Proof
  rw[wf_core_environment_def, lookup_enum_def, AllCaseEqs()] >>
  imp_res_tac alistTheory.ALOOKUP_MEM >>
  gvs[listTheory.EVERY_MEM] >>
  first_x_assum drule >> simp[wf_type_declaration_def]
QED

Triviality default_elementary_typed:
  is_elementary_type ty ⇒
  ∃s. default_elementary ty = SOME s ∧ elementary_scalar_has_type ty s
Proof
  Cases_on ‘ty’ >>
  simp[solidityMemoryTheory.default_elementary_def,
       elementary_scalar_has_type_def, integer_in_range_def]
QED

Theorem default_runtime_scalar_typed:
  wf_core_environment env ∧ wf_core_function_ids env ∧ core_scalar_type env ty ⇒
  ∃s. default_runtime_value env ty = SOME (ScalarValue s) ∧
      scalar_has_type env ty s
Proof
  Cases_on ‘ty’ >>
  rw[core_scalar_type_def, solidityASTTheory.is_value_type_def,
     default_runtime_value_def, default_scalar_def, scalar_has_type_def,
     solidityMemoryTheory.default_elementary_def, elementary_scalar_has_type_def,
     integer_in_range_def, declared_type_ok_def, optionTheory.IS_SOME_EXISTS]
  >- (drule_all lookup_enum_positive >> simp[])
  >- (drule_all wf_core_environment_user_value >>
      disch_then (mp_tac o MATCH_MP default_elementary_typed) >>
      Cases_on ‘x’ >> simp[solidityMemoryTheory.default_elementary_def])
  >- (Cases_on ‘f’ >>
      simp[solidityMemoryTheory.default_elementary_def, wf_core_function_ids_def,
           listTheory.MEM_MAP, listTheory.EVERY_MEM] >>
      rw[] >> Cases_on ‘y’ >> gvs[wf_core_function_ids_def, listTheory.EVERY_MEM] >>
      strip_tac >> first_x_assum drule >> simp[])
QED

Theorem default_runtime_value_typed:
  wf_core_environment env ∧ wf_core_function_ids env ∧ core_binding_type env ty ⇒
  ∃v. default_runtime_value env ty = SOME v ∧ value_has_type env (SingleType ty) v
Proof
  rw[core_binding_type_def]
  >- (drule_all default_runtime_scalar_typed >> metis_tac[value_has_type_def]) >>
  Cases_on ‘ty’ >> gvs[] >> rename1 ‘LocatedT loc element’ >>
  Cases_on ‘loc’ >> gvs[default_runtime_value_def, value_has_type_def]
QED

(* One checking context is the flattened view of the lexical scopes. The
 * per-scope relation records absence as well as presence, so pushing and
 * popping a branch or loop scope cannot change a binding's owner. *)
Definition core_scope_typed_def:
  core_scope_typed has_core_type bindings scope ⇔
    ∀x. case ALOOKUP bindings x of
           NONE => FLOOKUP scope (ast_key x) = NONE
         | SOME ty =>
             ∃b. FLOOKUP scope (ast_key x) = SOME b ∧
                 b.binding_type = ty ∧ has_core_type ty b.binding_value
End

Theorem core_scope_typed_empty:
  core_scope_typed has_core_type [] FEMPTY
Proof
  simp[core_scope_typed_def]
QED

Theorem core_scope_typed_insert:
  core_scope_typed has_core_type bindings scope ∧ has_core_type ty v ⇒
  core_scope_typed has_core_type ((x,ty) :: bindings)
    (scope |+ (ast_key x, <| binding_type := ty; binding_value := v |>))
Proof
  rw[core_scope_typed_def, alistTheory.ALOOKUP_def,
     finite_mapTheory.FLOOKUP_UPDATE, ast_key_injective] >>
  Cases_on ‘x = x'’ >> simp[]
QED

Triviality core_scopes_lookup_typed:
  ∀layers scopes.
    LIST_REL (core_scope_typed has_core_type) layers scopes ∧
    ALOOKUP (FLAT layers) x = SOME ty ⇒
    ∃b. lookup_binding x scopes = SOME b ∧
        b.binding_type = ty ∧ has_core_type ty b.binding_value
Proof
  Induct >- simp[] >>
  gen_tac >> Cases_on ‘scopes’ >>
  rw[alistTheory.ALOOKUP_APPEND, lookup_binding_def] >>
  rename1 ‘core_scope_typed has_core_type layer scope’ >>
  Cases_on ‘ALOOKUP layer x’ >>
  fs[core_scope_typed_def] >>
  first_x_assum (qspec_then ‘x’ mp_tac) >>
  rw[] >> gvs[]
QED

Theorem core_scope_layers_typed:
  LIST_REL (core_scope_typed has_core_type) layers scopes ∧
  ctx.bindings = FLAT layers ⇒
  core_bindings_typed has_core_type ctx scopes
Proof
  rw[core_bindings_typed_def] >>
  irule core_scopes_lookup_typed >>
  qexists_tac ‘layers’ >> simp[]
QED

Theorem core_scope_layers_define:
  LIST_REL (core_scope_typed has_core_type) (layer :: layers) st.scopes ∧
  has_core_type ty v ⇒
  LIST_REL (core_scope_typed has_core_type) (((x,ty) :: layer) :: layers)
    (define_binding x ty v st).scopes
Proof
  Cases_on ‘st.scopes’ >>
  rw[define_binding_def, bind_local_def] >>
  irule core_scope_typed_insert >> simp[]
QED

Theorem core_scope_layers_pop:
  LIST_REL (core_scope_typed has_core_type) (layer :: layers) st.scopes ⇒
  LIST_REL (core_scope_typed has_core_type) layers (pop_scopes st.scopes)
Proof
  Cases_on ‘st.scopes’ >> simp[pop_scopes_def]
QED

Triviality core_scope_replace_typed:
  core_scope_typed has_core_type layer scope ∧
  ALOOKUP layer x = SOME ty ∧ FLOOKUP scope (ast_key x) = SOME b ∧
  has_core_type ty v ⇒
  core_scope_typed has_core_type layer
    (scope |+ (ast_key x, b with binding_value := v))
Proof
  rw[core_scope_typed_def, finite_mapTheory.FLOOKUP_UPDATE, ast_key_injective] >>
  Cases_on ‘x = x'’ >> gvs[] >>
  first_x_assum (qspec_then ‘x’ mp_tac) >> simp[]
QED

Theorem core_scope_layers_update:
  ∀layers scopes.
    LIST_REL (core_scope_typed has_core_type) layers scopes ∧
    ALOOKUP (FLAT layers) x = SOME ty ∧ has_core_type ty v ⇒
    ∃scopes'. update_binding x v scopes = SOME scopes' ∧
      LIST_REL (core_scope_typed has_core_type) layers scopes'
Proof
  Induct >- simp[] >>
  gen_tac >> Cases_on ‘scopes’ >> simp[alistTheory.ALOOKUP_APPEND] >>
  rename1 ‘core_scope_typed has_core_type layer scope’ >>
  Cases_on ‘ALOOKUP layer x’ >> rw[]
  >- (first_x_assum drule_all >> strip_tac >>
      ‘FLOOKUP scope (ast_key x) = NONE’ by
        (fs[core_scope_typed_def] >> first_x_assum (qspec_then ‘x’ mp_tac) >> simp[]) >>
      simp[update_binding_def])
  >- (qpat_assum ‘core_scope_typed _ layer scope’
        (mp_tac o Q.SPEC ‘x’ o REWRITE_RULE [core_scope_typed_def]) >>
      simp[] >> strip_tac >> simp[update_binding_def] >>
      irule core_scope_replace_typed >> simp[])
QED

Theorem read_returns_typed:
  ∀rs.
    core_bindings_typed has_core_type ctx scopes ∧
    EVERY (λ(x,ty). ALOOKUP ctx.bindings x = SOME (SingleType ty)) rs ⇒
    ∃vs. read_returns scopes rs = SOME vs ∧
      LIST_REL has_core_type (MAP (λ(_,ty). SingleType ty) rs) vs
Proof
  Induct >> simp[read_returns_def] >>
  gen_tac >> rename1 ‘ret :: rs’ >> Cases_on ‘ret’ >>
  rw[] >> first_x_assum drule_all >> strip_tac >>
  fs[core_bindings_typed_def] >> first_x_assum drule >>
  rw[read_returns_def, eval_atom_def] >> simp[]
QED

Theorem procedure_returns_in_context:
  wf_core_procedure env p ∧ core_context_extends (procedure_check_context p) ctx ⇒
  EVERY (λ(x,ty). ALOOKUP ctx.bindings x = SOME (SingleType ty)) p.return_bindings
Proof
  rw[wf_core_procedure_def, core_context_extends_def,
     listTheory.EVERY_MEM, pairTheory.FORALL_PROD] >>
  first_x_assum irule >>
  simp[procedure_check_context_def, alistTheory.ALOOKUP_MAP] >>
  irule alistTheory.ALOOKUP_ALL_DISTINCT_MEM >>
  simp[listTheory.MAP_MAP_o, combinTheory.o_DEF, pairTheory.ELIM_UNCURRY,
       listTheory.MEM_MAP, pairTheory.EXISTS_PROD] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]
QED

Theorem eval_scalar_conversion_typed:
  wf_core_environment env ∧ core_scalar_type env dst ∧
  core_convertible env src dst ∧ scalar_has_type env src s ∧
  conversion_source_type scopes dst a = SOME src ∧ eval_atom scopes a = SOME (ScalarValue s) ⇒
  (∃v. eval_pure_operation env scopes (ConvertOperation dst a) =
          ValueOk (ScalarValue v) ∧ scalar_has_type env dst v) ∨
  (∃code. eval_pure_operation env scopes (ConvertOperation dst a) =
          ValueAbrupt (PanicCompletion code))
Proof
  rw[eval_pure_operation_def] >>
  drule_all eval_conversion_progress >>
  Cases_on ‘eval_conversion env src dst s’ >>
  simp[scalar_outcome_value_def] >>
  metis_tac[eval_conversion_canonical]
QED

Theorem eval_stmt_write_local_typed:
  LIST_REL (core_scope_typed (value_has_type env)) layers st.scopes ∧
  ctx.bindings = FLAT layers ∧
  FLOOKUP st.targets (ast_key t) = SOME (BindTarget x) ∧
  ALOOKUP ctx.bindings x = SOME (SingleType ty) ∧
  wf_core_atom env ctx (SingleType ty) a ⇒
  ∃scopes. eval_stmt n env (WriteScalarStmt t ty a) st gas =
             normal_result (st with scopes := scopes) gas ∧
           LIST_REL (core_scope_typed (value_has_type env)) layers scopes
Proof
  strip_tac >> drule_all core_scope_layers_typed >> strip_tac >>
  drule_all (Q.INST [‘has_core_type’ |-> ‘value_has_type env’]
              eval_core_atom_typed |> SIMP_RULE (srw_ss()) [value_has_type_def]) >>
  strip_tac >>
  ‘ALOOKUP (FLAT layers) x = SOME (SingleType ty)’ by
    (qpat_assum ‘ctx.bindings = FLAT layers’ (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
     simp[]) >>
  drule_all core_scope_layers_update >> strip_tac >>
  rw[eval_block_def, simple_stmt_def, static_storage_write_def, write_target_value_def] >>
  qexists_tac ‘scopes'’ >> Cases_on ‘v’ >> fs[]
QED

(* A block extends only its current scope. Loop control exits can occur
 * before that extension is complete, so only the outer scopes survive. *)
Definition core_scope_frame_typed_def:
  core_scope_frame_typed has_core_type ctx outer (st : source_state) ⇔
    ∃local_types. ctx.bindings = local_types ++ FLAT outer ∧
      LIST_REL (core_scope_typed has_core_type) (local_types :: outer) st.scopes
End

Definition core_control_result_typed_def:
  core_control_result_typed has_core_type boundary ctx outer (r : source_result) ⇔
    case r.completion of
      NormalCompletion => core_scope_frame_typed has_core_type ctx outer r.state
    | BreakCompletion => ctx.in_loop ∧
        ∃local_types. LIST_REL (core_scope_typed has_core_type)
                        (local_types :: outer) r.state.scopes
    | ContinueCompletion => ctx.in_loop ∧
        ∃local_types. LIST_REL (core_scope_typed has_core_type)
                        (local_types :: outer) r.state.scopes
    | ReturnCompletion vs => LIST_REL has_core_type (MAP SingleType ctx.returns) vs
    | InvalidCompletion reason => boundary reason
    | _ => T
End

Theorem core_scope_frame_bindings_typed:
  core_scope_frame_typed has_core_type ctx outer st ⇒
  core_bindings_typed has_core_type ctx st.scopes
Proof
  rw[core_scope_frame_typed_def] >>
  irule core_scope_layers_typed >> qexists_tac ‘local_types :: outer’ >> simp[]
QED

Theorem core_scope_frame_define:
  core_scope_frame_typed has_core_type ctx outer st ∧ has_core_type ty v ⇒
  core_scope_frame_typed has_core_type (bind_core_id x ty ctx) outer
    (define_binding x ty v st)
Proof
  rw[core_scope_frame_typed_def] >>
  qexists_tac ‘(x,ty) :: local_types’ >>
  simp[bind_core_id_def, define_binding_def, bind_local_def, core_scope_typed_insert]
QED

Theorem core_scope_frame_push:
  LIST_REL (core_scope_typed has_core_type) layers st.scopes ∧
  ctx.bindings = FLAT layers ⇒
  core_scope_frame_typed has_core_type ctx layers (push_scope st)
Proof
  rw[core_scope_frame_typed_def, push_scope_def, core_scope_typed_empty]
QED

Theorem core_control_result_pop:
  core_control_result_typed has_core_type boundary inner (local_types :: outer) r ∧
  ctx.bindings = local_types ++ FLAT outer ∧ ctx.returns = inner.returns ∧
  (inner.in_loop ⇒ ctx.in_loop) ⇒
  core_control_result_typed has_core_type boundary ctx outer (pop_result r)
Proof
  Cases_on ‘r.completion’ >>
  rw[core_control_result_typed_def, pop_result_def, core_scope_frame_typed_def,
     pop_scopes_def] >> gvs[pop_scopes_def] >> metis_tac[]
QED

Theorem core_control_result_normal[simp]:
  core_control_result_typed has_core_type boundary ctx outer (normal_result st gas) ⇔
  core_scope_frame_typed has_core_type ctx outer st
Proof
  simp[core_control_result_typed_def, normal_result_def]
QED

Theorem core_control_result_next:
  core_control_result_typed has_core_type boundary ctx outer r ∧
  core_context_extends ctx next ∧
  (r.completion = NormalCompletion ⇒
   core_control_result_typed has_core_type boundary next outer
     (eval_block n env rest r.state r.unused_gas_evidence)) ⇒
  core_control_result_typed has_core_type boundary next outer
    (block_next n env rest r)
Proof
  Cases_on ‘r.completion’ >> simp[block_next_def] >>
  rw[core_control_result_typed_def, core_context_extends_def] >> gvs[]
QED

Definition core_call_completion_typed_def:
  core_call_completion_typed has_core_type boundary tys c ⇔
    case c of
      NormalCompletion => F
    | BreakCompletion => F
    | ContinueCompletion => F
    | ReturnCompletion vs => LIST_REL has_core_type (MAP SingleType tys) vs
    | InvalidCompletion reason => boundary reason
    | _ => T
End

Theorem procedure_completion_typed:
  wf_core_procedure env p ∧
  check_core_stmts env (procedure_check_context p) p.body = SOME next ∧
  core_control_result_typed has_core_type boundary next outer r ⇒
  core_call_completion_typed has_core_type boundary (MAP SND p.return_bindings)
    (procedure_completion p r)
Proof
  strip_tac >> drule check_core_stmts_extends >> strip_tac >>
  ‘next.returns = MAP SND p.return_bindings ∧ ¬next.in_loop’ by
    fs[core_context_extends_def, procedure_check_context_def] >>
  Cases_on ‘r.completion’ >> gvs[core_control_result_typed_def,
    procedure_completion_def, core_call_completion_typed_def] >>
  drule_all core_scope_frame_bindings_typed >> strip_tac >>
  drule_all procedure_returns_in_context >> strip_tac >>
  drule_all read_returns_typed >>
  rw[listTheory.MAP_MAP_o, combinTheory.o_DEF, pairTheory.ELIM_UNCURRY] >> simp[]
QED

Theorem core_control_result_bind_call:
  core_scope_frame_typed (value_has_type env) ctx outer r.state ∧
  core_call_completion_typed (value_has_type env) boundary tys r.completion ⇒
  core_control_result_typed (value_has_type env) boundary
    (bind_core_id x (call_result_type tys) ctx) outer
    (bind_call_result x (call_result_type tys) r)
Proof
  Cases_on ‘r.completion’ >>
  simp[core_call_completion_typed_def, core_control_result_typed_def,
       bind_call_result_def, normal_result_def] >>
  metis_tac[pack_results_typed, core_scope_frame_define]
QED

Triviality bind_defaults_lookup_none:
  ∀rs scope x.
    bind_defaults env rs = SOME scope ∧ ALOOKUP rs x = NONE ⇒
    FLOOKUP scope (ast_key x) = NONE
Proof
  Induct >> simp[bind_defaults_def] >>
  gen_tac >> rename1 ‘ret :: rs’ >> Cases_on ‘ret’ >>
  rw[bind_defaults_def, alistTheory.ALOOKUP_def, AllCaseEqs(),
     finite_mapTheory.FLOOKUP_UPDATE, ast_key_injective] >>
  gvs[finite_mapTheory.FLOOKUP_UPDATE, ast_key_injective] >>
  first_x_assum drule_all >> simp[]
QED

Theorem entry_scope_frame_typed:
  LIST_REL has_core_type (MAP (λ(_, ty). SingleType ty) p.parameters) args ∧
  EVERY (λ(_, ty). ∃v. default_runtime_value env ty = SOME v ∧
                       has_core_type (SingleType ty) v) p.return_bindings ⇒
  ∃scope. entry_scope env p args = SOME scope ∧
    core_scope_frame_typed has_core_type (procedure_check_context p) []
      (enter_procedure st scope)
Proof
  strip_tac >> drule_all entry_scope_typed >> strip_tac >>
  qexists_tac ‘scope’ >>
  simp[core_scope_frame_typed_def, enter_procedure_def] >>
  rw[core_scope_typed_def] >> Cases_on ‘ALOOKUP (procedure_check_context p).bindings x’
  >- (gvs[procedure_check_context_def, listTheory.MAP_MAP_o, combinTheory.o_DEF,
          pairTheory.LAMBDA_PROD, listTheory.MAP_APPEND, alistTheory.ALOOKUP_APPEND,
          alistTheory.ALOOKUP_MAP, entry_scope_def, AllCaseEqs(),
          optionTheory.OPTION_MAP_EQ_NONE] >>
      ‘ALOOKUP p.parameters x = NONE ∧ ALOOKUP p.return_bindings x = NONE’ by
        (Cases_on ‘ALOOKUP p.parameters x’ >> gvs[]) >>
      drule_all bind_parameters_lookup_none >>
      drule_all bind_defaults_lookup_none >>
      simp[finite_mapTheory.FLOOKUP_FUNION]) >>
  gvs[core_bindings_typed_def, lookup_binding_def] >>
  first_x_assum drule >>
  Cases_on ‘FLOOKUP scope (ast_key x)’ >> simp[]
QED

Theorem core_procedure_entry_typed:
  wf_core_environment env ∧ wf_core_function_ids env ∧ wf_core_procedure env p ∧
  LIST_REL (value_has_type env) (MAP (λ(_,ty). SingleType ty) p.parameters) args ⇒
  ∃scope. entry_scope env p args = SOME scope ∧
    core_scope_frame_typed (value_has_type env) (procedure_check_context p) []
      (enter_procedure st scope)
Proof
  strip_tac >> irule entry_scope_frame_typed >>
  fs[wf_core_procedure_def, listTheory.EVERY_MEM, pairTheory.FORALL_PROD] >>
  metis_tac[default_runtime_value_typed]
QED
