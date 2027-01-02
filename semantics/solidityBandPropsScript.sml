Theory solidityBandProps
Ancestors
  arithmetic finite_map solidityScalar solidityState solidityMemory solidityEvaluator
  solidityEvaluatorProps[qualified,ignore_grammar]
  solidityABIBandProps yulAST yulState yulEvaluator yulEvaluatorProps

val _ = augment_srw_ss [rewrites
  [SIMP_CONV (srw_ss()) [yul_memory_in_bounds_def] “yul_memory_in_bounds p 0”,
   EVAL “yul_memory_in_bounds 0 32”, EVAL “yul_memory_in_bounds 0 36”,
   EVAL “yul_memory_in_bounds 64 32”, EVAL “yul_memory_in_bounds 96 32”]];


Definition memory_agrees_outside_band_def:
  memory_agrees_outside_band lo reserve mem1 mem2 ⇔
    ∀p. ¬band_overlaps lo reserve p 1 ⇒
        (case FLOOKUP mem1 p of NONE => (0w : word8) | SOME b => b) =
        (case FLOOKUP mem2 p of NONE => 0w | SOME b => b)
End

Definition source_agrees_outside_band_def:
  source_agrees_outside_band (st1 : source_state) st2 ⇔
    st1 with memory := st2.memory = st2 ∧
    memory_agrees_outside_band st1.band.base st1.band.reserve st1.memory st2.memory
End

Theorem band_overlaps_byte[local]:
  band_overlaps lo reserve p 1 ⇔ lo ≤ p ∧ p < lo + reserve
Proof
  simp[band_overlaps_def] >> decide_tac
QED

Theorem band_disjoint_suc[local]:
  ¬band_overlaps lo reserve p (SUC n) ⇒
  ¬band_overlaps lo reserve p 1 ∧ ¬band_overlaps lo reserve (p + 1) n
Proof
  simp[band_overlaps_def] >> decide_tac
QED

Theorem yul_mem_read_agrees_outside_band[local]:
  ∀n p. memory_agrees_outside_band lo reserve mem1 mem2 ∧
        ¬band_overlaps lo reserve p n ⇒
        yul_mem_read mem1 p n = yul_mem_read mem2 p n
Proof
  Induct >> simp[yul_mem_read_def] >> rpt strip_tac >>
  imp_res_tac band_disjoint_suc >>
  fs[memory_agrees_outside_band_def] >>
  first_x_assum (qspec_then ‘p’ mp_tac) >>
  simp[yul_mem_read_def]
QED

Theorem memory_agrees_outside_band_update[local]:
  memory_agrees_outside_band lo reserve mem1 mem2 ⇒
  memory_agrees_outside_band lo reserve (mem1 |+ (p,b)) (mem2 |+ (p,b))
Proof
  rw[memory_agrees_outside_band_def] >>
  rename1 ‘¬band_overlaps lo reserve a 1’ >>
  first_x_assum drule >> Cases_on ‘p = a’ >>
  simp[yul_mem_read_def, FLOOKUP_UPDATE]
QED

Theorem yul_mem_write_agrees_outside_band[local]:
  ∀bs mem1 mem2 p.
    memory_agrees_outside_band lo reserve mem1 mem2 ⇒
    memory_agrees_outside_band lo reserve
      (yul_mem_write mem1 p bs) (yul_mem_write mem2 p bs)
Proof
  Induct >> simp[yul_mem_write_def] >>
  metis_tac[memory_agrees_outside_band_update]
QED

Theorem source_agrees_outside_band_fields[local]:
  source_agrees_outside_band st1 st2 ⇒
    st1.world = st2.world ∧ st1.frame = st2.frame ∧
    st1.immutables = st2.immutables ∧ st1.scopes = st2.scopes ∧
    st1.memory_size = st2.memory_size ∧ st1.targets = st2.targets ∧
    st1.return_data = st2.return_data ∧ st1.band = st2.band ∧
    st1.call_outcomes = st2.call_outcomes ∧ st1.call_trace = st2.call_trace
Proof
  simp[source_agrees_outside_band_def, source_state_component_equality] >>
  metis_tac[]
QED

Theorem memory_touch_agrees_outside_band[local]:
  source_agrees_outside_band st1 st2 ⇒
  source_agrees_outside_band (memory_touch p n st1) (memory_touch p n st2)
Proof
  simp[source_agrees_outside_band_def, source_state_component_equality,
       memory_touch_def] >> rw[] >> gvs[]
QED

Theorem memory_touch_band[local,simp]:
  (memory_touch p n st).band.base = st.band.base ∧
  (memory_touch p n st).band.reserve = st.band.reserve ∧
  ((memory_touch p n st).band.violated ⇔
    st.band.violated ∨
    band_overlaps st.band.base st.band.reserve (p MOD 2 ** 256) n ∨
    ¬yul_memory_in_bounds (p MOD 2 ** 256) n)
Proof
  simp[memory_touch_def] >> rw[] >> gvs[]
QED

Theorem memory_read_agrees_outside_band[local]:
  source_agrees_outside_band st1 st2 ∧ ¬(SND (memory_read p n st1)).band.violated ⇒
  FST (memory_read p n st1) = FST (memory_read p n st2) ∧
  source_agrees_outside_band (SND (memory_read p n st1)) (SND (memory_read p n st2))
Proof
  simp[memory_read_def] >> strip_tac >>
  conj_tac >-
    (irule yul_mem_read_agrees_outside_band >>
     qexistsl_tac [‘st1.band.base’, ‘st1.band.reserve’] >>
     fs[source_agrees_outside_band_def]) >>
  simp[memory_touch_agrees_outside_band]
QED

Theorem memory_write_agrees_outside_band[local]:
  source_agrees_outside_band st1 st2 ⇒
  source_agrees_outside_band (memory_write p bs st1) (memory_write p bs st2)
Proof
  simp[source_agrees_outside_band_def, source_state_component_equality,
       memory_write_def, memory_touch_def] >> rw[] >> gvs[yul_mem_write_agrees_outside_band]
QED

Theorem memory_write_band[local,simp]:
  (memory_write p bs st).band = (memory_touch p (LENGTH bs) st).band
Proof
  simp[memory_write_def]
QED

Definition yul_agrees_outside_band_def:
  yul_agrees_outside_band lo reserve (m1 : yul_machine) m2 ⇔
    m1 with memory := m2.memory = m2 ∧ m1.band.base = lo ∧
    m1.band.reserve = reserve ∧ memory_agrees_outside_band lo reserve m1.memory m2.memory
End

Triviality yul_agrees_components =
  SIMP_RULE (srw_ss()) [yul_agrees_outside_band_def, yul_machine_component_equality]
    (ASSUME “yul_agrees_outside_band lo reserve m1 m2”)
  |> DISCH_ALL;

Theorem yul_related_read_band[local]:
  ∀n p cur m1 m2. yul_agrees_outside_band lo reserve m1 m2 ⇒
    yul_memory_read_band m1 cur p n = yul_memory_read_band m2 cur p n
Proof
  rpt gen_tac >> strip_tac >>
  drule yul_agrees_components >> strip_tac >>
  irule yulEvaluatorPropsTheory.yul_memory_read_band_agrees >>
  gvs[band_overlaps_byte, yul_memory_byte_def, memory_agrees_outside_band_def] >>
  first_assum ACCEPT_TAC
QED

Theorem yul_related_memory_region[local]:
  yul_agrees_outside_band lo reserve m1 m2 ⇒
    yul_agrees_outside_band lo reserve (FST (yul_memory_region m1 p n))
                           (FST (yul_memory_region m2 p n)) ∧
    SND (yul_memory_region m1 p n) = SND (yul_memory_region m2 p n)
Proof
  strip_tac >> drule yul_agrees_components >> strip_tac >>
  ‘m1.band = m2.band’ by fs[] >>
  simp[yul_memory_region_def, yul_memory_touch_def] >>
  conj_tac >-
    (Cases_on ‘band_overlaps m2.band.base m2.band.reserve p n’ >>
     gvs[yul_agrees_outside_band_def, yul_machine_component_equality]) >>
  Cases_on ‘band_overlaps m2.band.base m2.band.reserve p n’
  >- (simp[] >> irule yul_related_read_band >>
      gvs[yul_agrees_outside_band_def, yul_machine_component_equality]) >>
  simp[yul_memory_read_mem] >>
  irule yul_mem_read_agrees_outside_band >>
  qexistsl_tac [‘m2.band.base’, ‘m2.band.reserve’] >> gvs[]
QED

Triviality yul_related_region_components =
  let
    val agreement = UNDISCH yul_related_memory_region
    val fields = MATCH_MP yul_agrees_components (CONJUNCT1 agreement)
  in
    DISCH_ALL (Q.GENL [‘p’, ‘n’] (CONJ agreement fields))
  end;

Theorem yul_related_memory_store[local,simp]:
  yul_agrees_outside_band lo reserve m1 m2 ⇒
  yul_agrees_outside_band lo reserve (yul_memory_store m1 p n bs)
                         (yul_memory_store m2 p n bs)
Proof
  simp[yul_agrees_outside_band_def, yul_machine_component_equality,
       yul_memory_store_def, yul_memory_touch_def, yul_memory_write_mem] >>
  rw[] >> gvs[yul_mem_write_agrees_outside_band]
QED

Definition yul_results_agree_def:
  yul_results_agree lo reserve (r1 : yul_result) r2 ⇔
    r1.completion = r2.completion ∧
    yul_agrees_outside_band lo reserve r1.machine r2.machine
End

Definition yul_expr_results_agree_def:
  (yul_expr_results_agree lo reserve (EvalValues vs1 m1) (EvalValues vs2 m2) ⇔
    vs1 = vs2 ∧ yul_agrees_outside_band lo reserve m1 m2) ∧
  (yul_expr_results_agree lo reserve (EvalAbrupt c1 m1) (EvalAbrupt c2 m2) ⇔
    c1 = c2 ∧ yul_agrees_outside_band lo reserve m1 m2) ∧
  (yul_expr_results_agree lo reserve _ _ ⇔ F)
End

Theorem yul_related_finish_call[local]:
  yul_agrees_outside_band lo reserve m1 m2 ⇒
  yul_expr_results_agree lo reserve (finish_yul_call m1 output output_size result)
                         (finish_yul_call m2 output output_size result)
Proof
  strip_tac >> drule yul_agrees_components >> strip_tac >>
  Cases_on ‘result’ >> simp[finish_yul_call_def, yul_expr_results_agree_def] >>
  irule yul_related_memory_store >>
  IF_CASES_TAC >> gvs[yul_agrees_outside_band_def, yul_machine_component_equality]
QED

Theorem yul_related_call[local,simp]:
  yul_agrees_outside_band lo reserve m1 m2 ⇒
  yul_expr_results_agree lo reserve (yul_call m1 static delegate gas target value input input_size output output_size)
                         (yul_call m2 static delegate gas target value input input_size output output_size) ∧
  yul_expr_results_agree lo reserve (yul_call_code m1 gas target value input input_size output output_size)
                         (yul_call_code m2 gas target value input input_size output output_size)
Proof
  strip_tac >>
  drule (Q.GENL [‘p’, ‘n’] yul_related_memory_region) >>
  disch_then (qspecl_then [‘w2n input’, ‘w2n input_size’] strip_assume_tac) >>
  drule yul_agrees_components >> strip_tac >>
  ‘m1.call_input = m2.call_input’ by
    fs[yul_agrees_outside_band_def, yul_machine_component_equality] >>
  Cases_on ‘yul_memory_in_bounds (w2n input) (w2n input_size) ∧
            yul_memory_in_bounds (w2n output) (w2n output_size)’ >>
  simp[yul_call_with_result_def, yul_call_code_def, pairTheory.UNCURRY, LET_THM]
  >- (conj_tac
      >- (BasicProvers.TOP_CASE_TAC >> simp[yul_expr_results_agree_def] >>
          rename1 ‘select_source_call _ _ _ _ _ _ _ _ _ = INL picked’ >>
          PairCases_on ‘picked’ >> simp[pairTheory.UNCURRY] >>
          irule yul_related_finish_call >>
          gvs[yul_agrees_outside_band_def, yul_machine_component_equality]) >>
      Cases_on ‘m2.call_input’ >> gvs[yul_expr_results_agree_def, yul_related_finish_call]) >>
  Cases_on ‘m2.call_input’ >> simp[yul_expr_results_agree_def]
QED

Theorem yul_related_create[local,simp]:
  yul_agrees_outside_band lo reserve m1 m2 ⇒
  yul_expr_results_agree lo reserve (yul_create m1 salt value input input_size)
                         (yul_create m2 salt value input input_size)
Proof
  strip_tac >>
  drule (Q.GENL [‘p’, ‘n’] yul_related_memory_region) >>
  disch_then (qspecl_then [‘w2n input’, ‘w2n input_size’] strip_assume_tac) >>
  imp_res_tac yul_agrees_components >>
  Cases_on ‘yul_memory_in_bounds (w2n input) (w2n input_size)’ >>
  simp[yul_create_def, pairTheory.UNCURRY, LET_THM, yul_expr_results_agree_def] >>
  ‘m1.call_input = m2.call_input’ by
    fs[yul_agrees_outside_band_def, yul_machine_component_equality] >>
  gvs[] >>
  BasicProvers.TOP_CASE_TAC >> simp[yul_expr_results_agree_def] >>
  rename1 ‘select_source_create _ _ _ _ _ _ _ _ = INL picked’ >>
  PairCases_on ‘picked’ >>
  gvs[yul_expr_results_agree_def, yul_agrees_outside_band_def, yul_machine_component_equality]
QED

Theorem yul_related_update[local,simp]:
  yul_agrees_outside_band lo reserve m1 m2 ⇒
  yul_agrees_outside_band lo reserve (m1 with logs := logs) (m2 with logs := logs) ∧
  yul_agrees_outside_band lo reserve (m1 with gas_observations := gas) (m2 with gas_observations := gas) ∧
  yul_agrees_outside_band lo reserve (m1 with scopes := scopes) (m2 with scopes := scopes) ∧
  yul_agrees_outside_band lo reserve (m1 with immutables := imm) (m2 with immutables := imm)
Proof
  simp[yul_agrees_outside_band_def, yul_machine_component_equality] >>
  metis_tac[]
QED

Theorem yul_related_eval_builtin[local]:
  yul_agrees_outside_band lo reserve m1 m2 ⇒
  yul_expr_results_agree lo reserve (eval_yul_builtin op args m1) (eval_yul_builtin op args m2)
Proof
  strip_tac >> drule yul_agrees_components >> strip_tac >>
  Cases_on ‘op’ >>~-
  ([‘eval_yul_builtin _ _ _’],
   once_rewrite_tac[eval_yul_builtin_def] >>
   gvs[yul_call_mode_ok_def] >>
   CONV_TAC (DEPTH_CONV BETA_CONV) >>
   CONV_TAC BasicProvers.CASE_SIMP_CONV >>
   rpt BasicProvers.TOP_CASE_TAC >>
   PURE_ASM_REWRITE_TAC [yul_expr_results_agree_def, REFL_CLAUSE, AND_CLAUSES] >>
   gvs[yul_expr_results_agree_def, yul_sload_def, yul_tload_def,
       yul_mstore_def, yul_sstore_def, yul_tstore_def, yul_return_data_copy_def,
       yul_self_destruct_def, pairTheory.UNCURRY] >>
   drule yul_related_region_components >> strip_tac >>
   gvs[yul_mload_def] >>
   qpat_x_assum ‘∀p n. _’ kall_tac >>
   rw[yul_expr_results_agree_def] >>
   gvs[yul_agrees_outside_band_def, yul_machine_component_equality])
QED

Theorem yul_related_mstores[local]:
  ∀offsets m1 m2. yul_agrees_outside_band lo reserve m1 m2 ⇒
    yul_agrees_outside_band lo reserve
      (FOLDL (λm off. yul_mstore m (off + p) v) m1 offsets)
      (FOLDL (λm off. yul_mstore m (off + p) v) m2 offsets)
Proof
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> simp[yul_mstore_def]
QED

Theorem yul_related_set_immutable[local,simp]:
  yul_agrees_outside_band lo reserve m1 m2 ⇒
  yul_agrees_outside_band lo reserve (yul_set_immutable key pos v m1)
                         (yul_set_immutable key pos v m2)
Proof
  strip_tac >> drule yul_agrees_components >> strip_tac >>
  simp[yul_set_immutable_def, yul_related_update, yul_related_mstores]
QED

Theorem yul_related_eval_builtin_call[local,simp]:
  yul_agrees_outside_band lo reserve m1 m2 ⇒
  yul_expr_results_agree lo reserve (eval_yul_builtin_call op args vs m1)
                         (eval_yul_builtin_call op args vs m2)
Proof
  strip_tac >> drule yul_agrees_components >> strip_tac >>
  simp[eval_yul_builtin_call_def] >>
  rw[yul_related_eval_builtin, yul_expr_results_agree_def] >>
  rpt BasicProvers.TOP_CASE_TAC >>
  gvs[yul_related_eval_builtin, yul_expr_results_agree_def]
QED

Theorem yul_related_scopes[local,simp]:
  yul_agrees_outside_band lo reserve m1 m2 ⇒
  yul_agrees_outside_band lo reserve (yul_push_scope m1) (yul_push_scope m2) ∧
  yul_agrees_outside_band lo reserve (yul_pop_scope m1) (yul_pop_scope m2) ∧
  yul_agrees_outside_band lo reserve (yul_push_frame params args results m1)
                         (yul_push_frame params args results m2)
Proof
  strip_tac >> drule yul_agrees_components >> strip_tac >>
  simp[yul_push_scope_def, yul_pop_scope_def, yul_push_frame_def]
QED

Theorem yul_related_result_ops[local,simp]:
  (yul_agrees_outside_band lo reserve m1 m2 ⇒
   yul_results_agree lo reserve (yul_normal m1) (yul_normal m2) ∧
   yul_results_agree lo reserve (yul_abrupt c m1) (yul_abrupt c m2) ∧
   yul_results_agree lo reserve (yul_invalid reason m1) (yul_invalid reason m2) ∧
   yul_results_agree lo reserve (yul_bind names vs m1) (yul_bind names vs m2) ∧
   yul_results_agree lo reserve (yul_assign names vs m1) (yul_assign names vs m2)) ∧
  (yul_results_agree lo reserve r1 r2 ⇒
   yul_results_agree lo reserve (yul_pop_result r1) (yul_pop_result r2))
Proof
  conj_tac >-
    (strip_tac >> drule yul_agrees_components >> strip_tac >>
     simp[yul_abrupt_def, yul_normal_def, yul_invalid_def, yul_bind_def,
          yul_assign_def, yul_results_agree_def] >>
     rw[] >> rpt BasicProvers.TOP_CASE_TAC >>
     gvs[yul_abrupt_def, yul_normal_def, yul_invalid_def]) >>
  simp[yul_results_agree_def, yul_pop_result_def]
QED

val yul_expr_cases_tac =
  qpat_x_assum ‘∀m. yul_agrees_outside_band lo reserve _ m ⇒ yul_expr_results_agree lo reserve _ _’ drule >>
  disch_then (fn th =>
    case strip_comb (concl th) of
      (_, [_, _, lhs, rhs]) =>
        assume_tac th >> Cases_on [ANTIQUOTE lhs] >> Cases_on [ANTIQUOTE rhs]
    | _ => NO_TAC) >>
  gvs[yul_expr_results_agree_def];

Theorem yul_eval_agrees[local]:
  (∀n fns ss m1 m2. yul_agrees_outside_band lo reserve m1 m2 ⇒
     yul_results_agree lo reserve (eval_yul_block n fns ss m1) (eval_yul_block n fns ss m2)) ∧
  (∀n fns s m1 m2. yul_agrees_outside_band lo reserve m1 m2 ⇒
     yul_results_agree lo reserve (eval_yul_stmt n fns s m1) (eval_yul_stmt n fns s m2)) ∧
  (∀n fns e m1 m2. yul_agrees_outside_band lo reserve m1 m2 ⇒
     yul_expr_results_agree lo reserve (eval_yul_expr n fns e m1) (eval_yul_expr n fns e m2)) ∧
  (∀n fns es m1 m2. yul_agrees_outside_band lo reserve m1 m2 ⇒
     yul_expr_results_agree lo reserve (eval_yul_args n fns es m1) (eval_yul_args n fns es m2)) ∧
  (∀n fns cond post body m1 m2. yul_agrees_outside_band lo reserve m1 m2 ⇒
     yul_results_agree lo reserve (eval_yul_loop n fns cond post body m1)
                       (eval_yul_loop n fns cond post body m2)) ∧
  (∀n fns v cases default m1 m2. yul_agrees_outside_band lo reserve m1 m2 ⇒
     yul_results_agree lo reserve (eval_yul_cases n fns v cases default m1)
                       (eval_yul_cases n fns v cases default m2)) ∧
  (∀n fns key args m1 m2. yul_agrees_outside_band lo reserve m1 m2 ⇒
     yul_expr_results_agree lo reserve (invoke_yul n fns key args m1)
                            (invoke_yul n fns key args m2))
Proof
  ho_match_mp_tac eval_yul_block_ind >> rpt strip_tac >>
  once_rewrite_tac[eval_yul_block_def] >>
  simp[LET_THM, yul_expr_results_agree_def]
  >~ [‘eval_yul_stmt n fns s m1’] >-
    (qpat_x_assum ‘∀m. yul_agrees_outside_band lo reserve _ m ⇒ yul_results_agree lo reserve _ _’ drule >>
     strip_tac >>
     Cases_on ‘(eval_yul_stmt n fns s m1).completion = YulNormal’ >>
     gvs[yul_results_agree_def])
  >~ [‘yul_bind names (REPLICATE (LENGTH names) 0w) m1’] >-
    (Cases_on ‘value’ >> gvs[] >> yul_expr_cases_tac)
  >~ [‘yul_assign names’] >- yul_expr_cases_tac
  >~ [‘yul_invalid "condition is not one value" _’] >-
    (yul_expr_cases_tac >> rpt BasicProvers.TOP_CASE_TAC >> gvs[])
  >~ [‘yul_invalid "case value is not one value" _’] >-
    (yul_expr_cases_tac >> rpt BasicProvers.TOP_CASE_TAC >> gvs[])
  >~ [‘eval_yul_loop _ _ _ _ _ _’] >-
    (fs[] >>
     qpat_x_assum ‘∀m. yul_agrees_outside_band lo reserve _ m ⇒ yul_results_agree lo reserve _ _’
       (qspec_then ‘yul_push_scope m2’ mp_tac) >>
     simp[] >> strip_tac >>
     Cases_on ‘(eval_yul_block n fns ss (yul_push_scope m1)).completion = YulNormal’ >>
     gvs[yul_results_agree_def, yul_pop_result_def])
  >~ [‘case eval_yul_expr n fns e m1 of
         EvalValues vs m => yul_normal m | EvalAbrupt c m => yul_abrupt c m’] >-
    yul_expr_cases_tac
  >~ [‘yul_lookup x m1.scopes’] >-
    (drule yul_agrees_components >> strip_tac >>
     Cases_on ‘yul_lookup x m2.scopes’ >> simp[yul_expr_results_agree_def])
  >~ [‘yul_literal_value l’] >-
    (Cases_on ‘yul_literal_value l’ >> simp[yul_expr_results_agree_def])
  >~ [‘eval_yul_builtin_call’] >- yul_expr_cases_tac
  >~ [‘invoke_yul (n - 1) fns f’] >-
    (Cases_on ‘n = 0’ >> gvs[yul_expr_results_agree_def] >>
     yul_expr_cases_tac >> gvs[])
  >~ [‘YulInvalid "argument is not one value"’] >-
    (yul_expr_cases_tac >> yul_expr_cases_tac >>
     rpt BasicProvers.TOP_CASE_TAC >> gvs[yul_expr_results_agree_def])
  >~ [‘yul_invalid "case value out of range" _’] >-
    (rename1 ‘yul_literal_value lit’ >>
     Cases_on ‘yul_literal_value lit’ >> gvs[] >>
     rename1 ‘yul_literal_value lit = SOME w’ >>
     rename1 ‘w = v’ >> Cases_on ‘w = v’ >> gvs[])
  >~ [‘YulInvalid "unknown function"’] >-
    (Cases_on ‘n = 0’ >> gvs[yul_expr_results_agree_def] >>
     rename1 ‘FLOOKUP fns key’ >>
     Cases_on ‘FLOOKUP fns key’ >> gvs[yul_expr_results_agree_def] >>
     rename1 ‘FLOOKUP fns key = SOME fd’ >>
     Cases_on ‘LENGTH fd.function_params = LENGTH args’ >>
     gvs[yul_expr_results_agree_def] >>
     drule yul_agrees_components >> strip_tac >>
     ‘yul_results_agree lo reserve
        (eval_yul_block (n - 1) fns fd.function_body
          (yul_push_frame fd.function_params args fd.function_results m1))
        (eval_yul_block (n - 1) fns fd.function_body
          (yul_push_frame fd.function_params args fd.function_results m2))’ by simp[] >>
     fs[yul_results_agree_def] >>
     qpat_x_assum ‘yul_agrees_outside_band lo reserve (eval_yul_block _ _ _ _).machine _’
       (strip_assume_tac o MATCH_MP yul_agrees_components) >>
     gvs[] >>
     rw[] >> rpt BasicProvers.TOP_CASE_TAC >>
     simp[yul_expr_results_agree_def])
  >> yul_expr_cases_tac >>
  rename1 ‘eval_yul_expr n fns cond m1 = EvalValues vs left’ >>
  rename1 ‘eval_yul_expr n fns cond m2 = EvalValues vs right’ >>
  Cases_on ‘vs’ >> gvs[] >>
  rename1 ‘EvalValues (v :: tail) left’ >>
  Cases_on ‘tail’ >> gvs[] >>
  Cases_on ‘v = 0w’ >> gvs[] >>
  rename1 ‘eval_yul_block n fns loop_body (yul_push_scope left)’ >>
  qabbrev_tac ‘rb1 = eval_yul_block n fns loop_body (yul_push_scope left)’ >>
  qabbrev_tac ‘rb2 = eval_yul_block n fns loop_body (yul_push_scope right)’ >>
  ‘yul_results_agree lo reserve rb1 rb2’ by simp[Abbr ‘rb1’, Abbr ‘rb2’] >>
  ‘rb1.completion = rb2.completion ∧ yul_agrees_outside_band lo reserve rb1.machine rb2.machine’
    by fs[yul_results_agree_def] >>
  Cases_on ‘rb2.completion = YulBreak’ >> gvs[yul_pop_result_def] >>
  Cases_on ‘rb2.completion ≠ YulNormal ∧ rb2.completion ≠ YulContinue’ >> gvs[]
  >- gvs[yul_results_agree_def] >>
  qabbrev_tac ‘rp1 = eval_yul_block n fns post
    (yul_push_scope (yul_pop_scope rb1.machine))’ >>
  qabbrev_tac ‘rp2 = eval_yul_block n fns post
    (yul_push_scope (yul_pop_scope rb2.machine))’ >>
  ‘yul_results_agree lo reserve rp1 rp2’ by simp[Abbr ‘rp1’, Abbr ‘rp2’] >>
  ‘rp1.completion = rp2.completion ∧ yul_agrees_outside_band lo reserve rp1.machine rp2.machine’
    by fs[yul_results_agree_def] >>
  Cases_on ‘rp2.completion = YulBreak ∨ rp2.completion = YulContinue’ >>
  gvs[] >>
  Cases_on ‘rp2.completion = YulNormal’ >> gvs[yul_pop_result_def] >>
  Cases_on ‘n = 0’ >> gvs[yul_results_agree_def, yul_abrupt_def]
QED

Theorem run_yul_agrees_outside_band[local]:
  yul_agrees_outside_band lo reserve m1 m2 ⇒
  yul_results_agree lo reserve (run_yul n code m1) (run_yul n code m2)
Proof
  simp[run_yul_def, GSYM yul_push_scope_def, yul_eval_agrees]
QED

Definition source_results_agree_def:
  source_results_agree (r1 : source_result) r2 ⇔
    r1.completion = r2.completion ∧
    r1.unused_gas_evidence = r2.unused_gas_evidence ∧
    source_agrees_outside_band r1.state r2.state
End

Theorem source_abrupt_results_agree[local,simp]:
  source_agrees_outside_band st1 st2 ⇒
  source_results_agree (abrupt_result c st1 gas) (abrupt_result c st2 gas)
Proof
  Cases_on ‘c’ >>
  simp[abrupt_result_def, completion_memory_def, source_results_agree_def,
       memory_write_agrees_outside_band]
QED

Theorem source_normal_results_agree[local,simp]:
  source_agrees_outside_band st1 st2 ⇒
  source_results_agree (normal_result st1 gas) (normal_result st2 gas)
Proof
  simp[normal_result_def, source_results_agree_def]
QED

Theorem same_assembly_inputs[local]:
  source_agrees_outside_band st1 st2 ⇒
  assembly_inputs env st1 refs = assembly_inputs env st2 refs
Proof
  Induct_on ‘refs’ >> simp[assembly_inputs_def] >> Cases >>
  strip_tac >> drule source_agrees_outside_band_fields >> strip_tac >>
  ‘assembly_reference_word env st1 r = assembly_reference_word env st2 r’
    by (Cases_on ‘r’ >> simp[assembly_reference_word_def]) >>
  simp[assembly_inputs_def]
QED

Theorem assembly_machine_agreement[local]:
  source_agrees_outside_band st1 st2 ⇒
  yul_agrees_outside_band st1.band.base st1.band.reserve
    (assembly_machine st1 scope with gas_observations := gas)
    (assembly_machine st2 scope with gas_observations := gas)
Proof
  simp[assembly_machine_def, source_agrees_outside_band_def,
       yul_agrees_outside_band_def, source_state_component_equality,
       yul_machine_component_equality] >>
  metis_tac[]
QED

Theorem assembly_result_agrees_outside_band[local]:
  source_agrees_outside_band st1 st2 ∧
  yul_results_agree st1.band.base st1.band.reserve r1 r2 ⇒
  source_results_agree (assembly_result env refs st1 r1 gas)
                       (assembly_result env refs st2 r2 gas)
Proof
  strip_tac >>
  drule source_agrees_outside_band_fields >> strip_tac >>
  fs[yul_results_agree_def] >>
  drule yul_agrees_components >> strip_tac >>
  Cases_on ‘r2.completion’ >>
  gvs[assembly_result_def, assembly_band_def, assembly_return_data_def,
      assembly_world_def] >>
  rpt BasicProvers.TOP_CASE_TAC >>
  gvs[source_results_agree_def, source_agrees_outside_band_def,
      abrupt_result_def, normal_result_def, completion_memory_def,
      source_state_component_equality]
QED

Theorem eval_assembly_agrees_outside_band:
  source_agrees_outside_band st1 st2 ⇒
  source_results_agree (eval_assembly n env code refs st1 gas)
                       (eval_assembly n env code refs st2 gas)
Proof
  strip_tac >> drule source_agrees_outside_band_fields >> strip_tac >>
  drule (Q.GENL [‘env’, ‘refs’] same_assembly_inputs) >> strip_tac >>
  simp[eval_assembly_def] >>
  rw[] >> rpt BasicProvers.TOP_CASE_TAC >>
  simp[assembly_result_agrees_outside_band, run_yul_agrees_outside_band,
       assembly_machine_agreement]
QED

Definition supported_completion_def:
  (supported_completion (InvalidCompletion _) ⇔ F) ∧
  (supported_completion FuelExhausted ⇔ F) ∧
  (supported_completion _ ⇔ T)
End

Theorem supported_completion_cases[local]:
  supported_completion c ⇔ (∀reason. c ≠ InvalidCompletion reason) ∧ c ≠ FuelExhausted
Proof
  Cases_on ‘c’ >> simp[supported_completion_def]
QED

Definition source_band_inputs_def:
  source_band_inputs (st1 : source_state) st2 ⇔
    st1.band.violated ∨
    (96 ≤ st1.band.base ∧ source_agrees_outside_band st1 st2)
End

Definition source_band_results_def:
  source_band_results (st1 : source_state) (r1 : source_result) r2 ⇔
    supported_completion r1.completion ∧ ¬r1.state.band.violated ⇒
    ¬st1.band.violated ∧ 96 ≤ r1.state.band.base ∧ source_results_agree r1 r2
End

Theorem normal_result_band[local,simp]:
  (normal_result st gas).state = st ∧
  (normal_result st gas).completion = NormalCompletion ∧
  (normal_result st gas).unused_gas_evidence = gas
Proof
  simp[normal_result_def]
QED

Theorem abrupt_result_band[local,simp]:
  (abrupt_result c st gas).completion = c ∧
  (abrupt_result c st gas).state.band.base = st.band.base ∧
  (st.band.violated ⇒ (abrupt_result c st gas).state.band.violated)
Proof
  Cases_on ‘c’ >> simp[abrupt_result_def, completion_memory_def]
QED

Theorem abrupt_result_clear[local]:
  ¬(abrupt_result c st gas).state.band.violated ⇒ ¬st.band.violated
Proof
  metis_tac[abrupt_result_band]
QED

Theorem source_band_result_base[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_results st1 (normal_result st1 gas) (normal_result st2 gas) ∧
  source_band_results st1 (abrupt_result c st1 gas) (abrupt_result c st2 gas)
Proof
  simp[source_band_inputs_def, source_band_results_def, supported_completion_def] >>
  metis_tac[source_normal_results_agree, source_abrupt_results_agree, abrupt_result_clear]
QED

Theorem assembly_result_band[local]:
  (assembly_result env refs st r gas).state.band.base = st.band.base ∧
  (st.band.violated ⇒ (assembly_result env refs st r gas).state.band.violated)
Proof
  Cases_on ‘r.completion’ >>
  simp[assembly_result_def, assembly_band_def] >>
  rpt BasicProvers.TOP_CASE_TAC >>
  rw[]
QED

Theorem eval_assembly_band[local]:
  (eval_assembly n env code refs st gas).state.band.base = st.band.base ∧
  (st.band.violated ⇒ (eval_assembly n env code refs st gas).state.band.violated)
Proof
  simp[eval_assembly_def] >>
  rpt BasicProvers.TOP_CASE_TAC >>
  rw[assembly_result_band]
QED

Theorem eval_assembly_band_results[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_results st1 (eval_assembly n env code refs st1 gas)
                          (eval_assembly n env code refs st2 gas)
Proof
  rw[source_band_inputs_def, source_band_results_def] >-
    metis_tac[eval_assembly_band] >>
  simp[eval_assembly_agrees_outside_band, eval_assembly_band] >>
  metis_tac[eval_assembly_band]
QED

Theorem source_band_inputs_scope[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_inputs (push_scope st1) (push_scope st2) ∧
  source_band_inputs (enter_procedure st1 scope) (enter_procedure st2 scope)
Proof
  simp[source_band_inputs_def, source_agrees_outside_band_def,
       push_scope_def, enter_procedure_def, source_state_component_equality] >>
  metis_tac[]
QED

Definition source_band_pair_def:
  source_band_pair (v1, st1) (v2, st2) ⇔
    source_band_inputs st1 st2 ∧ (¬st1.band.violated ⇒ v1 = v2)
End

Theorem memory_touch_band_inputs[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_inputs (memory_touch p n st1) (memory_touch p n st2)
Proof
  rw[source_band_inputs_def] >> simp[memory_touch_agrees_outside_band]
QED

Theorem memory_write_band_inputs[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_inputs (memory_write p bs st1) (memory_write p bs st2)
Proof
  rw[source_band_inputs_def] >> simp[memory_write_agrees_outside_band]
QED

Theorem memory_read_band_pair[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_pair (memory_read p n st1) (memory_read p n st2)
Proof
  rw[memory_read_def, source_band_pair_def, source_band_inputs_def,
     memory_touch_agrees_outside_band] >>
  mp_tac (Q.SPECL [‘p’, ‘n’] (Q.GENL [‘p’, ‘n’] memory_read_agrees_outside_band)) >>
  simp[memory_read_def]
QED

Theorem memory_load_band_pair[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_pair (memory_load p st1) (memory_load p st2)
Proof
  strip_tac >>
  ‘source_band_pair (memory_read p 32 st1) (memory_read p 32 st2)’ by simp[] >>
  Cases_on ‘memory_read p 32 st1’ >> Cases_on ‘memory_read p 32 st2’ >>
  gvs[memory_load_def, source_band_pair_def]
QED

Theorem memory_load_band[local,simp]:
  (SND (memory_load p st)).band = (memory_touch p 32 st).band
Proof
  simp[memory_load_def, memory_read_def]
QED

Theorem memory_store_band[local,simp]:
  (memory_store p value st).band = (memory_touch p 32 st).band
Proof
  simp[memory_store_def, num_to_bytes_def]
QED

Theorem memory_store_band_inputs[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_inputs (memory_store p value st1) (memory_store p value st2)
Proof
  simp[memory_store_def]
QED

Theorem memory_load_free_pointer_band[local,simp]:
  96 ≤ st.band.base ⇒ (SND (memory_load 64 st)).band = st.band
Proof
  simp[memory_touch_def, band_overlaps_def]
QED

Theorem memory_store_free_pointer_band[local,simp]:
  96 ≤ st.band.base ⇒ (memory_store 64 value st).band = st.band
Proof
  simp[memory_touch_def, band_overlaps_def]
QED

Theorem memory_load_free_pointer_agrees[local]:
  source_agrees_outside_band st1 st2 ∧ 96 ≤ st1.band.base ⇒
  FST (memory_load 64 st1) = FST (memory_load 64 st2) ∧
  source_agrees_outside_band (SND (memory_load 64 st1)) (SND (memory_load 64 st2))
Proof
  strip_tac >>
  simp[memory_load_def, memory_read_def, memory_touch_agrees_outside_band] >>
  ‘yul_mem_read st1.memory 64 32 = yul_mem_read st2.memory 64 32’ suffices_by simp[] >>
  irule yul_mem_read_agrees_outside_band >>
  qexistsl_tac [‘st1.band.base’, ‘st1.band.reserve’] >>
  fs[source_agrees_outside_band_def, band_overlaps_def]
QED

Theorem source_band_step_inputs[local]:
  source_band_results st1 r1 r2 ∧ supported_completion r1.completion ⇒
  source_band_inputs r1.state r2.state
Proof
  rw[source_band_results_def, source_band_inputs_def, source_results_agree_def] >>
  metis_tac[]
QED

Theorem source_band_pop_result[local]:
  source_band_results st1 r1 r2 ⇒
  source_band_results st1 (pop_result r1) (pop_result r2)
Proof
  rw[source_band_results_def, pop_result_def] >>
  gvs[source_results_agree_def, source_agrees_outside_band_def,
      source_state_component_equality]
QED

Theorem source_band_bind_call_result[local]:
  source_band_results st1 r1 r2 ⇒
  source_band_results st1 (bind_call_result x ty r1) (bind_call_result x ty r2)
Proof
  Cases_on ‘r1.completion’ >>
  gvs[bind_call_result_def, source_band_results_def, supported_completion_def,
      define_binding_def] >>
  rw[] >>
  gvs[source_results_agree_def, source_agrees_outside_band_def,
      source_state_component_equality, normal_result_def] >>
  Cases_on ‘r2.completion’ >> gvs[normal_result_def, define_binding_def]
QED

Theorem source_band_restore_caller[local]:
  source_band_inputs st1 st2 ∧
  source_band_results (enter_procedure st1 scope) r1 r2 ⇒
  source_band_results st1
    (abrupt_result (procedure_completion p r1) (restore_caller st1 r1.state)
                   r1.unused_gas_evidence)
    (abrupt_result (procedure_completion p r2) (restore_caller st2 r2.state)
                   r2.unused_gas_evidence)
Proof
  rw[source_band_results_def, enter_procedure_def] >>
  ‘¬r1.state.band.violated’ by
    (drule abrupt_result_clear >> simp[restore_caller_def]) >>
  ‘supported_completion r1.completion’ by
    (Cases_on ‘r1.completion’ >> gvs[procedure_completion_def, supported_completion_def]) >>
  fs[source_results_agree_def, source_band_inputs_def] >>
  qpat_x_assum ‘source_agrees_outside_band st1 st2’
    (strip_assume_tac o MATCH_MP source_agrees_outside_band_fields) >>
  qpat_x_assum ‘source_agrees_outside_band r1.state r2.state’
    (fn th => assume_tac th >> strip_assume_tac (MATCH_MP source_agrees_outside_band_fields th)) >>
  ‘source_agrees_outside_band (restore_caller st1 r1.state) (restore_caller st2 r2.state)’
    by gvs[restore_caller_def, source_agrees_outside_band_def, source_state_component_equality] >>
  gvs[restore_caller_def] >>
  ‘procedure_completion p r1 = procedure_completion p r2’ by simp[procedure_completion_def] >>
  Cases_on ‘procedure_completion p r2’ >>
  gvs[abrupt_result_def, completion_memory_def, memory_write_agrees_outside_band]
QED

Theorem source_band_results_dirty_rhs[local]:
  st1.band.violated ∧ source_band_results st1 r1 r1 ⇒ source_band_results st1 r1 r2
Proof
  simp[source_band_results_def] >> metis_tac[]
QED

Theorem source_inputs_same[local,simp]:
  source_band_inputs st st ⇔ st.band.violated ∨ 96 ≤ st.band.base
Proof
  simp[source_band_inputs_def, source_agrees_outside_band_def,
       source_state_component_equality, memory_agrees_outside_band_def]
QED

Theorem source_band_results_push_scope[local,simp]:
  source_band_results (push_scope st) r1 r2 ⇔ source_band_results st r1 r2
Proof
  simp[source_band_results_def, push_scope_def]
QED

Theorem loop_after_body_supported[local]:
  loop_after_body c ≠ LoopStop ⇒ supported_completion c
Proof
  Cases_on ‘c’ >> simp[loop_after_body_def, supported_completion_def]
QED

Theorem loop_next_band_results[local]:
  source_band_results st1 a1 a2 ∧
  (loop_after_body a1.completion = LoopNext ∧ n ≠ 0 ⇒
    ∀st2. source_band_inputs a1.state st2 ⇒
      source_band_results a1.state
        (eval_loop (n - 1) env pre c bd a1.state a1.unused_gas_evidence)
        (eval_loop (n - 1) env pre c bd st2 a1.unused_gas_evidence)) ⇒
  source_band_results st1
    (case loop_after_body a1.completion of
       LoopExit => a1 with completion := NormalCompletion
     | LoopStop => a1
     | LoopNext => if n = 0 then a1 with completion := FuelExhausted
                   else eval_loop (n - 1) env pre c bd a1.state a1.unused_gas_evidence)
    (case loop_after_body a2.completion of
       LoopExit => a2 with completion := NormalCompletion
     | LoopStop => a2
     | LoopNext => if n = 0 then a2 with completion := FuelExhausted
                   else eval_loop (n - 1) env pre c bd a2.state a2.unused_gas_evidence)
Proof
  strip_tac >>
  Cases_on ‘loop_after_body a1.completion’ >>
  gvs[source_band_results_def, supported_completion_def]
  >~ [‘NormalCompletion’] >-
    (rw[] >> fs[source_results_agree_def] >>
     ‘supported_completion a1.completion’ by (irule loop_after_body_supported >> simp[]) >>
     gvs[source_results_agree_def])
  >~ [‘eval_loop (n - 1) env pre c bd a1.state _’] >-
    (Cases_on ‘n = 0’ >> gvs[supported_completion_def] >>
     rw[] >>
     ‘¬a1.state.band.violated’ by
       (CCONTR_TAC >> fs[] >>
        first_x_assum (qspec_then ‘a1.state’ mp_tac) >> simp[]) >>
     ‘supported_completion a1.completion’ by (irule loop_after_body_supported >> simp[]) >>
     fs[source_results_agree_def] >>
     ‘source_band_inputs a1.state a2.state’ by simp[source_band_inputs_def] >>
     first_x_assum (qspec_then ‘a2.state’ mp_tac) >> gvs[])
  >- (rw[] >> fs[source_results_agree_def] >> gvs[])
QED

Theorem loop_branches_band_results[local]:
  source_band_results st1 a1 a2 ∧
  (a1.completion = NormalCompletion ∧ branch_of a1.state c = SOME T ⇒
    ∀right. source_band_inputs a1.state right ⇒
      source_band_results a1.state
        (loop_step a1.state a1.unused_gas_evidence)
        (loop_step right a1.unused_gas_evidence)) ⇒
  source_band_results st1
    (if a1.completion ≠ NormalCompletion then pop_result a1 else
     case branch_of a1.state c of
       NONE => pop_result (a1 with completion := InvalidCompletion "non-boolean condition")
     | SOME b => if ¬b then pop_result a1
                 else loop_step a1.state a1.unused_gas_evidence)
    (if a2.completion ≠ NormalCompletion then pop_result a2 else
     case branch_of a2.state c of
       NONE => pop_result (a2 with completion := InvalidCompletion "non-boolean condition")
     | SOME b => if ¬b then pop_result a2
                 else loop_step a2.state a2.unused_gas_evidence)
Proof
  strip_tac >>
  Cases_on ‘a1.completion = NormalCompletion’
  >- (Cases_on ‘branch_of a1.state c’ >>
      gvs[source_band_results_def, pop_result_def, supported_completion_def] >>
      rename1 ‘SOME b’ >> Cases_on ‘b’ >>
      simp[supported_completion_def] >> strip_tac
      >- (‘¬a1.state.band.violated’ by
            (CCONTR_TAC >> fs[] >>
             first_x_assum (qspec_then ‘a1.state’ mp_tac) >> simp[]) >>
          fs[supported_completion_def, source_results_agree_def] >>
          ‘branch_of a2.state c = SOME T’ by
            metis_tac[branch_of_def, source_agrees_outside_band_fields] >>
          ‘source_band_inputs a1.state a2.state’ by simp[source_band_inputs_def] >>
          first_x_assum (qspec_then ‘a2.state’ mp_tac) >> gvs[]) >>
      fs[supported_completion_def, source_results_agree_def] >>
      ‘branch_of a2.state c = SOME F’ by
        metis_tac[branch_of_def, source_agrees_outside_band_fields] >>
      gvs[source_agrees_outside_band_def, source_state_component_equality])
  >- (simp[source_band_results_def, pop_result_def] >>
      strip_tac >> fs[source_band_results_def, source_results_agree_def] >>
      gvs[source_agrees_outside_band_def, source_state_component_equality])
QED

Theorem eval_control_band_results[local]:
  (∀n env s st1 gas st2. source_band_inputs st1 st2 ⇒
     source_band_results st1 (simple_stmt n env s st1 gas)
                             (simple_stmt n env s st2 gas)) ⇒
  (∀n env ss st1 gas st2. source_band_inputs st1 st2 ⇒
     source_band_results st1 (eval_block n env ss st1 gas)
                             (eval_block n env ss st2 gas)) ∧
  (∀n env s st1 gas st2. source_band_inputs st1 st2 ⇒
     source_band_results st1 (eval_stmt n env s st1 gas)
                             (eval_stmt n env s st2 gas)) ∧
  (∀n env prelude c bd st1 gas st2. source_band_inputs st1 st2 ⇒
     source_band_results st1 (eval_loop n env prelude c bd st1 gas)
                             (eval_loop n env prelude c bd st2 gas)) ∧
  (∀n env f args st1 gas st2. source_band_inputs st1 st2 ⇒
     source_band_results st1 (invoke_source n env f args st1 gas)
                             (invoke_source n env f args st2 gas))
Proof
  strip_tac >> ho_match_mp_tac eval_block_ind >> rpt strip_tac >>
  once_rewrite_tac[eval_block_def] >> PURE_REWRITE_TAC[LET_THM] >>
  asm_simp_tac bool_ss [source_band_result_base, eval_assembly_band_results]
  >~ [‘eval_stmt n env s st1 gas’] >-
    (qabbrev_tac ‘a1 = eval_stmt n env s st1 gas’ >>
     qabbrev_tac ‘a2 = eval_stmt n env s st2 gas’ >>
     ‘source_band_results st1 a1 a2’ by simp[Abbr ‘a1’, Abbr ‘a2’] >>
     Cases_on ‘a1.completion = NormalCompletion’ >> fs[]
     >- (‘source_band_inputs a1.state a2.state’ by
           metis_tac[source_band_step_inputs, supported_completion_def] >>
         ‘source_band_results a1.state
            (eval_block n env ss a1.state a1.unused_gas_evidence)
            (eval_block n env ss a2.state a1.unused_gas_evidence)’ by simp[] >>
         rw[source_band_results_def] >>
         fs[source_band_results_def, source_results_agree_def, supported_completion_def] >> gvs[]) >>
     rw[source_band_results_def] >> fs[source_band_results_def, source_results_agree_def])
  >~ [‘InvalidCompletion "unbound atom"’] >-
    (Cases_on ‘st1.band.violated’ >-
       (irule source_band_results_dirty_rhs >>
        simp[] >> Cases_on ‘eval_atoms st1.scopes atoms’ >>
        gvs[source_band_bind_call_result, source_band_inputs_def]) >>
     fs[source_band_inputs_def] >> drule source_agrees_outside_band_fields >>
     strip_tac >>
     Cases_on ‘eval_atoms st2.scopes atoms’ >>
     gvs[source_band_bind_call_result, source_band_inputs_def])
  >~ [‘panic_zero_function’] >-
    (Cases_on ‘st1.band.violated’
     >- (irule source_band_results_dirty_rhs >> simp[] >>
         rpt BasicProvers.TOP_CASE_TAC >>
         rw[] >> gvs[source_band_bind_call_result, source_band_inputs_def]) >>
     fs[source_band_inputs_def] >> drule source_agrees_outside_band_fields >>
     strip_tac >>
     gvs[] >> rpt BasicProvers.TOP_CASE_TAC >>
     rw[] >> gvs[source_band_bind_call_result, source_band_inputs_def])
  >~ [‘InvalidCompletion "non-boolean condition"’, ‘branch_of st1 _’] >-
    (Cases_on ‘st1.band.violated’
     >- (irule source_band_results_dirty_rhs >> simp[] >>
         Cases_on ‘branch_of st1 c’ >> gvs[source_band_inputs_def] >>
         rename1 ‘SOME b’ >> Cases_on ‘b’ >>
         gvs[source_band_pop_result, source_band_inputs_def, push_scope_def]) >>
     ‘source_agrees_outside_band st1 st2’ by fs[source_band_inputs_def] >>
     ‘branch_of st1 c = branch_of st2 c’ by
       metis_tac[branch_of_def, source_agrees_outside_band_fields] >>
     ‘source_band_inputs (push_scope st1) (push_scope st2)’ by simp[] >>
     Cases_on ‘branch_of st2 c’ >> gvs[] >>
     rename1 ‘SOME b’ >> Cases_on ‘b’ >>
     simp[source_band_pop_result])
  >~ [‘lookup_procedure env f’] >-
    (Cases_on ‘n = 0’ >> gvs[] >>
     Cases_on ‘lookup_procedure env f’ >> gvs[] >>
     rename1 ‘lookup_procedure env f = SOME p’ >>
     Cases_on ‘entry_scope env p args’ >> gvs[] >>
     irule source_band_restore_caller >>
     gvs[] >>
     rename1 ‘entry_scope env p args = SOME scope’ >>
     qexists_tac ‘scope’ >> gvs[])
  >~ [‘branch_of (eval_block n env prelude _ _).state c’] >-
    (match_mp_tac
       (SIMP_RULE (srw_ss()) [] (BETA_RULE (Q.INST
         [‘a1’ |-> ‘eval_block n env prelude (push_scope st1) gas’,
          ‘a2’ |-> ‘eval_block n env prelude (push_scope st2) gas’,
          ‘loop_step’ |->
         ‘λst g.
            case loop_after_body (pop_result (eval_block n env bd st g)).completion of
              LoopExit => pop_result (eval_block n env bd st g) with completion := NormalCompletion
            | LoopStop => pop_result (eval_block n env bd st g)
            | LoopNext => if n = 0 then
                            pop_result (eval_block n env bd st g) with completion := FuelExhausted
                          else eval_loop (n - 1) env prelude c bd
                                 (pop_result (eval_block n env bd st g)).state
                                 (pop_result (eval_block n env bd st g)).unused_gas_evidence’]
         loop_branches_band_results))) >>
     conj_tac >-
       (qpat_x_assum ‘∀right. source_band_inputs (push_scope st1) right ⇒ _’
          (qspec_then ‘push_scope st2’ mp_tac) >> simp[]) >>
     rpt strip_tac >>
     match_mp_tac (SIMP_RULE (srw_ss()) [] (Q.INST
       [‘st1’ |-> ‘(eval_block n env prelude (push_scope st1) gas).state’,
        ‘a1’ |-> ‘pop_result (eval_block n env bd
           (eval_block n env prelude (push_scope st1) gas).state
           (eval_block n env prelude (push_scope st1) gas).unused_gas_evidence)’,
        ‘a2’ |-> ‘pop_result (eval_block n env bd
           right (eval_block n env prelude (push_scope st1) gas).unused_gas_evidence)’]
       loop_next_band_results)) >>
     simp[source_band_pop_result])
QED

open solidityABITheory

Definition source_band_value_def:
  source_band_value (st1 : source_state) result1 result2 ⇔
    case result1 of
      INR c => supported_completion c ∧ ¬st1.band.violated ⇒ result2 = INR c
    | INL (v1, out1) =>
        ¬out1.band.violated ⇒
        ¬st1.band.violated ∧ 96 ≤ out1.band.base ∧
        ∃out2. result2 = INL (v1, out2) ∧ source_agrees_outside_band out1 out2
End

Theorem define_binding_outside_band[local,simp]:
  source_agrees_outside_band st1 st2 ⇒
  source_agrees_outside_band (define_binding x ty v st1) (define_binding x ty v st2)
Proof
  simp[define_binding_def, source_agrees_outside_band_def,
       source_state_component_equality] >>
  strip_tac >> gvs[]
QED

Theorem source_band_value_result[local]:
  source_band_inputs st1 st2 ∧ source_band_value st1 result1 result2 ⇒
  source_band_results st1
    (case result1 of
       INL (v, out) => normal_result (define_binding x ty v out) gas
     | INR c => abrupt_result c st1 gas)
    (case result2 of
       INL (v, out) => normal_result (define_binding x ty v out) gas
     | INR c => abrupt_result c st2 gas)
Proof
  Cases_on ‘result1’ >> simp[source_band_value_def]
  >- (BasicProvers.TOP_CASE_TAC >>
      simp[source_band_results_def, supported_completion_def] >>
      rename1 ‘define_binding x ty v out’ >>
      ntac 2 strip_tac >>
      ‘¬out.band.violated’ by fs[define_binding_def] >>
      fs[] >> gvs[source_results_agree_def] >>
      simp[define_binding_def])
  >- (simp[source_band_results_def] >> ntac 2 strip_tac >>
      ‘¬st1.band.violated’ by metis_tac[abrupt_result_clear] >>
      gvs[source_band_inputs_def, source_abrupt_results_agree])
QED

Theorem source_band_value_ok[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1 (INL (v, st1)) (INL (v, st2)) ∧
  source_band_value st1 (INR c) (INR c)
Proof
  simp[source_band_value_def, source_band_inputs_def] >> metis_tac[]
QED

Theorem memory_touch_band_base[local,simp]:
  (memory_touch p n st).band.base = st.band.base ∧
  (st.band.violated ⇒ (memory_touch p n st).band.violated)
Proof
  simp[memory_touch_def] >> rw[]
QED

Theorem memory_write_band_base[local,simp]:
  (memory_write p bs st).band.base = st.band.base ∧
  (st.band.violated ⇒ (memory_write p bs st).band.violated)
Proof
  simp[memory_write_def]
QED

Theorem memory_store_band_base[local,simp]:
  (memory_store p value st).band.base = st.band.base ∧
  (st.band.violated ⇒ (memory_store p value st).band.violated)
Proof
  simp[memory_store_def]
QED

Theorem source_band_memory_write_value[local,simp]:
  ∀entry l r (pack : 'a -> 'b) (address_of : 'a -> num) bs.
  source_band_value entry l r ⇒
  source_band_value entry
    (case l of INR c => INR c | INL (v, out) => INL (pack v, memory_write (address_of v) bs out))
    (case r of INR c => INR c | INL (v, out) => INL (pack v, memory_write (address_of v) bs out))
Proof
  rpt gen_tac >> Cases_on ‘l’ >> simp[source_band_value_def] >>
  rpt BasicProvers.TOP_CASE_TAC >> rw[] >>
  ‘¬r'.band.violated’ by metis_tac[memory_write_band_base] >>
  gvs[memory_write_agrees_outside_band]
QED

Theorem allocate_memory_band_value[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1 (allocate_memory n st1) (allocate_memory n st2)
Proof
  strip_tac >>
  Cases_on ‘st1.band.violated’
  >- (simp[allocate_memory_def, finalize_allocation_def, source_band_value_def, LET_THM, pairTheory.UNCURRY] >>
      rpt (COND_CASES_TAC >> simp[source_band_value_def]) >>
      gvs[]) >>
  fs[source_band_inputs_def] >>
  drule_all memory_load_free_pointer_agrees >> strip_tac >>
  ‘96 ≤ st2.band.base’ by metis_tac[source_agrees_outside_band_fields] >>
  simp[allocate_memory_def, finalize_allocation_def, source_band_value_def, LET_THM, pairTheory.UNCURRY] >>
  rpt (COND_CASES_TAC >> simp[source_band_value_def]) >>
  gvs[memory_store_def, memory_write_agrees_outside_band]
QED

Theorem source_band_value_bind[local]:
  source_band_value entry left right ∧
  (∀v st1 st2. left = INL (v, st1) ∧ source_band_inputs st1 st2 ⇒
     source_band_value st1 (next v st1) (next v st2)) ∧
  (∀v st. left = INL (v, st) ∧ st.band.violated ⇒
     ∀c. next v st = INR c ⇒ ¬supported_completion c) ⇒
  source_band_value entry
    (case left of INL (v, st) => next v st | INR c => INR c)
    (case right of INL (v, st) => next v st | INR c => INR c)
Proof
  Cases_on ‘left’ >> simp[source_band_value_def]
  >- (BasicProvers.TOP_CASE_TAC >> strip_tac >>
      rename1 ‘next v st’ >>
      Cases_on ‘next v st’ >> fs[]
      >- (BasicProvers.TOP_CASE_TAC >> fs[] >> strip_tac >>
          ‘¬st.band.violated’ by
            (CCONTR_TAC >> fs[] >>
             first_x_assum (qspec_then ‘st’ mp_tac) >> simp[]) >>
          fs[] >> gvs[] >>
          first_x_assum (qspec_then ‘out2’ mp_tac) >>
          simp[source_band_inputs_def]) >>
      strip_tac >>
      ‘¬st.band.violated’ by metis_tac[] >> fs[] >> gvs[] >>
      first_x_assum (qspec_then ‘out2’ mp_tac) >>
      simp[source_band_inputs_def]) >>
  rw[] >> gvs[]
QED

Theorem memory_read_band_value[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1 (INL (memory_read p n st1)) (INL (memory_read p n st2))
Proof
  strip_tac >>
  ‘source_band_pair (memory_read p n st1) (memory_read p n st2)’ by simp[] >>
  Cases_on ‘memory_read p n st1’ >> Cases_on ‘memory_read p n st2’ >>
  gvs[memory_read_def, source_band_pair_def, source_band_value_def,
      source_band_inputs_def] >> metis_tac[]
QED

Theorem memory_load_band_fields[local]:
  memory_load p st = (v, out) ⇒
  out.band.base = st.band.base ∧ (st.band.violated ⇒ out.band.violated)
Proof
  disch_then (mp_tac o AP_TERM (Term ‘λp : num # source_state. (SND p).band’)) >>
  simp[] >> metis_tac[memory_touch_band_base]
QED

Theorem memory_load_band_value[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1 (INL (memory_load p st1)) (INL (memory_load p st2))
Proof
  strip_tac >>
  ‘source_band_pair (memory_load p st1) (memory_load p st2)’ by simp[] >>
  Cases_on ‘memory_load p st1’ >> Cases_on ‘memory_load p st2’ >>
  gvs[source_band_pair_def, source_band_value_def, source_band_inputs_def] >>
  qpat_x_assum ‘memory_load p st1 = _’ (mp_tac o MATCH_MP memory_load_band_fields) >> metis_tac[]
QED

Theorem memory_bytes_band_value[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1 (INL (memory_bytes p st1)) (INL (memory_bytes p st2))
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.ISPECL
    [‘st1 : source_state’, ‘INL (memory_load p st1) : num # source_state + source_completion’,
     ‘INL (memory_load p st2) : num # source_state + source_completion’,
     ‘λn st. INL (memory_read (p + 32) n st) : word8 list # source_state + source_completion’]
    (Q.GENL [‘entry’, ‘left’, ‘right’, ‘next’] source_band_value_bind))) >>
  simp[memory_bytes_def, LET_THM, pairTheory.pair_CASE_UNCURRY, pairTheory.UNCURRY]
QED

Theorem allocate_byte_array_band_value[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1 (allocate_byte_array n st1) (allocate_byte_array n st2)
Proof
  strip_tac >> simp[allocate_byte_array_def] >>
  IF_CASES_TAC >- simp[source_band_value_def] >>
  mp_tac (BETA_RULE (Q.ISPECL
    [‘st1 : source_state’, ‘allocate_memory ((n + 31) DIV 32 * 32 + 32) st1’,
     ‘allocate_memory ((n + 31) DIV 32 * 32 + 32) st2’,
     ‘I : num -> num’, ‘I : num -> num’, ‘num_to_bytes 32 n’]
    source_band_memory_write_value)) >>
  simp[memory_store_def]
QED

Theorem yul_mem_read_length[local,simp]:
  ∀n p. LENGTH (yul_mem_read mem p n) = n
Proof
  Induct >> simp[yul_mem_read_def]
QED

Theorem yul_mem_read_take[local]:
  ∀k n p. TAKE k (yul_mem_read mem p n) = yul_mem_read mem p (MIN k n)
Proof
  Induct >> simp[yul_mem_read_def, MIN_DEF] >>
  Cases_on ‘n’ >> rw[yul_mem_read_def, MIN_DEF]
QED

Theorem memory_load_word_bound[local]:
  FST (memory_load p st) < 2 ** 256
Proof
  simp[memory_load_def, memory_read_def] >>
  mp_tac (Q.ISPEC ‘yul_mem_read (st : source_state).memory (p MOD 2 ** 256) 32’
    (GEN_ALL num_of_be_bytes_bound)) >> simp[]
QED

Theorem decode_memory_payload_agrees[local]:
  source_agrees_outside_band st1 st2 ∧
  reach ≤ FST (memory_load 64 st1) - (p + 32) ∧
  ¬(decode_reads (MemoryReference p ty) reach st1).band.violated ⇒
  TAKE reach (yul_mem_read st1.memory (p + 32) held) =
  TAKE reach (yul_mem_read st2.memory (p + 32) held)
Proof
  Cases_on ‘reach = 0’ >> simp[decode_reads_def, yul_mem_read_take, MIN_0, yul_mem_read_def] >>
  strip_tac >>
  ‘p + 32 < 2 ** 256’ by
    (mp_tac (Q.INST [‘p’ |-> ‘64’, ‘st’ |-> ‘st1 : source_state’] memory_load_word_bound) >> simp[] >> decide_tac) >>
  fs[LESS_MOD, source_agrees_outside_band_def] >>
  irule yul_mem_read_agrees_outside_band >>
  qexistsl_tac [‘st1.band.base’, ‘st1.band.reserve’] >>
  fs[band_overlaps_def, MIN_DEF] >> decide_tac
QED

Theorem source_band_value_error[local,simp]:
  source_band_value st (INR c) (INR c)
Proof
  simp[source_band_value_def]
QED

Theorem band_fail_supported[local,simp]:
  supported_completion (band_fail st c) ⇔ ¬st.band.violated ∧ supported_completion c
Proof
  simp[band_fail_def] >> rw[supported_completion_def]
QED

Theorem source_band_value_read[local]:
  ∀entry l r (sample : 'a -> 'b + source_completion).
    source_band_value entry (INL l) (INL r) ⇒
    source_band_value entry
      (case sample (FST l) of INL v => INL (v, SND l)
                           | INR c => INR (band_fail (SND l) c))
      (case sample (FST r) of INL v => INL (v, SND r)
                           | INR c => INR (band_fail (SND r) c))
Proof
  rpt gen_tac >> PairCases_on ‘l’ >> PairCases_on ‘r’ >>
  simp[source_band_value_def] >> strip_tac >>
  Cases_on ‘sample l0’ >> simp[source_band_value_def] >> rw[] >>
  gvs[band_fail_def] >> drule source_agrees_outside_band_fields >> strip_tac >> gvs[]
QED

Theorem read_result_memory_word_band_value[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1 (read_result (read_memory_word env ty p st1))
                        (read_result (read_memory_word env ty p st2))
Proof
  strip_tac >>
  mp_tac (Q.ISPECL [‘st1 : source_state’, ‘memory_load p st1’, ‘memory_load p st2’,
                   ‘word_value env ty’] source_band_value_read) >>
  simp[read_result_def, read_memory_word_def, LET_THM, pairTheory.UNCURRY]
QED

Theorem memory_byte_element_band_value[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1 (memory_byte_element p i st1) (memory_byte_element p i st2)
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.ISPECL
    [‘st1 : source_state’, ‘memory_load p st1’, ‘memory_load p st2’,
     ‘λn. if i < 0 ∨ &n ≤ i then INR (PanicCompletion 50)
          else INL ((p + 32 + Num i) MOD 2 ** 256)’] source_band_value_read)) >>
  simp[memory_byte_element_def, LET_THM, pairTheory.UNCURRY] >> rw[]
QED

Definition source_band_state_def:
  source_band_state (entry : source_state) left right ⇔
    case left of
      INR c => supported_completion c ⇒ ¬entry.band.violated ∧ right = INR c
    | INL st1 =>
        ¬st1.band.violated ⇒
        ¬entry.band.violated ∧ 96 ≤ st1.band.base ∧
        ∃st2. right = INL st2 ∧ source_agrees_outside_band st1 st2
End

Theorem source_band_state_ok[local,simp]:
  source_band_inputs st1 st2 ⇒ source_band_state st1 (INL st1) (INL st2)
Proof
  simp[source_band_state_def, source_band_inputs_def] >> metis_tac[]
QED

Theorem source_band_state_bind[local]:
  ∀entry entry2 left right (next : 'a -> source_state -> source_state + source_completion).
    source_band_inputs entry entry2 ∧ source_band_value entry left right ∧
    (∀v st1 st2. left = INL (v, st1) ∧ source_band_inputs st1 st2 ⇒
       source_band_state st1 (next v st1) (next v st2)) ⇒
    source_band_state entry
      (case left of INL (v, s) => next v s | INR c => INR (band_fail entry c))
      (case right of INL (v, s) => next v s | INR c => INR (band_fail entry2 c))
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on ‘left’ >> simp[source_band_value_def, source_band_state_def]
  >- (rename1 ‘source_band_value entry (INL item) right’ >>
      Cases_on ‘item’ >> fs[source_band_value_def] >>
      rename1 ‘next v st’ >>
      Cases_on ‘next v st’ >> fs[]
      >- (strip_tac >>
          ‘¬st.band.violated’ by
            (CCONTR_TAC >> fs[] >>
             first_x_assum (qspec_then ‘st’ mp_tac) >> simp[source_band_state_def]) >>
          fs[] >> gvs[] >>
          first_x_assum (qspec_then ‘out2’ mp_tac) >>
          simp[source_band_inputs_def, source_band_state_def]) >>
      strip_tac >>
      ‘¬st.band.violated’ by
        (CCONTR_TAC >> fs[] >>
         first_x_assum (qspec_then ‘st’ mp_tac) >> simp[source_band_state_def]) >>
      fs[] >> gvs[] >>
      first_x_assum (qspec_then ‘out2’ mp_tac) >>
      simp[source_band_inputs_def, source_band_state_def]) >>
  fs[source_band_value_def, band_fail_supported] >> rw[] >> gvs[band_fail_def, source_band_inputs_def] >>
  drule source_agrees_outside_band_fields >> strip_tac >> gvs[]
QED

Theorem source_band_state_write[local,simp]:
  source_band_state (memory_write p bs st) left right ⇒ source_band_state st left right
Proof
  Cases_on ‘left’ >> simp[source_band_state_def] >>
  metis_tac[memory_write_band_base]
QED

Theorem source_band_state_store[local,simp]:
  source_band_state (memory_store p value st) left right ⇒ source_band_state st left right
Proof
  simp[memory_store_def] >> metis_tac[source_band_state_write]
QED

Theorem source_band_state_written[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_state st1 (INL (memory_write p bs st1)) (INL (memory_write p bs st2))
Proof
  simp[source_band_state_def, source_band_inputs_def] >>
  metis_tac[memory_write_agrees_outside_band, memory_write_band_base]
QED

Theorem source_band_state_wrap[local]:
  source_band_state st1 left right ⇒
  source_band_value st1
    (case left of INL out => INL (v, out) | INR c => INR c)
    (case right of INL out => INL (v, out) | INR c => INR c) ∧
  (∀c. (case left of INL out => INL (v, out) | INR c => INR c) = INR c ∧
       supported_completion c ⇒ ¬st1.band.violated)
Proof
  Cases_on ‘left’ >> rw[source_band_state_def, source_band_value_def] >> gvs[]
QED

Theorem source_band_value_bind_state[local]:
  ∀entry l r (continue : 'a -> source_state -> source_state + source_completion).
    source_band_value entry l r ∧
    (∀v st1 st2. l = INL (v, st1) ∧ source_band_inputs st1 st2 ⇒
       source_band_state st1 (continue v st1) (continue v st2)) ⇒
    source_band_value entry
      (case l of
         INR c => INR c
       | INL (v, st) => (case continue v st of INL out => INL (v, out) | INR c => INR c))
      (case r of
         INR c => INR c
       | INL (v, st) => (case continue v st of INL out => INL (v, out) | INR c => INR c))
Proof
  rpt strip_tac >>
  mp_tac (BETA_RULE (Q.ISPECL [‘entry : source_state’, ‘l : 'a # source_state + source_completion’,
     ‘r : 'a # source_state + source_completion’,
     ‘λ(v : 'a) (st : source_state).
        case (continue v st : source_state + source_completion) of
          INL out => INL (v, out) | INR c => INR c’]
    (Q.GENL [‘entry’, ‘left’, ‘right’, ‘next’] source_band_value_bind))) >>
  disch_then match_mp_tac >> simp[] >>
  rpt strip_tac
  >- (first_x_assum drule_all >> strip_tac >>
      drule source_band_state_wrap >> simp[])
  >- (CCONTR_TAC >> fs[] >>
      ‘source_band_state st (continue v st) (continue v st)’ by metis_tac[source_inputs_same] >>
      metis_tac[source_band_state_wrap])
QED

Theorem zero_value_band[local]:
  (∀env fuel ty st1 st2. source_band_inputs st1 st2 ⇒
     source_band_value st1 (zero_value env fuel ty st1) (zero_value env fuel ty st2)) ∧
  (∀env fuel element p k st1 st2. source_band_inputs st1 st2 ⇒
     source_band_state st1 (zero_elements env fuel element p k st1)
                           (zero_elements env fuel element p k st2)) ∧
  (∀env fuel tys p st1 st2. source_band_inputs st1 st2 ⇒
     source_band_state st1 (zero_words env fuel tys p st1)
                           (zero_words env fuel tys p st2))
Proof
  ho_match_mp_tac zero_value_ind >> rpt strip_tac >>
  once_rewrite_tac[zero_value_def] >> simp[LET_THM]
  >~ [‘case ty of _ => _’] >-
    (Cases_on ‘ty’ >> gvs[]
     >~ [‘allocate_memory (32 * _) st1’, ‘zero_elements _ _ _ _ _ _’] >-
       (BasicProvers.TOP_CASE_TAC >> gvs[] >>
        ho_match_mp_tac source_band_value_bind_state >> simp[])
     >~ [‘lookup_struct env _’] >-
       (BasicProvers.TOP_CASE_TAC >> gvs[] >>
        Cases_on ‘fuel = 0’ >> gvs[] >>
        ho_match_mp_tac source_band_value_bind_state >> simp[]))
  >~ [‘memory_object_type element’] >-
    (Cases_on ‘k = 0’ >> simp[] >>
     Cases_on ‘memory_object_type element’ >> simp[] >>
     ho_match_mp_tac source_band_state_bind >>
     simp[] >> rpt strip_tac >>
     rename1 ‘memory_store p w left_state’ >>
     irule source_band_state_store >> qexistsl_tac [‘p’, ‘w’] >> gvs[])
  >- (ho_match_mp_tac source_band_state_bind >>
      simp[] >> rpt strip_tac >>
      rename1 ‘memory_store p w left_state’ >>
     irule source_band_state_store >> qexistsl_tac [‘p’, ‘w’] >> gvs[])
QED

Theorem new_memory_array_band_value[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1 (new_memory_array env ty n st1) (new_memory_array env ty n st2)
Proof
  strip_tac >>
  simp[new_memory_array_def, LET_THM] >>
  IF_CASES_TAC >> simp[] >>
  Cases_on ‘ty’ >> gvs[]
  >~ [‘zero_elements env _ _ _ _ _’] >-
    (ho_match_mp_tac source_band_value_bind_state >> simp[] >> rpt strip_tac >>
     rename1 ‘memory_store p n left_state’ >>
     irule source_band_state_store >> qexistsl_tac [‘p’, ‘n’] >>
     simp[zero_value_band]) >>
  ho_match_mp_tac (GEN_ALL source_band_value_bind) >> simp[] >>
  rw[source_band_value_def, source_band_inputs_def] >>
  gvs[memory_write_agrees_outside_band, memory_store_def]
QED

Theorem new_byte_array_band_value[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1 (new_byte_array bs st1) (new_byte_array bs st2)
Proof
  strip_tac >> simp[new_byte_array_def] >>
  ho_match_mp_tac (GEN_ALL source_band_value_bind) >> simp[] >>
  rw[source_band_value_def, copy_with_cleanup_def, source_band_inputs_def] >>
  gvs[memory_write_agrees_outside_band]
QED

Theorem source_band_value_map[local]:
  ∀entry left right (f : 'a -> 'b).
    source_band_value entry left right ⇒
    source_band_value entry
      (case left of INL (v, s) => INL (f v, s) | INR c => INR c)
      (case right of INL (v, s) => INL (f v, s) | INR c => INR c)
Proof
  rpt gen_tac >> Cases_on ‘left’ >> simp[source_band_value_def] >>
  Cases_on ‘x’ >>
  simp[source_band_value_def] >> rw[] >> gvs[]
QED

Theorem materialize_written_words_band[local]:
  ∀env ty p v st1 st2 (rest : source_state -> source_state + source_completion).
    source_band_inputs st1 st2 ∧
    (∀s1 s2. write_memory_word env ty p v st1 = INL s1 ∧ source_band_inputs s1 s2 ⇒
       source_band_state s1 (rest s1) (rest s2)) ⇒
    source_band_state st1
      (case write_memory_word env ty p v st1 of INL s => rest s | INR c => INR (band_fail st1 c))
      (case write_memory_word env ty p v st2 of INL s => rest s | INR c => INR (band_fail st2 c))
Proof
  rpt gen_tac >> strip_tac >>
  simp[write_memory_word_def] >> Cases_on ‘memory_word env ty v’ >>
  simp[band_fail_supported, source_band_state_ok] >-
    simp[source_band_state_def, band_fail_supported, supported_completion_def] >>
  irule source_band_state_store >> qexistsl_tac [‘p’, ‘x’] >> fs[write_memory_word_def]
QED

Theorem materialize_value_band[local]:
  (∀env ty v st1 st2. source_band_inputs st1 st2 ⇒
     source_band_value st1 (materialize_value env ty v st1) (materialize_value env ty v st2)) ∧
  (∀env tys vs p st1 st2. source_band_inputs st1 st2 ⇒
     source_band_state st1 (materialize_words env tys vs p st1) (materialize_words env tys vs p st2))
Proof
  ho_match_mp_tac materialize_value_ind >> rpt conj_tac >> rpt strip_tac >>
  simp[Once materialize_value_def] >> simp[Once materialize_value_def]
  >- (Cases_on ‘v’ >> simp[]
      >- (Cases_on ‘s’ >> simp[] >>
          IF_CASES_TAC >> simp[] >>
          ho_match_mp_tac source_band_value_map >> simp[]) >>
      Cases_on ‘ty’ >> gvs[Once ADD_COMM]
      >~ [‘REPLICATE’] >-
        (rename1 ‘ArrayT element length’ >> Cases_on ‘length’ >> gvs[] >>
         ho_match_mp_tac (GEN_ALL source_band_value_bind) >> simp[] >>
         rpt strip_tac >> gvs[]
         >- (irule (DISCH_ALL (CONJUNCT1 (UNDISCH (SPEC_ALL source_band_state_wrap)))) >>
             rename1 ‘source_band_state left
               (materialize_words env _ vs (p + 32) (memory_store p (LENGTH vs) left)) _’ >>
             irule source_band_state_store >> qexistsl_tac [‘p’, ‘LENGTH vs’] >> simp[])
         >- (rename1 ‘allocate_memory _ st1 = INL (p, left)’ >>
             rename1 ‘memory_store p (LENGTH vs) left’ >>
             ‘source_band_state left
               (materialize_words env (REPLICATE (LENGTH vs) element) vs
                 (p + 32) (memory_store p (LENGTH vs) left))
               (materialize_words env (REPLICATE (LENGTH vs) element) vs
                 (p + 32) (memory_store p (LENGTH vs) left))’ by
               (irule source_band_state_store >> qexistsl_tac [‘p’, ‘LENGTH vs’] >>
                simp[source_inputs_same]) >>
             metis_tac[source_band_state_wrap])
         >> metis_tac[source_band_state_wrap, source_inputs_same])
      >~ [‘lookup_struct env _’] >-
        (BasicProvers.TOP_CASE_TAC >> gvs[] >>
         ho_match_mp_tac (GEN_ALL source_band_value_bind) >> simp[] >>
         rpt strip_tac
         >- (irule (DISCH_ALL (CONJUNCT1 (UNDISCH (SPEC_ALL source_band_state_wrap)))) >> simp[])
         >> metis_tac[source_band_state_wrap, source_inputs_same]))
  >~ [‘write_memory_word env _ _ _ _’] >-
    (simp[List.nth (CONJUNCTS materialize_value_def, 2)] >>
     ho_match_mp_tac source_band_state_bind >>
     simp[] >> rpt strip_tac >>
     ho_match_mp_tac materialize_written_words_band >> simp[] >> metis_tac[])
  >> fs[CONJUNCT2 materialize_value_def, source_band_state_def, supported_completion_def, source_band_inputs_def]
QED

Theorem source_band_value_bind_fail[local]:
  ∀entry entry2 left right (next : 'a -> source_state -> ('b # source_state + source_completion)).
    source_band_inputs entry entry2 ∧ source_band_value entry left right ∧
    (∀v st1 st2. left = INL (v, st1) ∧ source_band_inputs st1 st2 ⇒
       source_band_value st1 (next v st1) (next v st2)) ⇒
    source_band_value entry
      (case left of INL (v, s) => (case next v s of INL r => INL r | INR c => INR (band_fail s c))
                  | INR c => INR (band_fail entry c))
      (case right of INL (v, s) => (case next v s of INL r => INL r | INR c => INR (band_fail s c))
                   | INR c => INR (band_fail entry2 c)) ∧
    (∀c. (case left of INL (v, s) => (case next v s of INL r => INL r | INR c => INR (band_fail s c))
                    | INR c => INR (band_fail entry c)) = INR c ∧
         supported_completion c ⇒ ¬entry.band.violated)
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on ‘left’ >> gvs[source_band_value_def, band_fail_supported]
  >- (Cases_on ‘x’ >> gvs[] >>
      rename1 ‘next v st’ >>
      Cases_on ‘next v st’ >> gvs[]
      >- (Cases_on ‘x’ >> gvs[] >> strip_tac >>
          ‘¬st.band.violated’ by
            (CCONTR_TAC >> fs[] >>
             first_x_assum (qspec_then ‘st’ mp_tac) >> simp[]) >>
          fs[] >> gvs[] >>
          first_x_assum (qspec_then ‘out2’ mp_tac) >> simp[source_band_inputs_def] >>
          rw[] >> gvs[]) >>
      strip_tac >> gvs[] >>
      first_x_assum (qspec_then ‘out2’ mp_tac) >>
      simp[source_band_inputs_def, band_fail_def] >> strip_tac >>
      drule source_agrees_outside_band_fields >> strip_tac >> gvs[]) >>
  rpt strip_tac >> gvs[band_fail_def, source_band_inputs_def] >>
  drule source_agrees_outside_band_fields >> strip_tac >> gvs[]
QED

Theorem materialize_argument_band_value[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1
    (case ty of LocatedT MemoryLoc element => materialize_value env element v st1
              | _ => INL (call_result_value st1.frame.self_address ty v, st1))
    (case ty of LocatedT MemoryLoc element => materialize_value env element v st2
              | _ => INL (call_result_value st2.frame.self_address ty v, st2))
Proof
  strip_tac >> Cases_on ‘ty’ >> simp[]
  >~ [‘materialize_value env _ v st1’] >-
    (rename1 ‘LocatedT loc element’ >> Cases_on ‘loc’ >> simp[materialize_value_band] >>
     rw[source_band_value_def, source_band_inputs_def] >>
     fs[source_band_inputs_def] >> drule source_agrees_outside_band_fields >> simp[]) >>
  rw[source_band_value_def, source_band_inputs_def] >>
  fs[source_band_inputs_def] >> drule source_agrees_outside_band_fields >> simp[]
QED

Theorem band_fail_arguments_cons[local]:
  (case (case result of INL (vs, out) => INL (v :: vs, out) | INR c => INR c) of
     INL r => INL r | INR c => INR (band_fail st c)) =
  (case result of INL (vs, out) => INL (v :: vs, out) | INR c => INR (band_fail st c))
Proof
  Cases_on ‘result’ >> simp[] >> Cases_on ‘x’ >> simp[]
QED

Theorem materialize_arguments_band_value[local]:
  ∀tys vs st1 st2. source_band_inputs st1 st2 ⇒
     source_band_value st1
       (materialize_arguments env tys vs st1) (materialize_arguments env tys vs st2) ∧
     (∀c. materialize_arguments env tys vs st1 = INR c ∧
          supported_completion c ⇒ ¬st1.band.violated)
Proof
  Induct >> Cases_on ‘vs’ >>
  simp[materialize_arguments_def, supported_completion_def] >>
  rpt gen_tac >> strip_tac >>
  simp_tac bool_ss [GSYM band_fail_arguments_cons] >>
  ho_match_mp_tac source_band_value_bind_fail >> simp[] >>
  rpt strip_tac >> ho_match_mp_tac source_band_value_map >> simp[]
QED

Theorem source_band_value_write[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1 (INL (v, memory_write p bs st1))
                        (INL (v, memory_write p bs st2))
Proof
  simp[source_band_value_def, source_band_inputs_def] >>
  metis_tac[memory_write_agrees_outside_band]
QED

Theorem scratch_write_band[local,simp]:
  (scratch_write w st).band.base = st.band.base ∧
  (scratch_write w st).band.reserve = st.band.reserve ∧
  (scratch_write w st).band.violated =
   (st.band.violated ∨ IS_SOME w ∧ band_overlaps st.band.base st.band.reserve 0 32)
Proof
  Cases_on ‘w’ >> simp[scratch_write_def, num_to_bytes_def]
QED

Theorem scratch_write_band_inputs[local,simp]:
  source_band_inputs st1 st2 ⇒ source_band_inputs (scratch_write w st1) (scratch_write w st2)
Proof
  Cases_on ‘w’ >> simp[scratch_write_def]
QED

Theorem byte_contents_band_value[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1 (byte_contents st1 r) (byte_contents st2 r)
Proof
  strip_tac >> Cases_on ‘st1.band.violated’
  >- (Cases_on ‘r’ >> simp[byte_contents_def] >>
      rpt BasicProvers.TOP_CASE_TAC >>
      gvs[source_band_value_def, memory_bytes_def, LET_THM, pairTheory.UNCURRY])
  >> fs[source_band_inputs_def] >>
  drule source_agrees_outside_band_fields >> strip_tac >>
  Cases_on ‘r’ >> simp[byte_contents_def] >>
  rpt BasicProvers.TOP_CASE_TAC >>
  gvs[source_band_value_def, scratch_write_def, memory_write_agrees_outside_band,
      memory_bytes_band_value, source_band_inputs_def] >>
  BasicProvers.TOP_CASE_TAC >> simp[memory_write_agrees_outside_band]
QED

Theorem read_result_memory_array_element_band_value[local]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1
    (case memory_array_element ty p i st1 of INL (q, elt, s) => INL ((q, elt), s) | INR c => INR c)
    (case memory_array_element ty p i st2 of INL (q, elt, s) => INL ((q, elt), s) | INR c => INR c)
Proof
  strip_tac >>
  Cases_on ‘ty’ >> simp[memory_array_element_def] >>
  rename1 ‘memory_length (ArrayT element len) p st1’ >>
  Cases_on ‘len’ >> simp[memory_length_def, memory_data_def, LET_THM, pairTheory.UNCURRY]
  >- (mp_tac (BETA_RULE (Q.ISPECL
        [‘st1 : source_state’, ‘memory_load p st1’, ‘memory_load p st2’,
         ‘λn. if i < 0 ∨ &n ≤ i then INR (PanicCompletion 50)
              else INL (((p + 32 + 32 * Num i) MOD 2 ** 256), element : sol_type)’]
        source_band_value_read)) >>
      simp[LET_THM, pairTheory.UNCURRY] >> rw[] >> fs[]) >>
  IF_CASES_TAC >> simp[]
QED

Theorem source_band_value_then[local]:
  ∀entry l r (next : 'a -> source_state -> 'b # source_state + source_completion).
    source_band_value entry l r ∧
    (∀v st1 st2. source_band_inputs st1 st2 ⇒
       source_band_value st1 (next v st1) (next v st2)) ∧
    (∀v st c. st.band.violated ∧ next v st = INR c ⇒ ¬supported_completion c) ⇒
    source_band_value entry
      (case l of INL (v, s) => next v s | INR c => INR c)
      (case r of INL (v, s) => next v s | INR c => INR c)
Proof
  rpt strip_tac >> irule source_band_value_bind >> simp[] >> metis_tac[]
QED

Theorem read_result_memory_word_failure_band[local,simp]:
  st.band.violated ∧ read_result (read_memory_word env ty p st) = INR c ⇒
  ¬supported_completion c
Proof
  rw[read_result_def, read_memory_word_def, LET_THM, pairTheory.UNCURRY, AllCaseEqs(),
     band_fail_supported] >>
  gvs[band_fail_supported]
QED

Theorem memory_index_band_value[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1
    (case memory_array_element ty p i st1 of
       INL (q, elt, s) => read_result (read_memory_word env elt q s) | INR c => INR c)
    (case memory_array_element ty p i st2 of
       INL (q, elt, s) => read_result (read_memory_word env elt q s) | INR c => INR c)
Proof
  strip_tac >>
  qspecl_then
    [‘st1’,
     ‘case memory_array_element ty p i st1 of INL (q, elt, s) => INL ((q, elt), s) | INR c => INR c’,
     ‘case memory_array_element ty p i st2 of INL (q, elt, s) => INL ((q, elt), s) | INR c => INR c’,
     ‘λ(q, elt) s. read_result (read_memory_word env elt q s)’]
    mp_tac (INST_TYPE [alpha |-> “:num # sol_type”, beta |-> “:runtime_value”] source_band_value_then) >>
  simp[read_result_memory_array_element_band_value, pairTheory.FORALL_PROD, pairTheory.UNCURRY] >>
  disch_then mp_tac >>
  Cases_on ‘memory_array_element ty p i st1’ >>
  Cases_on ‘memory_array_element ty p i st2’ >>
  simp[] >> rpt BasicProvers.TOP_CASE_TAC >>
  gvs[pairTheory.pair_CASE_UNCURRY, pairTheory.UNCURRY] >>
  metis_tac[read_result_memory_word_failure_band]
QED

Theorem memory_byte_index_band_value[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1
    (case memory_byte_element p i st1 of
       INL (q, s) => read_result (read_memory_word env (FixedBytesT 1) q s) | INR c => INR c)
    (case memory_byte_element p i st2 of
       INL (q, s) => read_result (read_memory_word env (FixedBytesT 1) q s) | INR c => INR c)
Proof
  strip_tac >> ho_match_mp_tac source_band_value_then >> simp[] >> metis_tac[read_result_memory_word_failure_band]
QED

Theorem packed_call_data_band_value[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1 (packed_call_data st1 v) (packed_call_data st2 v)
Proof
  strip_tac >> simp[packed_call_data_def] >>
  ho_match_mp_tac source_band_value_then >> simp[] >>
  conj_tac
  >- (Cases_on ‘v’ >> simp[] >> BasicProvers.TOP_CASE_TAC >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  simp[LET_THM, pairTheory.UNCURRY] >>
  rw[source_band_value_def, source_band_inputs_def] >>
  gvs[] >> drule_all memory_load_free_pointer_agrees >> strip_tac >>
  drule source_agrees_outside_band_fields >> strip_tac >>
  gvs[LET_THM, pairTheory.UNCURRY,
      memory_write_agrees_outside_band, band_overlaps_def]
QED

Theorem source_agrees_return_data[local,simp]:
  source_agrees_outside_band st1 st2 ⇒
  source_agrees_outside_band (st1 with return_data := data) (st2 with return_data := data)
Proof
  simp[source_agrees_outside_band_def, source_state_component_equality] >>
  strip_tac >> gvs[]
QED

Theorem source_agrees_targets[local,simp]:
  source_agrees_outside_band st1 st2 ⇒
  source_agrees_outside_band (st1 with targets := targets) (st2 with targets := targets)
Proof
  simp[source_agrees_outside_band_def, source_state_component_equality] >>
  strip_tac >> gvs[]
QED

Theorem source_agrees_world[local,simp]:
  source_agrees_outside_band st1 st2 ⇒
  source_agrees_outside_band (st1 with world := world) (st2 with world := world)
Proof
  simp[source_agrees_outside_band_def, source_state_component_equality] >>
  strip_tac >> gvs[]
QED

Theorem eval_precompile_failure_unsupported[local,simp]:
  eval_precompile st name address allow_empty decode input = INR c ⇒
  ¬supported_completion c
Proof
  simp[eval_precompile_def, AllCaseEqs()] >> rw[] >> simp[supported_completion_def]
QED

Theorem eval_precompile_band_value[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1
    (eval_precompile st1 name address allow_empty decode input)
    (eval_precompile st2 name address allow_empty decode input)
Proof
  strip_tac >> Cases_on ‘st1.band.violated’
  >- (simp[eval_precompile_def] >> rpt BasicProvers.TOP_CASE_TAC >>
      gvs[source_band_value_def, supported_completion_def]) >>
  fs[source_band_inputs_def] >>
  drule source_agrees_outside_band_fields >> strip_tac >>
  simp[eval_precompile_def] >> rpt BasicProvers.TOP_CASE_TAC >>
  gvs[source_band_value_def, supported_completion_def, memory_write_agrees_outside_band]
QED

Theorem eval_precompile_read_band_value[local]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1
    (eval_precompile
       (SND (memory_read p n (memory_store 0 0 (memory_write p input st1))))
       name a empty decode
       (FST (memory_read p n (memory_store 0 0 (memory_write p input st1)))))
    (eval_precompile
       (SND (memory_read p n (memory_store 0 0 (memory_write p input st2))))
       name a empty decode
       (FST (memory_read p n (memory_store 0 0 (memory_write p input st2)))))
Proof
  strip_tac >>
  qabbrev_tac ‘s1 = memory_store 0 0 (memory_write p input st1)’ >>
  qabbrev_tac ‘s2 = memory_store 0 0 (memory_write p input st2)’ >>
  ‘source_band_value s1 (INL (memory_read p n s1)) (INL (memory_read p n s2))’ by
    simp[Abbr ‘s1’, Abbr ‘s2’] >>
  ‘source_band_value st1 (INL (memory_read p n s1)) (INL (memory_read p n s2))’ by
    (fs[source_band_value_def, pairTheory.pair_CASE_UNCURRY, pairTheory.UNCURRY] >>
     metis_tac[memory_store_band_base, memory_write_band_base, Abbr ‘s1’]) >>
  mp_tac (Q.ISPECL
    [‘st1 : source_state’,
     ‘INL (memory_read p n s1) : byte list # source_state + source_completion’,
     ‘INL (memory_read p n s2) : byte list # source_state + source_completion’,
     ‘λbs st. eval_precompile st name a empty decode bs’] source_band_value_then) >>
  simp[pairTheory.pair_CASE_UNCURRY, pairTheory.UNCURRY] >>
  metis_tac[eval_precompile_failure_unsupported]
QED

Theorem ecrecover_band_value[local]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1
    (eval_builtin st1 EcrecoverBuiltin
      [ScalarValue (BytesValue hb); ScalarValue (IntegerValue vi);
       ScalarValue (BytesValue rb); ScalarValue (BytesValue sb)])
    (eval_builtin st2 EcrecoverBuiltin
      [ScalarValue (BytesValue hb); ScalarValue (IntegerValue vi);
       ScalarValue (BytesValue rb); ScalarValue (BytesValue sb)])
Proof
  strip_tac >>
  qabbrev_tac ‘bs = hb ++ num_to_bytes 32 (Num vi) ++ rb ++ sb’ >>
  mp_tac (Q.ISPECL
    [‘st1 : source_state’,
     ‘INL (memory_load 64 st1) : num # source_state + source_completion’,
     ‘INL (memory_load 64 st2) : num # source_state + source_completion’,
     ‘λp st. case memory_read p 128 (memory_store 0 0 (memory_write p bs st)) of
               (input, st') => eval_precompile st' "ecrecover" 1w T
                 (λdata. AddressValue (word_of_bytes_be (DROP 12 data))) input’]
    source_band_value_then) >>
  simp[eval_builtin_def, LET_THM, pairTheory.pair_CASE_UNCURRY, pairTheory.UNCURRY] >>
  disch_then irule >> rpt strip_tac
  >~ [‘F’] >- (drule eval_precompile_failure_unsupported >> simp[]) >>
  irule eval_precompile_read_band_value >> simp[]
QED

Theorem ecrecover_bad_operands[local]:
  (∀hb vi rb sb. vs ≠
    [ScalarValue (BytesValue hb); ScalarValue (IntegerValue vi);
     ScalarValue (BytesValue rb); ScalarValue (BytesValue sb)]) ⇒
  eval_builtin st EcrecoverBuiltin vs = INR (InvalidCompletion "bad builtin operands")
Proof
  Cases_on ‘vs’ >- simp[eval_builtin_def] >>
  rename1 ‘eval_builtin st EcrecoverBuiltin (a :: rest)’ >>
  Cases_on ‘rest’ >- simp[eval_builtin_def] >>
  rename1 ‘eval_builtin st EcrecoverBuiltin (a :: b :: rest)’ >>
  Cases_on ‘rest’ >- simp[eval_builtin_def] >>
  rename1 ‘eval_builtin st EcrecoverBuiltin (a :: b :: c :: rest)’ >>
  Cases_on ‘rest’ >- simp[eval_builtin_def] >>
  rename1 ‘eval_builtin st EcrecoverBuiltin (a :: b :: c :: d :: rest)’ >>
  Cases_on ‘rest’ >> simp[eval_builtin_def] >>
  rpt strip_tac >> rpt (BasicProvers.TOP_CASE_TAC >> gvs[])
QED

Theorem packed_precompile_band_value[local]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1
    (case packed_call_data st1 v of
       INL (bs, st) => eval_precompile st name addr allow_empty decode bs
     | INR c => INR c)
    (case packed_call_data st2 v of
       INL (bs, st) => eval_precompile st name addr allow_empty decode bs
     | INR c => INR c)
Proof
  strip_tac >> ho_match_mp_tac source_band_value_then >> simp[] >>
  metis_tac[eval_precompile_failure_unsupported]
QED

Theorem eval_builtin_band_value[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1 (eval_builtin st1 op vs) (eval_builtin st2 op vs)
Proof
  strip_tac >> Cases_on ‘op’
  >~ [‘eval_builtin st1 EcrecoverBuiltin vs’] >-
    (Cases_on ‘∃hb vi rb sb. vs =
        [ScalarValue (BytesValue hb); ScalarValue (IntegerValue vi);
         ScalarValue (BytesValue rb); ScalarValue (BytesValue sb)]’ >>
     gvs[ecrecover_band_value, ecrecover_bad_operands]) >>
  Cases_on ‘vs’ >> simp[eval_builtin_def, solidityCoreTheory.operand_cases_constant] >>
  Cases_on ‘t’ >> simp[packed_precompile_band_value, solidityCoreTheory.operand_cases_constant]
  >~ [‘byte_contents st1 _’] >-
   (Cases_on ‘h’ >> simp[] >>
    ho_match_mp_tac source_band_value_then >>
    simp[supported_completion_def])
  >~ [‘erc7201_preimage _’] >-
   (Cases_on ‘h’ >> simp[] >>
    ho_match_mp_tac source_band_value_then >>
    simp[supported_completion_def])
  >> (Cases_on ‘st1.band.violated’
      >- (rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> simp[source_band_value_def] >>
          rename1 ‘allocate_byte_array n st1 = INL (p, out)’ >>
          mp_tac (Q.INST [‘n’ |-> ‘n’, ‘st1’ |-> ‘st1’, ‘st2’ |-> ‘st1’]
            allocate_byte_array_band_value) >>
          asm_simp_tac bool_ss [source_inputs_same, source_band_value_def, sumTheory.sum_case_def,
                                pairTheory.pair_case_def]) >>
      fs[source_band_inputs_def] >> drule source_agrees_outside_band_fields >> strip_tac >>
      ‘source_band_inputs st1 st2’ by
        (simp[source_band_inputs_def] >> metis_tac[]) >>
      gvs[] >> rpt (BasicProvers.TOP_CASE_TAC >> gvs[])
      >> gvs[source_band_value_def, memory_write_agrees_outside_band])
QED

Theorem decode_reads_band_inputs[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_inputs (decode_reads r reach st1) (decode_reads r reach st2)
Proof
  Cases_on ‘r’ >> simp[decode_reads_def]
QED

Theorem decode_reads_band_state[local,simp]:
  (decode_reads r reach st).band.base = st.band.base ∧
  (st.band.violated ⇒ (decode_reads r reach st).band.violated)
Proof
  Cases_on ‘r’ >> simp[decode_reads_def] >> metis_tac[]
QED

Theorem decode_reads_clear[local]:
  ¬st.band.violated ∧ ¬decode_reads_band st.band r reach ∧
  reach ≤ decode_bound r (FST (memory_load 64 st)) input_len ⇒
  ¬(decode_reads r reach st).band.violated
Proof
  Cases_on ‘r’ >> simp[decode_reads_band_def, decode_reads_def, decode_bound_def] >>
  rpt strip_tac >>
  rename1 ‘p + 32’ >>
  Cases_on ‘reach = 0’ >> fs[band_overlaps_def] >>
  ‘p + 32 < 2 ** 256’ by
    (mp_tac (Q.INST [‘p’ |-> ‘64’, ‘st’ |-> ‘st : source_state’] memory_load_word_bound) >>
     simp[] >> decide_tac) >>
  fs[LESS_MOD]
QED

Theorem decode_source_band[local]:
  source_band_inputs st1 st2 ⇒
  case decode_source st1 r of
    INR c =>
      supported_completion c ∧ ¬st1.band.violated ⇒ decode_source st2 r = INR c
  | INL (bs, input_len, out1) =>
      ¬out1.band.violated ⇒
      ¬st1.band.violated ∧ 96 ≤ out1.band.base ∧
      ∃bs2 out2.
        decode_source st2 r = INL (bs2, input_len, out2) ∧ LENGTH bs2 = LENGTH bs ∧
        source_agrees_outside_band out1 out2 ∧
        ∀reach. reach ≤ decode_bound r (FST (memory_load 64 out1)) input_len ∧
                ¬(decode_reads r reach out1).band.violated ⇒ TAKE reach bs = TAKE reach bs2
Proof
  strip_tac >> Cases_on ‘r’ >> simp[decode_source_def]
  >~ [‘memory_load p st1’] >-
   (rename1 ‘memory_load p st1’ >>
    IF_CASES_TAC >> simp[LET_THM, pairTheory.UNCURRY] >>
    mp_tac (Q.INST [‘p’ |-> ‘p’] memory_load_band_value) >>
    Cases_on ‘memory_load p st1’ >>
    asm_simp_tac bool_ss [source_band_value_def, sumTheory.sum_case_def, pairTheory.pair_case_def] >>
    rpt strip_tac >> gvs[] >>
    drule source_agrees_outside_band_fields >> strip_tac >>
    simp[decode_bound_def] >> rpt strip_tac >> irule decode_memory_payload_agrees >>
    simp[] >> qexists_tac ‘s’ >> simp[])
  >> qmatch_goalsub_abbrev_tac ‘byte_contents st1 r0’ >>
  ‘source_band_value st1 (byte_contents st1 r0) (byte_contents st2 r0)’ by simp[] >>
  Cases_on ‘byte_contents st1 r0’ >> gvs[source_band_value_def] >>
  Cases_on ‘x’ >> gvs[] >> rw[] >> gvs[]
QED

Theorem abi_materialize_result_band[local]:
  source_band_inputs entry1 entry2 ∧ source_band_inputs st1 st2 ∧
  (entry1.band.violated ⇒ st1.band.violated) ⇒
  source_band_results entry1
    (case materialize_arguments env tys vs st1 of
       INL (values, s) => normal_result (define_binding x ty (pack_results values) s) gas
     | INR c => abrupt_result c entry1 gas)
    (case materialize_arguments env tys vs st2 of
       INL (values, s) => normal_result (define_binding x ty (pack_results values) s) gas
     | INR c => abrupt_result c entry2 gas)
Proof
  strip_tac >>
  qpat_x_assum ‘source_band_inputs st1 st2’ (mp_tac o MATCH_MP
    (Q.SPECL [‘tys’, ‘vs’, ‘st1’, ‘st2’] materialize_arguments_band_value)) >>
  Cases_on ‘materialize_arguments env tys vs st1’ >> simp[source_band_value_def]
  >- (Cases_on ‘x'’ >> simp[source_band_results_def, define_binding_def, supported_completion_def] >>
      rw[] >> gvs[source_normal_results_agree, source_agrees_outside_band_def,
                  source_state_component_equality]) >>
  simp[source_band_results_def] >> rw[] >> gvs[] >>
  drule abrupt_result_clear >> rfs[source_band_inputs_def, source_abrupt_results_agree] >> gvs[]
QED

Theorem decode_source_length[local]:
  decode_source st r = INL (bs, input_len, out) ⇒ LENGTH bs ≤ input_len
Proof
  Cases_on ‘r’ >> simp[decode_source_def, LET_THM, pairTheory.UNCURRY] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[MIN_DEF]) >> rw[] >> simp[] >>
  qpat_x_assum ‘(_,_) = memory_load _ _’ (assume_tac o SYM) >> simp[]
QED

Theorem source_band_unsupported_result[local,simp]:
  ¬supported_completion c ⇒ source_band_results entry (abrupt_result c st gas) r
Proof
  simp[source_band_results_def]
QED

Theorem source_band_results_require[local]:
  ∀entry l r gate.
    (supported_completion l.completion ∧ ¬l.state.band.violated ⇒ gate) ∧
    (gate ⇒ source_band_results entry l r) ⇒ source_band_results entry l r
Proof
  simp[source_band_results_def] >> metis_tac[]
QED

Theorem materialize_arguments_result_clear[local]:
  (case materialize_arguments env tys vs st of
     INL (values, s) => normal_result (define_binding x ty (f values) s) gas
   | INR c => abrupt_result c entry gas) = res ∧
  supported_completion res.completion ∧ ¬res.state.band.violated ⇒ ¬st.band.violated
Proof
  strip_tac >>
  Cases_on ‘st.band.violated’ >> fs[] >>
  ‘source_band_inputs st st’ by simp[] >>
  qpat_x_assum ‘source_band_inputs st st’ (mp_tac o MATCH_MP
    (Q.SPECL [‘tys’, ‘vs’, ‘st’, ‘st’] materialize_arguments_band_value)) >>
  Cases_on ‘materialize_arguments env tys vs st’ >>
  simp_tac bool_ss [source_band_value_def, sumTheory.sum_case_def] >>
  rpt strip_tac >> gvs[define_binding_def] >>
  gvs[source_band_value_def, define_binding_def] >>
  BasicProvers.TOP_CASE_TAC >> gvs[]
QED

val abi_materialize_clear =
  Q.INST [‘f’ |-> ‘pack_results’] materialize_arguments_result_clear

Theorem abi_decode_stmt_band_results[local]:
  source_band_inputs st1 st2 ⇒
  source_band_results st1
    (simple_stmt n env (DefineStmt x ty (AbiDecodeOperation tys atom)) st1 gas)
    (simple_stmt n env (DefineStmt x ty (AbiDecodeOperation tys atom)) st2 gas)
Proof
  strip_tac >>
  simp[simple_stmt_def, LET_THM] >>
  Cases_on ‘eval_atom st1.scopes atom’ >> gvs[supported_completion_def] >>
  rename1 ‘eval_atom st1.scopes atom = SOME value’ >>
  Cases_on ‘value’ >> gvs[supported_completion_def] >>
  rename1 ‘decode_source st1 r’ >>
  drule decode_source_band >> disch_then (qspec_then ‘r’ mp_tac) >>
  Cases_on ‘decode_source st1 r’ >> simp[]
  >- (rename1 ‘decode_source st1 r = INL item’ >>
      PairCases_on ‘item’ >> simp[] >> strip_tac >>
      irule source_band_results_require >> qexists_tac ‘¬(item2 : source_state).band.violated’ >>
      conj_tac
      >~ [‘source_band_results st1 _ _’] >-
        (strip_tac >> gvs[] >>
         ‘source_agrees_outside_band st1 st2’ by fs[source_band_inputs_def] >>
         qpat_x_assum ‘source_agrees_outside_band st1 st2’
           (fn th => assume_tac th >> strip_assume_tac (MATCH_MP source_agrees_outside_band_fields th)) >>
         drule_all memory_load_free_pointer_agrees >> strip_tac >>
         qpat_x_assum ‘source_agrees_outside_band item2 out2’
           (fn th => assume_tac th >> strip_assume_tac (MATCH_MP source_agrees_outside_band_fields th)) >>
         gvs[] >>
         COND_CASES_TAC
         >- simp[source_band_results_def, supported_completion_def] >>
         simp[] >>
         qabbrev_tac ‘free = FST (memory_load 64 out2)’ >>
         qabbrev_tac ‘bound = decode_bound r free item1’ >>
         Cases_on ‘decode_input env tys item0 item1 bound 0 free out2.band’ >> simp[]
         >- (rename1 ‘decode_input _ _ _ _ _ _ _ _ = INL item’ >>
             PairCases_on ‘item’ >> simp[] >>
             rename1 ‘decode_input _ _ _ _ _ _ _ _ = INL (vs, reach)’ >>
             Cases_on ‘bound < reach’ >> simp[supported_completion_def] >>
             Cases_on ‘¬NULL tys ∧ decode_reads_free_pointer r reach’ >>
             simp[supported_completion_def] >>
             irule source_band_results_require >> qexists_tac ‘¬(decode_reads r reach item2).band.violated’ >>
             conj_tac
             >~ [‘source_band_results st1 _ _’] >-
               (strip_tac >>
                ‘TAKE reach item0 = TAKE reach bs2’ by fs[] >>
                drule_all decode_input_prefix >> strip_tac >>
                simp[] >> irule abi_materialize_result_band >>
                simp[decode_reads_band_inputs, source_band_inputs_def])
             >> strip_tac >> irule abi_materialize_clear >> metis_tac[])
         >> Cases_on ‘LENGTH item0 < item1 ∨ bound < item1’ >> simp[supported_completion_def] >>
         Cases_on ‘decode_reads_free_pointer r item1’ >> simp[supported_completion_def] >>
         Cases_on ‘decode_reads_band out2.band r item1’ >> simp[supported_completion_def] >>
         ‘¬(decode_reads r item1 item2).band.violated’ by
           (irule decode_reads_clear >> fs[] >> qexists_tac ‘item1’ >> simp[Abbr ‘bound’]) >>
         ‘TAKE item1 item0 = TAKE item1 bs2’ by fs[] >>
         drule decode_source_length >> strip_tac >>
         ‘item0 = bs2’ by metis_tac[listTheory.TAKE_LENGTH_TOO_LONG] >>
         gvs[source_band_results_def])
      >> rpt strip_tac >>
      Cases_on ‘2 ** 255 ≤ item1’ >> gvs[supported_completion_def] >>
      qabbrev_tac ‘free = FST (memory_load 64 item2)’ >>
      qabbrev_tac ‘bound = decode_bound r free item1’ >>
      Cases_on ‘decode_input env tys item0 item1 bound 0 free item2.band’ >> gvs[]
      >- (rename1 ‘decode_input _ _ _ _ _ _ _ _ = INL item’ >>
          PairCases_on ‘item’ >> gvs[] >>
          rename1 ‘decode_input _ _ _ _ _ _ _ _ = INL (vs, reach)’ >>
          Cases_on ‘bound < reach’ >> gvs[supported_completion_def] >>
          Cases_on ‘¬NULL tys ∧ decode_reads_free_pointer r reach’ >>
          gvs[supported_completion_def] >>
          metis_tac[abi_materialize_clear, decode_reads_band_state])
      >> Cases_on ‘LENGTH item0 < item1 ∨ bound < item1’ >> gvs[supported_completion_def] >>
      Cases_on ‘decode_reads_free_pointer r item1’ >> gvs[supported_completion_def] >>
      Cases_on ‘decode_reads_band item2.band r item1’ >> gvs[supported_completion_def] >>
      metis_tac[abrupt_result_clear]) >>
  simp[source_band_results_def] >> rpt strip_tac >> gvs[] >>
  drule abrupt_result_clear >> rfs[source_band_inputs_def] >> gvs[] >>
  drule source_agrees_outside_band_fields >> strip_tac >> gvs[]
QED

Theorem source_band_value_dirty_rhs[local]:
  entry.band.violated ∧ source_band_value entry left left ⇒
  source_band_value entry left right
Proof
  Cases_on ‘left’ >> simp[source_band_value_def] >>
  Cases_on ‘x’ >> simp[] >> metis_tac[]
QED

Theorem source_band_value_related[local]:
  ∀(f : source_state -> 'a # source_state + source_completion) st1 st2.
    source_band_inputs st1 st2 ∧
    (∀s1 s2. source_agrees_outside_band s1 s2 ∧ source_band_inputs s1 s2 ⇒
               source_band_value s1 (f s1) (f s2)) ⇒
    source_band_value st1 (f st1) (f st2)
Proof
  rpt strip_tac >>
  Cases_on ‘st1.band.violated’
  >- (irule source_band_value_dirty_rhs >> simp[] >>
      first_x_assum match_mp_tac >>
      simp[source_agrees_outside_band_def, memory_agrees_outside_band_def]) >>
  first_x_assum match_mp_tac >> fs[source_band_inputs_def]
QED

Theorem outcome_result_band_value[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1 (outcome_result st1 outcome) (outcome_result st2 outcome)
Proof
  Cases_on ‘outcome’ >> simp[outcome_result_def]
QED

Theorem navigate_result_band_value[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1 (navigate_result env r scalar st1) (navigate_result env r scalar st2)
Proof
  strip_tac >> ho_match_mp_tac source_band_value_related >> simp[] >> rpt strip_tac >>
  drule source_agrees_outside_band_fields >> strip_tac >>
  simp[navigate_result_def] >> BasicProvers.TOP_CASE_TAC >> simp[]
QED

Theorem key_preimage_write_band[local,simp]:
  (key_preimage_write bs slot st).band.base = st.band.base ∧
  (st.band.violated ⇒ (key_preimage_write bs slot st).band.violated)
Proof
  simp[key_preimage_write_def, LET_THM, pairTheory.UNCURRY]
QED

Theorem key_preimage_write_band_inputs[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_inputs (key_preimage_write bs slot st1) (key_preimage_write bs slot st2)
Proof
  rw[source_band_inputs_def] >> simp[] >>
  drule_all memory_load_free_pointer_agrees >>
  rw[key_preimage_write_def, LET_THM, pairTheory.UNCURRY, memory_store_def,
     memory_write_agrees_outside_band]
QED

Theorem navigate_mapping_key_band_value[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1
    (navigate_result env
      (StorageReference PersistentStorage addr slot 0 (MappingT key valty) layout)
      (BytesValue bs)
      (key_preimage_write bs slot st1))
    (navigate_result env
      (StorageReference PersistentStorage addr slot 0 (MappingT key valty) layout)
      (BytesValue bs)
      (key_preimage_write bs slot st2))
Proof
  strip_tac >>
  ‘source_band_value (key_preimage_write bs slot st1)
    (navigate_result env
      (StorageReference PersistentStorage addr slot 0 (MappingT key valty) layout)
      (BytesValue bs) (key_preimage_write bs slot st1))
    (navigate_result env
      (StorageReference PersistentStorage addr slot 0 (MappingT key valty) layout)
      (BytesValue bs) (key_preimage_write bs slot st2))’ by simp[] >>
  qmatch_goalsub_abbrev_tac ‘source_band_value st1 left right’ >>
  Cases_on ‘left’ >> gvs[source_band_value_def]
  >- (Cases_on ‘x’ >> fs[] >> metis_tac[key_preimage_write_band]) >>
  gvs[navigate_result_def, solidityStorageTheory.navigate_storage_def, AllCaseEqs(),
      supported_completion_def]
QED

Theorem navigate_mapping_key_failure[local]:
  navigate_result env
    (StorageReference PersistentStorage addr slot 0 (MappingT key valty) layout)
    (BytesValue bs) st = INR c ⇒ ¬supported_completion c
Proof
  simp[navigate_result_def, solidityStorageTheory.navigate_storage_def] >>
  Cases_on ‘mapping_key_bytes env key (BytesValue bs)’ >> simp[supported_completion_def]
QED

Theorem memory_bytes_to_fixed_band_value[local]:
  source_band_inputs st1 st2 ∧
  memory_load p st1 = (n1, left) ∧ memory_load p st2 = (n2, right) ∧
  memory_load (p + 32) left = (w1, out1) ∧
  memory_load (p + 32) right = (w2, out2) ⇒
  source_band_value st1
    (INL (ScalarValue (BytesValue (take_pad_0 k (TAKE n1 (num_to_bytes 32 w1)))), out1))
    (INL (ScalarValue (BytesValue (take_pad_0 k (TAKE n2 (num_to_bytes 32 w2)))), out2))
Proof
  strip_tac >>
  ‘source_band_pair (n1, left) (n2, right)’ by metis_tac[memory_load_band_pair] >>
  ‘source_band_inputs left right’ by fs[source_band_pair_def] >>
  ‘source_band_pair (w1, out1) (w2, out2)’ by metis_tac[memory_load_band_pair] >>
  gvs[source_band_pair_def, source_band_value_def, source_band_inputs_def] >>
  rpt strip_tac >> imp_res_tac memory_load_band_fields >> gvs[]
QED

Theorem memory_array_length_band_value[local]:
  source_band_inputs st1 st2 ∧
  memory_length ty p st1 = (n1, out1) ∧ memory_length ty p st2 = (n2, out2) ⇒
  source_band_value st1
    (if n1 < 2 ** 256 then INL (ScalarValue (IntegerValue (&n1)), out1)
     else INR (InvalidCompletion "array length out of range"))
    (if n2 < 2 ** 256 then INL (ScalarValue (IntegerValue (&n2)), out2)
     else INR (InvalidCompletion "array length out of range"))
Proof
  strip_tac >>
  ‘source_band_value st1 (INL (memory_length ty p st1)) (INL (memory_length ty p st2))’ by
    (qpat_x_assum ‘memory_length ty p st1 = _’ kall_tac >>
     qpat_x_assum ‘memory_length ty p st2 = _’ kall_tac >>
     Cases_on ‘ty’ >> simp[memory_length_def] >> BasicProvers.TOP_CASE_TAC >> simp[]) >>
  gvs[source_band_value_def] >>
  IF_CASES_TAC >> simp[supported_completion_def] >>
  rw[] >> gvs[]
QED

Theorem source_band_value_scratch[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1 (INL (v, scratch_write ws st1)) (INL (v, scratch_write ws st2))
Proof
  Cases_on ‘ws’ >> simp[scratch_write_def]
QED

Theorem source_band_value_outcome_write[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1 (outcome_result (memory_write p bs st1) outcome)
                        (outcome_result (memory_write p bs st2) outcome)
Proof
  Cases_on ‘outcome’ >> simp[outcome_result_def]
QED

val _ = augment_srw_ss [rewrites [memory_write_world]];

Theorem memory_byte_reference_band_value[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1
    (case memory_byte_element p i st1 of
       INL (q, s) => INL (ReferenceValue (MemoryReference q (FixedBytesT 1)), s)
     | INR c => INR c)
    (case memory_byte_element p i st2 of
       INL (q, s) => INL (ReferenceValue (MemoryReference q (FixedBytesT 1)), s)
     | INR c => INR c)
Proof
  strip_tac >> ho_match_mp_tac source_band_value_map >> simp[]
QED

Theorem navigate_mapping_reference_band_value[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1
    (case byte_contents st1 r of
       INL (bs, s) => navigate_result env
         (StorageReference PersistentStorage addr slot 0 (MappingT key valty) layout)
         (BytesValue bs) (key_preimage_write bs slot s)
     | INR c => INR c)
    (case byte_contents st2 r of
       INL (bs, s) => navigate_result env
         (StorageReference PersistentStorage addr slot 0 (MappingT key valty) layout)
         (BytesValue bs) (key_preimage_write bs slot s)
     | INR c => INR c)
Proof
  strip_tac >> ho_match_mp_tac source_band_value_then >>
  simp[] >> metis_tac[navigate_mapping_key_failure]
QED

Theorem eval_operation_band_value[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1 (eval_operation env st1 op) (eval_operation env st2 op)
Proof
  strip_tac >>
  match_mp_tac (BETA_RULE (Q.ISPECL [‘λst. eval_operation env st op’, ‘st1 : source_state’, ‘st2 : source_state’]
    source_band_value_related)) >> simp[] >>
  rpt strip_tac >> rename1 ‘source_agrees_outside_band left right’ >>
  drule source_agrees_outside_band_fields >> strip_tac >>
  Cases_on ‘op’
  >~ [‘eval_operation env left (ArrayIndexOperation a idx)’] >-
    (simp[eval_operation_def] >>
     Cases_on ‘eval_atom right.scopes a’ >> Cases_on ‘eval_atom right.scopes idx’ >> simp[] >>
     rename1 ‘eval_atom right.scopes idx = SOME index_value’ >>
     Cases_on ‘index_value’ >> simp[] >>
     rename1 ‘eval_atom right.scopes idx = SOME (ScalarValue index_scalar)’ >>
     Cases_on ‘index_scalar’ >> simp[] >>
     rename1 ‘eval_atom right.scopes a = SOME input_value’ >>
     Cases_on ‘input_value’ >> simp[]
     >- (rename1 ‘eval_atom right.scopes a = SOME (ScalarValue input_scalar)’ >>
         Cases_on ‘input_scalar’ >> simp[]) >>
     rename1 ‘eval_atom right.scopes a = SOME (ReferenceValue input_ref)’ >>
     Cases_on ‘input_ref’ >> simp[byte_contents_def]
     >~ [‘navigate_result env _ _ _’] >-
       (rename1 ‘StorageReference backend addr slot offset ty layout’ >>
        Cases_on ‘indexed_element_type (LocatedT StorageLoc ty)’ >> simp[navigate_result_def] >>
        rename1 ‘ScalarValue (IntegerValue i)’ >>
        Cases_on ‘navigate_storage env right.world.accounts
          (StorageReference backend addr slot offset ty layout) (IntegerValue i)’ >>
        simp[] >> rename1 ‘ValueOk v’ >> Cases_on ‘v’ >> simp[])
     >~ [‘memory_byte_element _ _ _’] >-
       (rename1 ‘MemoryReference p rty’ >> Cases_on ‘rty’ >>
        simp[solidityCoreWfTheory.byte_sequence_type_def])
      >> rpt (BasicProvers.TOP_CASE_TAC >> simp[solidityCoreWfTheory.byte_sequence_type_def]))
  >~ [‘eval_operation env left (ArrayLengthOperation a)’] >-
    (simp[eval_operation_def] >>
     Cases_on ‘eval_atom right.scopes a’ >> simp[] >>
     rename1 ‘eval_atom right.scopes a = SOME v’ >> Cases_on ‘v’ >> simp[] >>
     rename1 ‘ReferenceValue r’ >> Cases_on ‘r’ >> simp[]
     >~ [‘memory_length _ _ _’] >-
       (COND_CASES_TAC >> simp[] >>
        qmatch_goalsub_rename_tac ‘memory_length ty p left’ >>
        Cases_on ‘memory_length ty p left’ >> Cases_on ‘memory_length ty p right’ >>
        simp[LET_THM, pairTheory.UNCURRY] >>
        match_mp_tac (SIMP_RULE (srw_ss()) []
          (Q.INST [‘st2’ |-> ‘right’, ‘ty’ |-> ‘ty’, ‘p’ |-> ‘p’]
            memory_array_length_band_value)) >> simp[])
     >> IF_CASES_TAC >> simp[])
  >~ [‘eval_operation env left (CalldataSliceOperation _ _ end_atom)’] >-
    (Cases_on ‘end_atom’ >> simp[eval_operation_def, LET_THM] >>
     rpt (BasicProvers.TOP_CASE_TAC >> simp[]))
  >~ [‘eval_operation env left (NavigateOperation ty a nav)’] >-
    (Cases_on ‘nav’ >> simp[eval_operation_def] >>
     rpt (BasicProvers.TOP_CASE_TAC >> simp[] >> rpt (COND_CASES_TAC >> simp[])))
  >> simp[eval_operation_def]
  >~ [‘read_result _’] >-
    (rpt (BasicProvers.TOP_CASE_TAC >> simp[]))
  >~ [‘take_pad_0 _ _’] >-
    (rename1 ‘valid_fixed_bytes_width k’ >>
     Cases_on ‘valid_fixed_bytes_width k’ >> simp[] >>
     rename1 ‘eval_atom right.scopes a’ >>
     Cases_on ‘eval_atom right.scopes a’ >> simp[] >>
     rename1 ‘eval_atom right.scopes a = SOME v’ >>
     Cases_on ‘v’ >> simp[] >> rename1 ‘ReferenceValue r’ >> Cases_on ‘r’ >>
     simp[]
     >~ [‘storage_byte_length _ _ _’] >-
       (rename1 ‘StorageReference backend addr slot offset ty layout’ >>
        Cases_on ‘backend’ >> Cases_on ‘offset’ >> simp[]
        >~ [‘storage_byte_length _ _ _’] >-
          (Cases_on ‘byte_sequence_type ty’ >> simp[] >>
           Cases_on ‘storage_byte_length right.world.accounts addr slot’ >> simp[])
        >> ho_match_mp_tac source_band_value_map >> simp[])
     >~ [‘memory_load p left’] >-
       (IF_CASES_TAC >> simp[] >>
        Cases_on ‘memory_load p left’ >> Cases_on ‘memory_load p right’ >>
        rename1 ‘memory_load p left = (n1, left_read)’ >>
        rename1 ‘memory_load p right = (n2, right_read)’ >>
        Cases_on ‘memory_load (p + 32) left_read’ >>
        Cases_on ‘memory_load (p + 32) right_read’ >>
        simp[LET_THM, pairTheory.UNCURRY] >>
        match_mp_tac (Q.INST [‘st2’ |-> ‘right’, ‘p’ |-> ‘p’,
          ‘left’ |-> ‘left_read’, ‘right’ |-> ‘right_read’] memory_bytes_to_fixed_band_value) >>
        simp[])
     >> ho_match_mp_tac source_band_value_map >> simp[])
  >> rpt (BasicProvers.TOP_CASE_TAC >> simp[])
QED

Definition source_band_effect_def:
  source_band_effect (entry : source_state) l r ⇔
    source_band_pair l r ∧ (entry.band.violated ⇒ (SND l).band.violated)
End

Definition source_band_trace_def:
  source_band_trace entry (x, k, st1) (y, m, st2) ⇔
    source_band_effect entry ((x, k), st1) ((y, m), st2)
End

Theorem source_band_effect_ok[local,simp]:
  source_band_inputs st1 st2 ⇒ source_band_effect st1 (x, st1) (x, st2)
Proof
  simp[source_band_effect_def, source_band_pair_def]
QED

Theorem source_band_trace_ok[local,simp]:
  source_band_inputs st1 st2 ⇒ source_band_trace st1 (x, k, st1) (x, k, st2)
Proof
  simp[source_band_trace_def]
QED

Theorem source_band_effect_bind[local]:
  ∀entry l r (next : 'a -> source_state -> 'b # source_state).
    source_band_effect entry l r ∧
    (∀v st1 st2. l = (v, st1) ∧ source_band_inputs st1 st2 ⇒
       source_band_effect st1 (next v st1) (next v st2)) ⇒
    source_band_effect entry
      (case l of (v, s) => next v s)
      (case r of (v, s) => next v s)
Proof
  rpt gen_tac >> PairCases_on ‘l’ >> PairCases_on ‘r’ >>
  simp[source_band_effect_def, source_band_pair_def] >> strip_tac >>
  rename1 ‘source_band_inputs left right’ >>
  Cases_on ‘next l0 left’ >> Cases_on ‘next r0 right’ >>
  Cases_on ‘(left : source_state).band.violated’
  >- (first_x_assum (qspec_then ‘left’ mp_tac) >>
      simp[source_band_inputs_def, source_band_pair_def]) >>
  first_x_assum (qspec_then ‘right’ mp_tac) >> gvs[]
QED

Theorem source_band_trace_bind[local]:
  ∀entry l r (next : 'a -> num -> source_state -> 'b # num # source_state).
    source_band_trace entry l r ∧
    (∀v k st1 st2. l = (v, k, st1) ∧ source_band_inputs st1 st2 ⇒
       source_band_trace st1 (next v k st1) (next v k st2)) ⇒
    source_band_trace entry
      ((λ(v, k, s). next v k s) l)
      ((λ(v, k, s). next v k s) r)
Proof
  rpt gen_tac >> PairCases_on ‘l’ >> PairCases_on ‘r’ >>
  simp[source_band_trace_def, source_band_effect_def, source_band_pair_def] >> strip_tac >>
  rename1 ‘source_band_inputs left right’ >>
  Cases_on ‘next l0 l1 left’ >> Cases_on ‘next r0 r1 right’ >>
  rename1 ‘next l0 l1 left = (lv, lrest)’ >>
  rename1 ‘next r0 r1 right = (rv, rrest)’ >>
  PairCases_on ‘lrest’ >> PairCases_on ‘rrest’ >>
  Cases_on ‘(left : source_state).band.violated’
  >- (first_x_assum (qspec_then ‘left’ mp_tac) >>
      simp[source_band_trace_def, source_band_effect_def, source_band_inputs_def, source_band_pair_def]) >>
  first_x_assum (qspec_then ‘right’ mp_tac) >> gvs[source_band_trace_def, source_band_effect_def]
QED

Theorem source_band_trace_case_bind[local]:
  ∀entry l r (next : 'a -> num -> source_state -> 'b # num # source_state).
    source_band_trace entry l r ∧
    (∀v k st1 st2. l = (v, k, st1) ∧ source_band_inputs st1 st2 ⇒
       source_band_trace st1 (next v k st1) (next v k st2)) ⇒
    source_band_trace entry
      ((λ(v, tail). (λ(k, s). next v k s) tail) l)
      ((λ(v, tail). (λ(k, s). next v k s) tail) r)
Proof
  rpt gen_tac >> PairCases_on ‘l’ >> PairCases_on ‘r’ >>
  mp_tac (Q.SPECL [‘entry’, ‘(l0, l1, l2)’, ‘(r0, r1, r2)’, ‘next’] source_band_trace_bind) >>
  simp[]
QED

Theorem source_band_effect_to_trace[local]:
  ∀entry l r (next : 'a -> source_state -> 'b # num # source_state).
    source_band_effect entry l r ∧
    (∀v st1 st2. l = (v, st1) ∧ source_band_inputs st1 st2 ⇒
       source_band_trace st1 (next v st1) (next v st2)) ⇒
    source_band_trace entry
      (case l of (v, s) => next v s)
      (case r of (v, s) => next v s)
Proof
  rpt gen_tac >> PairCases_on ‘l’ >> PairCases_on ‘r’ >>
  simp[source_band_trace_def, source_band_effect_def, source_band_pair_def] >> strip_tac >>
  rename1 ‘source_band_inputs left right’ >>
  Cases_on ‘next l0 left’ >> Cases_on ‘next r0 right’ >>
  rename1 ‘next l0 left = (lv, lrest)’ >>
  rename1 ‘next r0 right = (rv, rrest)’ >>
  PairCases_on ‘lrest’ >> PairCases_on ‘rrest’ >>
  Cases_on ‘(left : source_state).band.violated’
  >- (first_x_assum (qspec_then ‘left’ mp_tac) >>
      simp[source_band_trace_def, source_band_effect_def, source_band_inputs_def, source_band_pair_def]) >>
  first_x_assum (qspec_then ‘right’ mp_tac) >> gvs[source_band_trace_def, source_band_effect_def]
QED

Theorem source_band_trace_map[local]:
  ∀entry l r (f g : 'a -> num -> source_state -> 'b).
    source_band_trace entry l r ∧
    (∀v k s1 s2. ¬entry.band.violated ∧ source_agrees_outside_band s1 s2 ⇒
       f v k s1 = g v k s2) ⇒
    source_band_trace entry
      ((λ(v, k, st). (f v k st, k, st)) l)
      ((λ(v, k, st). (g v k st, k, st)) r)
Proof
  rpt gen_tac >> PairCases_on ‘l’ >> PairCases_on ‘r’ >>
  rw[source_band_trace_def, source_band_effect_def, source_band_pair_def, source_band_inputs_def] >>
  gvs[] >> metis_tac[]
QED

Theorem memory_load_band_effect[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1 (memory_load p st1) (memory_load p st2)
Proof
  strip_tac >> simp[source_band_effect_def]
QED

Theorem memory_length_band_effect[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1 (memory_length ty p st1) (memory_length ty p st2)
Proof
  strip_tac >> Cases_on ‘ty’ >> simp[memory_length_def] >>
  BasicProvers.TOP_CASE_TAC >> simp[]
QED

Theorem memory_bytes_band_effect[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1 (memory_bytes p st1) (memory_bytes p st2)
Proof
  strip_tac >>
  drule memory_bytes_band_value >> disch_then (qspec_then ‘p’ mp_tac) >>
  Cases_on ‘memory_bytes p st1’ >> Cases_on ‘memory_bytes p st2’ >>
  simp_tac (srw_ss()) [source_band_value_def, source_band_effect_def, source_band_pair_def,
     source_band_inputs_def] >> metis_tac[]
QED

Theorem read_memory_word_band_effect[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1 (read_memory_word env ty p st1) (read_memory_word env ty p st2)
Proof
  strip_tac >>
  drule memory_load_band_effect >> disch_then (qspec_then ‘p’ mp_tac) >>
  Cases_on ‘memory_load p st1’ >> Cases_on ‘memory_load p st2’ >>
  simp[read_memory_word_def, LET_THM, source_band_effect_def, source_band_pair_def] >>
  metis_tac[]
QED

Theorem memory_value_band_trace[local]:
  (∀env fuel ty v reach st1 st2. source_band_inputs st1 st2 ⇒
     source_band_trace st1
       (memory_value env fuel ty v reach st1) (memory_value env fuel ty v reach st2)) ∧
  (∀env fuel elt p n reach st1 st2. source_band_inputs st1 st2 ⇒
     source_band_trace st1
       (memory_elements env fuel elt p n reach st1)
       (memory_elements env fuel elt p n reach st2)) ∧
  (∀env fuel tys p reach st1 st2. source_band_inputs st1 st2 ⇒
     source_band_trace st1
       (memory_fields env fuel tys p reach st1)
       (memory_fields env fuel tys p reach st2))
Proof
  ho_match_mp_tac memory_value_ind >> rpt conj_tac >> rpt strip_tac >>
  CONV_TAC (RATOR_CONV (RAND_CONV (ONCE_REWRITE_CONV [memory_value_def]))) >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [memory_value_def])) >>
  simp[]
  >- (Cases_on ‘v’ >> simp[] >>
      Cases_on ‘r’ >> simp[] >>
      Cases_on ‘ty’ >> gvs[LET_THM]
      >~ [‘memory_elements env _ _ _ _ _ _’] >-
        (IF_CASES_TAC >> gvs[] >>
         ho_match_mp_tac (SIMP_RULE bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM] source_band_effect_to_trace) >>
         simp[] >> rpt strip_tac >> gvs[] >>
         ho_match_mp_tac source_band_trace_bind >> simp[])
      >~ [‘memory_fields env _ _ _ _ _’] >-
        (IF_CASES_TAC >> gvs[] >>
         rename1 ‘lookup_struct env struct_id’ >> Cases_on ‘lookup_struct env struct_id’ >> gvs[] >>
         Cases_on ‘fuel = 0’ >> gvs[] >>
         ho_match_mp_tac source_band_trace_bind >>
         simp[])
      >> IF_CASES_TAC >> simp[] >>
      ho_match_mp_tac (SIMP_RULE bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM] source_band_effect_to_trace) >>
      simp[])
  >> rpt (COND_CASES_TAC >> simp[]) >>
  ho_match_mp_tac source_band_effect_to_trace >> simp[] >> rpt strip_tac >>
  rename1 ‘read_memory_word env _ p st1 = (word, first)’ >>
  Cases_on ‘word’ >> gvs[] >>
  simp_tac bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM] >>
  ho_match_mp_tac source_band_trace_case_bind >>
  simp[] >> rpt strip_tac >> gvs[] >>
  rename1 ‘memory_value env _ _ _ _ first = (payload, _, _)’ >>
  Cases_on ‘payload’ >> gvs[] >|
    [ho_match_mp_tac source_band_trace_bind >> simp[],
     PairCases_on ‘y’ >> simp[],
     ho_match_mp_tac source_band_trace_bind >> simp[],
     PairCases_on ‘y’ >> simp[]]
QED

Theorem source_band_trace_dirty[local,simp]:
  st1.band.violated ⇒ source_band_trace entry (x, k, st1) r
Proof
  PairCases_on ‘r’ >> simp[source_band_trace_def, source_band_effect_def,
    source_band_pair_def, source_band_inputs_def]
QED

Theorem source_band_trace_scratch[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_trace st1
    (v, scratch_reach reach w, scratch_write w st1)
    (v, scratch_reach reach w, scratch_write w st2)
Proof
  simp[source_band_trace_def, source_band_effect_def, source_band_pair_def]
QED

Theorem array_copy_value_band_trace[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_trace st1 (array_copy_value env reach st1 ty r)
    (array_copy_value env reach st2 ty r)
Proof
  strip_tac >> Cases_on ‘st1.band.violated’
  >- (Cases_on ‘r’ >> simp[array_copy_value_def, memory_value_band_trace] >>
      rpt (BasicProvers.TOP_CASE_TAC >> simp[LET_THM, source_band_inputs_def])) >>
  ‘source_agrees_outside_band st1 st2’ by fs[source_band_inputs_def] >>
  drule source_agrees_outside_band_fields >>
  strip_tac >> Cases_on ‘r’ >>
  simp[array_copy_value_def, memory_value_band_trace] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[LET_THM, source_band_inputs_def])
QED

Theorem runtime_abi_value_band_trace[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_trace st1 (runtime_abi_value env reach st1 ty v)
    (runtime_abi_value env reach st2 ty v)
Proof
  strip_tac >> simp[Once runtime_abi_value_def] >> simp[Once runtime_abi_value_def] >>
  simp[LET_THM] >> qabbrev_tac ‘ty' = case ty of LocatedT _ t => t | t => t’ >>
  Cases_on ‘v’ >> simp[]
  >~ [‘array_copy_value’] >-
    (Cases_on ‘r’ >> simp[]
     >~ [‘storage_abi_value env’] >-
       (Cases_on ‘s’ >> simp[] >> Cases_on ‘n’ >> simp[] >>
        Cases_on ‘s0 = ty'’ >> simp[]
        >~ [‘storage_abi_value env’] >-
        (Cases_on ‘st1.band.violated’
        >- (BasicProvers.TOP_CASE_TAC >> simp[]) >>
        ‘source_agrees_outside_band st1 st2’ by fs[source_band_inputs_def] >>
        drule source_agrees_outside_band_fields >> strip_tac >>
        gvs[] >> BasicProvers.TOP_CASE_TAC >> simp[]) >>
        simp_tac bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM] >>
        ho_match_mp_tac source_band_trace_case_bind >>
        simp[] >> rpt strip_tac >> rpt (BasicProvers.TOP_CASE_TAC >> simp[])) >>
     simp_tac bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM] >>
     ho_match_mp_tac source_band_trace_case_bind >>
     simp[] >> rpt strip_tac >> rpt (BasicProvers.TOP_CASE_TAC >> simp[])) >>
  BasicProvers.TOP_CASE_TAC >> simp[]
QED

Theorem runtime_abi_values_band_trace[local,simp]:
  ∀env reach st1 tys vs st2.
    source_band_inputs st1 st2 ⇒
    source_band_trace st1 (runtime_abi_values env reach st1 tys vs)
      (runtime_abi_values env reach st2 tys vs)
Proof
  ho_match_mp_tac runtime_abi_values_ind >> rpt conj_tac >> rpt strip_tac >>
  simp[Once runtime_abi_values_def] >> simp[Once runtime_abi_values_def] >>
  simp_tac bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM] >>
  ho_match_mp_tac source_band_trace_case_bind >> simp[] >>
  rpt strip_tac >> gvs[] >>
  rename1 ‘runtime_abi_value env reach st1 ty v = (result, _, _)’ >>
  Cases_on ‘result’ >> gvs[]
  >- (PairCases_on ‘x’ >> gvs[LET_THM] >>
      ho_match_mp_tac source_band_trace_bind >> simp[] >>
      rpt strip_tac >> rpt (BasicProvers.TOP_CASE_TAC >> simp[LET_THM])) >>
  PairCases_on ‘y’ >> simp[]
QED

Definition abi_completion_def:
  abi_completion c ⇔ abi_read_failure c ∨ ¬supported_completion c
End

Theorem abi_completion_cases[local,simp]:
  abi_completion (InvalidCompletion reason) ∧ abi_completion FuelExhausted ∧
  abi_completion (PanicCompletion code) ∧ abi_completion (RevertCompletion data)
Proof
  simp[abi_completion_def, supported_completion_def, abi_read_failure_def]
QED

Definition abi_outcome_def:
  abi_outcome r ⇔ case r of INL _ => T | INR (c, _) => abi_completion c
End

Definition abi_read_outcome_def:
  abi_read_outcome r ⇔ case r of INL _ => T | INR c => abi_completion c
End

Theorem abi_outcome_cases[local,simp]:
  abi_outcome (INL x) ∧ (abi_outcome (INR (c, q)) ⇔ abi_completion c) ∧
  abi_read_outcome (INL x) ∧ (abi_read_outcome (INR c) ⇔ abi_completion c)
Proof
  simp[abi_outcome_def, abi_read_outcome_def]
QED

Theorem storage_byte_length_abi_failure[local]:
  storage_byte_length accounts addr slot = INR c ⇒ abi_completion c
Proof
  rw[solidityStorageTheory.storage_byte_length_def, LET_THM, AllCaseEqs()]
QED

Theorem storage_array_abi_outcome[local,simp]:
  (∀env fuel accounts addr slot ty.
     abi_read_outcome (storage_array_value env fuel accounts addr slot ty)) ∧
  (∀env fuel accounts addr data element i n.
     abi_read_outcome (storage_array_elements env fuel accounts addr data element i n)) ∧
  (∀env fuel accounts addr slot layout fields.
     abi_read_outcome (storage_struct_fields env fuel accounts addr slot layout fields))
Proof
  ho_match_mp_tac solidityStorageTheory.storage_array_value_ind >> rpt conj_tac >> rpt strip_tac >>
  simp[Once solidityStorageTheory.storage_array_value_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM]) >>
  fs[AllCaseEqs()]
  >~ [‘storage_byte_length accounts addr slot = INR _’] >-
    (drule storage_byte_length_abi_failure >> simp[]) >>
  gvs[]
QED

Theorem storage_abi_value_outcome[local]:
  (∀env fuel accounts addr slot ty r w.
     storage_abi_value env fuel accounts addr slot ty = (r, w) ⇒ abi_outcome r) ∧
  (∀env fuel accounts addr data element i n r w.
     storage_abi_elements env fuel accounts addr data element i n = (r, w) ⇒ abi_outcome r) ∧
  (∀env fuel accounts addr slot layout fields r w.
     storage_abi_fields env fuel accounts addr slot layout fields = (r, w) ⇒ abi_outcome r)
Proof
  ho_match_mp_tac storage_abi_value_ind >> rpt conj_tac >> rpt gen_tac >>
  rpt (FIRST [gen_tac, disch_then strip_assume_tac]) >>
  qpat_x_assum ‘_ = (_, _)’ mp_tac >> simp[Once storage_abi_value_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM]) >>
  rw[] >> gvs[AllCaseEqs()]
  >~ [‘storage_byte_length accounts addr slot = INR _’] >-
    (drule storage_byte_length_abi_failure >> simp[]) >>
  rpt (qpat_x_assum ‘_ = (r, w)’ (fn th =>
    let val input = rand (lhs (concl th))
    in assume_tac th >> Cases_on [ANTIQUOTE input] end) >>
  gvs[] >> qpat_x_assum ‘_ = (r, w)’ mp_tac >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  rw[AllCaseEqs()] >> gvs[AllCaseEqs()])
QED

Theorem calldata_tail_abi_failure[local]:
  calldata_tail cd origin ptr stride = INR c ⇒ abi_completion c
Proof
  rw[calldata_tail_def, LET_THM, AllCaseEqs()] >> simp[]
QED

Theorem calldata_part_abi_failure[local]:
  calldata_part env cd ty origin ptr = INR c ⇒ abi_completion c
Proof
  simp[calldata_part_def, LET_THM] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM]) >>
  rw[] >> gvs[AllCaseEqs()] >> metis_tac[calldata_tail_abi_failure]
QED

Theorem calldata_value_abi_outcome[local,simp]:
  (∀env fuel cd ty data n. abi_outcome (calldata_value env fuel cd ty data n)) ∧
  (∀env fuel cd ty data i n. abi_outcome (calldata_values env fuel cd ty data i n)) ∧
  (∀env fuel cd tys origin head. abi_outcome (calldata_fields env fuel cd tys origin head)) ∧
  (∀env fuel cd ty origin head. abi_outcome (calldata_part_value env fuel cd ty origin head))
Proof
  ho_match_mp_tac calldata_value_ind >> rpt conj_tac >> rpt strip_tac >>
  simp[Once calldata_value_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  fs[AllCaseEqs()] >> metis_tac[calldata_part_abi_failure]
QED

Theorem scalar_word_value_abi_failure[local]:
  (case kind of
     SOME BoolT => INL (ScalarValue (BoolValue (w ≠ 0)))
   | SOME (FixedBytesT k) =>
       (case stored_value (FixedBytesT k) (w DIV 2 ** (8 * (32 - k))) of
          SOME s => INL (ScalarValue s)
        | NONE => INR (InvalidCompletion "bad memory word type"))
   | SOME u =>
       (case storage_bytes u of
          SOME bytes =>
            (case stored_value u (w MOD 2 ** (8 * bytes)) of
               SOME s => INL (ScalarValue s)
             | NONE => INR (InvalidCompletion "bad memory word type"))
        | NONE => INR (InvalidCompletion "bad memory word type"))
   | NONE => INR (InvalidCompletion "bad memory word type")) = INR c ⇒
  abi_completion c
Proof
  Cases_on ‘kind’ >> simp[] >> Cases_on ‘x’ >> simp[] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >> rw[] >> simp[]
QED

Theorem word_value_abi_failure[local]:
  word_value env ty w = INR c ⇒ abi_completion c
Proof
  simp[Once word_value_def] >> IF_CASES_TAC >> simp[] >>
  qabbrev_tac ‘kind = word_type env ty’ >>
  Cases_on ‘ty’ >> simp_tac std_ss [TypeBase.case_def_of (Type ‘:sol_type’)] >>
  FIRST [MATCH_ACCEPT_TAC scalar_word_value_abi_failure,
         rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >> rw[] >> simp[]]
QED

Theorem read_memory_word_abi_failure[local]:
  read_memory_word env ty p st = (INR c, st') ⇒ abi_completion c
Proof
  simp[read_memory_word_def, LET_THM, pairTheory.UNCURRY] >>
  metis_tac[word_value_abi_failure]
QED

Theorem memory_value_abi_outcome[local]:
  (∀env fuel ty v reach st r k out.
     memory_value env fuel ty v reach st = (r, k, out) ⇒ abi_outcome r) ∧
  (∀env fuel ty p n reach st r k out.
     memory_elements env fuel ty p n reach st = (r, k, out) ⇒ abi_outcome r) ∧
  (∀env fuel tys p reach st r k out.
     memory_fields env fuel tys p reach st = (r, k, out) ⇒ abi_outcome r)
Proof
  ho_match_mp_tac memory_value_ind >> rpt conj_tac >>
  rpt (FIRST [gen_tac, disch_then strip_assume_tac]) >>
  qpat_x_assum ‘_ = (_, _, _)’ mp_tac >> simp[Once memory_value_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM]) >>
  rw[] >> gvs[AllCaseEqs()]
  >~ [‘read_memory_word env _ _ _ = (INR _, _)’] >-
    (drule read_memory_word_abi_failure >> simp[])
  >~ [‘read_memory_word env _ _ _ = (INR _, _)’] >-
    (drule read_memory_word_abi_failure >> simp[]) >>
  rpt (qpat_x_assum ‘_ = (r, k, out)’ (fn th =>
    let val input = rand (lhs (concl th))
    in assume_tac th >> Cases_on [ANTIQUOTE input] end) >>
  gvs[] >> qpat_x_assum ‘_ = (r, k, out)’ mp_tac >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  rw[AllCaseEqs()] >> gvs[AllCaseEqs()])
QED

Theorem array_copy_abi_outcome[local]:
  array_copy_value env reach st ty ref = (r, k, out) ⇒ abi_outcome r
Proof
  Cases_on ‘ref’ >> simp[array_copy_value_def, memory_value_abi_outcome] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM]) >> rw[] >> gvs[]
  >~ [‘storage_array_value env (LENGTH env.type_declarations) out.world.accounts c c0 s0 = INR y’] >-
    (mp_tac (Q.SPECL [‘env’, ‘LENGTH env.type_declarations’, ‘out.world.accounts’, ‘c’, ‘c0’, ‘s0’]
       (CONJUNCT1 storage_array_abi_outcome)) >>
     asm_simp_tac bool_ss [abi_outcome_cases]) >>
  drule (CONJUNCT1 memory_value_abi_outcome) >> simp[]
QED

Theorem runtime_abi_value_outcome[local]:
  runtime_abi_value env reach st ty v = (r, k, out) ⇒ abi_outcome r
Proof
  simp[runtime_abi_value_def, LET_THM] >>
  qabbrev_tac ‘ty' = case ty of LocatedT _ t => t | t => t’ >>
  Cases_on ‘v’ >> simp[]
  >~ [‘array_copy_value’] >- (
    Cases_on ‘r'’ >> simp[] >>
    rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM]) >> rw[] >> gvs[AllCaseEqs()]
    >~ [‘storage_abi_value env’] >-
      (drule (CONJUNCT1 storage_abi_value_outcome) >> simp[]) >>
    PairCases_on ‘y’ >> drule array_copy_abi_outcome >> simp[]) >>
  BasicProvers.TOP_CASE_TAC >> simp[] >> rw[] >> simp[]
QED

Theorem runtime_abi_values_outcome[local]:
  ∀env reach st tys vs r k out.
    runtime_abi_values env reach st tys vs = (r, k, out) ⇒ abi_outcome r
Proof
  ho_match_mp_tac runtime_abi_values_ind >>
  rpt conj_tac >> rpt (FIRST [gen_tac, disch_then strip_assume_tac]) >>
  qpat_x_assum ‘_ = (_, _, _)’ mp_tac >> simp[Once runtime_abi_values_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM]) >>
  rw[] >> gvs[AllCaseEqs()]
  >~ [‘runtime_abi_value env _ _ _ _ = (INR _, _, _)’] >-
    (drule runtime_abi_value_outcome >> simp[]) >>
  qpat_x_assum ‘_ = (r, k, out)’ (fn th =>
    let val input = rand (lhs (concl th))
    in assume_tac th >> Cases_on [ANTIQUOTE input] end) >>
  gvs[] >> qpat_x_assum ‘_ = (r, k, out)’ mp_tac >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  rw[AllCaseEqs()] >> PairCases_on ‘r'’ >> gvs[AllCaseEqs()]
QED

Definition source_band_encoded_def:
  source_band_encoded entry l r ⇔
    (case FST l of INL _ => T | INR (c, _) => supported_completion c) ⇒
    source_band_effect entry l r
End

Theorem source_band_pair_dirty[local,simp]:
  st1.band.violated ⇒ source_band_pair (v, st1) r
Proof
  Cases_on ‘r’ >> simp[source_band_pair_def, source_band_inputs_def]
QED

Theorem encoded_runtime_values_band_encoded[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_encoded st1 (encoded_runtime_values env st1 tys vs)
    (encoded_runtime_values env st2 tys vs)
Proof
  strip_tac >>
  ‘source_band_trace st1 (runtime_abi_values env 0 st1 tys vs)
      (runtime_abi_values env 0 st2 tys vs)’ by simp[] >>
  Cases_on ‘runtime_abi_values env 0 st1 tys vs’ >> Cases_on ‘runtime_abi_values env 0 st2 tys vs’ >>
  rename1 ‘runtime_abi_values env 0 st1 tys vs = (v, left)’ >>
  rename1 ‘runtime_abi_values env 0 st2 tys vs = (v', right)’ >>
  PairCases_on ‘left’ >> PairCases_on ‘right’ >>
  ‘abi_outcome v’ by metis_tac[runtime_abi_values_outcome] >>
  simp[encoded_runtime_values_def, LET_THM, encoder_state_def] >>
  IF_CASES_TAC >> simp[source_band_encoded_def, supported_completion_def] >>
  Cases_on ‘v’ >|
    [PairCases_on ‘x’ >> simp[],
     PairCases_on ‘y’ >> gvs[abi_completion_def] >>
     Cases_on ‘abi_read_failure y0’ >> gvs[]] >>
  Cases_on ‘(left1 : source_state).band.violated’ >>
  gvs[source_band_effect_def, source_band_trace_def, source_band_inputs_def] >>
  fs[source_band_pair_def, source_band_inputs_def] >>
  ‘FST (memory_load 64 st1) = FST (memory_load 64 st2)’ by
    metis_tac[memory_load_free_pointer_agrees] >>
  gvs[source_band_pair_def, source_band_inputs_def]
QED

Theorem byte_contents_abi_failure[local]:
  byte_contents st ref = INR c ⇒ abi_completion c
Proof
  Cases_on ‘ref’ >> simp[byte_contents_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> rw[] >> simp[] >>
  fs[solidityStorageTheory.storage_byte_contents_def, LET_THM, AllCaseEqs()] >>
  metis_tac[storage_byte_length_abi_failure]
QED

Theorem source_band_effect_map[local]:
  ∀entry l r (f : 'a -> 'b).
    source_band_effect entry l r ⇒
    source_band_effect entry
      (case l of (v, st) => (f v, st))
      (case r of (v, st) => (f v, st))
Proof
  rpt gen_tac >> PairCases_on ‘l’ >> PairCases_on ‘r’ >>
  simp[source_band_effect_def, source_band_pair_def] >> metis_tac[]
QED

Theorem byte_contents_pair_band_effect[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1
    (case byte_contents st1 ref of INL (bs, st) => (INL bs, st) | INR c => (INR c, st1))
    (case byte_contents st2 ref of INL (bs, st) => (INL bs, st) | INR c => (INR c, st2))
Proof
  strip_tac >>
  Cases_on ‘ref’ >> simp[byte_contents_def]
  >~ [‘storage_byte_contents’] >- (
    Cases_on ‘st1.band.violated’
    >- (Cases_on ‘storage_byte_contents st1.world.accounts (StorageReference s c c0 n s0 l)’ >>
        simp[source_band_effect_def]) >>
    ‘source_agrees_outside_band st1 st2’ by fs[source_band_inputs_def] >>
    drule source_agrees_outside_band_fields >> strip_tac >> gvs[] >>
    Cases_on ‘storage_byte_contents st2.world.accounts (StorageReference s c c0 n s0 l)’ >>
    simp[source_band_effect_def, source_band_pair_def])
  >~ [‘memory_bytes’] >-
    (IF_CASES_TAC >> simp[] >>
     ho_match_mp_tac source_band_effect_map >> simp[]) >>
  Cases_on ‘st1.band.violated’
  >- (IF_CASES_TAC >> simp[source_band_effect_def]) >>
  ‘source_agrees_outside_band st1 st2’ by fs[source_band_inputs_def] >>
  drule source_agrees_outside_band_fields >> strip_tac >> gvs[] >>
  IF_CASES_TAC >> simp[]
QED

Theorem packed_reference_band_trace[local]:
  source_band_inputs st1 st2 ⇒
  source_band_trace st1
    (case byte_contents st1 ref of
       INL (bs, st) =>
         (INL bs,
          (case ref of
             MemoryReference p _ =>
               touched_reach (touched_reach reach p 32) (p + 32) (LENGTH bs)
           | StorageReference _ addr slot _ _ _ =>
               scratch_reach reach (long_bytes_scratch st1.world.accounts addr slot)
           | _ => reach), st)
     | INR c => (INR (c, []), reach, st1))
    (case byte_contents st2 ref of
       INL (bs, st) =>
         (INL bs,
          (case ref of
             MemoryReference p _ =>
               touched_reach (touched_reach reach p 32) (p + 32) (LENGTH bs)
           | StorageReference _ addr slot _ _ _ =>
               scratch_reach reach (long_bytes_scratch st2.world.accounts addr slot)
           | _ => reach), st)
     | INR c => (INR (c, []), reach, st2))
Proof
  strip_tac >>
  drule byte_contents_pair_band_effect >> disch_then (qspec_then ‘ref’ mp_tac) >>
  Cases_on ‘byte_contents st1 ref’ >> Cases_on ‘byte_contents st2 ref’ >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  simp[source_band_trace_def, source_band_effect_def, source_band_pair_def] >>
  rpt strip_tac >> gvs[source_band_inputs_def] >>
  qpat_x_assum ‘source_agrees_outside_band st1 st2’
    (mp_tac o MATCH_MP source_agrees_outside_band_fields) >> simp[]
QED

Theorem packed_scalar_band_trace[local]:
  source_band_inputs st1 st2 ⇒
  source_band_trace st1
    (case (abi_value ty v, storage_bytes ty) of
       (SOME a, SOME width) =>
         (INL (case a of BytesV _ => TAKE width (enc (abi_type env 0 ty) a)
                       | _ => DROP (32 - width) (enc (abi_type env 0 ty) a)), reach, st1)
     | _ => (INR (InvalidCompletion "bad packed value", []), reach, st1))
    (case (abi_value ty v, storage_bytes ty) of
       (SOME a, SOME width) =>
         (INL (case a of BytesV _ => TAKE width (enc (abi_type env 0 ty) a)
                       | _ => DROP (32 - width) (enc (abi_type env 0 ty) a)), reach, st2)
     | _ => (INR (InvalidCompletion "bad packed value", []), reach, st2))
Proof
  strip_tac >> Cases_on ‘abi_value ty v’ >> Cases_on ‘storage_bytes ty’ >> simp[]
QED

Theorem packed_value_band_trace[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_trace st1 (packed_value env reach st1 ty v) (packed_value env reach st2 ty v)
Proof
  strip_tac >> Cases_on ‘ty’ >> simp[packed_value_def, LET_THM] >>
  FIRST [match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] packed_scalar_band_trace) >> simp[],
         ALL_TAC] >>
  Cases_on ‘s’ >> simp[]
  >~ [‘runtime_abi_value’] >- (
    IF_CASES_TAC >> simp[] >>
    simp_tac bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM] >>
    ho_match_mp_tac source_band_trace_case_bind >> simp[] >>
    rpt strip_tac >>
    rename1 ‘runtime_abi_value env reach st1 _ v = (result, _, _)’ >>
    Cases_on ‘result’ >> simp[]
    >- (PairCases_on ‘x’ >> simp[] >> BasicProvers.TOP_CASE_TAC >> simp[]) >>
    PairCases_on ‘y’ >> simp[] >> BasicProvers.TOP_CASE_TAC >> simp[]) >>
  Cases_on ‘v’ >> simp[packed_reference_band_trace] >>
  BasicProvers.TOP_CASE_TAC >> simp[]
QED

Theorem packed_values_band_trace[local,simp]:
  ∀env reach st1 tys vs st2.
    source_band_inputs st1 st2 ⇒
    source_band_trace st1 (packed_values env reach st1 tys vs)
      (packed_values env reach st2 tys vs)
Proof
  ho_match_mp_tac packed_values_ind >> rpt conj_tac >> rpt strip_tac >>
  simp[Once packed_values_def] >> simp[Once packed_values_def] >>
  simp_tac bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM] >>
  ho_match_mp_tac source_band_trace_case_bind >> simp[] >>
  rpt strip_tac >> gvs[] >>
  rename1 ‘packed_value env reach st1 ty v = (result, _, _)’ >>
  Cases_on ‘result’ >> gvs[] >>
  ho_match_mp_tac source_band_trace_map >> simp[] >>
  rw[] >>
  ‘source_agrees_outside_band st1' st1''’ by fs[source_band_inputs_def] >>
  qpat_x_assum ‘source_agrees_outside_band st1' st1''’
    (mp_tac o MATCH_MP source_agrees_outside_band_fields) >> simp[]
QED

Theorem packed_value_outcome[local]:
  packed_value env reach st ty v = (r, k, out) ⇒ abi_outcome r
Proof
  Cases_on ‘ty’ >> simp[packed_value_def, LET_THM] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM]) >>
  rw[] >> gvs[AllCaseEqs()]
  >~ [‘runtime_abi_value env _ _ _ _ = (INR _, _, _)’] >-
    (drule runtime_abi_value_outcome >> simp[]) >>
  drule byte_contents_abi_failure >> simp[]
QED

Theorem packed_values_outcome[local]:
  ∀env reach st tys vs r k out.
    packed_values env reach st tys vs = (r, k, out) ⇒ abi_outcome r
Proof
  ho_match_mp_tac packed_values_ind >>
  rpt conj_tac >> rpt (FIRST [gen_tac, disch_then strip_assume_tac]) >>
  qpat_x_assum ‘_ = (_, _, _)’ mp_tac >> simp[Once packed_values_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM]) >>
  rw[] >> gvs[AllCaseEqs()]
  >~ [‘packed_value env _ _ _ _ = (INR _, _, _)’] >-
    (PairCases_on ‘y’ >> drule packed_value_outcome >> simp[]) >>
  qpat_x_assum ‘_ = (r, k, out)’ (fn th =>
    let val input = rand (lhs (concl th))
    in assume_tac th >> Cases_on [ANTIQUOTE input] end) >>
  gvs[] >> qpat_x_assum ‘_ = (r, k, out)’ mp_tac >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  rw[AllCaseEqs()] >> PairCases_on ‘r'’ >> gvs[AllCaseEqs()]
QED

Theorem packed_encoding_band_encoded[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_encoded st1 (packed_encoding env st1 tys vs)
    (packed_encoding env st2 tys vs)
Proof
  strip_tac >>
  ‘source_band_trace st1 (packed_values env 0 st1 tys vs)
      (packed_values env 0 st2 tys vs)’ by simp[] >>
  Cases_on ‘packed_values env 0 st1 tys vs’ >> Cases_on ‘packed_values env 0 st2 tys vs’ >>
  rename1 ‘packed_values env 0 st1 tys vs = (v, left)’ >>
  rename1 ‘packed_values env 0 st2 tys vs = (v', right)’ >>
  PairCases_on ‘left’ >> PairCases_on ‘right’ >>
  ‘abi_outcome v’ by metis_tac[packed_values_outcome] >>
  simp[packed_encoding_def, LET_THM, encoder_state_def] >>
  IF_CASES_TAC >> simp[source_band_encoded_def, supported_completion_def] >>
  Cases_on ‘v’ >|
    [simp[],
     PairCases_on ‘y’ >> gvs[abi_completion_def] >>
     Cases_on ‘abi_read_failure y0’ >> gvs[]] >>
  Cases_on ‘(left1 : source_state).band.violated’ >>
  gvs[source_band_effect_def, source_band_trace_def, source_band_inputs_def] >>
  fs[source_band_pair_def, source_band_inputs_def] >>
  ‘FST (memory_load 64 st1) = FST (memory_load 64 st2)’ by
    metis_tac[memory_load_free_pointer_agrees] >>
  gvs[source_band_pair_def, source_band_inputs_def]
QED

Theorem source_band_effect_dirty[local,simp]:
  st1.band.violated ⇒ source_band_effect entry (v, st1) r
Proof
  simp[source_band_effect_def]
QED

Theorem memory_read_band_effect[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1 (memory_read p n st1) (memory_read p n st2)
Proof
  simp[source_band_effect_def, memory_read_def]
QED

Theorem copy_bytes_to_storage_finish_band_effect[local]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1
    (case replace_storage_bytes st1.world.accounts addr slot bs F of
       INL accounts => (INL (), st1 with world := st1.world with accounts := accounts)
     | INR c => (INR c, st1))
    (case replace_storage_bytes st2.world.accounts addr slot bs F of
       INL accounts => (INL (), st2 with world := st2.world with accounts := accounts)
     | INR c => (INR c, st2))
Proof
  strip_tac >> Cases_on ‘st1.band.violated’
  >- (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  ‘source_agrees_outside_band st1 st2’ by fs[source_band_inputs_def] >>
  drule source_agrees_outside_band_fields >> strip_tac >> gvs[] >>
  BasicProvers.TOP_CASE_TAC >> gvs[source_band_effect_def, source_band_pair_def,
    source_band_inputs_def]
QED

Theorem source_band_effect_related[local]:
  ∀(opn : source_state -> 'a # source_state) st1 st2.
    source_band_inputs st1 st2 ∧
    (∀s1 s2. source_agrees_outside_band s1 s2 ∧ source_band_inputs s1 s2 ⇒
               source_band_effect s1 (opn s1) (opn s2)) ⇒
    source_band_effect st1 (opn st1) (opn st2)
Proof
  rpt strip_tac >> Cases_on ‘st1.band.violated’
  >- (first_x_assum (qspecl_then [‘st1’, ‘st1’] mp_tac) >>
      simp[source_agrees_outside_band_def, memory_agrees_outside_band_def] >>
      Cases_on ‘opn st1’ >> simp[source_band_effect_def]) >>
  first_x_assum match_mp_tac >> fs[source_band_inputs_def]
QED

fun band_related_tac lemma (asms, goal) =
  let
    val (with_entry, left) = dest_comb (rator goal)
    val operation = mk_abs (rand with_entry, left)
  in
    match_mp_tac (BETA_RULE (ISPEC operation lemma)) (asms, goal)
  end

Theorem source_band_effect_scratch_entry[local]:
  source_band_effect (scratch_write w st) l r ⇒ source_band_effect st l r
Proof
  simp[source_band_effect_def] >> metis_tac[]
QED

Theorem copy_bytes_to_storage_body_band_effect[local]:
  ∀(read : source_state -> word8 list # source_state) before_store st1 st2.
  source_band_inputs st1 st2 ∧
  (∀s1 s2. source_band_inputs s1 s2 ⇒ source_band_effect s1 (read s1) (read s2)) ∧
  (∀old s1 s2. source_band_inputs s1 s2 ⇒
    source_band_effect s1 ((INR AbortCompletion : unit + source_completion), before_store old s1)
      ((INR AbortCompletion : unit + source_completion), before_store old s2)) ⇒
  source_band_effect st1
    (if 2 ** 64 ≤ n then (INR (PanicCompletion 65), st1) else
     case storage_byte_length st1.world.accounts addr slot of
       INR c => (INR c, st1)
     | INL old =>
         if static then ((INR AbortCompletion : unit + source_completion), before_store old st1) else
         (λ(bs, st).
           case replace_storage_bytes st.world.accounts addr slot bs F of
             INL accounts => (INL (), st with world := st.world with accounts := accounts)
           | INR c => (INR c, st))
         (read (scratch_write (if 32 ≤ n ∨ 32 ≤ old then SOME slot else NONE) st1)))
    (if 2 ** 64 ≤ n then (INR (PanicCompletion 65), st2) else
     case storage_byte_length st2.world.accounts addr slot of
       INR c => (INR c, st2)
     | INL old =>
         if static then ((INR AbortCompletion : unit + source_completion), before_store old st2) else
         (λ(bs, st).
           case replace_storage_bytes st.world.accounts addr slot bs F of
             INL accounts => (INL (), st with world := st.world with accounts := accounts)
           | INR c => (INR c, st))
         (read (scratch_write (if 32 ≤ n ∨ 32 ≤ old then SOME slot else NONE) st2)))
Proof
  rpt strip_tac >> band_related_tac source_band_effect_related >> simp[] >>
  rpt strip_tac >> drule source_agrees_outside_band_fields >> strip_tac >>
  simp[] >> IF_CASES_TAC >> simp[] >>
  BasicProvers.TOP_CASE_TAC >> simp[] >> IF_CASES_TAC >> simp[] >>
  ho_match_mp_tac (SIMP_RULE bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM]
    source_band_effect_bind) >> simp[] >>
  conj_tac
  >- (qabbrev_tac ‘w = if 32 ≤ n ∨ 32 ≤ x then SOME slot else NONE’ >>
      match_mp_tac (Q.INST [‘w’ |-> ‘w : bytes32 option’] source_band_effect_scratch_entry) >>
      first_x_assum match_mp_tac >> simp[]) >>
  rpt strip_tac >> match_mp_tac copy_bytes_to_storage_finish_band_effect >> simp[]
QED

Theorem copy_bytes_to_storage_band_effect[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1 (copy_bytes_to_storage addr slot v from_calldata static st1)
    (copy_bytes_to_storage addr slot v from_calldata static st2)
Proof
  strip_tac >>
  simp[copy_bytes_to_storage_def, LET_THM] >>
  Cases_on ‘v’ >> simp[]
  >~ [‘memory_load’] >- (
    Cases_on ‘r’ >> simp[] >>
    IF_CASES_TAC >> simp[] >>
    simp_tac bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM] >>
    ho_match_mp_tac (SIMP_RULE bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM]
      source_band_effect_bind) >> simp[] >>
    rpt strip_tac >>
    match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM]
      (Q.SPECL [‘λst. (λ(ws, st'). (TAKE n' ws, st'))
        (memory_read (n + 32) (32 * ((n' + 31) DIV 32)) st)’,
      ‘λold st. let s = scratch_write
                    (if 32 ≤ old ∧ n' < old ∨ 32 ≤ n' then SOME slot else NONE) st in
                if n' ≠ 0 ∧ (old < 32 ∨ (32 ≤ n' ∧ (old + 31) DIV 32 ≤ (n' + 31) DIV 32))
                then memory_touch (n + 32) 32 s else s’]
        (Q.INST [‘n’ |-> ‘n' : num’] copy_bytes_to_storage_body_band_effect))) >> simp[] >>
    conj_tac
    >- (rpt strip_tac >>
        ho_match_mp_tac (SIMP_RULE bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM]
          source_band_effect_map) >> simp[]) >>
    rpt strip_tac >> simp[LET_THM, source_band_effect_def, source_band_pair_def] >>
    IF_CASES_TAC >> simp[]) >>
  Cases_on ‘s’ >> simp[] >>
  rename1 ‘LENGTH bytes’ >>
  match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM]
    (Q.SPECL [‘λ(st : source_state). (bytes : word8 list, st)’,
      ‘λold st. scratch_write (if 32 ≤ old ∧ LENGTH bytes < old ∨ 32 ≤ LENGTH bytes ∧ from_calldata then SOME slot else NONE) st’]
      copy_bytes_to_storage_body_band_effect)) >>
  simp[source_band_effect_def, source_band_pair_def]
QED

Theorem source_length_band_effect[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1 (source_length ty v st1) (source_length ty v st2)
Proof
  strip_tac >>
  band_related_tac source_band_effect_related >> simp[] >>
  rpt strip_tac >> drule source_agrees_outside_band_fields >> strip_tac >>
  Cases_on ‘v’ >> simp[source_length_def] >> Cases_on ‘r’ >> simp[LET_THM]
  >~ [‘memory_length’] >-
    (ho_match_mp_tac (SIMP_RULE bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM]
       source_band_effect_map) >> simp[]) >>
  Cases_on ‘s’ >> simp[] >> Cases_on ‘n’ >> simp[]
QED

Theorem source_part_band_effect[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1 (source_part env ty v i st1) (source_part env ty v i st2)
Proof
  strip_tac >>
  band_related_tac source_band_effect_related >> simp[] >>
  rpt strip_tac >> drule source_agrees_outside_band_fields >> strip_tac >>
  Cases_on ‘v’ >> simp[source_part_def] >> Cases_on ‘r’ >> simp[]
  >~ [‘navigate_storage_field’] >- (
    Cases_on ‘s’ >> simp[] >> Cases_on ‘n’ >> simp[] >>
    rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM])) >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM])
QED

Theorem source_slot_word_band[local,simp]:
  source_agrees_outside_band st1 st2 ⇒
  source_slot_word env ty v i st1 = source_slot_word env ty v i st2
Proof
  strip_tac >> drule source_agrees_outside_band_fields >> strip_tac >>
  simp[source_slot_word_def]
QED

Theorem source_band_inputs_world[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_inputs (st1 with world := world) (st2 with world := world)
Proof
  rw[source_band_inputs_def] >> simp[]
QED

Theorem source_band_effect_scratch_world[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1
    (v, scratch_write w (st1 with world := world))
    (v, scratch_write w (st2 with world := world))
Proof
  simp[source_band_effect_def, source_band_pair_def]
QED

Theorem source_band_effect_bind_value[local]:
  ∀entry st2 l r (next : 'a -> source_state -> ('b + 'c) # source_state).
    source_band_effect entry
      (case l of INL (v, s) => (INL v, s) | INR c => (INR c, entry))
      (case r of INL (v, s) => (INL v, s) | INR c => (INR c, st2)) ∧
    (∀v s1 s2. l = INL (v, s1) ∧ source_band_inputs s1 s2 ⇒
       source_band_effect s1 (next v s1) (next v s2)) ⇒
    source_band_effect entry
      (case l of INL (v, s) => next v s | INR c => (INR c, entry))
      (case r of INL (v, s) => next v s | INR c => (INR c, st2))
Proof
  rpt gen_tac >>
  qmatch_goalsub_abbrev_tac ‘source_band_effect entry left right’ >>
  ‘∀v st1 st2. left = (v, st1) ∧ source_band_inputs st1 st2 ∧
      (∀v s1 s2. l = INL (v, s1) ∧ source_band_inputs s1 s2 ⇒
         source_band_effect s1 (next v s1) (next v s2)) ⇒
      source_band_effect st1
        (case v of INL x => next x st1 | INR c => (INR c, st1))
        (case v of INL x => next x st2 | INR c => (INR c, st2))’ by
    (Cases_on ‘l’ >> gvs[Abbr ‘left’] >> BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  strip_tac >>
  ‘source_band_effect entry
     (case left of (v, s) => case v of INL x => next x s | INR c => (INR c, s))
     (case right of (v, s) => case v of INL x => next x s | INR c => (INR c, s))’ by
    (ho_match_mp_tac source_band_effect_bind >> simp[]) >>
  Cases_on ‘l’ >> Cases_on ‘r’ >> gvs[Abbr ‘left’, Abbr ‘right’] >>
  rpt BasicProvers.TOP_CASE_TAC >> gvs[]
QED

Theorem copy_bytes_from_reference_band_effect[local]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1
    (case byte_contents st1 src of INR c => (INR c, st1)
     | INL (bs, st) => copy_bytes_to_storage addr slot (ScalarValue (BytesValue bs))
         from_calldata static st)
    (case byte_contents st2 src of INR c => (INR c, st2)
     | INL (bs, st) => copy_bytes_to_storage addr slot (ScalarValue (BytesValue bs))
         from_calldata static st)
Proof
  strip_tac >> ho_match_mp_tac source_band_effect_bind_value >> simp[]
QED

Theorem copy_byte_contents_mode_band_effect[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1 (copy_byte_contents_mode static v dst st1)
    (copy_byte_contents_mode static v dst st2)
Proof
  strip_tac >>
  band_related_tac source_band_effect_related >> simp[] >>
  rpt strip_tac >> drule source_agrees_outside_band_fields >> strip_tac >>
  Cases_on ‘dst’ >> simp[copy_byte_contents_mode_def, LET_THM] >>
  Cases_on ‘s’ >> simp[] >>
  Cases_on ‘v’ >> simp[] >>
  IF_CASES_TAC >> simp[copy_bytes_from_reference_band_effect] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[LET_THM, copy_bytes_from_reference_band_effect]) >>
  simp[source_band_effect_def, source_band_pair_def]
QED

Theorem copy_byte_contents_in_frame_band_effect[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1 (copy_byte_contents_mode (static ∨ st1.frame.static_context) v dst st1)
    (copy_byte_contents_mode (static ∨ st2.frame.static_context) v dst st2)
Proof
  strip_tac >> band_related_tac source_band_effect_related >> simp[] >>
  rpt strip_tac >> drule source_agrees_outside_band_fields >> strip_tac >> simp[]
QED

Theorem copy_byte_contents_band_effect[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1 (copy_byte_contents v dst st1) (copy_byte_contents v dst st2)
Proof
  strip_tac >> band_related_tac source_band_effect_related >> simp[] >>
  rpt strip_tac >> drule source_agrees_outside_band_fields >> strip_tac >>
  simp[copy_byte_contents_def]
QED

Theorem source_band_effect_world_entry[local]:
  source_band_effect (st with world := world) l r ⇒ source_band_effect st l r
Proof
  simp[source_band_effect_def]
QED

Theorem source_band_effect_world[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1 (v, st1 with world := world) (v, st2 with world := world)
Proof
  simp[source_band_effect_def, source_band_pair_def]
QED

Theorem store_storage_word_band_effect[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1 (store_storage_word static env addr slot off ty x st1)
    (store_storage_word static env addr slot off ty x st2)
Proof
  strip_tac >>
  band_related_tac source_band_effect_related >> simp[] >>
  rpt strip_tac >> drule source_agrees_outside_band_fields >> strip_tac >>
  simp[store_storage_word_def] >> BasicProvers.TOP_CASE_TAC >> simp[] >> IF_CASES_TAC >> simp[]
QED

Theorem store_scalar_source_band_effect[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1
    (case v of ReferenceValue (StorageReference _ _ _ _ _ _) =>
       (case read_storage_word env cache off src of
          SOME x => (INL (ScalarValue x), st1)
        | NONE => (INR (InvalidCompletion "bad storage read"), st1))
     | _ => source_part env src v i st1)
    (case v of ReferenceValue (StorageReference _ _ _ _ _ _) =>
       (case read_storage_word env cache off src of
          SOME x => (INL (ScalarValue x), st2)
        | NONE => (INR (InvalidCompletion "bad storage read"), st2))
     | _ => source_part env src v i st2)
Proof
  strip_tac >> Cases_on ‘v’ >> simp[] >> Cases_on ‘r’ >> simp[] >>
  BasicProvers.TOP_CASE_TAC >> simp[]
QED

Theorem source_band_effect_dirty_rhs[local]:
  entry.band.violated ∧ source_band_effect entry l l ⇒ source_band_effect entry l r
Proof
  Cases_on ‘l’ >> simp[source_band_effect_def]
QED

Theorem store_scalar_elements_band_effect[local,simp]:
  ∀static env addr data src dst v cache word i n st1 st2.
    source_band_inputs st1 st2 ⇒
    source_band_effect st1 (store_scalar_elements static env addr data src dst v cache word i n st1)
      (store_scalar_elements static env addr data src dst v cache word i n st2)
Proof
  ho_match_mp_tac store_scalar_elements_ind >> rpt strip_tac >>
  CONV_TAC (RATOR_CONV (RAND_CONV (ONCE_REWRITE_CONV [store_scalar_elements_def]))) >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [store_scalar_elements_def])) >> simp[] >>
  IF_CASES_TAC >> simp[] >>
  Cases_on ‘storage_element_location env data dst i’ >> simp[] >>
  rename1 ‘storage_element_location env data dst i = SOME location’ >>
  PairCases_on ‘location’ >> gvs[] >>
  Cases_on ‘storage_element_location env data dst (i + 1)’ >> simp[] >>
  rename1 ‘storage_element_location env data dst (i + 1) = SOME location’ >>
  PairCases_on ‘location’ >> gvs[] >>
  Cases_on ‘storage_element_location env 0w src i’ >> simp[] >>
  rename1 ‘storage_element_location env 0w src i = SOME location’ >>
  PairCases_on ‘location’ >> gvs[] >>
  Cases_on ‘storage_element_location env 0w src (i + 1)’ >> simp[] >>
  rename1 ‘storage_element_location env 0w src (i + 1) = SOME location’ >>
  PairCases_on ‘location’ >> gvs[] >>
  simp_tac bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM] >>
  ho_match_mp_tac (SIMP_RULE bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM]
    source_band_effect_bind) >> simp[] >>
  rpt strip_tac >>
  Cases_on ‘v1’ >> simp[] >> Cases_on ‘x’ >> simp[] >>
  BasicProvers.TOP_CASE_TAC >> simp[] >>
  BasicProvers.TOP_CASE_TAC >> simp[] >>
  rename1 ‘write_storage_word env word location1 dst _ = SOME stored’ >>
  IF_CASES_TAC >> gvs[] THEN_LT
  Q.SELECT_GOALS_LT_THEN [‘if static then (INR AbortCompletion, _) else _’]
    (Cases_on ‘static’ >> gvs[]) >>
  Cases_on ‘(st1' : source_state).band.violated’
  >- (irule source_band_effect_dirty_rhs >> simp[] >>
      match_mp_tac (Q.INST [‘world’ |-> ‘st1'.world with accounts :=
        set_storage_word st1'.world.accounts addr location0 stored’] source_band_effect_world_entry) >>
      first_x_assum match_mp_tac >> simp[source_band_inputs_def])
  >- (‘source_agrees_outside_band st1' st1''’ by fs[source_band_inputs_def] >>
      ‘source_slot_word env src v (i + 1) st1' =
        source_slot_word env src v (i + 1) st1''’ by metis_tac[source_slot_word_band] >>
      qpat_x_assum ‘source_slot_word _ _ _ _ _ = _’ SUBST_ALL_TAC >>
      drule source_agrees_outside_band_fields >> strip_tac >> gvs[] >>
      match_mp_tac (Q.INST [‘world’ |-> ‘st1''.world with accounts :=
        set_storage_word st1''.world.accounts addr location0 stored’] source_band_effect_world_entry) >> simp[])
  >- (irule source_band_effect_dirty_rhs >> simp[] >>
      first_x_assum match_mp_tac >> simp[source_band_inputs_def]) >>
  ‘source_agrees_outside_band st1' st1''’ by fs[source_band_inputs_def] >>
  ‘source_slot_word env src v (i + 1) st1' =
        source_slot_word env src v (i + 1) st1''’ by metis_tac[source_slot_word_band] >>
  qpat_x_assum ‘source_slot_word _ _ _ _ _ = _’ SUBST_ALL_TAC >> simp[]
QED

Theorem source_band_effect_bind_agree[local]:
  ∀entry l r (next : 'a -> source_state -> 'b # source_state).
    source_band_effect entry l r ∧
    (∀v st1 st2. l = (v, st1) ∧ source_band_inputs st1 st2 ∧
       source_agrees_outside_band st1 st2 ⇒
       source_band_effect st1 (next v st1) (next v st2)) ⇒
    source_band_effect entry
      (case l of (v, s) => next v s)
      (case r of (v, s) => next v s)
Proof
  rpt gen_tac >> PairCases_on ‘l’ >> PairCases_on ‘r’ >>
  simp[source_band_effect_def, source_band_pair_def] >> strip_tac >>
  rename1 ‘source_band_inputs left right’ >>
  Cases_on ‘next l0 left’ >> Cases_on ‘next r0 right’ >>
  Cases_on ‘(left : source_state).band.violated’
  >- (first_x_assum (qspec_then ‘left’ mp_tac) >>
      simp[source_band_inputs_def, source_band_pair_def, source_agrees_outside_band_def,
        memory_agrees_outside_band_def]) >>
  first_x_assum (qspec_then ‘right’ mp_tac) >> gvs[source_band_inputs_def]
QED

Theorem source_band_effect_scratch_world_entry[local]:
  source_band_effect (scratch_write w (st with world := world)) l r ⇒
  source_band_effect st l r
Proof
  simp[source_band_effect_def] >> metis_tac[]
QED

val _ = augment_srw_ss [rewrites [scratch_write_world]];

Theorem store_storage_value_band_effect[local]:
  (∀static env fuel addr slot layout src dst v st1 st2. source_band_inputs st1 st2 ⇒
     source_band_effect st1 (store_storage_value static env fuel addr slot layout src dst v st1)
       (store_storage_value static env fuel addr slot layout src dst v st2)) ∧
  (∀static env fuel addr data layout src dst v i n st1 st2. source_band_inputs st1 st2 ⇒
     source_band_effect st1 (store_storage_elements static env fuel addr data layout src dst v i n st1)
       (store_storage_elements static env fuel addr data layout src dst v i n st2)) ∧
  (∀static env fuel addr slot layout field_layout fields v j st1 st2. source_band_inputs st1 st2 ⇒
     source_band_effect st1 (store_storage_fields static env fuel addr slot layout field_layout fields v j st1)
       (store_storage_fields static env fuel addr slot layout field_layout fields v j st2))
Proof
  ho_match_mp_tac store_storage_value_ind >> rpt conj_tac >> rpt strip_tac >>
  CONV_TAC (RATOR_CONV (RAND_CONV (ONCE_REWRITE_CONV [store_storage_value_def]))) >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [store_storage_value_def])) >>
  simp[LET_THM]
  >- (rpt (COND_CASES_TAC >> simp[]) >>
      Cases_on ‘src’ >> simp[] >> Cases_on ‘dst’ >> simp[]
      >~ [‘source_length’] >- (
        simp_tac bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM] >>
        ho_match_mp_tac (SIMP_RULE bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM]
          source_band_effect_bind_agree) >> simp[] >>
        rpt strip_tac >>
        drule source_agrees_outside_band_fields >> strip_tac >>
        gvs[] >> rename1 ‘source_length _ _ _ = (length_result, left)’ >>
        Cases_on ‘length_result’ >> simp[] >>
        Cases_on ‘is_stored_scalar_type s'’ >> simp[] >>
        IF_CASES_TAC >> simp[] >>
        Cases_on ‘storage_array_data st1''.world.accounts addr slot (ArrayT s' o'')’ >> simp[] >>
        rename1 ‘storage_array_data _ _ _ _ = (old_length, data)’ >>
        IF_CASES_TAC >> simp[] >>
        Cases_on ‘shrink_storage_array_checked static env fuel
          (if o'' = NONE then set_storage_word st1''.world.accounts addr slot (n2w x)
           else st1''.world.accounts) addr data s' old_length x’ >> simp[]
        >>~- ([‘shrink_storage_array_checked _ _ _ _ _ _ _ _ _ = INR err (* a *)’],
              rename1 ‘shrink_storage_array_checked _ _ _ _ _ _ _ _ _ = INR err’ >>
              PairCases_on ‘err’ >> simp[]) >>
        rename1 ‘shrink_storage_array_checked _ _ _ _ _ _ _ _ _ = INL copied’ >>
        PairCases_on ‘copied’ >> gvs[] >>
        match_mp_tac (Q.INST [‘w’ |-> ‘if (o'' : num option) = NONE then SOME slot else copied1’,
          ‘world’ |-> ‘st1''.world with accounts := copied0’] source_band_effect_scratch_world_entry) >>
        simp[] >>
        simp[source_slot_word_def])
      >> rpt (BasicProvers.TOP_CASE_TAC >> gvs[]))

  >- (IF_CASES_TAC >> simp[] >>
      Cases_on ‘storage_element_location env data dst i’ >> simp[] >>
      rename1 ‘storage_element_location _ _ _ _ = SOME loc’ >> PairCases_on ‘loc’ >> gvs[] >>
      simp_tac bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM] >>
      ho_match_mp_tac (SIMP_RULE bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM]
        source_band_effect_bind) >> simp[] >>
      rpt strip_tac >> rename1 ‘source_part _ _ _ _ _ = (result, _)’ >>
      Cases_on ‘result’ >> gvs[] >>
      ho_match_mp_tac (SIMP_RULE bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM]
        source_band_effect_bind) >> simp[] >>
      rpt strip_tac >> rename1 ‘store_storage_value _ _ _ _ _ _ _ _ _ _ = (result, _)’ >>
      Cases_on ‘result’ >> gvs[])
  >> BasicProvers.TOP_CASE_TAC >> simp[] >>
  simp_tac bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM] >>
  ho_match_mp_tac (SIMP_RULE bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM]
    source_band_effect_bind) >> simp[] >>
  rpt strip_tac >> rename1 ‘source_part _ _ _ _ _ = (result, _)’ >>
  Cases_on ‘result’ >> gvs[] >>
  ho_match_mp_tac (SIMP_RULE bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM]
    source_band_effect_bind) >> simp[] >>
  conj_tac
  >- (IF_CASES_TAC >> simp[] >- (Cases_on ‘x'’ >> simp[]) >>
      Cases_on ‘src’ >> gvs[]) >>
  rpt strip_tac >> Cases_on ‘v1’ >> gvs[]
QED

Definition materialized_pair_def:
  materialized_pair r =
    case r of INL (v, st : source_state) => (INL v, st) | INR (c, st) => (INR c, st)
End

Definition materialized_state_def:
  materialized_state r =
    case r of INL (st : source_state) => (INL (), st) | INR (c, st) => (INR c, st)
End

Theorem materialized_cases[local,simp]:
  materialized_pair (INL (v, st)) = (INL v, st) ∧
  materialized_pair (INR (c, st)) = (INR c, st) ∧
  materialized_state (INL st) = (INL (), st) ∧
  materialized_state (INR (c, st)) = (INR c, st)
Proof
  simp[materialized_pair_def, materialized_state_def]
QED

Theorem materialized_state_map[local]:
  materialized_pair
    (case r of INL st => INL (v, st) | INR p => INR p) =
  (λ(res, st). ((case res of INL _ => INL v | INR c => INR c), st))
    (materialized_state r)
Proof
  Cases_on ‘r’ >> simp[] >> PairCases_on ‘y’ >> simp[]
QED

Theorem materialized_pair_bind[local]:
  ∀entry l r (next : 'a -> source_state -> ('b + 'c) # source_state).
    source_band_effect entry (materialized_pair l) (materialized_pair r) ∧
    (∀v st1 st2. l = INL (v, st1) ∧ source_band_inputs st1 st2 ⇒
       source_band_effect st1 (next v st1) (next v st2)) ⇒
    source_band_effect entry
      (case l of INL (v, st) => next v st | INR (c, st) => (INR c, st))
      (case r of INL (v, st) => next v st | INR (c, st) => (INR c, st))
Proof
  rpt gen_tac >>
  ‘∀v st1 st2. materialized_pair l = (v, st1) ∧ source_band_inputs st1 st2 ∧
      (∀x s1 s2. l = INL (x, s1) ∧ source_band_inputs s1 s2 ⇒
         source_band_effect s1 (next x s1) (next x s2)) ⇒
      source_band_effect st1
        (case v of INL x => next x st1 | INR c => (INR c, st1))
        (case v of INL x => next x st2 | INR c => (INR c, st2))’ by
    (Cases_on ‘l’ >| [PairCases_on ‘x’, PairCases_on ‘y’] >> gvs[]) >>
  strip_tac >>
  ‘source_band_effect entry
     (case materialized_pair l of (v, s) => case v of INL x => next x s | INR c => (INR c, s))
     (case materialized_pair r of (v, s) => case v of INL x => next x s | INR c => (INR c, s))’ by
    (ho_match_mp_tac source_band_effect_bind >> simp[]) >>
  Cases_on ‘l’ >| [PairCases_on ‘x’, PairCases_on ‘y’] >>
  Cases_on ‘r’ >| [PairCases_on ‘x’, PairCases_on ‘y’, PairCases_on ‘x’, PairCases_on ‘y’] >> gvs[]
QED

Theorem allocate_memory_pair_band_effect[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1
    (case allocate_memory n st1 of INL (p, st) => (INL p, st) | INR c => (INR c, st1))
    (case allocate_memory n st2 of INL (p, st) => (INL p, st) | INR c => (INR c, st2))
Proof
  strip_tac >> band_related_tac source_band_effect_related >> simp[] >>
  rpt strip_tac >>
  simp[allocate_memory_def, finalize_allocation_def, LET_THM, pairTheory.UNCURRY] >>
  Cases_on ‘(s1 : source_state).band.violated’
  >- (IF_CASES_TAC >> simp[source_band_effect_def]) >>
  fs[source_band_inputs_def] >> drule_all memory_load_free_pointer_agrees >> strip_tac >>
  gvs[] >> IF_CASES_TAC >> simp[source_band_effect_def, source_band_pair_def, source_band_inputs_def] >>
  fs[memory_store_def, memory_write_agrees_outside_band]
QED

Theorem materialized_pair_case[local]:
  materialized_state (case res of INL (v, st) => next v st | INR p => INR p) =
  (case res of INL (v, st) => materialized_state (next v st) | INR (c, st) => (INR c, st))
Proof
  Cases_on ‘res’ >| [PairCases_on ‘x’, PairCases_on ‘y’] >> simp[]
QED

Theorem materialized_pair_apply[local]:
  materialized_pair ((λ(v, st). next v st) lhs) =
    (λ(v, st). materialized_pair (next v st)) lhs
Proof
  PairCases_on ‘lhs’ >> simp[]
QED

Theorem materialized_finish_band_effect[local]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1
    (materialized_pair (case finalize_allocation p bytes st1 of
       INL st => INL (v, st) | INR c => INR (c, st1)))
    (materialized_pair (case finalize_allocation p bytes st2 of
       INL st => INL (v, st) | INR c => INR (c, st2)))
Proof
  simp[finalize_allocation_def, LET_THM] >> strip_tac >>
  IF_CASES_TAC >> simp[source_band_effect_def, source_band_pair_def]
QED

Theorem source_band_effect_entry[local]:
  source_band_effect s l r ∧ ((entry : source_state).band.violated ⇒ s.band.violated) ⇒
  source_band_effect entry l r
Proof
  simp[source_band_effect_def] >> metis_tac[]
QED

Theorem materialized_byte_sequence_band_effect[local]:
  source_band_inputs st1 st2 ∧
  out1 = memory_write (p + 32) (storage_byte_data accounts addr slot len)
    (scratch_write (long_bytes_scratch accounts addr slot) (memory_store p len st1)) ∧
  out2 = memory_write (p + 32) (storage_byte_data accounts addr slot len)
    (scratch_write (long_bytes_scratch accounts addr slot) (memory_store p len st2)) ⇒
  source_band_effect st1
    (materialized_pair (case finalize_allocation p (32 * ((len + 31) DIV 32) + 32) out1 of
       INL st => INL (ReferenceValue (MemoryReference p ty), st) | INR c => INR (c, out1)))
    (materialized_pair (case finalize_allocation p (32 * ((len + 31) DIV 32) + 32) out2 of
       INL st => INL (ReferenceValue (MemoryReference p ty), st) | INR c => INR (c, out2)))
Proof
  strip_tac >>
  ‘source_band_inputs out1 out2’ by simp[] >>
  irule source_band_effect_entry >> qexists_tac ‘out1’ >>
  simp[materialized_finish_band_effect]
QED

Theorem materialized_allocation_case[local]:
  materialized_pair (case alloc of INL (p, st) => next p st | INR c => INR (c, entry)) =
    (case alloc of INL (p, st) => materialized_pair (next p st) | INR c => (INR c, entry))
Proof
  Cases_on ‘alloc’ >> simp[] >> PairCases_on ‘x’ >> simp[]
QED

Theorem materialized_load_band_effect[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1
    (case memory_load 64 st1 of (p, st) => (INL p, st))
    (case memory_load 64 st2 of (p, st) => (INL p, st))
Proof
  strip_tac >> ho_match_mp_tac source_band_effect_map >> simp[]
QED

Theorem materialized_state_case[local]:
  materialized_pair (case r of INL st => next st | INR p => INR p) =
  (λ(res, st). case res of INL _ => materialized_pair (next st) | INR c => (INR c, st))
    (materialized_state r)
Proof
  Cases_on ‘r’ >> simp[] >> PairCases_on ‘y’ >> simp[]
QED

Theorem source_band_effect_memory_store_entry[local]:
  source_band_effect (scratch_write w (memory_store p value st)) l r ⇒
  source_band_effect st l r
Proof
  simp[source_band_effect_def, memory_touch_def] >> IF_CASES_TAC >> simp[] >> metis_tac[]
QED

Theorem source_band_effect_store_entry[local]:
  source_band_effect (memory_store p value st) l r ⇒ source_band_effect st l r
Proof
  simp[source_band_effect_def, memory_touch_def] >> IF_CASES_TAC >> simp[] >> metis_tac[]
QED

val materialize_storage_step_tac =
  simp[materialized_pair_case] >>
      ho_match_mp_tac materialized_pair_bind >> simp[] >>
      conj_tac
      >- (IF_CASES_TAC >> simp[] >> BasicProvers.TOP_CASE_TAC >> simp[]) >>
      rpt strip_tac >> simp[write_memory_word_def] >>
      rename1 ‘memory_word env elem val_to_write’ >>
      Cases_on ‘memory_word env elem val_to_write’ >> gvs[write_memory_word_def] >>
      rename1 ‘memory_word _ _ _ = SOME word’ >>
      match_mp_tac (Q.INST [‘p’ |-> ‘q : num’, ‘value’ |-> ‘word : num’]
        source_band_effect_store_entry) >> simp[]

Theorem materialize_storage_band_effect[local]:
  (∀env fuel accounts addr slot ty st1 st2. source_band_inputs st1 st2 ⇒
     source_band_effect st1
       (materialized_pair (materialize_storage env fuel accounts addr slot ty st1))
       (materialized_pair (materialize_storage env fuel accounts addr slot ty st2))) ∧
  (∀env fuel accounts addr data element i n q st1 st2. source_band_inputs st1 st2 ⇒
     source_band_effect st1
       (materialized_state (materialize_storage_elements env fuel accounts addr data element i n q st1))
       (materialized_state (materialize_storage_elements env fuel accounts addr data element i n q st2))) ∧
  (∀env fuel accounts addr slot layout fields q st1 st2. source_band_inputs st1 st2 ⇒
     source_band_effect st1
       (materialized_state (materialize_storage_fields env fuel accounts addr slot layout fields q st1))
       (materialized_state (materialize_storage_fields env fuel accounts addr slot layout fields q st2)))
Proof
  ho_match_mp_tac materialize_storage_ind >> rpt conj_tac >> rpt strip_tac >>
  CONV_TAC (RATOR_CONV (RAND_CONV (RAND_CONV (ONCE_REWRITE_CONV [materialize_storage_def])))) >>
  CONV_TAC (RAND_CONV (RAND_CONV (ONCE_REWRITE_CONV [materialize_storage_def]))) >>
  simp[LET_THM]
  >- (IF_CASES_TAC >> simp[]
      >- (Cases_on ‘storage_byte_length accounts addr slot’ >> simp[] >>
          IF_CASES_TAC >> simp[materialized_pair_apply] >>
          ho_match_mp_tac (SIMP_RULE bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM]
            source_band_effect_bind) >> simp[] >>
          rpt strip_tac >>
          rename1 ‘memory_load 64 st1 = (p, read_left)’ >>
          rename1 ‘source_band_inputs read_left read_right’ >>
          match_mp_tac (Q.INST [‘st2’ |-> ‘read_right’]
            materialized_byte_sequence_band_effect) >> simp[]) >>
      Cases_on ‘ty’ >> simp[]
      >- (Cases_on ‘storage_array_data accounts addr slot (ArrayT s o')’ >> gvs[LET_THM] >>
          IF_CASES_TAC >> simp[] >>
          simp[materialized_allocation_case] >>
          ho_match_mp_tac source_band_effect_bind_value >> simp[] >>
          conj_tac
          >- (IF_CASES_TAC >> simp[materialized_load_band_effect]) >>
          rpt strip_tac >> gvs[materialized_state_case] >>
          ho_match_mp_tac (SIMP_RULE bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM]
            source_band_effect_bind) >> simp[] >>
          conj_tac
          >- (IF_CASES_TAC >> gvs[] >>
              match_mp_tac (Q.INST [‘w’ |-> ‘SOME (slot : bytes32)’, ‘p’ |-> ‘p : num’,
                ‘value’ |-> ‘q : num’] source_band_effect_memory_store_entry) >> simp[]) >>
          rpt strip_tac >> Cases_on ‘res’ >> simp[materialized_finish_band_effect] >>
          IF_CASES_TAC >> simp[materialized_finish_band_effect]) >>
      rename1 ‘lookup_struct env struct_id’ >>
      Cases_on ‘lookup_struct env struct_id’ >> simp[] >>
      Cases_on ‘lookup_struct_layout env struct_id’ >> simp[] >>
      IF_CASES_TAC >> simp[] >>
      simp[materialized_allocation_case] >>
      ho_match_mp_tac source_band_effect_bind_value >> simp[] >>
      rpt strip_tac >> gvs[materialized_state_map] >>
      ho_match_mp_tac (SIMP_RULE bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM]
        source_band_effect_map) >> simp[])
  >- (IF_CASES_TAC >> simp[] >>
      Cases_on ‘storage_element_location env data element i’ >> simp[] >>
      rename1 ‘storage_element_location _ _ _ _ = SOME loc’ >> PairCases_on ‘loc’ >> gvs[] >>
      materialize_storage_step_tac) >>
  BasicProvers.TOP_CASE_TAC >> simp[] >>
  materialize_storage_step_tac
QED

Theorem store_storage_restore_pointer_band_effect[local]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1
    (case store_storage_value static env fuel addr slot layout src ty v st1 of
       (INL _, st) => (INL (), memory_store 64 p st) | res => res)
    (case store_storage_value static env fuel addr slot layout src ty v st2 of
       (INL _, st) => (INL (), memory_store 64 p st) | res => res)
Proof
  strip_tac >>
  simp_tac bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM] >>
  ho_match_mp_tac (SIMP_RULE bool_ss [pairTheory.pair_CASE_UNCURRY,
    combinTheory.C_DEF, ETA_THM] source_band_effect_bind) >>
  simp[store_storage_value_band_effect] >>
  rpt strip_tac >> rename1 ‘store_storage_value _ _ _ _ _ _ _ _ _ _ = (result, _)’ >>
  Cases_on ‘result’ >>
  simp[source_band_effect_def, source_band_pair_def, memory_touch_def] >>
  IF_CASES_TAC >> simp[]
QED

Theorem copy_storage_snapshot_band_effect[local]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1
    (case memory_load 64 st1 of (p, st) =>
       case materialize_storage env fuel st.world.accounts addr slot src st of
         INR (c, out) => (INR c, out)
       | INL (tmp, out) =>
           case store_storage_value static env fuel addr dst layout src ty tmp out of
             (INL _, done_st) => (INL (), memory_store 64 p done_st) | res => res)
    (case memory_load 64 st2 of (p, st) =>
       case materialize_storage env fuel st.world.accounts addr slot src st of
         INR (c, out) => (INR c, out)
       | INL (tmp, out) =>
           case store_storage_value static env fuel addr dst layout src ty tmp out of
             (INL _, done_st) => (INL (), memory_store 64 p done_st) | res => res)
Proof
  strip_tac >>
  simp_tac bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM] >>
  ho_match_mp_tac (SIMP_RULE bool_ss [pairTheory.pair_CASE_UNCURRY,
    combinTheory.C_DEF, ETA_THM] source_band_effect_bind_agree) >> simp[] >>
  rpt strip_tac >> drule source_agrees_outside_band_fields >> strip_tac >> gvs[] >>
  ho_match_mp_tac (SIMP_RULE bool_ss [pairTheory.pair_CASE_UNCURRY,
    combinTheory.C_DEF, ETA_THM] materialized_pair_bind) >>
  simp[materialize_storage_band_effect,
    SIMP_RULE bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM]
      store_storage_restore_pointer_band_effect]
QED

Theorem source_band_effect_scratch[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1 (v, scratch_write w st1) (v, scratch_write w st2)
Proof
  simp[source_band_effect_def, source_band_pair_def]
QED

Theorem copy_to_storage_band_effect[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1 (copy_to_storage env fuel guarded ty v ref static st1)
    (copy_to_storage env fuel guarded ty v ref static st2)
Proof
  strip_tac >> band_related_tac source_band_effect_related >> simp[] >>
  rpt strip_tac >> drule source_agrees_outside_band_fields >> strip_tac >>
  Cases_on ‘ref’ >> simp[copy_to_storage_def, LET_THM] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[store_storage_value_band_effect]) >>
  pairarg_tac >> gvs[] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[store_storage_value_band_effect]) >>
  TRY (qmatch_goalsub_rename_tac ‘scratch_write w s1’ >>
       match_mp_tac (Q.INST [‘w’ |-> ‘w : bytes32 option’] source_band_effect_scratch_entry) >>
       simp[store_storage_value_band_effect]) >>
  simp_tac bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM] >>
  match_mp_tac (SIMP_RULE bool_ss [pairTheory.pair_CASE_UNCURRY,
    combinTheory.C_DEF, ETA_THM] copy_storage_snapshot_band_effect) >> simp[]
QED

Theorem source_band_results_related[local]:
  ∀(opn : source_state -> source_result) st1 st2.
    source_band_inputs st1 st2 ∧
    (∀s1 s2. source_agrees_outside_band s1 s2 ∧ source_band_inputs s1 s2 ⇒
               source_band_results s1 (opn s1) (opn s2)) ⇒
    source_band_results st1 (opn st1) (opn st2)
Proof
  rpt strip_tac >> Cases_on ‘st1.band.violated’
  >- (match_mp_tac source_band_results_dirty_rhs >> simp[] >>
      first_x_assum match_mp_tac >>
      simp[source_agrees_outside_band_def, memory_agrees_outside_band_def]) >>
  first_x_assum match_mp_tac >> fs[source_band_inputs_def]
QED

Theorem source_band_inputs_binding[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_inputs (define_binding x ty v st1) (define_binding x ty v st2)
Proof
  simp[source_band_inputs_def, define_binding_def, source_agrees_outside_band_def,
    source_state_component_equality] >>
  rpt strip_tac >> simp[]
QED

Theorem source_band_results_abrupt[local,simp]:
  source_band_inputs l r ∧ (entry.band.violated ⇒ l.band.violated) ⇒
  source_band_results (entry : source_state) (abrupt_result c l gas) (abrupt_result c r gas)
Proof
  simp[source_band_inputs_def, source_band_results_def] >>
  metis_tac[source_abrupt_results_agree, abrupt_result_clear]
QED

Theorem source_band_results_normal[local,simp]:
  source_band_inputs l r ∧ (entry.band.violated ⇒ l.band.violated) ⇒
  source_band_results (entry : source_state) (normal_result l gas) (normal_result r gas)
Proof
  simp[source_band_inputs_def, source_band_results_def] >> metis_tac[source_normal_results_agree]
QED

Theorem source_band_results_bind_effect[local]:
  ∀(k k' : 'a -> source_state -> source_result) l r st.
    source_band_effect st l r ∧
    (∀v s1 s2. l = (v, s1) ∧ source_band_inputs s1 s2 ⇒ source_band_results s1 (k v s1) (k' v s2)) ⇒
    source_band_results st ((λ(v, s). k v s) l) ((λ(v, s). k' v s) r)
Proof
  rpt gen_tac >> PairCases_on ‘l’ >> PairCases_on ‘r’ >>
  simp_tac bool_ss [source_band_effect_def, source_band_pair_def, source_band_results_def,
    pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
  metis_tac[source_inputs_same]
QED

Theorem source_band_results_map_value[local]:
  ∀(k k' : 'a -> source_state -> source_result) l r st1 st2 gas.
    source_band_inputs st1 st2 ∧ source_band_value st1 l r ∧
    (∀v s1 s2. source_band_inputs s1 s2 ⇒ source_band_results s1 (k v s1) (k' v s2)) ⇒
    source_band_results st1
      (case l of INL (v, s) => k v s | INR c => abrupt_result c st1 gas)
      (case r of INL (v, s) => k' v s | INR c => abrupt_result c st2 gas)
Proof
  rpt gen_tac >> Cases_on ‘l’ >> simp[source_band_value_def]
  >- (PairCases_on ‘x’ >> simp[] >> simp[source_band_results_def] >> ntac 2 strip_tac >>
      Cases_on ‘x1.band.violated’
      >- (qpat_x_assum ‘∀v s1 s2. _’ (qspecl_then [‘x0’, ‘x1’, ‘x1’] mp_tac) >>
          simp[source_band_results_def]) >>
      gvs[] >> qpat_x_assum ‘∀v s1 s2. _’ (qspecl_then [‘x0’, ‘x1’, ‘out2’] mp_tac) >>
      simp[source_band_inputs_def, source_band_results_def]) >>
  simp[source_band_results_def] >> ntac 2 strip_tac >> ‘¬st1.band.violated’ by metis_tac[abrupt_result_clear] >>
  gvs[] >> ‘source_agrees_outside_band st1 st2’ by fs[source_band_inputs_def] >>
  gvs[source_band_results_def, source_band_inputs_def] >> metis_tac[]
QED

Theorem source_band_effect_forward_revert[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1 ((), forward_revert data st1) ((), forward_revert data st2)
Proof
  strip_tac >> simp[forward_revert_def] >> Cases_on ‘st1.band.violated’
  >- simp[] >>
  ‘FST (memory_load 64 st1) = FST (memory_load 64 st2)’ by
    metis_tac[source_band_inputs_def, memory_load_free_pointer_agrees] >>
  simp[source_band_effect_def, source_band_pair_def]
QED

Theorem source_band_result_forward_revert[local,simp]:
  source_band_inputs st1 st2 ∧ ((entry : source_state).band.violated ⇒ st1.band.violated) ⇒
  source_band_results entry
    (abrupt_result (RevertCompletion data) (forward_revert data st1) gas)
    (abrupt_result (RevertCompletion data) (forward_revert data st2) gas)
Proof
  strip_tac >> match_mp_tac source_band_results_abrupt >>
  drule (Q.INST [‘data’ |-> ‘data : word8 list’] source_band_effect_forward_revert) >>
  simp_tac bool_ss [source_band_effect_def, source_band_pair_def, pairTheory.FST, pairTheory.SND] >>
  metis_tac[]
QED

Theorem materialize_revert_data_band_value[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1 (materialize_revert_data data st1) (materialize_revert_data data st2)
Proof
  strip_tac >> simp[materialize_revert_data_def] >> IF_CASES_TAC >> simp[] >>
  ho_match_mp_tac source_band_memory_write_value >> simp[]
QED

val band_fields_tac =
  rpt strip_tac >>
  qpat_x_assum ‘source_agrees_outside_band _ _’
    (fn th => assume_tac th >> strip_assume_tac (MATCH_MP source_agrees_outside_band_fields th)) >>
  gvs[]

Theorem source_band_inputs_return_data[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_inputs (st1 with return_data := v) (st2 with return_data := v)
Proof
  rw[source_band_inputs_def] >> simp[]
QED

Theorem source_band_inputs_call_progress[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_inputs
    (st1 with <| call_outcomes := outcomes; call_trace := trace |>)
    (st2 with <| call_outcomes := outcomes; call_trace := trace |>)
Proof
  rw[source_band_inputs_def, source_agrees_outside_band_def,
     source_state_component_equality] >> fs[]
QED

Theorem source_band_inputs_call_return[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_inputs
    (st1 with <| return_data := data; call_outcomes := outcomes; call_trace := trace |>)
    (st2 with <| return_data := data; call_outcomes := outcomes; call_trace := trace |>)
Proof
  rw[source_band_inputs_def, source_agrees_outside_band_def,
     source_state_component_equality] >> fs[]
QED

Theorem define_binding_band[local,simp]:
  (define_binding x ty v st).band = st.band
Proof
  simp[define_binding_def]
QED

Theorem call_transfer_band_results[local,simp]:
  source_band_inputs st1 st2 ⇒ source_band_results st1
    (call_transfer revert_on_failure x ty target value st1 gas)
    (call_transfer revert_on_failure x ty target value st2 gas)
Proof
  strip_tac >> band_related_tac source_band_results_related >> simp[] >>
  rpt gen_tac >> strip_tac >> simp[call_transfer_def, LET_THM] >> band_fields_tac >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM]) >>
  simp[source_band_results_normal] >>
  gvs[source_band_inputs_def, source_agrees_outside_band_def,
      define_binding_def, source_state_component_equality]
QED

Theorem self_destruct_stmt_band_results[local,simp]:
  source_band_inputs st1 st2 ⇒ source_band_results st1
    (self_destruct_stmt target st1 gas) (self_destruct_stmt target st2 gas)
Proof
  strip_tac >> band_related_tac source_band_results_related >> simp[] >>
  rpt gen_tac >> strip_tac >> simp[self_destruct_stmt_def, LET_THM] >> band_fields_tac >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM]) >>
  simp[pairTheory.UNCURRY]
QED

Theorem source_band_inputs_scopes[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_inputs (st1 with scopes := v) (st2 with scopes := v)
Proof
  rw[source_band_inputs_def, source_agrees_outside_band_def, source_state_component_equality] >>
  simp[]
QED

Theorem write_target_value_band_effect[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_effect st1
    (case write_target_value env t v st1 of NONE => (F, st1) | SOME s => (T, s))
    (case write_target_value env t v st2 of NONE => (F, st2) | SOME s => (T, s))
Proof
  strip_tac >> band_related_tac source_band_effect_related >> simp[] >>
  rpt gen_tac >> strip_tac >> simp[write_target_value_def] >> band_fields_tac >>
  Cases_on ‘FLOOKUP s2.targets (ast_key t)’ >> simp[] >>
  Cases_on ‘x’ >> simp[]
  >- (BasicProvers.CASE_TAC >> simp[source_band_effect_def, source_band_pair_def]) >>
  rename1 ‘SOME (ValueTarget ref)’ >> Cases_on ‘ref’ >> simp[write_memory_word_def, LET_THM] >>
  rpt (BasicProvers.CASE_TAC >> gvs[write_memory_word_def, LET_THM]) >>
  rpt (IF_CASES_TAC >> gvs[write_memory_word_def, LET_THM]) >>
  simp[source_band_effect_def, source_band_pair_def]
QED

Theorem push_storage_array_band_results[local,simp]:
  source_band_inputs st1 st2 ⇒ source_band_results st1
    (push_storage_array clear_tail env x ty a st1 gas)
    (push_storage_array clear_tail env x ty a st2 gas)
Proof
  strip_tac >> band_related_tac source_band_results_related >> simp[] >>
  rpt gen_tac >> strip_tac >> simp[push_storage_array_def, LET_THM] >> band_fields_tac >>
  Cases_on ‘eval_atom s2.scopes a’ >> simp[] >>
  rename1 ‘eval_atom _ _ = SOME v’ >> Cases_on ‘v’ >> simp[] >>
  rename1 ‘SOME (ReferenceValue ref)’ >> Cases_on ‘ref’ >> simp[] >>
  rename1 ‘StorageReference loc _ _ offset element _’ >> Cases_on ‘loc’ >> simp[] >>
  Cases_on ‘offset’ >> simp[] >> Cases_on ‘element’ >> simp[] >>
  rpt ((BasicProvers.TOP_CASE_TAC ORELSE IF_CASES_TAC) >> gvs[LET_THM]) >>
  simp[pairTheory.UNCURRY]
QED

Theorem pop_storage_array_band_results[local,simp]:
  source_band_inputs st1 st2 ⇒ source_band_results st1
    (pop_storage_array n env x ty a st1 gas) (pop_storage_array n env x ty a st2 gas)
Proof
  strip_tac >> band_related_tac source_band_results_related >> simp[] >>
  rpt gen_tac >> strip_tac >> simp[pop_storage_array_def, LET_THM] >> band_fields_tac >>
  Cases_on ‘eval_atom s2.scopes a’ >> simp[] >>
  rename1 ‘eval_atom _ _ = SOME v’ >> Cases_on ‘v’ >> simp[] >>
  rename1 ‘SOME (ReferenceValue ref)’ >> Cases_on ‘ref’ >> simp[] >>
  rename1 ‘StorageReference loc _ _ offset element _’ >> Cases_on ‘loc’ >> simp[] >>
  Cases_on ‘offset’ >> simp[] >> Cases_on ‘element’ >> simp[] >>
  rpt ((BasicProvers.TOP_CASE_TAC ORELSE IF_CASES_TAC) >> gvs[LET_THM]) >>
  simp[pairTheory.UNCURRY]
QED

Theorem try_decode_error_band_value[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1 (try_decode_error kind write_selector data st1)
    (try_decode_error kind write_selector data st2)
Proof
  strip_tac >>
  qabbrev_tac ‘start1 = if write_selector ∧ 3 < LENGTH data then memory_write 0 (TAKE 4 data) st1 else st1’ >>
  qabbrev_tac ‘start2 = if write_selector ∧ 3 < LENGTH data then memory_write 0 (TAKE 4 data) st2 else st2’ >>
  ‘source_band_inputs start1 start2 ∧ start1.band.base = st1.band.base ∧
   (st1.band.violated ⇒ start1.band.violated)’ by
      (unabbrev_all_tac >> IF_CASES_TAC >> simp[]) >>
  ‘¬st1.band.violated ⇒ 96 ≤ start1.band.base ∧ source_agrees_outside_band start1 start2’ by
    (strip_tac >> simp[Abbr ‘start1’, Abbr ‘start2’] >> IF_CASES_TAC >>
     fs[source_band_inputs_def, memory_write_agrees_outside_band]) >>
  ‘¬st1.band.violated ⇒ FST (memory_load 64 start1) = FST (memory_load 64 start2) ∧
     source_agrees_outside_band (SND (memory_load 64 start1)) (SND (memory_load 64 start2))’ by
    metis_tac[memory_load_free_pointer_agrees] >>
  Cases_on ‘kind’ >>
  PURE_REWRITE_TAC [try_decode_error_def, LET_THM, pairTheory.UNCURRY] >>
  qpat_x_assum ‘Abbrev (start1 = _)’ (fn th => PURE_REWRITE_TAC [SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_x_assum ‘Abbrev (start2 = _)’ (fn th => PURE_REWRITE_TAC [SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  simp[]
  >- (Cases_on ‘st1.band.violated’
      >- (simp[finalize_allocation_def, LET_THM] >>
          rpt (IF_CASES_TAC >> simp[source_band_value_def]) >>
          gvs[memory_store_band_base, band_fail_supported] >>
          metis_tac[]) >>
      fs[] >>
      qpat_x_assum ‘source_agrees_outside_band start1 start2’
        (fn th => assume_tac th >> strip_assume_tac (MATCH_MP source_agrees_outside_band_fields th)) >>
      simp[finalize_allocation_def, LET_THM] >>
      rpt (IF_CASES_TAC >> simp[source_band_value_def]) >>
      gvs[memory_store_band_base, band_fail_supported, band_fail_def, memory_store_def, memory_write_agrees_outside_band] >>
      metis_tac[source_agrees_outside_band_fields])
  >- (rpt (IF_CASES_TAC >> simp[source_band_value_def, source_band_inputs_def, memory_write_agrees_outside_band]) >> metis_tac[memory_write_agrees_outside_band]) >>
  simp[]
QED

Theorem write_target_value_band_results[local]:
  source_band_inputs st1 st2 ⇒ source_band_results st1
    (case write_target_value env t v st1 of NONE => abrupt_result c st1 gas
      | SOME s => normal_result s gas)
    (case write_target_value env t v st2 of NONE => abrupt_result c st2 gas
      | SOME s => normal_result s gas)
Proof
  strip_tac >>
  ‘source_band_effect st1
    (case write_target_value env t v st1 of NONE => (F, st1) | SOME s => (T, s))
    (case write_target_value env t v st2 of NONE => (F, st2) | SOME s => (T, s))’ by simp[] >>
  Cases_on ‘write_target_value env t v st1’ >>
  Cases_on ‘write_target_value env t v st2’ >>
  gvs[source_band_effect_def, source_band_pair_def] >>
  TRY (match_mp_tac source_band_results_abrupt >> simp[] >> NO_TAC) >>
  TRY (match_mp_tac source_band_results_normal >> simp[] >> NO_TAC) >>
  gvs[source_band_results_def, source_band_inputs_def] >>
  metis_tac[abrupt_result_clear]
QED

Theorem reset_default_band_results[local]:
  source_band_inputs st1 st2 ⇒ source_band_results st1
    (case default_scalar env ty of
       SOME v =>
         (case write_target_value env t (ScalarValue v) st1 of
            SOME out => normal_result out gas
          | NONE => abrupt_result
             (if static_storage_write env t (ScalarValue v) st2 then AbortCompletion
              else InvalidCompletion "bad reset target") st1 gas)
     | NONE => abrupt_result (InvalidCompletion "bad reset type") st1 gas)
    (case default_scalar env ty of
       SOME v =>
         (case write_target_value env t (ScalarValue v) st2 of
            SOME out => normal_result out gas
          | NONE => abrupt_result
             (if static_storage_write env t (ScalarValue v) st2 then AbortCompletion
              else InvalidCompletion "bad reset target") st2 gas)
     | NONE => abrupt_result (InvalidCompletion "bad reset type") st2 gas)
Proof
  Cases_on ‘default_scalar env ty’ >>
  simp[write_target_value_band_results]
QED

Theorem reset_target_band_results[local,simp]:
  source_band_inputs st1 st2 ⇒ source_band_results st1
    (reset_target n env t ty st1 gas) (reset_target n env t ty st2 gas)
Proof
  strip_tac >> band_related_tac source_band_results_related >> simp[] >>
  rpt gen_tac >> strip_tac >> simp[reset_target_def, LET_THM] >> band_fields_tac >>
  ‘∀v. static_storage_write env t v s1 = static_storage_write env t v s2’ by
    simp[static_storage_write_def] >>
  Cases_on ‘FLOOKUP s2.targets (ast_key t)’ >> simp[reset_default_band_results] >>
  Cases_on ‘x’ >> simp[reset_default_band_results] >>
  rename1 ‘SOME (ValueTarget ref)’ >> Cases_on ‘ref’ >> simp[reset_default_band_results] >>
  rename1 ‘StorageReference loc _ _ _ _ _’ >> Cases_on ‘loc’ >> gvs[reset_default_band_results] >>
  BasicProvers.TOP_CASE_TAC >> simp[]
  >- (rename1 ‘clear_storage_value_checked _ _ _ _ _ _ _ _ = INL payload’ >>
      PairCases_on ‘payload’ >> simp[]) >>
  rename1 ‘clear_storage_value_checked _ _ _ _ _ _ _ _ = INR failure’ >>
  PairCases_on ‘failure’ >> simp[]
QED

Definition source_band_outcome_def:
  source_band_outcome st l r ⇔
    (case FST l of INL _ => T | INR c => supported_completion c) ⇒
    source_band_effect st l r
End

Theorem source_band_value_outcome[local]:
  source_band_inputs st1 st2 ∧ source_band_value st1 l r ⇒
  source_band_outcome st1
    (materialized_pair (case l of INL p => INL p | INR c => INR (c, st1)))
    (materialized_pair (case r of INL p => INL p | INR c => INR (c, st2)))
Proof
  Cases_on ‘l’ >> Cases_on ‘r’ >>
  gvs[source_band_value_def, source_band_outcome_def, source_band_inputs_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[materialized_pair_def]) >>
  gvs[materialized_pair_def, source_band_effect_def, source_band_pair_def, source_band_inputs_def] >> metis_tac[source_band_pair_dirty]
QED

Theorem source_band_outcome_related[local]:
  ∀(opn : source_state -> ('a + source_completion) # source_state) st1 st2.
    source_band_inputs st1 st2 ∧
    (∀s1 s2. source_agrees_outside_band s1 s2 ∧ source_band_inputs s1 s2 ⇒
               source_band_outcome s1 (opn s1) (opn s2)) ⇒
    source_band_outcome st1 (opn st1) (opn st2)
Proof
  rpt strip_tac >> Cases_on ‘st1.band.violated’
  >- (first_x_assum (qspecl_then [‘st1’, ‘st1’] mp_tac) >>
      simp[source_agrees_outside_band_def, memory_agrees_outside_band_def] >>
      Cases_on ‘opn st1’ >> simp[source_band_outcome_def, source_band_effect_def]) >>
  first_x_assum match_mp_tac >> fs[source_band_inputs_def]
QED

Theorem copy_calldata_to_memory_band_value[local]:
  source_band_inputs st1 st2 ⇒
  source_band_value st1
    (case copy_calldata_array env st1.frame.call_data ty data n (FST (memory_load 64 st1)) st1.band of
       INL v => materialize_value env ty v st1 | INR c => INR c)
    (case copy_calldata_array env st2.frame.call_data ty data n (FST (memory_load 64 st2)) st2.band of
       INL v => materialize_value env ty v st2 | INR c => INR c)
Proof
  strip_tac >> Cases_on ‘st1.band.violated’
  >- (Cases_on ‘copy_calldata_array env st1.frame.call_data ty data n (FST (memory_load 64 st1)) st1.band’ >>
      simp[source_band_value_def] >>
      ‘source_band_inputs st1 st1’ by simp[] >>
      qpat_x_assum ‘source_band_inputs st1 st1’ (mp_tac o MATCH_MP
        (Q.SPECL [‘env’, ‘ty’, ‘x’, ‘st1’, ‘st1’] (CONJUNCT1 materialize_value_band))) >>
      Cases_on ‘materialize_value env ty x st1’ >>
      simp[source_band_value_def] >>
      BasicProvers.TOP_CASE_TAC >> simp[]) >>
  ‘source_agrees_outside_band st1 st2 ∧ 96 ≤ st1.band.base’ by fs[source_band_inputs_def] >>
  ‘FST (memory_load 64 st1) = FST (memory_load 64 st2)’ by
    metis_tac[memory_load_free_pointer_agrees] >>
  band_fields_tac >>
  BasicProvers.CASE_TAC >> simp[materialize_value_band]
QED

Theorem materialized_value_case[local]:
  (case q of INL v => (case f v of INL r => INL r | INR c => INR (c, st))
           | INR c => INR (c, st)) =
  (case (case q of INL v => f v | INR c => INR c) of
     INL r => INL r | INR c => INR (c, st))
Proof
  Cases_on ‘q’ >> simp[]
QED

Theorem copy_to_memory_band_outcome[local,simp]:
  source_band_inputs st1 st2 ⇒ source_band_outcome st1
    (materialized_pair (copy_to_memory env fuel v st1))
    (materialized_pair (copy_to_memory env fuel v st2))
Proof
  strip_tac >> band_related_tac source_band_outcome_related >> simp[] >>
  rpt gen_tac >> strip_tac >> simp[copy_to_memory_def] >> band_fields_tac >>
  Cases_on ‘v’ >> simp[source_band_outcome_def] >>
  Cases_on ‘r’ >> simp[source_band_outcome_def]
  >~ [‘copy_calldata_array env _ _ _ _ _ _’] >-
    (Ho_Rewrite.PURE_REWRITE_TAC [materialized_value_case] >>
     match_mp_tac (REWRITE_RULE [source_band_outcome_def] source_band_value_outcome) >>
     rename1 ‘copy_calldata_array env _ elem src limit _ _’ >>
     qpat_x_assum ‘source_band_inputs s1 s2’ (fn th => assume_tac th >>
       mp_tac (MATCH_MP (Q.INST [‘ty’ |-> ‘elem : sol_type’, ‘data’ |-> ‘src : num’,
          ‘n’ |-> ‘limit : num’] copy_calldata_to_memory_band_value) th)) >> simp[]) >>
  rename1 ‘case loc of PersistentStorage => _ | TransientStorage => _’ >>
  Cases_on ‘loc’ >> simp[source_band_outcome_def] >>
  rename1 ‘case offset of 0 => _ | SUC _ => _’ >>
  Cases_on ‘offset’ >> simp[source_band_outcome_def, materialize_storage_band_effect]
QED

Theorem write_call_data_band[local,simp]:
  (write_call_data p prefix data st).band.base = st.band.base ∧
  (st.band.violated ⇒ (write_call_data p prefix data st).band.violated)
Proof
  simp[write_call_data_def] >> IF_CASES_TAC >> simp[]
QED

Theorem write_call_data_band_inputs[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_inputs (write_call_data p prefix data st1) (write_call_data p prefix data st2)
Proof
  simp[write_call_data_def] >> strip_tac >> IF_CASES_TAC >> simp[]
QED

Theorem apply_writes_band[local,simp]:
  ∀ws st. (apply_writes p ws st).band.base = st.band.base ∧
          (st.band.violated ⇒ (apply_writes p ws st).band.violated)
Proof
  Induct >> simp[apply_writes_def] >> gen_tac >> PairCases_on ‘h’ >>
  simp[apply_writes_def]
QED

Theorem apply_writes_band_inputs[local,simp]:
  ∀ws st1 st2. source_band_inputs st1 st2 ⇒
    source_band_inputs (apply_writes p ws st1) (apply_writes p ws st2)
Proof
  Induct >> simp[apply_writes_def] >> gen_tac >> PairCases_on ‘h’ >> simp[apply_writes_def]
QED

Theorem finalize_encoding_band_results[local]:
  source_band_inputs st1 st2 ∧ source_band_inputs s1 s2 ∧
  (st1.band.violated ⇒ s1.band.violated) ⇒ source_band_results st1
    (case finalize_allocation p bytes s1 of INR c => abrupt_result (band_fail s1 c) st1 gas
       | INL st => normal_result (define_binding x ty v st) gas)
    (case finalize_allocation p bytes s2 of INR c => abrupt_result (band_fail s2 c) st2 gas
       | INL st => normal_result (define_binding x ty v st) gas)
Proof
  strip_tac >> simp[finalize_allocation_def, LET_THM] >> IF_CASES_TAC >> simp[]
  >- (Cases_on ‘s1.band.violated’ >> simp[band_fail_def, supported_completion_def] >>
      ‘s1.band = s2.band’ by metis_tac[source_band_inputs_def, source_agrees_outside_band_fields] >>
      gvs[]) >>
  simp[GSYM DISJ_IMP_THM]
QED

Theorem allocate_encoding_band_results[local,simp]:
  source_band_inputs st1 st2 ⇒ source_band_results st1
    (allocate_encoding x ty prefix bs spill entry1 st1 gas)
    (allocate_encoding x ty prefix bs spill entry2 st2 gas)
Proof
  strip_tac >> simp[allocate_encoding_def, LET_THM, pairTheory.UNCURRY] >>
  IF_CASES_TAC >> simp[supported_completion_def] >>
  Cases_on ‘st1.band.violated’
  >- (simp[finalize_allocation_def, LET_THM] >>
      rpt (IF_CASES_TAC >> simp[source_band_results_def, band_fail_supported,
        band_fail_def, supported_completion_def])) >>
  ‘FST (memory_load 64 st1) = FST (memory_load 64 st2)’ by
    metis_tac[source_band_inputs_def, memory_load_free_pointer_agrees] >>
  simp[] >>
  match_mp_tac finalize_encoding_band_results >> simp[memory_load_def, memory_read_def]
QED

Theorem source_band_results_bind_encoded[local]:
  ∀(k k' : (('a + source_completion # 'b)) -> source_state -> source_result) l r st.
    source_band_encoded st l r ∧
    (∀c ws s. l = (INR (c, ws), s) ⇒ ¬supported_completion c ⇒
              ¬supported_completion (k (INR (c, ws)) s).completion) ∧
    (∀v s1 s2. l = (v, s1) ∧ source_band_inputs s1 s2 ⇒
                source_band_results s1 (k v s1) (k' v s2)) ⇒
    source_band_results st ((λ(v, s). k v s) l) ((λ(v, s). k' v s) r)
Proof
  rpt gen_tac >> PairCases_on ‘l’ >> PairCases_on ‘r’ >>
  simp_tac bool_ss [source_band_encoded_def, source_band_effect_def, source_band_pair_def,
    source_band_results_def, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
  strip_tac >> Cases_on ‘l0’ >> fs[]
  >- metis_tac[source_inputs_same] >>
  PairCases_on ‘y’ >> gvs[] >> metis_tac[source_inputs_same]
QED

Theorem encoded_runtime_values_abi_outcome:
  encoded_runtime_values env st tys vs = (INR (c, ws), out) ⇒ abi_completion c
Proof
  simp[encoded_runtime_values_def, LET_THM, pairTheory.UNCURRY, encoder_state_def] >>
  rpt (BasicProvers.CASE_TAC >> gvs[abi_completion_def, supported_completion_def]) >>
  rpt strip_tac >> gvs[] >>
  Cases_on ‘runtime_abi_values env 0 out tys vs’ >>
  rename1 ‘runtime_abi_values env 0 out tys vs = (_, rest)’ >> PairCases_on ‘rest’ >>
  gvs[] >> drule runtime_abi_values_outcome >> simp[abi_completion_def]
QED

Theorem packed_encoding_abi_outcome:
  packed_encoding env st tys vs = (INR (c, ws), out) ⇒ abi_completion c
Proof
  simp[packed_encoding_def, LET_THM, pairTheory.UNCURRY, encoder_state_def] >>
  rpt (BasicProvers.CASE_TAC >> gvs[abi_completion_def, supported_completion_def]) >>
  rpt strip_tac >> gvs[] >>
  Cases_on ‘packed_values env 0 out tys vs’ >>
  rename1 ‘packed_values env 0 out tys vs = (_, rest)’ >> PairCases_on ‘rest’ >>
  gvs[] >> drule packed_values_outcome >> simp[abi_completion_def]
QED

Theorem apply_writes_at_free_pointer_band_results[local]:
  source_band_inputs st1 st2 ⇒
  source_band_results st1
    (abrupt_result c (apply_writes (FST (memory_load 64 st1) + off) ws st1) gas)
    (abrupt_result c (apply_writes (FST (memory_load 64 st2) + off) ws st2) gas)
Proof
  strip_tac >> Cases_on ‘st1.band.violated’
  >- simp[source_band_results_def] >>
  ‘FST (memory_load 64 st1) = FST (memory_load 64 st2)’ by
    metis_tac[source_band_inputs_def, memory_load_free_pointer_agrees] >>
  simp[]
QED

val band_encoded_result_tac =
  simp_tac bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM] >>
  ho_match_mp_tac (SIMP_RULE bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM]
    source_band_results_bind_encoded) >>
  simp[]

Theorem abi_encode_packed_band_results[local,simp]:
  source_band_inputs st1 st2 ⇒ source_band_results st1
    (abi_encode_packed env x ty tys args st1 gas)
    (abi_encode_packed env x ty tys args st2 gas)
Proof
  strip_tac >> band_related_tac source_band_results_related >> simp[] >>
  rpt gen_tac >> strip_tac >> simp[abi_encode_packed_def] >> band_fields_tac >>
  Cases_on ‘eval_atoms s2.scopes args’ >> simp[] >>
  band_encoded_result_tac >>
  rpt gen_tac >> strip_tac >>
  Cases_on ‘v’ >>
  simp[pairTheory.UNCURRY, apply_writes_at_free_pointer_band_results]
QED

Theorem copy_to_memory_band_results[local]:
  source_band_inputs st1 st2 ⇒ source_band_results st1
    (case copy_to_memory env fuel v st1 of INL (v', st) =>
       normal_result (define_binding x ty v' st) gas | INR (c, st) => abrupt_result c st gas)
    (case copy_to_memory env fuel v st2 of INL (v', st) =>
       normal_result (define_binding x ty v' st) gas | INR (c, st) => abrupt_result c st gas)
Proof
  strip_tac >>
  qpat_x_assum ‘source_band_inputs st1 st2’ (fn th => assume_tac th >>
    mp_tac (MATCH_MP (Q.INST [‘v’ |-> ‘v : runtime_value’, ‘fuel’ |-> ‘fuel : num’]
      copy_to_memory_band_outcome) th)) >>
  PURE_REWRITE_TAC [source_band_outcome_def] >>
  Cases_on ‘copy_to_memory env fuel v st1’ >> Cases_on ‘copy_to_memory env fuel v st2’ >>
  simp[materialized_pair_def] >>
  rpt (BasicProvers.CASE_TAC >> simp[materialized_pair_def]) >>
  simp[source_band_effect_def, source_band_pair_def, source_band_results_def,
    source_band_inputs_def, supported_completion_def] >>
  metis_tac[abrupt_result_clear, source_abrupt_results_agree, source_normal_results_agree, define_binding_outside_band]
QED

Theorem abi_completion_cases[local,simp]:
  abi_completion (PanicCompletion n) ∧ abi_completion (RevertCompletion data) ∧
  abi_completion (InvalidCompletion msg) ∧ abi_completion FuelExhausted ∧
  (abi_completion (band_fail st c) ⇔ st.band.violated ∨ abi_completion c)
Proof
  simp[abi_completion_def, supported_completion_def, abi_read_failure_def, band_fail_def] >>
  IF_CASES_TAC >> simp[abi_read_failure_def, supported_completion_def]
QED

Theorem finalize_failure_abi_completion[local]:
  finalize_allocation p n st = INR c ⇒ abi_completion c
Proof
  simp[finalize_allocation_def, LET_THM] >> IF_CASES_TAC >> simp[]
QED

Theorem allocate_failure_abi_completion[local]:
  allocate_memory n st = INR c ⇒ abi_completion c
Proof
  simp[allocate_memory_def, LET_THM, pairTheory.UNCURRY] >>
  BasicProvers.CASE_TAC >> simp[] >> metis_tac[finalize_failure_abi_completion]
QED

Theorem byte_allocation_failure_abi_completion[local]:
  allocate_byte_array n st = INR c ⇒ abi_completion c
Proof
  simp[allocate_byte_array_def] >> IF_CASES_TAC >> simp[] >>
  BasicProvers.CASE_TAC >> simp[]
  >- (PairCases_on ‘x’ >> simp[]) >>
  metis_tac[allocate_failure_abi_completion]
QED

Theorem allocation_failure_abi_completion[local]:
  (finalize_allocation p n st = INR c ⇒ abi_completion c) ∧
  (allocate_memory n st = INR c ⇒ abi_completion c) ∧
  (allocate_byte_array n st = INR c ⇒ abi_completion c) ∧
  (new_byte_array bs st = INR c ⇒ abi_completion c) ∧
  (write_memory_word env ty p v st = INR c ⇒ abi_completion c)
Proof
  rpt conj_tac
  >- ACCEPT_TAC finalize_failure_abi_completion
  >- ACCEPT_TAC allocate_failure_abi_completion
  >- ACCEPT_TAC byte_allocation_failure_abi_completion
  >- (simp[new_byte_array_def] >> BasicProvers.CASE_TAC >> simp[]
      >- (PairCases_on ‘x’ >> simp[]) >>
      metis_tac[byte_allocation_failure_abi_completion]) >>
  simp[write_memory_word_def] >> BasicProvers.CASE_TAC >> simp[]
QED

Theorem materialize_storage_abi_completion[local]:
  (∀env fuel accounts addr slot ty st c out.
     materialize_storage env fuel accounts addr slot ty st = INR (c, out) ⇒ abi_completion c) ∧
  (∀env fuel accounts addr data element i n q st c out.
     materialize_storage_elements env fuel accounts addr data element i n q st = INR (c, out) ⇒ abi_completion c) ∧
  (∀env fuel accounts addr slot layout fields q st c out.
     materialize_storage_fields env fuel accounts addr slot layout fields q st = INR (c, out) ⇒ abi_completion c)
Proof
  ho_match_mp_tac materialize_storage_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> once_rewrite_tac[materialize_storage_def] >>
  simp[LET_THM, pairTheory.UNCURRY, storage_byte_length_abi_failure]
  >- (IF_CASES_TAC >> simp[]
      >- (rpt (BasicProvers.CASE_TAC >> gvs[LET_THM, pairTheory.UNCURRY]) >>
          rpt strip_tac >> gvs[] >> metis_tac[allocation_failure_abi_completion,
            storage_byte_length_abi_failure]) >>
      Cases_on ‘ty’ >> simp[]
      >~ [‘storage_array_data accounts addr slot (ArrayT elem len)’] >-
        (rename1 ‘storage_array_data accounts addr slot (ArrayT elem len)’ >>
         Cases_on ‘is_stored_scalar_type elem’ >> gvs[] >>
         rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM, pairTheory.UNCURRY]) >>
         rpt strip_tac >> gvs[] >> metis_tac[allocation_failure_abi_completion]) >>
      rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM, pairTheory.UNCURRY]) >>
      rpt strip_tac >> gvs[] >> metis_tac[allocation_failure_abi_completion]) >>
  rpt (BasicProvers.CASE_TAC >> gvs[LET_THM, pairTheory.UNCURRY]) >>
  rpt strip_tac >> gvs[]
  >~ [‘materialize_storage_fields _ _ _ _ _ _ [] _ _ = INR _’] >- gvs[materialize_storage_def] >>
  metis_tac[el 5 (CONJUNCTS allocation_failure_abi_completion)]
QED

Theorem materialize_value_abi_completion[local]:
  (∀env ty v st c. materialize_value env ty v st = INR c ⇒ abi_completion c) ∧
  (∀env tys vs p st c. materialize_words env tys vs p st = INR c ⇒ abi_completion c)
Proof
  ho_match_mp_tac materialize_value_ind >> rpt conj_tac >>
  rpt (FIRST [gen_tac, disch_then strip_assume_tac]) >>
  pop_assum mp_tac >> simp[Once materialize_value_def, LET_THM]
  >- (Cases_on ‘ty’ >> Cases_on ‘v’ >> simp[LET_THM] >>
      rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM]) >>
      rpt strip_tac >> gvs[] >> metis_tac[allocation_failure_abi_completion]) >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM]) >>
  rpt strip_tac >> gvs[] >> metis_tac[allocation_failure_abi_completion]
QED

Theorem decode_scalar_abi_completion[local]:
  (if invalid then INR (RevertCompletion []) else
     case scalar of SOME (ScalarValue v) =>
       if reject v then INR (RevertCompletion []) else INL (ScalarValue v, free, reach)
     | _ => INR (InvalidCompletion msg)) = INR c ⇒ abi_completion c
Proof
  IF_CASES_TAC >> simp[abi_completion_def, supported_completion_def, abi_read_failure_def] >>
  Cases_on ‘scalar’
  >- (simp[optionTheory.option_case_def] >> strip_tac >> gvs[supported_completion_def]) >>
  Cases_on ‘x’ >> simp[optionTheory.option_case_def] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  strip_tac >> gvs[supported_completion_def]
QED

Theorem decode_memory_abi_completion[local]:
  (∀env fuel ty bs total bound pos free band k c.
    decode_memory_value env fuel ty bs total bound pos free band k = INR c ⇒ abi_completion c) ∧
  (∀env fuel ty bs total bound data i n free band k c.
    decode_memory_elements env fuel ty bs total bound data i n free band k = INR c ⇒ abi_completion c) ∧
  (∀env fuel tys bs total bound base src free band k c.
    decode_memory_fields env fuel tys bs total bound base src free band k = INR c ⇒ abi_completion c) ∧
  (∀env fuel ty bs total bound base src free band k c.
    decode_memory_part env fuel ty bs total bound base src free band k = INR c ⇒ abi_completion c)
Proof
  ho_match_mp_tac decode_memory_value_ind >> rpt conj_tac >>
  rpt (FIRST [gen_tac, disch_then strip_assume_tac]) >>
  pop_assum mp_tac >> simp[Once decode_memory_value_def, LET_THM]
  >- (Cases_on ‘ty’ >>
      simp_tac std_ss [LET_THM, solidityCoreWfTheory.byte_sequence_type_def,
        TypeBase.case_def_of (Type ‘:sol_type’), decode_scalar_abi_completion,
        TypeBase.distinct_of (Type ‘:sol_type’), combinTheory.K_THM] >>
      Ho_Rewrite.PURE_REWRITE_TAC [decode_scalar_abi_completion,
        (SIMP_RULE bool_ss [] (BETA_RULE (Q.INST [‘reject’ |-> ‘λ(v : scalar). F’]
          decode_scalar_abi_completion)))] >>
      rpt (BasicProvers.TOP_CASE_TAC >> asm_simp_tac std_ss [LET_THM, sumTheory.sum_case_def,
        sumTheory.sum_distinct, sumTheory.INR_11, abi_completion_cases]) >>
      rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> simp_tac std_ss [abi_completion_cases] >> gvs[solidityCoreWfTheory.byte_sequence_type_def] >> metis_tac[]) >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM]) >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem copy_calldata_array_abi_completion[local]:
  copy_calldata_array env cd ty data len p (region : source_band) = INR c ⇒ abi_completion c
Proof
  simp[copy_calldata_array_def, LET_THM] >> IF_CASES_TAC >> simp[]
  >- (rpt (IF_CASES_TAC >> simp[]) >> rw[abi_completion_cases]) >>
  Cases_on ‘ty’ >> simp[] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM]) >>
  rw[] >> metis_tac[decode_memory_abi_completion, abi_completion_cases]
QED

Theorem copy_to_memory_abi_completion[local]:
  copy_to_memory env fuel v st = INR (c, out) ⇒ abi_completion c
Proof
  Cases_on ‘v’ >> simp[copy_to_memory_def] >>
  Cases_on ‘r’ >> simp[]
  >~ [‘copy_calldata_array env _ _ _ _ _ _’] >-
    (rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
     rw[] >> metis_tac[copy_calldata_array_abi_completion, materialize_value_abi_completion]) >>
  rename1 ‘case loc of PersistentStorage => _ | TransientStorage => _’ >>
  Cases_on ‘loc’ >> simp[] >>
  rename1 ‘case off of 0 => _ | SUC _ => _’ >>
  Cases_on ‘off’ >> simp[] >>
  metis_tac[materialize_storage_abi_completion]
QED

Theorem source_band_outcome_bind_effect[local]:
  ∀(k k' : 'a -> source_state -> ('b + source_completion) # source_state) l r st.
    source_band_effect st l r ∧
    (∀v s1 s2. l = (v, s1) ∧ source_band_inputs s1 s2 ⇒
               source_band_outcome s1 (k v s1) (k' v s2)) ⇒
    source_band_outcome st ((λ(v, s). k v s) l) ((λ(v, s). k' v s) r)
Proof
  rpt gen_tac >> PairCases_on ‘l’ >> PairCases_on ‘r’ >>
  simp_tac bool_ss [source_band_outcome_def, source_band_effect_def, source_band_pair_def,
    pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
  strip_tac >> Cases_on ‘l1.band.violated’
  >- (first_x_assum (qspecl_then [‘l0’, ‘l1’, ‘l1’] mp_tac) >>
      simp[source_band_effect_def, source_band_pair_def, source_band_inputs_def] >>
      Cases_on ‘k l0 l1’ >> simp[]) >>
  first_x_assum (qspecl_then [‘l0’, ‘l1’, ‘r1’] mp_tac) >>
  gvs[source_band_effect_def]
QED

Theorem source_band_outcome_bind[local]:
  ∀(k k' : ('a + source_completion) -> source_state -> ('b + source_completion) # source_state) l r st.
    source_band_outcome st l r ∧
    (∀c s. l = (INR c, s) ⇒ ¬supported_completion c ⇒ FST (k (INR c) s) = INR c) ∧
    (∀v s1 s2. l = (v, s1) ∧ source_band_inputs s1 s2 ⇒
               source_band_outcome s1 (k v s1) (k' v s2)) ⇒
    source_band_outcome st ((λ(v, s). k v s) l) ((λ(v, s). k' v s) r)
Proof
  rpt gen_tac >> strip_tac >>
  reverse (Cases_on ‘case FST l of INL _ => T | INR c => supported_completion c’)
  >- (PairCases_on ‘l’ >> Cases_on ‘l0’ >> gvs[] >>
      simp[source_band_outcome_def]) >>
  match_mp_tac source_band_outcome_bind_effect >> gvs[source_band_outcome_def]
QED

Theorem finalize_signature_band_outcome[local]:
  source_band_inputs st1 st2 ⇒
  source_band_outcome st1
    (case finalize_allocation p 0 st1 of INL st => (INL prefix, st)
     | INR c => (INR c, if abi_read_failure c then st1 else entry1))
    (case finalize_allocation p 0 st2 of INL st => (INL prefix, st)
     | INR c => (INR c, if abi_read_failure c then st2 else entry2))
Proof
  strip_tac >> simp[finalize_allocation_def, LET_THM] >> IF_CASES_TAC >>
  simp[abi_read_failure_def, source_band_outcome_def, source_band_effect_def, source_band_pair_def]
QED

Theorem signature_memory_band_outcome[local]:
  source_band_inputs st1 st2 ⇒
  source_band_outcome st1
    ((λ(bs, st). case finalize_allocation p 0 st of
         INL st' => (INL (TAKE 4 (Keccak_256_w64 bs)), st')
       | INR c => (INR c, if abi_read_failure c then st else entry1)) (memory_bytes q st1))
    ((λ(bs, st). case finalize_allocation p 0 st of
         INL st' => (INL (TAKE 4 (Keccak_256_w64 bs)), st')
       | INR c => (INR c, if abi_read_failure c then st else entry2)) (memory_bytes q st2))
Proof
  strip_tac >> ho_match_mp_tac source_band_outcome_bind_effect >>
  simp[finalize_signature_band_outcome]
QED

Theorem materialized_pair_cases[local]:
  materialized_pair (case res of INL (v, s) => success v s | INR (c, s) => failure c s) =
  (λ(tag, s). case tag of INL v => materialized_pair (success v s)
                | INR c => materialized_pair (failure c s)) (materialized_pair res)
Proof
  Cases_on ‘res’ >| [PairCases_on ‘x’, PairCases_on ‘y’] >> simp[]
QED

Theorem materialized_pair_case_inr[local]:
  materialized_pair r = (INR c, st) ⇔ r = INR (c, st)
Proof
  Cases_on ‘r’ >| [PairCases_on ‘x’, PairCases_on ‘y’] >> simp[]
QED

Theorem materialized_pair_finalize_signature[local]:
  materialized_pair (case finalize_allocation p 0 st of INL st' => INL (prefix, st')
    | INR c => INR (c, if abi_read_failure c then st else entry)) =
  (case finalize_allocation p 0 st of INL st' => (INL prefix, st')
    | INR c => (INR c, if abi_read_failure c then st else entry))
Proof
  BasicProvers.TOP_CASE_TAC >> simp[]
QED

Theorem signature_selector_band_outcome[local,simp]:
  source_band_inputs st1 st2 ⇒ source_band_outcome st1
    (materialized_pair (signature_selector env r st1))
    (materialized_pair (signature_selector env r st2))
Proof
  strip_tac >>
  simp[signature_selector_def, LET_THM, materialized_pair_apply] >>
  ho_match_mp_tac source_band_outcome_bind_effect >> simp[] >>
  rpt gen_tac >> strip_tac >> rename1 ‘source_band_inputs s1 s2’ >>
  simp[materialized_pair_cases] >>
  ho_match_mp_tac source_band_outcome_bind >> simp[] >>
  conj_tac
  >- (Cases_on ‘r’ >> simp[] >> simp[source_band_outcome_def]) >>
  rpt gen_tac >> strip_tac >> rename1 ‘source_band_inputs out1 out2’ >>
  Cases_on ‘tag’ >> simp[]
  >- (rename1 ‘(INL value, out1)’ >> Cases_on ‘value’ >> simp[source_band_outcome_def, supported_completion_def]
      >- (rename1 ‘_ = (INL (ReferenceValue ref), out1)’ >> Cases_on ‘ref’ >> simp[supported_completion_def] >>
          simp[materialized_pair_apply, materialized_pair_finalize_signature] >>
          match_mp_tac (REWRITE_RULE [source_band_outcome_def] signature_memory_band_outcome) >>
          simp[])) >>
  rename1 ‘(INR c, out1)’ >>
  Cases_on ‘supported_completion c’ >> simp[source_band_outcome_def] >>
  ‘abi_completion c’ by
    (Cases_on ‘r’ >> gvs[materialized_pair_case_inr] >> metis_tac[copy_to_memory_abi_completion]) >>
  gvs[abi_completion_def]
QED

Theorem signature_selector_abi_completion[local]:
  signature_selector env r st = INR (c, out) ⇒ abi_completion c
Proof
  simp[signature_selector_def, LET_THM, pairTheory.UNCURRY] >>
  Cases_on ‘r’ >> simp[] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM, pairTheory.UNCURRY]) >>
  rpt strip_tac >> gvs[] >>
  metis_tac[copy_to_memory_abi_completion, finalize_failure_abi_completion]
QED

Theorem encoding_selector_band_outcome[local,simp]:
  source_band_inputs st1 st2 ⇒ source_band_outcome st1
    (materialized_pair (encoding_selector env sel st1))
    (materialized_pair (encoding_selector env sel st2))
Proof
  strip_tac >> band_related_tac source_band_outcome_related >> simp[] >>
  rpt gen_tac >> strip_tac >> simp[encoding_selector_def] >> band_fields_tac >>
  rpt (BasicProvers.CASE_TAC >> simp[]) >>
  simp[source_band_outcome_def, supported_completion_def]
QED

Theorem encoding_selector_abi_completion[local]:
  encoding_selector env sel st = INR (c, out) ⇒ abi_completion c
Proof
  simp[encoding_selector_def] >>
  rpt (BasicProvers.CASE_TAC >> simp[]) >>
  rw[] >> gvs[] >> metis_tac[signature_selector_abi_completion]
QED

Theorem source_band_results_bind_outcome[local]:
  ∀(k k' : ('a + source_completion) -> source_state -> source_result) l r st.
    source_band_outcome st l r ∧
    (∀c s. l = (INR c, s) ⇒ ¬supported_completion c ⇒
           ¬supported_completion (k (INR c) s).completion) ∧
    (∀v s1 s2. l = (v, s1) ∧ source_band_inputs s1 s2 ⇒
               source_band_results s1 (k v s1) (k' v s2)) ⇒
    source_band_results st ((λ(v, s). k v s) l) ((λ(v, s). k' v s) r)
Proof
  rpt gen_tac >> PairCases_on ‘l’ >> PairCases_on ‘r’ >>
  simp_tac bool_ss [source_band_outcome_def, source_band_effect_def, source_band_pair_def,
    source_band_results_def, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
  strip_tac >> Cases_on ‘l0’ >> fs[] >> metis_tac[source_inputs_same]
QED

Theorem materialized_result_cases[local]:
  (case res of INL (v, s : source_state) => good v s | INR (c, s) => bad c s) =
  (λ(tag, s). case tag of INL v => good v s | INR c => bad c s) (materialized_pair res)
Proof
  Cases_on ‘res’ >| [PairCases_on ‘x’, PairCases_on ‘y’] >> simp[]
QED

Theorem encode_failure_band_results[local]:
  source_band_inputs st1 st2 ∧ abi_completion c ⇒ source_band_results st1
    (abrupt_result c
       (if abi_read_failure c then
          apply_writes (FST (memory_load 64 st1) + (LENGTH prefix + off)) ws
            (write_call_data (FST (memory_load 64 st1) + off) prefix [] st1)
        else entry1) gas)
    (abrupt_result c
       (if abi_read_failure c then
          apply_writes (FST (memory_load 64 st2) + (LENGTH prefix + off)) ws
            (write_call_data (FST (memory_load 64 st2) + off) prefix [] st2)
        else entry2) gas)
Proof
  strip_tac >> Cases_on ‘abi_read_failure c’ >> gvs[abi_completion_def] >>
  Cases_on ‘st1.band.violated’
  >- simp[source_band_results_def] >>
  ‘FST (memory_load 64 st1) = FST (memory_load 64 st2)’ by
    metis_tac[source_band_inputs_def, memory_load_free_pointer_agrees] >>
  simp[]
QED

Theorem abi_encode_body_band_results[local]:
  source_band_inputs st1 st2 ⇒ source_band_results st1
    (case encoded_runtime_values env st1 tys vs of
       (INL (bs, spill), out) => allocate_encoding x ty prefix bs spill entry1 out gas
     | (INR (c, ws), out) =>
         abrupt_result c (if abi_read_failure c then
           apply_writes (FST (memory_load 64 out) + (LENGTH prefix + 32)) ws
             (write_call_data (FST (memory_load 64 out) + 32) prefix [] out)
         else entry1) gas)
    (case encoded_runtime_values env st2 tys vs of
       (INL (bs, spill), out) => allocate_encoding x ty prefix bs spill entry2 out gas
     | (INR (c, ws), out) =>
         abrupt_result c (if abi_read_failure c then
           apply_writes (FST (memory_load 64 out) + (LENGTH prefix + 32)) ws
             (write_call_data (FST (memory_load 64 out) + 32) prefix [] out)
         else entry2) gas)
Proof
  strip_tac >> band_encoded_result_tac >>
  rpt gen_tac >> strip_tac >> Cases_on ‘v’ >> simp[pairTheory.UNCURRY] >>
  rename1 ‘encoded_runtime_values _ _ _ _ = (INR failure, out)’ >>
  PairCases_on ‘failure’ >> gvs[] >>
  match_mp_tac encode_failure_band_results >>
  simp[] >> metis_tac[encoded_runtime_values_abi_outcome]
QED

Theorem abi_encode_band_results[local,simp]:
  source_band_inputs st1 st2 ⇒ source_band_results st1
    (abi_encode env x ty sel tys args st1 gas)
    (abi_encode env x ty sel tys args st2 gas)
Proof
  strip_tac >> band_related_tac source_band_results_related >> simp[] >>
  rpt gen_tac >> strip_tac >> simp[abi_encode_def, LET_THM] >> band_fields_tac >>
  Cases_on ‘eval_atoms s2.scopes args’ >> simp[] >>
  Ho_Rewrite.PURE_REWRITE_TAC [materialized_result_cases] >>
  ho_match_mp_tac source_band_results_bind_outcome >> simp[] >>
  rpt gen_tac >> strip_tac >> Cases_on ‘tag’ >> simp[abi_encode_body_band_results] >>
  gvs[materialized_pair_case_inr] >>
  drule encoding_selector_abi_completion >> simp[abi_completion_def] >>
  Cases_on ‘abi_read_failure y’ >> simp[]
QED

Theorem revert_error_body_band_results[local]:
  source_band_inputs st1 st2 ⇒ source_band_results st1
    ((λ(res, out).
      (λ(p, st). case res of
        INL (data, spill) => abrupt_result (RevertCompletion (sel ++ data))
          (memory_write (p + LENGTH sel + LENGTH data) spill (write_call_data p sel data st)) gas
      | INR (c, ws) => abrupt_result c
          (if abi_read_failure c then apply_writes (p + LENGTH sel) ws (write_call_data p sel [] st)
           else st1) gas)
      (if error_payload_at_scratch params then (0, out) else memory_load 64 out))
      (encoded_runtime_values env st1 params vs))
    ((λ(res, out).
      (λ(p, st). case res of
        INL (data, spill) => abrupt_result (RevertCompletion (sel ++ data))
          (memory_write (p + LENGTH sel + LENGTH data) spill (write_call_data p sel data st)) gas
      | INR (c, ws) => abrupt_result c
          (if abi_read_failure c then apply_writes (p + LENGTH sel) ws (write_call_data p sel [] st)
           else st2) gas)
      (if error_payload_at_scratch params then (0, out) else memory_load 64 out))
      (encoded_runtime_values env st2 params vs))
Proof
  strip_tac >> band_encoded_result_tac >> conj_tac
  >- (rpt strip_tac >> gvs[pairTheory.UNCURRY]) >>
  rpt gen_tac >> strip_tac >>
  rename1 ‘encoded_runtime_values _ _ _ _ = (res, out)’ >>
  ‘∀c ws. res = INR (c, ws) ⇒ abi_completion c’ by
    (rpt strip_tac >> gvs[] >> metis_tac[encoded_runtime_values_abi_outcome]) >>
  Cases_on ‘res’ >> simp[pairTheory.UNCURRY]
  >- (rename1 ‘encoded_runtime_values _ _ _ _ = (INL payload, out)’ >>
      PairCases_on ‘payload’ >> gvs[] >>
      Cases_on ‘error_payload_at_scratch params’ >> simp[] >>
      Cases_on ‘out.band.violated’
      >- simp[source_band_results_def] >>
      rename1 ‘source_band_inputs out out2’ >>
      ‘FST (memory_load 64 out) = FST (memory_load 64 out2)’ by
        metis_tac[source_band_inputs_def, memory_load_free_pointer_agrees] >>
      simp[memory_load_def, memory_read_def]) >>
  PairCases_on ‘y’ >> gvs[abi_completion_def] >>
  Cases_on ‘abi_read_failure y0’ >> gvs[] >>
  Cases_on ‘error_payload_at_scratch params’ >> simp[] >>
  Cases_on ‘out.band.violated’
  >- simp[source_band_results_def] >>
  rename1 ‘source_band_inputs out out2’ >>
  ‘FST (memory_load 64 out) = FST (memory_load 64 out2)’ by
    metis_tac[source_band_inputs_def, memory_load_free_pointer_agrees] >>
  simp[memory_load_def, memory_read_def]
QED

Theorem source_band_results_entry[local]:
  source_band_results (s : source_state) l r ∧ (entry.band.violated ⇒ s.band.violated) ⇒
  source_band_results entry l r
Proof
  simp[source_band_results_def] >> metis_tac[]
QED

Theorem low_level_result_band_results[local]:
  source_band_inputs st1 st2 ∧ ((entry : source_state).band.violated ⇒ st1.band.violated) ⇒
  source_band_results entry
    (case materialize_revert_data data st1 of
       INL (v, s) => normal_result (define_binding x ty (TupleValue [success; v]) s) gas
     | INR c => abrupt_result c st1 gas)
    (case materialize_revert_data data st2 of
       INL (v, s) => normal_result (define_binding x ty (TupleValue [success; v]) s) gas
     | INR c => abrupt_result c st2 gas)
Proof
  strip_tac >>
  ‘source_band_results st1
    (case materialize_revert_data data st1 of
       INL (v, s) => normal_result (define_binding x ty (TupleValue [success; v]) s) gas
     | INR c => abrupt_result c st1 gas)
    (case materialize_revert_data data st2 of
       INL (v, s) => normal_result (define_binding x ty (TupleValue [success; v]) s) gas
     | INR c => abrupt_result c st2 gas)’ suffices_by metis_tac[source_band_results_entry] >>
  ho_match_mp_tac source_band_results_map_value >> simp[]
QED

Theorem source_band_results_related_pair[local]:
  ∀(opn opn' : source_state -> source_result) st1 st2.
    source_band_inputs st1 st2 ∧
    (∀s1 s2. source_agrees_outside_band s1 s2 ∧ source_band_inputs s1 s2 ⇒
               source_band_results s1 (opn s1) (opn' s2)) ⇒
    source_band_results st1 (opn st1) (opn' st2)
Proof
  rpt strip_tac >> Cases_on ‘st1.band.violated’
  >- (first_x_assum (qspecl_then [‘st1’, ‘st1’] mp_tac) >>
      simp[source_agrees_outside_band_def, memory_agrees_outside_band_def, source_band_results_def]) >>
  first_x_assum match_mp_tac >> fs[source_band_inputs_def]
QED

fun band_results_related_pair_tac right_state (asms, goal) =
  let
    val (with_left, right) = dest_comb goal
    val (with_entry, left) = dest_comb with_left
    val entry = rand with_entry
    val lemma = Q.ISPECL [[ANTIQUOTE (mk_abs (entry, left))],
                          [ANTIQUOTE (mk_abs (right_state, right))]]
                          source_band_results_related_pair
  in
    match_mp_tac (BETA_RULE lemma) (asms, goal)
  end


Theorem call_low_level_band_results[local,simp]:
  source_band_inputs st1 st2 ⇒ source_band_results st1
    (call_low_level x ty kind target value g data st1 gas)
    (call_low_level x ty kind target value g data st2 gas)
Proof
  strip_tac >> band_related_tac source_band_results_related >> simp[] >>
  rpt gen_tac >> strip_tac >> simp[call_low_level_def, LET_THM] >> band_fields_tac >>
  Cases_on ‘eval_atom s2.scopes target’ >> simp[] >>
  rename1 ‘eval_atom _ target = SOME target_value’ >> Cases_on ‘target_value’ >> simp[] >>
  rename1 ‘SOME (ScalarValue address)’ >> Cases_on ‘address’ >> simp[] >>
  Cases_on ‘eval_atom s2.scopes value’ >> simp[] >>
  rename1 ‘eval_atom _ value = SOME amount’ >> Cases_on ‘amount’ >> simp[] >>
  rename1 ‘eval_atom _ value = SOME (ScalarValue amount)’ >> Cases_on ‘amount’ >> simp[] >>
  Cases_on ‘callee_gas s2.scopes g’ >> simp[] >>
  Cases_on ‘eval_atom s2.scopes data’ >> simp[] >>
  ho_match_mp_tac source_band_results_map_value >> simp[] >>
  conj_tac
  >- (rename1 ‘eval_atom _ data = SOME d’ >> Cases_on ‘d’ >> simp[low_level_call_data_def] >>
      rename1 ‘SOME (ReferenceValue dat)’ >> Cases_on ‘dat’ >> simp[low_level_call_data_def] >>
      IF_CASES_TAC >> simp[] >>
      simp[source_band_value_def, source_band_pair_def, memory_touch_agrees_outside_band] >>
      fs[source_band_inputs_def]) >>
  rpt gen_tac >> strip_tac >>
  rename1 ‘source_band_inputs r1 r2’ >>
  band_results_related_pair_tac (Term ‘r2 : source_state’) >> simp[] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum ‘source_agrees_outside_band s1' s2'’
    (fn th => assume_tac th >> strip_assume_tac (MATCH_MP source_agrees_outside_band_fields th)) >>
  gvs[LET_THM] >>
  IF_CASES_TAC >> simp[supported_completion_def] >>
  BasicProvers.TOP_CASE_TAC >> gvs[supported_completion_def, LET_THM] >>
  rename1 ‘select_source_call _ _ _ _ _ _ _ _ _ = INL picked’ >>
  PairCases_on ‘picked’ >> simp[pairTheory.UNCURRY] >>
  match_mp_tac low_level_result_band_results >> simp[] >>
  gvs[source_band_inputs_def, source_agrees_outside_band_def,
      source_state_component_equality]
QED

Theorem free_pointer_load_flag[local]:
  source_band_inputs st1 st2 ⇒
  (SND (memory_load 64 st1)).band.violated = st1.band.violated
Proof
  simp[source_band_inputs_def] >> strip_tac >> simp[band_overlaps_def]
QED

val _ = augment_srw_ss [rewrites [memory_write_frame]];

Theorem memory_write_call_fields[local,simp]:
  (memory_write p bs st).call_outcomes = st.call_outcomes ∧
  (memory_write p bs st).call_trace = st.call_trace
Proof
  simp[memory_write_def, memory_touch_def]
QED

val create_size_failure_tac =
  match_mp_tac source_band_results_abrupt >> simp[] >>
  qpat_x_assum ‘memory_load 64 s1 = _’ (fn load_eq =>
    qpat_x_assum ‘source_band_inputs s1 s2’
      (mp_tac o REWRITE_RULE [load_eq, pairTheory.SND] o MATCH_MP free_pointer_load_flag)) >> simp[]

Theorem source_band_inputs_creation_result[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_inputs
    (st1 with <|world := w; return_data := d; call_outcomes := outcomes; call_trace := sites|>)
    (st2 with <|world := w; return_data := d; call_outcomes := outcomes; call_trace := sites|>)
Proof
  simp[source_band_inputs_def, source_agrees_outside_band_def,
       source_state_component_equality] >> metis_tac[]
QED

val create_abi_failure_tac =
  rename1 ‘encoded_runtime_values _ _ _ _ = (INR failure, out)’ >>
  PairCases_on ‘failure’ >> gvs[] >>
  drule encoded_runtime_values_abi_outcome >> simp[abi_completion_def] >>
  Cases_on ‘abi_read_failure failure0’ >> simp[]

val create_encode_tac =
  band_encoded_result_tac >>
  rpt gen_tac >> strip_tac >> rename1 ‘encoded_runtime_values _ _ _ _ = (res, out)’ >> Cases_on ‘res’ >> simp[pairTheory.UNCURRY]
  >- (rename1 ‘encoded_runtime_values _ _ _ _ = (INL payload, out)’ >>
      PairCases_on ‘payload’ >> gvs[] >>
      rename1 ‘source_band_inputs out out2’ >>
      band_results_related_pair_tac (Term ‘out2 : source_state’) >> simp[] >>
      rpt gen_tac >> strip_tac >> band_fields_tac >>
      IF_CASES_TAC >> simp[supported_completion_def] >>
      BasicProvers.TOP_CASE_TAC >> gvs[LET_THM, supported_completion_def] >>
      rename1 ‘select_source_create _ _ _ _ _ _ _ _ = INL picked’ >>
      PairCases_on ‘picked’ >> simp[pairTheory.UNCURRY] >>
      Cases_on ‘picked0’ >> Cases_on ‘catching’ >>
      simp[LET_THM] >> match_mp_tac source_band_results_normal >>
      simp[source_band_inputs_creation_result]) >>
  create_abi_failure_tac

Theorem call_create_band_results[local,simp]:
  source_band_inputs st1 st2 ⇒ source_band_results st1
    (call_create catching env x ty code params val_atom salt args st1 gas)
    (call_create catching env x ty code params val_atom salt args st2 gas)
Proof
  strip_tac >> band_related_tac source_band_results_related >> simp[] >>
  rpt gen_tac >> strip_tac >> simp[call_create_def, LET_THM] >> band_fields_tac >>
  Cases_on ‘eval_atom s2.scopes val_atom’ >> simp[] >>
  rename1 ‘eval_atom _ val_atom = SOME amount’ >> Cases_on ‘amount’ >> simp[] >>
  rename1 ‘SOME (ScalarValue amount)’ >> Cases_on ‘amount’ >> simp[] >>
  Cases_on ‘eval_atoms s2.scopes args’ >> simp[] >>
  (Cases_on ‘salt’ >> simp[])
  >| [ALL_TAC,
     qmatch_goalsub_rename_tac ‘eval_atom _ salt_operand’ >>
     Cases_on ‘eval_atom s2.scopes salt_operand’ >> simp[] >>
     rename1 ‘eval_atom _ salt_operand = SOME sv’ >> Cases_on ‘sv’ >> simp[] >>
     rename1 ‘eval_atom _ salt_operand = SOME (ScalarValue sval)’ >> Cases_on ‘sval’ >> simp[] >>
     IF_CASES_TAC >> simp[]] >>
  ho_match_mp_tac source_band_results_bind_effect >> simp[] >>
  rpt gen_tac >> strip_tac >> rename1 ‘source_band_inputs input1 input2’ >>
  (IF_CASES_TAC >> simp[])
  >| [create_size_failure_tac, create_encode_tac,
      create_size_failure_tac, create_encode_tac]
QED

val _ = augment_srw_ss [rewrites [solidityEvaluatorPropsTheory.write_call_data_fields]];

Theorem write_call_data_band[local,simp]:
  (write_call_data p selector bs st).band.base = st.band.base ∧
  (write_call_data p selector bs st).band.reserve = st.band.reserve
Proof
  simp[write_call_data_def] >> IF_CASES_TAC >> simp[]
QED

val _ = augment_srw_ss [rewrites [solidityEvaluatorPropsTheory.call_output_band_fields]];

Theorem call_output_band_inputs[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_inputs (call_output p len bs st1) (call_output p len bs st2)
Proof
  simp[call_output_def]
QED

Theorem call_output_clear[local]:
  ¬(call_output p out bs st).band.violated ∧ len ≤ out ⇒
  ¬band_overlaps st.band.base st.band.reserve (p MOD 2 ** 256) len
Proof
  simp[call_output_def, band_overlaps_def] >> decide_tac
QED

Theorem source_band_call_decode[local]:
  source_band_inputs st1 st2 ∧
  (¬st1.band.violated ⇒
    ¬band_overlaps st1.band.base st1.band.reserve (p MOD 2 ** 256) len) ⇒
  source_band_results st1
    (case decode_arguments env words (FST (memory_read p len st1)) 0
            (FST (memory_load 64 st1)) st1.band of
       INL rvs =>
         (case materialize_arguments env rets rvs st1 of
            INL (vs, out) => normal_result (define_binding x ty (f vs) out) gas
          | INR c => abrupt_result c st1 gas)
     | INR c => abrupt_result c st1 gas)
    (case decode_arguments env words (FST (memory_read p len st2)) 0
            (FST (memory_load 64 st2)) st2.band of
       INL rvs =>
         (case materialize_arguments env rets rvs st2 of
            INL (vs, out) => normal_result (define_binding x ty (f vs) out) gas
          | INR c => abrupt_result c st2 gas)
     | INR c => abrupt_result c st2 gas)
Proof
  strip_tac >>
  irule source_band_results_require >> qexists_tac ‘¬(st1 : source_state).band.violated’ >>
  conj_tac
  >~ [‘supported_completion _ ∧ _ ⇒ _’]
  >- (Cases_on ‘decode_arguments env words (FST (memory_read p len st1)) 0
                      (FST (memory_load 64 st1)) st1.band’ >> simp[]
      >- (strip_tac >> irule materialize_arguments_result_clear >>
      qexistsl_tac [‘st1’, ‘env’, ‘f’, ‘gas’,
        ‘case materialize_arguments env rets x' st1 of
            INL (vs,out) => normal_result (define_binding x ty (f vs) out) gas
          | INR c => abrupt_result c st1 gas’, ‘ty’, ‘rets’, ‘x'’, ‘x’] >> fs[]) >>
      metis_tac[abrupt_result_clear]) >>
  strip_tac >>
  ‘source_agrees_outside_band st1 st2 ∧ 96 ≤ st1.band.base’ by fs[source_band_inputs_def] >>
  ‘FST (memory_read p len st2) = FST (memory_read p len st1)’ by
    (simp[memory_read_def] >> sym_tac >>
     irule yul_mem_read_agrees_outside_band >>
     qexistsl_tac [‘st1.band.base’, ‘st1.band.reserve’] >>
     fs[source_agrees_outside_band_def]) >>
  ‘FST (memory_load 64 st2) = FST (memory_load 64 st1)’ by
    (sym_tac >> drule_all memory_load_free_pointer_agrees >> simp[]) >>
  ‘st2.band = st1.band’ by metis_tac[source_agrees_outside_band_fields] >>
  simp[] >>
  qmatch_goalsub_rename_tac ‘decode_arguments env words bytes 0 fp b’ >>
  Cases_on ‘decode_arguments env words bytes 0 fp b’ >> simp[] >>
  ho_match_mp_tac source_band_results_map_value >> simp[materialize_arguments_band_value]
QED

Theorem call_return_band_results[local]:
  source_band_inputs st1 st2 ∧
  (¬st1.band.violated ⇒
    ¬band_overlaps st1.band.base st1.band.reserve (p MOD 2 ** 256) n) ⇒
  source_band_results st1
    (case finalize_allocation p n st1 of
       INR c => abrupt_result c st1 gas
     | INL s' =>
       case decode_arguments env words (FST (memory_read p n s')) 0
                   (FST (memory_load 64 s')) s'.band of
         INL rvs =>
           (case materialize_arguments env rets rvs s' of
              INL (vs, out) => normal_result (define_binding x ty (f vs) out) gas
            | INR c => abrupt_result c s' gas)
       | INR c => abrupt_result c s' gas)
    (case finalize_allocation p n st2 of
       INR c => abrupt_result c st2 gas
     | INL s' =>
       case decode_arguments env words (FST (memory_read p n s')) 0
                   (FST (memory_load 64 s')) s'.band of
         INL rvs =>
           (case materialize_arguments env rets rvs s' of
              INL (vs, out) => normal_result (define_binding x ty (f vs) out) gas
            | INR c => abrupt_result c s' gas)
       | INR c => abrupt_result c s' gas)
Proof
  strip_tac >>
  simp[LET_THM, finalize_allocation_def] >> IF_CASES_TAC >> simp[] >>
  qmatch_goalsub_rename_tac ‘memory_read p n (memory_store 64 fp st1)’ >>
  irule source_band_results_entry >> qexists_tac ‘memory_store 64 fp st1’ >> simp[] >>
  match_mp_tac (SIMP_RULE bool_ss [memory_store_band]
    (Q.INST [‘st1’ |-> ‘memory_store 64 fp st1’, ‘st2’ |-> ‘memory_store 64 fp st2’] source_band_call_decode)) >> simp[] >>
  ‘p < 2 ** 256’ by (simp[] >> decide_tac) >>
  gvs[arithmeticTheory.LESS_MOD]
QED

fun abbrev_call_states_tac (asms, goal) =
  let
    val (with_left, right) = dest_comb goal
    val left = rand with_left
    fun current_state result =
      List.last (snd (strip_comb (hd (snd (strip_comb result)))))
  in
    (qabbrev_tac ‘mid1 = ^(current_state left)’ >>
     qabbrev_tac ‘mid2 = ^(current_state right)’) (asms, goal)
  end

val call_return_normalized = (SIMP_RULE bool_ss [pairTheory.pair_CASE_UNCURRY, pairTheory.ELIM_UNCURRY, combinTheory.C_DEF, ETA_THM, listTheory.APPEND]
      (Q.INST [‘f’ |-> ‘λvs. if catching then
        TupleValue (ScalarValue (BoolValue T) :: (vs ++ [ScalarValue (BytesValue [])]))
        else pack_results vs’] call_return_band_results))
val call_inputs_tac =
  simp[] >>
  rpt (FIRST (map match_mp_tac
    [memory_write_band_inputs, source_band_inputs_world, call_output_band_inputs,
     source_band_inputs_return_data, source_band_inputs_call_progress,
     source_band_inputs_call_return, write_call_data_band_inputs, source_band_inputs_binding])) >>
  FIRST_ASSUM ACCEPT_TAC

fun typed_call_allocated_tac (asms, goal) =
  if is_imp goal then
    simp[Abbr ‘mid1’] (asms, goal)
  else
    (match_mp_tac call_return_normalized >>
     simp[Abbr ‘mid1’, Abbr ‘mid2’] >>
     REPEAT CONJ_TAC >>
     FIRST [call_inputs_tac,
       strip_tac >>
       drule (REWRITE_RULE [GSYM AND_IMP_INTRO] (GEN_ALL call_output_clear)) >>
       simp[]]) (asms, goal)

val typed_call_allocate_tac =
  abbrev_call_states_tac >>
  irule source_band_results_entry >> qexists_tac ‘mid1’ >> conj_tac >>
  typed_call_allocated_tac

val typed_call_success_tac =
  Cases_on ‘EXISTS is_dynamic
    (abi_types env (LENGTH env.type_declarations) (MAP external_abi_type rets))’ >>
  simp[] >> typed_call_allocate_tac

val typed_call_body_tac =
  rename1 ‘select_source_call _ _ _ _ _ _ _ _ _ = INL picked’ >>
  PairCases_on ‘picked’ >> simp[pairTheory.UNCURRY] >>
  rename1 ‘select_source_call _ _ _ _ _ _ _ _ _ = INL (r,_,_)’ >>
  Cases_on ‘r.call_success’ >> gvs[LET_THM]
  >- typed_call_success_tac >>
  (Cases_on ‘catching’ >> simp[])
  >| [Cases_on ‘default_call_results env rets’ >> simp[supported_completion_def] >>
      match_mp_tac source_band_results_normal >> simp[] >> call_inputs_tac,
      match_mp_tac source_band_result_forward_revert >> simp[]]

val typed_call_encode_tac =
  band_encoded_result_tac >>
  rpt gen_tac >> strip_tac >> rename1 ‘encoded_runtime_values _ _ _ _ = (res, out)’ >>
  Cases_on ‘res’ >> simp[pairTheory.UNCURRY]
  >| [rename1 ‘encoded_runtime_values _ _ _ _ = (INL payload, out)’ >>
      PairCases_on ‘payload’ >> gvs[LET_THM] >>
      (IF_CASES_TAC >> simp[supported_completion_def])
      >- (IF_CASES_TAC >> simp[supported_completion_def]) >>
      rename1 ‘source_band_inputs out out2’ >>
      band_results_related_pair_tac (Term ‘out2 : source_state’) >> simp[] >>
      rpt gen_tac >> strip_tac >> band_fields_tac >>
      BasicProvers.TOP_CASE_TAC >> gvs[supported_completion_def, LET_THM] >>
      typed_call_body_tac,
  rename1 ‘encoded_runtime_values _ _ _ _ = (INR failure, out)’ >>
  PairCases_on ‘failure’ >> gvs[] >>
  drule encoded_runtime_values_abi_outcome >> simp[abi_completion_def] >>
  Cases_on ‘abi_read_failure failure0’ >> simp[]]

Theorem call_external_mode_band_results[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_results st1
    (call_external_mode catching env x ty kind sel params rets target value g args st1 gas)
    (call_external_mode catching env x ty kind sel params rets target value g args st2 gas)
Proof
  strip_tac >> band_related_tac source_band_results_related >> simp[] >>
  rpt gen_tac >> strip_tac >> simp[call_external_mode_def, LET_THM] >> band_fields_tac >>
  Cases_on ‘eval_atom s2.scopes sel’ >> simp[] >>
  rename1 ‘eval_atom _ sel = SOME selector’ >> Cases_on ‘selector’ >> simp[] >>
  rename1 ‘SOME (ScalarValue selector)’ >> Cases_on ‘selector’ >> simp[] >>
  Cases_on ‘eval_atom s2.scopes target’ >> simp[] >>
  rename1 ‘eval_atom _ target = SOME callee’ >> Cases_on ‘callee’ >> simp[] >>
  rename1 ‘SOME (ScalarValue callee)’ >> Cases_on ‘callee’ >> simp[] >>
  Cases_on ‘eval_atom s2.scopes value’ >> simp[] >>
  rename1 ‘eval_atom _ value = SOME amount’ >> Cases_on ‘amount’ >> simp[] >>
  rename1 ‘SOME (ScalarValue amount)’ >> Cases_on ‘amount’ >> simp[] >>
  Cases_on ‘callee_gas s2.scopes g’ >> simp[] >>
  Cases_on ‘eval_atoms s2.scopes args’ >> simp[] >>
  IF_CASES_TAC >> simp[supported_completion_def] >>
  IF_CASES_TAC >> simp[] >>
  ho_match_mp_tac source_band_results_bind_effect >> simp[] >>
  rpt gen_tac >> strip_tac >> typed_call_encode_tac
QED

Theorem event_part_band_trace[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_trace st1 (event_part env reach st1 ty v) (event_part env reach st2 ty v)
Proof
  strip_tac >> simp[event_part_def, LET_THM] >>
  simp_tac bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM] >>
  ho_match_mp_tac source_band_trace_case_bind >> simp[] >>
  rpt gen_tac >> strip_tac >> rename1 ‘source_band_inputs r1 r2’ >>
  ‘r1.band.violated ∨ r1.world = r2.world’ by
    metis_tac[source_band_inputs_def, source_agrees_outside_band_fields] >>
  rename1 ‘runtime_abi_value env reach st1 ty v = (result, k, r1)’ >>
  (Cases_on ‘result’
   >| [rename1 ‘(INL item, k, r1)’ >> PairCases_on ‘item’,
       rename1 ‘(INR failure, k, r1)’ >> PairCases_on ‘failure’]) >>
  gvs[LET_THM, pairTheory.UNCURRY] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM, pairTheory.UNCURRY,
        source_band_trace_def, source_band_effect_def, source_band_pair_def,
        source_band_inputs_def])
QED

Definition event_parts_trace_def:
  event_parts_trace (r, temps, reach, st) = ((r, temps), reach, st)
End

Theorem event_parts_trace_cons[local]:
  event_parts_trace
    (case l of
       (INL (word, temp), reach1, st1) =>
         (λ(r, temps, reach2, st2).
            ((case r of INL topics => INL (word :: topics) | INR c => INR c),
             temp ++ temps, reach2, st2)) (event_parts env reach1 st1 args)
     | (INR c, reach1, st1) => (INR c, [], reach1, st1)) =
  (λ(v, reach1, st1).
     case v of
       INL (word, temp) =>
         (λ(r, reach2, st2).
            ((case FST r of INL topics => INL (word :: topics) | INR c => INR c),
             temp ++ SND r), reach2, st2) (event_parts_trace (event_parts env reach1 st1 args))
     | INR c => ((INR c, []), reach1, st1)) l
Proof
  PairCases_on ‘l’ >> Cases_on ‘l0’ >> simp[event_parts_trace_def]
  >- (PairCases_on ‘x’ >> Cases_on ‘event_parts env l1 l2 args’ >> PairCases_on ‘r’ >>
      simp[event_parts_trace_def]) >>
  simp[]
QED

Theorem event_parts_band_trace[local,simp]:
  ∀args reach st1 st2.
    source_band_inputs st1 st2 ⇒
    source_band_trace st1 (event_parts_trace (event_parts env reach st1 args))
                          (event_parts_trace (event_parts env reach st2 args))
Proof
  Induct >> simp[event_parts_def, event_parts_trace_def] >>
  gen_tac >> PairCases_on ‘h’ >> rpt gen_tac >> strip_tac >>
  simp[event_parts_def, LET_THM] >>
  PURE_REWRITE_TAC [event_parts_trace_cons] >>
  ho_match_mp_tac source_band_trace_bind >> simp[] >>
  rpt gen_tac >> strip_tac >>
  rename1 ‘event_part _ _ _ _ _ = (result, k, r1)’ >>
  Cases_on ‘result’ >> simp[] >>
  rename1 ‘_ = (INL wt, k, r1)’ >> PairCases_on ‘wt’ >> simp[] >>
  ho_match_mp_tac source_band_trace_map >> simp[]
QED

Theorem write_at_each_band_effect[local,simp]:
  ∀temps st1 st2. source_band_inputs st1 st2 ⇒
  source_band_effect st1 (write_at_each temps st1) (write_at_each temps st2)
Proof
  Induct >> simp[write_at_each_def, LET_THM]
  >- (rpt strip_tac >>
      Cases_on ‘st1.band.violated’ >> gvs[source_band_inputs_def] >>
      ‘FST (memory_load 64 st1) = FST (memory_load 64 st2)’ by
        metis_tac[memory_load_free_pointer_agrees] >>
      simp[source_band_effect_def, source_band_pair_def, source_band_inputs_def]) >>
  rpt gen_tac >> strip_tac >>
  simp_tac bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM] >>
  ho_match_mp_tac
    (SIMP_RULE bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM]
      source_band_effect_bind) >> simp[] >>
  rpt gen_tac >> strip_tac >>
  ho_match_mp_tac
    (SIMP_RULE bool_ss [pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM]
      source_band_effect_map) >> simp[] >>
  rename1 ‘source_band_inputs r1 r2’ >>
  irule source_band_effect_entry >> qexists_tac ‘memory_write p h r1’ >> simp[]
QED

Theorem event_part_outcome[local]:
  event_part env reach st ty v = (INR (c, ws), k, out) ⇒ abi_completion c
Proof
  simp[event_part_def, LET_THM] >>
  Cases_on ‘runtime_abi_value env reach st ty v’ >>
  rename1 ‘runtime_abi_value env reach st ty v = (res, tail)’ >>
  PairCases_on ‘tail’ >> Cases_on ‘res’ >> simp[]
  >- (PairCases_on ‘x’ >> simp[] >>
      rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM, pairTheory.UNCURRY]) >>
      rpt strip_tac >> gvs[]) >>
  PairCases_on ‘y’ >> simp[] >> BasicProvers.TOP_CASE_TAC >>
  rw[] >> gvs[] >> drule runtime_abi_value_outcome >> simp[abi_outcome_def]
QED

Theorem event_parts_outcome[local]:
  ∀args reach st c ws temps k out.
    event_parts env reach st args = (INR (c, ws), temps, k, out) ⇒ abi_completion c
Proof
  Induct >> simp[event_parts_def] >> gen_tac >> PairCases_on ‘h’ >>
  simp[event_parts_def, LET_THM] >>
  rpt gen_tac >>
  Cases_on ‘event_part env reach st h0 h1’ >>
  rename1 ‘event_part env reach st h0 h1 = (res, tail)’ >>
  PairCases_on ‘tail’ >> Cases_on ‘res’ >> simp[]
  >- (PairCases_on ‘x’ >> Cases_on ‘event_parts env tail0 tail1 args’ >>
      PairCases_on ‘r’ >> Cases_on ‘q’ >> gvs[AllCaseEqs()] >> metis_tac[]) >>
  gvs[] >> strip_tac >> gvs[] >> metis_tac[event_part_outcome]
QED

Definition event_log_trace_def:
  event_log_trace env st logger topic0 args =
    let indexed_args = MAP (λ(ty, indexed, v). (ty, v))
      (FILTER (λ(ty, indexed, v). indexed) args) in
    let data_args = FILTER (λ(ty, indexed, v). ¬indexed) args in
    let tys = MAP FST data_args in
    (λ(v, reach, st1).
       case FST v of
         INR c => ((INR c, SND v), reach, st1)
       | INL topics =>
           (λ(r, k, st2).
              (((case r of
                  INL (parts, spill) =>
                    INL (<| logger := logger;
                            topics := (case topic0 of SOME t => t :: topics | NONE => topics);
                            data := encoded_abi_tuple parts |>,
                         (case spill of SOME sp => sp | NONE => []))
                | INR (c, done, q) => INR (c, tuple_partial_writes env tys done q)),
                SND v), k, st2))
             (runtime_abi_values env reach st1 tys (MAP (SND o SND) data_args)))
      (event_parts_trace (event_parts env 0 st indexed_args))
End

Theorem event_log_band_trace[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_trace st1 (event_log_trace env st1 logger topic0 args)
                        (event_log_trace env st2 logger topic0 args)
Proof
  strip_tac >> simp[event_log_trace_def, LET_THM] >>
  ho_match_mp_tac source_band_trace_bind >> simp[] >>
  rpt gen_tac >> strip_tac >> rename1 ‘event_parts_trace _ = (res, k, s1)’ >>
  PairCases_on ‘res’ >> Cases_on ‘res0’ >> simp[] >>
  ho_match_mp_tac source_band_trace_map >> simp[]
QED

Theorem event_log_trace_outcome[local]:
  event_log_trace env st logger topic0 args = ((INR (c, ws), temps), k, out) ⇒
  abi_completion c
Proof
  simp[event_log_trace_def, LET_THM] >>
  qmatch_goalsub_rename_tac ‘event_parts_trace (event_parts env 0 st indexed_args)’ >>
  Cases_on ‘event_parts env 0 st indexed_args’ >>
  rename1 ‘event_parts env 0 st indexed_args = (res, tail)’ >>
  PairCases_on ‘tail’ >> Cases_on ‘res’ >> simp[event_parts_trace_def]
  >- (rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM, pairTheory.UNCURRY]) >>
      ntac 1 strip_tac >> gvs[] >>
      qpat_x_assum ‘FST (runtime_abi_values _ _ _ _ _) = _’
        (fn th => assume_tac th >> Cases_on [ANTIQUOTE (rand (lhs (concl th)))]) >>
      gvs[] >> drule runtime_abi_values_outcome >> simp[abi_outcome_def]) >>
  strip_tac >> gvs[] >> metis_tac[event_parts_outcome]
QED

Theorem event_log_from_trace[local]:
  event_log env st logger topic0 args =
    (λ(v, k, out).
      case event_state st (SND v) k out of
        INR c => (INR (c, []), st)
      | INL next =>
          case FST v of
            INL value => (INL value, next)
          | INR (c, ws) =>
              if abi_read_failure c then (INR (c, ws), next) else (INR (c, []), st))
      (event_log_trace env st logger topic0 args)
Proof
  simp[event_log_def, event_log_trace_def, LET_THM] >>
  qmatch_goalsub_rename_tac ‘event_parts_trace (event_parts env 0 st indexed_args)’ >>
  Cases_on ‘event_parts env 0 st indexed_args’ >>
  rename1 ‘event_parts env 0 st indexed_args = (res, tail)’ >>
  PairCases_on ‘tail’ >> Cases_on ‘res’ >> simp[event_parts_trace_def]
  >- (rpt (BasicProvers.TOP_CASE_TAC >> gvs[LET_THM, pairTheory.UNCURRY])) >>
  PairCases_on ‘y’ >> simp[] >> BasicProvers.TOP_CASE_TAC >> simp[]
QED

Theorem event_log_abi_outcome:
  event_log env st logger topic0 args = (INR (c,ws),next) ⇒ abi_completion c
Proof
  simp[event_log_from_trace] >>
  Cases_on ‘event_log_trace env st logger topic0 args’ >>
  rename1 ‘event_log_trace _ _ _ _ _ = (trace,tail)’ >>
  PairCases_on ‘trace’ >> PairCases_on ‘tail’ >> simp[] >>
  Cases_on ‘event_state st trace1 tail0 tail1’ >> simp[]
  >- (Cases_on ‘trace0’ >> simp[] >> PairCases_on ‘y’ >>
      drule event_log_trace_outcome >> strip_tac >>
      simp[] >> IF_CASES_TAC >> simp[] >> rw[] >> simp[]) >>
  rename1 ‘event_state _ _ _ _ = INR failure’ >>
  qpat_x_assum ‘event_state _ _ _ _ = INR failure’ mp_tac >>
  simp[event_state_def, encoder_state_def, LET_THM] >> IF_CASES_TAC >> simp[] >>
  Cases_on ‘write_at_each trace1 tail1’ >> simp[] >> IF_CASES_TAC >> simp[]
QED

val event_log_dirty_tac =
  ‘source_band_effect item (write_at_each preimages item) (write_at_each preimages item)’ by simp[] >>
      Cases_on ‘write_at_each preimages item’ >>
      gvs[source_band_effect_def, source_band_pair_def, source_band_inputs_def, abi_completion_def] >>
      rename1 ‘write_at_each preimages item = (least, out)’ >>
      Cases_on ‘least < ltail0’ >> gvs[supported_completion_def] >>
      Cases_on ‘abi_read_failure y0’ >> simp[]

val event_log_clean_tac =
  gvs[source_band_trace_def, source_band_effect_def, source_band_pair_def] >>
      ‘¬st1.band.violated’ by metis_tac[] >>
      ‘FST (memory_load 64 st1) = FST (memory_load 64 st2)’ by
        (fs[source_band_inputs_def] >> metis_tac[memory_load_free_pointer_agrees]) >>
      gvs[] >>
      ‘source_band_effect item (write_at_each preimages item)
        (write_at_each preimages rtail1)’ by simp[] >>
      Cases_on ‘write_at_each preimages item’ >>
      Cases_on ‘write_at_each preimages rtail1’ >>
      rename1 ‘write_at_each preimages item = (least, out)’ >>
      Cases_on ‘least < ltail0’ >> gvs[supported_completion_def] >>
      gvs[source_band_effect_def, source_band_pair_def] >>
      (Cases_on ‘out.band.violated’ >> gvs[source_band_pair_def]) >>
      gvs[abi_completion_def] >>
      Cases_on ‘abi_read_failure y0’ >> simp[source_band_pair_def]

Theorem event_log_band_encoded[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_encoded st1 (event_log env st1 logger topic0 args)
                          (event_log env st2 logger topic0 args)
Proof
  strip_tac >>
  ‘source_band_trace st1 (event_log_trace env st1 logger topic0 args)
                         (event_log_trace env st2 logger topic0 args)’ by simp[] >>
  Cases_on ‘event_log_trace env st1 logger topic0 args’ >>
  Cases_on ‘event_log_trace env st2 logger topic0 args’ >>
  rename1 ‘event_log_trace env st1 logger topic0 args = (left, ltail)’ >>
  rename1 ‘event_log_trace env st2 logger topic0 args = (right, rtail)’ >>
  PairCases_on ‘left’ >> PairCases_on ‘ltail’ >> PairCases_on ‘right’ >> PairCases_on ‘rtail’ >>
  Cases_on ‘left0’ >|
    [simp[],
     PairCases_on ‘y’ >> drule event_log_trace_outcome >> strip_tac] >>
  simp[event_log_from_trace, event_state_def, encoder_state_def, LET_THM] >>
  IF_CASES_TAC >> simp[source_band_encoded_def, supported_completion_def] >>
  qmatch_goalsub_rename_tac ‘write_at_each preimages (item : source_state)’ >>
  (Cases_on ‘item.band.violated’)
  >| [event_log_dirty_tac, event_log_clean_tac,
      event_log_dirty_tac, event_log_clean_tac]
QED

Theorem emit_event_band_results[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_results st1 (emit_event env topic args st1 gas)
                          (emit_event env topic args st2 gas)
Proof
  strip_tac >> band_related_tac source_band_results_related >> simp[] >>
  rpt gen_tac >> strip_tac >> simp[emit_event_def, LET_THM] >> band_fields_tac >>
  Cases_on ‘eval_event_args s2.scopes args’ >> simp[] >>
  band_encoded_result_tac >>
  rpt gen_tac >> strip_tac >>
  rename1 ‘event_log _ _ _ _ _ = (res, out)’ >>
  Cases_on ‘res’ >> simp[pairTheory.UNCURRY]
  >- (rename1 ‘event_log _ _ _ _ _ = (INL payload, out)’ >>
      PairCases_on ‘payload’ >> gvs[LET_THM] >>
      rename1 ‘source_band_inputs out out2’ >>
      Cases_on ‘out.band.violated’
       >- (Cases_on ‘s2.frame.static_context’ >>
          simp[source_band_results_def, supported_completion_def, memory_load_def, memory_read_def]) >>
      ‘source_agrees_outside_band out out2 ∧ 96 ≤ out.band.base’ by fs[source_band_inputs_def] >>
      drule_all memory_load_free_pointer_agrees >> strip_tac >>
      band_fields_tac >>
      Cases_on ‘s2.frame.static_context’ >> simp[supported_completion_def]
      >- (match_mp_tac source_band_results_abrupt >> simp[memory_load_def, memory_read_def]) >>
      match_mp_tac source_band_results_normal >> simp[] >>
      simp[memory_load_def, memory_read_def]) >>
  match_mp_tac (SIMP_RULE (srw_ss()) []
    (Q.INST [‘off’ |-> ‘0’] apply_writes_at_free_pointer_band_results)) >> simp[]
QED

val map_value_result_tac =
  ho_match_mp_tac source_band_results_map_value >> simp[]

val define_atom_tac =
  qmatch_goalsub_rename_tac ‘eval_atom s2.scopes atom’ >>
  Cases_on ‘eval_atom s2.scopes atom’ >> simp[]

val define_scalar_tac =
  define_atom_tac >>
  rename1 ‘eval_atom _ atom = SOME rv’ >> Cases_on ‘rv’ >> simp[] >>
  rename1 ‘SOME (ScalarValue sv)’ >> Cases_on ‘sv’ >> simp[]

val allocate_stmt_tac =
  define_scalar_tac >>
  IF_CASES_TAC >> simp[] >>
  ho_match_mp_tac source_band_results_map_value >> simp[] >>
  qmatch_goalsub_rename_tac ‘new_memory_array env elt _ _’ >>
  Cases_on ‘elt’ >> simp[] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[])

Theorem define_stmt_band_results[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_results st1 (simple_stmt n env (DefineStmt x ty opn) st1 gas)
                          (simple_stmt n env (DefineStmt x ty opn) st2 gas)
Proof
  strip_tac >> band_related_tac source_band_results_related >> simp[] >>
  rpt gen_tac >> strip_tac >> band_fields_tac >>
  Cases_on ‘opn’ >>
  simp[abi_decode_stmt_band_results] >>
  simp[simple_stmt_def, source_band_value_result, copy_to_memory_band_results]
  >~ [‘environment_field_CASE’]
  >- (rename1 ‘ef : environment_field’ >> Cases_on ‘ef’ >>
      simp[source_band_value_result] >> Cases_on ‘gas’ >> simp[] >>
      Cases_on ‘h’ >> simp[] >> IF_CASES_TAC >> simp[])
  >~ [‘new_memory_array’] >- allocate_stmt_tac
  >~ [‘copy_to_memory’] >- (define_atom_tac >> simp[copy_to_memory_band_results])
  >~ [‘eval_builtin’] >-
    (qmatch_goalsub_rename_tac ‘eval_atoms s2.scopes atoms’ >>
     Cases_on ‘eval_atoms s2.scopes atoms’ >> simp[] >>
     map_value_result_tac >> rpt gen_tac >> strip_tac >> IF_CASES_TAC >>
     simp[] >> match_mp_tac source_band_results_normal >> simp[])
  >~ [‘materialize_revert_data’] >- (define_scalar_tac >> simp[source_band_value_result])
  >~ [‘try_decode_error’] >- (define_scalar_tac >> simp[source_band_value_result]) >>
  map_value_result_tac >> simp[zero_value_band]
QED

Theorem source_band_inputs_targets[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_inputs (st1 with targets := targets) (st2 with targets := targets)
Proof
  simp[source_band_inputs_def, source_agrees_outside_band_def,
       source_state_component_equality] >> metis_tac[]
QED

Theorem source_band_inputs_set_target[local,simp]:
  source_band_inputs st1 st2 ⇒
  source_band_inputs (st1 with targets := set_target t v st1.targets)
                     (st2 with targets := set_target t v st2.targets)
Proof
  Cases_on ‘st1.band.violated’
  >- simp[source_band_inputs_def] >>
  simp[source_band_inputs_def] >> strip_tac >>
  ‘st1.targets = st2.targets’ by metis_tac[source_agrees_outside_band_fields] >>
  simp[]
QED

Theorem source_band_copy_results[local]:
  source_band_effect entry l r ⇒
  source_band_results entry
    (case l of (INL _, st) => normal_result st gas | (INR c, st) => abrupt_result c st gas)
    (case r of (INL _, st) => normal_result st gas | (INR c, st) => abrupt_result c st gas)
Proof
  PairCases_on ‘l’ >> PairCases_on ‘r’ >>
  Cases_on ‘l0’ >> Cases_on ‘r0’ >>
  gvs[source_band_effect_def, source_band_pair_def, source_band_results_def,
      source_band_inputs_def, supported_completion_def] >>
  metis_tac[source_normal_results_agree, source_abrupt_results_agree, abrupt_result_clear]
QED

Theorem capture_array_result_cases[local]:
  (case result of INL (q, elt, s) => f q elt s | INR c => g c) =
  (case (case result of INL (q, elt, s) => INL ((q, elt), s) | INR c => INR c) of
     INL (v, s) => f (FST v) (SND v) s | INR c => g c)
Proof
  Cases_on ‘result’ >> simp[] >> PairCases_on ‘x’ >> simp[]
QED

val capture_reference_tac =
  define_atom_tac >>
  rename1 ‘eval_atom _ atom = SOME rv’ >> Cases_on ‘rv’ >> simp[] >>
  rename1 ‘SOME (ReferenceValue ref)’ >> Cases_on ‘ref’ >> simp[]

val capture_memory_field_tac =
  capture_reference_tac >>
  rename1 ‘SOME (ReferenceValue (MemoryReference p field_type))’ >>
  Cases_on ‘field_type’ >> simp[] >>
  qmatch_goalsub_rename_tac ‘memory_struct_field env struct_id ptr field_id’ >>
  Cases_on ‘memory_struct_field env struct_id ptr field_id’ >> simp[] >>
  PairCases_on ‘x’ >> simp[]

val capture_memory_index_tac =
  capture_reference_tac >>
  qmatch_goalsub_rename_tac ‘eval_atom s2.scopes index’ >>
  Cases_on ‘eval_atom s2.scopes index’ >> simp[] >>
  rename1 ‘eval_atom _ index = SOME ix’ >> Cases_on ‘ix’ >> simp[] >>
  rename1 ‘SOME (ScalarValue sv)’ >> Cases_on ‘sv’ >> simp[] >>
  (IF_CASES_TAC >> simp[])
  >| [map_value_result_tac >>
      rpt gen_tac >> strip_tac >> match_mp_tac source_band_results_normal >> simp[],
      Ho_Rewrite.PURE_ONCE_REWRITE_TAC [capture_array_result_cases] >>
      map_value_result_tac >> simp[read_result_memory_array_element_band_value] >>
      rpt gen_tac >> strip_tac >> match_mp_tac source_band_results_normal >> simp[]]

val copy_contents_stmt_tac =
  define_atom_tac >> qmatch_goalsub_rename_tac ‘eval_atom s2.scopes dst’ >>
  Cases_on ‘eval_atom s2.scopes dst’ >> simp[] >>
  rename1 ‘eval_atom _ dst = SOME rv’ >> Cases_on ‘rv’ >> simp[] >>
  qmatch_goalsub_abbrev_tac ‘option_CASE (cty : sol_type option) _ _’ >>
  Cases_on ‘cty’ >> simp[] >>
  match_mp_tac source_band_copy_results >> simp[]

Theorem simple_stmt_band_results[local]:
  ∀n env s st1 gas st2. source_band_inputs st1 st2 ⇒
    source_band_results st1 (simple_stmt n env s st1 gas)
                            (simple_stmt n env s st2 gas)
Proof
  rpt strip_tac >> band_related_tac source_band_results_related >> simp[] >>
  rpt gen_tac >> strip_tac >> band_fields_tac >>
  Cases_on ‘s’ >> simp[] >>
  simp[simple_stmt_def, LET_THM, supported_completion_def]
  >~ [‘encoded_runtime_values’]
  >- (qmatch_goalsub_rename_tac ‘eval_atoms s2.scopes atoms’ >>
      Cases_on ‘eval_atoms s2.scopes atoms’ >> simp[] >>
      qmatch_goalsub_rename_tac ‘encoded_runtime_values env s1 params vs’ >>
      qmatch_goalsub_rename_tac ‘write_call_data _ selector _ _’ >>
      mp_tac (Q.INST [‘st1’ |-> ‘s1’, ‘st2’ |-> ‘s2’, ‘sel’ |-> ‘selector’]
        revert_error_body_band_results) >>
      simp[LET_THM, pairTheory.pair_CASE_UNCURRY, combinTheory.C_DEF, ETA_THM,
           arithmeticTheory.ADD_COMM])
  >~ [‘forward_revert’] >- (define_scalar_tac >> simp[])
  >~ [‘eval_atoms’] >- (qmatch_goalsub_rename_tac ‘eval_atoms s2.scopes atoms’ >>
    Cases_on ‘eval_atoms s2.scopes atoms’ >> simp[])
  >~ [‘copy_to_storage’] >- copy_contents_stmt_tac
  >~ [‘navigation_CASE’]
  >- ((rename1 ‘nav : navigation’ >> Cases_on ‘nav’ >> simp[])
      >| [capture_memory_field_tac, capture_memory_index_tac])
  >~ [‘set_target’] >- (define_atom_tac >>
    rename1 ‘eval_atom _ atom = SOME rv’ >> Cases_on ‘rv’ >> simp[]) >>
  simp[write_target_def] >> define_atom_tac >> simp[supported_completion_def] >>
  TRY (match_mp_tac write_target_value_band_results >> simp[] >> NO_TAC) >>
  rename1 ‘eval_atom _ _ = SOME v’ >> Cases_on ‘v’ >>
  simp[static_storage_write_def] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  match_mp_tac write_target_value_band_results >> simp[]
QED

Theorem eval_block_agrees_outside_band:
  source_agrees_outside_band st1 st2 ∧
  96 ≤ st1.band.base ∧ ¬st1.band.violated ∧
  eval_block n env code st1 gas = r1 ∧
  (∀reason. r1.completion ≠ InvalidCompletion reason) ∧
  r1.completion ≠ FuelExhausted ∧ ¬r1.state.band.violated ⇒
  ∃r2. eval_block n env code st2 gas = r2 ∧
       r2.completion = r1.completion ∧
       r2.unused_gas_evidence = r1.unused_gas_evidence ∧
       source_agrees_outside_band r1.state r2.state ∧
       ¬r2.state.band.violated
Proof
  strip_tac >>
  ‘source_band_inputs st1 st2’ by simp[source_band_inputs_def] >>
  mp_tac (CONJUNCT1 (MATCH_MP eval_control_band_results simple_stmt_band_results)) >>
  disch_then (qspecl_then [‘n’, ‘env’, ‘code’, ‘st1’, ‘gas’, ‘st2’] mp_tac) >>
  simp[source_band_results_def, supported_completion_cases, source_results_agree_def] >>
  metis_tac[source_agrees_outside_band_fields]
QED
