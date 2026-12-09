Theory solidityBandProps
Ancestors
  arithmetic finite_map solidityState solidityMemory solidityEvaluator
  yulAST yulState yulEvaluator yulEvaluatorProps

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
    st1.return_data = st2.return_data ∧ st1.band = st2.band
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
    band_overlaps st.band.base st.band.reserve (p MOD 2 ** 256) n)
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
  Induct >> simp[yul_memory_read_band_def] >> rpt strip_tac >>
  drule yul_agrees_components >> strip_tac >>
  qpat_x_assum ‘∀p cur m1 m2. _’ drule >> strip_tac >>
  Cases_on ‘band_overlaps m2.band.base m2.band.reserve p 1’ >>
  gvs[band_overlaps_byte, yul_memory_byte_def, memory_agrees_outside_band_def]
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
  gvs[yul_agrees_outside_band_def, yul_machine_component_equality]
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
  simp[yul_call_with_result_def, yul_call_code_def] >>
  simp[pairTheory.UNCURRY, LET_THM] >>
  gvs[yul_related_finish_call]
QED

Theorem yul_related_create[local,simp]:
  yul_agrees_outside_band lo reserve m1 m2 ⇒
  yul_expr_results_agree lo reserve (yul_create m1 salt value input input_size)
                         (yul_create m2 salt value input input_size)
Proof
  strip_tac >>
  drule (Q.GENL [‘p’, ‘n’] yul_related_memory_region) >>
  disch_then (qspecl_then [‘w2n input’, ‘w2n input_size’] strip_assume_tac) >>
  drule yul_agrees_components >> strip_tac >>
  simp[yul_create_def, pairTheory.UNCURRY] >>
  BasicProvers.TOP_CASE_TAC >> gvs[yul_expr_results_agree_def] >>
  gvs[yul_agrees_outside_band_def, yul_machine_component_equality]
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
  once_rewrite_tac[eval_yul_builtin_def] >> Cases_on ‘op’ >> simp[] >>
  rpt BasicProvers.TOP_CASE_TAC >>
  gvs[yul_expr_results_agree_def, yul_sload_def, yul_tload_def,
      yul_mstore_def, yul_sstore_def, yul_tstore_def, yul_return_data_copy_def,
      yul_self_destruct_def, pairTheory.UNCURRY] >>
  drule yul_related_region_components >> strip_tac >>
  gvs[yul_mload_def] >>
  qpat_x_assum ‘∀p n. _’ kall_tac >>
  rw[yul_expr_results_agree_def] >>
  gvs[yul_agrees_outside_band_def, yul_machine_component_equality]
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
