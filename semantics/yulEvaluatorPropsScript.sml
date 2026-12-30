(* Fuel stability for the Yul evaluator: a run that does not run out of fuel
 * is unchanged by more fuel.
 *
 * Fuel is only ever tested for zero, and is spent only where the recursion is
 * not structural -- a loop's back edge and a call's entry -- so a larger bound
 * can neither turn a real answer into out-of-fuel nor change one: it can only
 * replace YulOutOfFuel by the answer the run would have reached.
 *
 * Expressions return a yul_expr_result rather than a yul_result, so the "did
 * not stop for fuel" side condition is yul_running instead of a completion
 * test.  The conjuncts are in the definition's order: block, stmt, expr, args,
 * loop, cases, call.  The whole mutual fact is exported as
 * `eval_yul_fuel_stable`, for proofs about a statement, block or loop; the
 * per-case lemmas behind it stay local.
 *)
Theory yulEvaluatorProps
Ancestors
  yulEvaluator solidityCoreWf solidityEVMBoundaryProps[qualified,ignore_grammar]
  rich_list[qualified,ignore_grammar]

Definition yul_running_def:
  (yul_running (EvalValues vs m) ⇔ T) ∧
  (yul_running (EvalAbrupt c m) ⇔ c ≠ YulOutOfFuel)
End

Theorem yul_result_completion[simp]:
  (yul_normal m).completion = YulNormal /\
  (yul_abrupt c m).completion = c /\
  (yul_invalid reason m).completion = YulInvalid reason /\
  (yul_pop_result r).completion = r.completion
Proof
  simp[yul_normal_def, yul_abrupt_def, yul_invalid_def,
       yul_pop_result_def]
QED

Theorem yul_fuel_predecessor:
  (n:num) <= k /\ n <> 0 ==> k <> 0 /\ n - 1 <= k - 1
Proof
  decide_tac
QED

Theorem yul_fuel_block_nil[local]:
  !n fns m k.
    (eval_yul_block n fns [] m).completion <> YulOutOfFuel /\ n <= k ==>
    eval_yul_block k fns [] m = eval_yul_block n fns [] m
Proof
  once_rewrite_tac[eval_yul_block_def] >> simp[]
QED

Theorem yul_fuel_stmt_block[local]:
  !n fns ss m.
    (!k. (eval_yul_block n fns ss (yul_push_scope m)).completion <>
          YulOutOfFuel /\ n <= k ==>
         eval_yul_block k fns ss (yul_push_scope m) =
         eval_yul_block n fns ss (yul_push_scope m)) ==>
    !k. (eval_yul_stmt n fns (YulBlock ss) m).completion <>
         YulOutOfFuel /\ n <= k ==>
        eval_yul_stmt k fns (YulBlock ss) m =
        eval_yul_stmt n fns (YulBlock ss) m
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  once_rewrite_tac[eval_yul_block_def] >> simp[] >> strip_tac >>
  first_x_assum drule_all >> simp[]
QED

Theorem yul_fuel_expr_base[local]:
  (!n fns l m k.
    yul_running (eval_yul_expr n fns (YulLit l) m) /\ n <= k ==>
    eval_yul_expr k fns (YulLit l) m = eval_yul_expr n fns (YulLit l) m) /\
  (!n fns x m k.
    yul_running (eval_yul_expr n fns (YulName x) m) /\ n <= k ==>
    eval_yul_expr k fns (YulName x) m = eval_yul_expr n fns (YulName x) m) /\
  (!n fns m k.
    yul_running (eval_yul_args n fns [] m) /\ n <= k ==>
    eval_yul_args k fns [] m = eval_yul_args n fns [] m)
Proof
  once_rewrite_tac[eval_yul_block_def] >> simp[]
QED

Theorem yul_fuel_expr_builtin[local]:
  !n fns op args m.
    (!k. yul_running (eval_yul_args n fns (yul_builtin_value_args op args) m) /\ n <= k ==>
         eval_yul_args k fns (yul_builtin_value_args op args) m = eval_yul_args n fns (yul_builtin_value_args op args) m) ==>
    !k. yul_running (eval_yul_expr n fns (YulBuiltin op args) m) /\ n <= k ==>
        eval_yul_expr k fns (YulBuiltin op args) m =
        eval_yul_expr n fns (YulBuiltin op args) m
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  once_rewrite_tac[eval_yul_block_def] >>
  Cases_on `eval_yul_args n fns (yul_builtin_value_args op args) m` >> simp[yul_running_def] >>
  strip_tac >> first_x_assum (qspec_then `k` mp_tac) >>
  simp[yul_running_def] >> disch_then SUBST1_TAC >> simp[]
QED

Theorem yul_fuel_cases_nil[local]:
  !n fns v default m.
    (!k. (eval_yul_block n fns default (yul_push_scope m)).completion <>
          YulOutOfFuel /\ n <= k ==>
         eval_yul_block k fns default (yul_push_scope m) =
         eval_yul_block n fns default (yul_push_scope m)) ==>
    !k. (eval_yul_cases n fns v [] default m).completion <> YulOutOfFuel /\ n <= k ==>
        eval_yul_cases k fns v [] default m = eval_yul_cases n fns v [] default m
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  once_rewrite_tac[eval_yul_block_def] >> simp[] >> strip_tac >>
  first_x_assum drule_all >> simp[]
QED

Theorem yul_fuel_cases_cons[local]:
  !n fns v lit body rest default m.
    (!w. yul_literal_value lit = SOME w /\ w <> v ==>
      !k. (eval_yul_cases n fns v rest default m).completion <> YulOutOfFuel /\ n <= k ==>
          eval_yul_cases k fns v rest default m = eval_yul_cases n fns v rest default m) /\
    (!w. yul_literal_value lit = SOME w /\ w = v ==>
      !k. (eval_yul_block n fns body (yul_push_scope m)).completion <> YulOutOfFuel /\ n <= k ==>
          eval_yul_block k fns body (yul_push_scope m) =
          eval_yul_block n fns body (yul_push_scope m)) ==>
    !k. (eval_yul_cases n fns v ((lit,body)::rest) default m).completion <> YulOutOfFuel /\ n <= k ==>
        eval_yul_cases k fns v ((lit,body)::rest) default m =
        eval_yul_cases n fns v ((lit,body)::rest) default m
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  once_rewrite_tac[eval_yul_block_def] >>
  Cases_on `yul_literal_value lit` >> simp[] >>
  rename1 `yul_literal_value lit = SOME w` >>
  Cases_on `w = v` >> gvs[] >> strip_tac >>
  first_x_assum drule_all >> simp[]
QED

Theorem yul_fuel_args_cons[local]:
  !n fns a args m.
    (!vs m'. eval_yul_args n fns args m = EvalValues vs m' ==>
      !k. yul_running (eval_yul_expr n fns a m') /\ n <= k ==>
          eval_yul_expr k fns a m' = eval_yul_expr n fns a m') /\
    (!k. yul_running (eval_yul_args n fns args m) /\ n <= k ==>
         eval_yul_args k fns args m = eval_yul_args n fns args m) ==>
    !k. yul_running (eval_yul_args n fns (a::args) m) /\ n <= k ==>
        eval_yul_args k fns (a::args) m = eval_yul_args n fns (a::args) m
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  once_rewrite_tac[eval_yul_block_def] >>
  Cases_on `eval_yul_args n fns args m` >> gvs[yul_running_def] >>
  strip_tac >> gvs[] >>
  rename1 `eval_yul_expr n fns a m'` >>
  Cases_on `eval_yul_expr n fns a m'` >> gvs[yul_running_def]
QED

Theorem yul_fuel_expr_apply[local]:
  !n fns f args m.
    (!vs m'. n <> 0 /\ eval_yul_args n fns args m = EvalValues vs m' ==>
      !k. yul_running (invoke_yul (n-1) fns f vs m') /\ n-1 <= k ==>
          invoke_yul k fns f vs m' = invoke_yul (n-1) fns f vs m') /\
    (n <> 0 ==>
      !k. yul_running (eval_yul_args n fns args m) /\ n <= k ==>
          eval_yul_args k fns args m = eval_yul_args n fns args m) ==>
    !k. yul_running (eval_yul_expr n fns (YulApply f args) m) /\ n <= k ==>
        eval_yul_expr k fns (YulApply f args) m =
        eval_yul_expr n fns (YulApply f args) m
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  once_rewrite_tac[eval_yul_block_def] >>
  Cases_on `n = 0` >> gvs[yul_running_def] >>
  Cases_on `eval_yul_args n fns args m` >> gvs[yul_running_def] >>
  strip_tac >> drule_all yul_fuel_predecessor >> strip_tac >> gvs[]
QED

Theorem yul_fuel_block_cons[local]:
  !n fns s ss m.
    (!r. r = eval_yul_stmt n fns s m /\ r.completion = YulNormal ==>
      !k. (eval_yul_block n fns ss r.machine).completion <> YulOutOfFuel /\ n <= k ==>
          eval_yul_block k fns ss r.machine = eval_yul_block n fns ss r.machine) /\
    (!k. (eval_yul_stmt n fns s m).completion <> YulOutOfFuel /\ n <= k ==>
         eval_yul_stmt k fns s m = eval_yul_stmt n fns s m) ==>
    !k. (eval_yul_block n fns (s::ss) m).completion <> YulOutOfFuel /\ n <= k ==>
        eval_yul_block k fns (s::ss) m = eval_yul_block n fns (s::ss) m
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  once_rewrite_tac[eval_yul_block_def] >> simp_tac (srw_ss()) [] >>
  Cases_on `(eval_yul_stmt n fns s m).completion = YulNormal` >> gvs[] >>
  strip_tac >> gvs[]
QED

Theorem yul_fuel_stmt_base[local]:
  (!n fns name params results body m k.
    (eval_yul_stmt n fns (YulFunction name params results body) m).completion <> YulOutOfFuel /\ n <= k ==>
    eval_yul_stmt k fns (YulFunction name params results body) m =
    eval_yul_stmt n fns (YulFunction name params results body) m) /\
  (!n fns m k. (eval_yul_stmt n fns YulBreak m).completion <> YulOutOfFuel /\ n <= k ==>
    eval_yul_stmt k fns YulBreak m = eval_yul_stmt n fns YulBreak m) /\
  (!n fns m k. (eval_yul_stmt n fns YulContinue m).completion <> YulOutOfFuel /\ n <= k ==>
    eval_yul_stmt k fns YulContinue m = eval_yul_stmt n fns YulContinue m) /\
  (!n fns m k. (eval_yul_stmt n fns YulLeave m).completion <> YulOutOfFuel /\ n <= k ==>
    eval_yul_stmt k fns YulLeave m = eval_yul_stmt n fns YulLeave m)
Proof
  once_rewrite_tac[eval_yul_block_def] >> simp[]
QED

Theorem yul_fuel_stmt_let[local]:
  !n fns names value m.
    (!e. value = SOME e ==>
      !k. yul_running (eval_yul_expr n fns e m) /\ n <= k ==>
          eval_yul_expr k fns e m = eval_yul_expr n fns e m) ==>
    !k. (eval_yul_stmt n fns (YulLet names value) m).completion <> YulOutOfFuel /\ n <= k ==>
        eval_yul_stmt k fns (YulLet names value) m = eval_yul_stmt n fns (YulLet names value) m
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  once_rewrite_tac[eval_yul_block_def] >>
  Cases_on `value` >> gvs[] >> rename1 `eval_yul_expr n fns e m` >>
  Cases_on `eval_yul_expr n fns e m` >> gvs[yul_running_def] >> strip_tac >> gvs[]
QED

Theorem yul_fuel_stmt_assign[local]:
  !n fns names e m.
    (!k. yul_running (eval_yul_expr n fns e m) /\ n <= k ==>
         eval_yul_expr k fns e m = eval_yul_expr n fns e m) ==>
    !k. (eval_yul_stmt n fns (YulAssign names e) m).completion <> YulOutOfFuel /\ n <= k ==>
        eval_yul_stmt k fns (YulAssign names e) m = eval_yul_stmt n fns (YulAssign names e) m
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  once_rewrite_tac[eval_yul_block_def] >>
  Cases_on `eval_yul_expr n fns e m` >> gvs[yul_running_def] >> strip_tac >> gvs[]
QED

Theorem yul_fuel_stmt_expr[local]:
  !n fns e m.
    (!k. yul_running (eval_yul_expr n fns e m) /\ n <= k ==>
         eval_yul_expr k fns e m = eval_yul_expr n fns e m) ==>
    !k. (eval_yul_stmt n fns (YulExprStmt e) m).completion <> YulOutOfFuel /\ n <= k ==>
        eval_yul_stmt k fns (YulExprStmt e) m = eval_yul_stmt n fns (YulExprStmt e) m
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  once_rewrite_tac[eval_yul_block_def] >>
  Cases_on `eval_yul_expr n fns e m` >> gvs[yul_running_def] >> strip_tac >> gvs[]
QED

Theorem yul_fuel_stmt_if[local]:
  !n fns c body m.
    (!vs m' v tail. eval_yul_expr n fns c m = EvalValues vs m' /\
      vs = v::tail /\ tail = [] /\ v <> 0w ==>
      !k. (eval_yul_block n fns body (yul_push_scope m')).completion <> YulOutOfFuel /\ n <= k ==>
          eval_yul_block k fns body (yul_push_scope m') = eval_yul_block n fns body (yul_push_scope m')) /\
    (!k. yul_running (eval_yul_expr n fns c m) /\ n <= k ==>
         eval_yul_expr k fns c m = eval_yul_expr n fns c m) ==>
    !k. (eval_yul_stmt n fns (YulIf c body) m).completion <> YulOutOfFuel /\ n <= k ==>
        eval_yul_stmt k fns (YulIf c body) m = eval_yul_stmt n fns (YulIf c body) m
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  once_rewrite_tac[eval_yul_block_def] >>
  Cases_on `eval_yul_expr n fns c m` >> gvs[yul_running_def] >>
  rename1 `EvalValues vs m'` >>
  Cases_on `vs` >> gvs[] >> rename1 `EvalValues (v::tail) m'` >>
  Cases_on `tail` >> gvs[] >> Cases_on `v = 0w` >> gvs[] >> strip_tac >> gvs[]
QED

Theorem yul_fuel_stmt_switch[local]:
  !n fns e cases default m.
    (!vs m' v tail. eval_yul_expr n fns e m = EvalValues vs m' /\
      vs = v::tail /\ tail = [] ==>
      !k. (eval_yul_cases n fns v cases default m').completion <> YulOutOfFuel /\ n <= k ==>
          eval_yul_cases k fns v cases default m' = eval_yul_cases n fns v cases default m') /\
    (!k. yul_running (eval_yul_expr n fns e m) /\ n <= k ==>
         eval_yul_expr k fns e m = eval_yul_expr n fns e m) ==>
    !k. (eval_yul_stmt n fns (YulSwitch e cases default) m).completion <> YulOutOfFuel /\ n <= k ==>
        eval_yul_stmt k fns (YulSwitch e cases default) m = eval_yul_stmt n fns (YulSwitch e cases default) m
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  once_rewrite_tac[eval_yul_block_def] >>
  Cases_on `eval_yul_expr n fns e m` >> gvs[yul_running_def] >>
  rename1 `EvalValues vs m'` >>
  Cases_on `vs` >> gvs[] >> rename1 `EvalValues (v::tail) m'` >>
  Cases_on `tail` >> gvs[] >> strip_tac >> gvs[]
QED

Theorem yul_fuel_stmt_for[local]:
  !n fns init cond post body m.
    (!m1 r. m1 = yul_push_scope m /\ r = eval_yul_block n fns init m1 /\
      r.completion = YulNormal ==>
      !k. (eval_yul_loop n fns cond post body r.machine).completion <> YulOutOfFuel /\ n <= k ==>
          eval_yul_loop k fns cond post body r.machine = eval_yul_loop n fns cond post body r.machine) /\
    (!m1. m1 = yul_push_scope m ==>
      !k. (eval_yul_block n fns init m1).completion <> YulOutOfFuel /\ n <= k ==>
          eval_yul_block k fns init m1 = eval_yul_block n fns init m1) ==>
    !k. (eval_yul_stmt n fns (YulFor init cond post body) m).completion <> YulOutOfFuel /\ n <= k ==>
        eval_yul_stmt k fns (YulFor init cond post body) m = eval_yul_stmt n fns (YulFor init cond post body) m
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  once_rewrite_tac[eval_yul_block_def] >> simp_tac (srw_ss()) [] >>
  Cases_on `(eval_yul_block n fns init (yul_push_scope m)).completion = YulNormal` >>
  gvs[] >> strip_tac >> gvs[]
QED

Theorem yul_fuel_invoke[local]:
  !n fns name args m.
    (!fd m1. n <> 0 /\ FLOOKUP fns name = SOME fd /\
      ~(LENGTH fd.function_params <> LENGTH args) /\
      m1 = yul_push_frame fd.function_params args fd.function_results m ==>
      !k. (eval_yul_block (n-1) fns fd.function_body m1).completion <> YulOutOfFuel /\ n-1 <= k ==>
          eval_yul_block k fns fd.function_body m1 = eval_yul_block (n-1) fns fd.function_body m1) ==>
    !k. yul_running (invoke_yul n fns name args m) /\ n <= k ==>
        invoke_yul k fns name args m = invoke_yul n fns name args m
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  once_rewrite_tac[eval_yul_block_def] >>
  Cases_on `n = 0` >> gvs[yul_running_def] >>
  Cases_on `k = 0` >- simp[] >>
  Cases_on `FLOOKUP fns name` >> gvs[] >> rename1 `SOME fd` >>
  Cases_on `LENGTH fd.function_params = LENGTH args` >> gvs[] >>
  qmatch_goalsub_abbrev_tac `eval_yul_block (n-1) fns fd.function_body m1` >>
  Cases_on `(eval_yul_block (n-1) fns fd.function_body m1).completion = YulNormal \/
            (eval_yul_block (n-1) fns fd.function_body m1).completion = YulLeave` >>
  gvs[yul_running_def] >> strip_tac >>
  drule_all yul_fuel_predecessor >> strip_tac >> gvs[]
QED

Theorem yul_fuel_loop[local]:
  !n fns cond post body m.
    (!vs m' v tail rb rp.
      eval_yul_expr n fns cond m = EvalValues vs m' /\ vs = v::tail /\ tail = [] /\ v <> 0w /\
      rb = yul_pop_result (eval_yul_block n fns body (yul_push_scope m')) /\
      rb.completion <> YulBreak /\ ~(rb.completion <> YulNormal /\ rb.completion <> YulContinue) /\
      rp = yul_pop_result (eval_yul_block n fns post (yul_push_scope rb.machine)) /\
      ~(rp.completion = YulBreak \/ rp.completion = YulContinue) /\
      ~(rp.completion <> YulNormal) /\ n <> 0 ==>
      !k. (eval_yul_loop (n-1) fns cond post body rp.machine).completion <> YulOutOfFuel /\ n-1 <= k ==>
          eval_yul_loop k fns cond post body rp.machine = eval_yul_loop (n-1) fns cond post body rp.machine) /\
    (!vs m' v tail rb.
      eval_yul_expr n fns cond m = EvalValues vs m' /\ vs = v::tail /\ tail = [] /\ v <> 0w /\
      rb = yul_pop_result (eval_yul_block n fns body (yul_push_scope m')) /\
      rb.completion <> YulBreak /\ ~(rb.completion <> YulNormal /\ rb.completion <> YulContinue) ==>
      !k. (eval_yul_block n fns post (yul_push_scope rb.machine)).completion <> YulOutOfFuel /\ n <= k ==>
          eval_yul_block k fns post (yul_push_scope rb.machine) = eval_yul_block n fns post (yul_push_scope rb.machine)) /\
    (!vs m' v tail.
      eval_yul_expr n fns cond m = EvalValues vs m' /\ vs = v::tail /\ tail = [] /\ v <> 0w ==>
      !k. (eval_yul_block n fns body (yul_push_scope m')).completion <> YulOutOfFuel /\ n <= k ==>
          eval_yul_block k fns body (yul_push_scope m') = eval_yul_block n fns body (yul_push_scope m')) /\
    (!k. yul_running (eval_yul_expr n fns cond m) /\ n <= k ==>
         eval_yul_expr k fns cond m = eval_yul_expr n fns cond m) ==>
    !k. (eval_yul_loop n fns cond post body m).completion <> YulOutOfFuel /\ n <= k ==>
        eval_yul_loop k fns cond post body m = eval_yul_loop n fns cond post body m
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  once_rewrite_tac[eval_yul_block_def] >>
  Cases_on `eval_yul_expr n fns cond m` >> gvs[yul_running_def] >>
  rename1 `EvalValues vs m'` >>
  Cases_on `vs` >> gvs[] >> rename1 `EvalValues (v::tail) m'` >>
  Cases_on `tail` >> gvs[] >> Cases_on `v = 0w` >> gvs[] >>
  qmatch_goalsub_abbrev_tac `B.completion = YulBreak` >>
  qmatch_goalsub_abbrev_tac `yul_pop_scope rb.machine` >>
  qabbrev_tac `P = eval_yul_block n fns post (yul_push_scope rb.machine)` >>
  qabbrev_tac `rp = yul_pop_result P` >>
  Cases_on `B.completion = YulBreak`
  >- (simp[] >> strip_tac >> simp[Abbr `rb`]) >>
  Cases_on `B.completion <> YulNormal /\ B.completion <> YulContinue`
  >- (simp[Abbr `rb`] >> strip_tac >> simp[]) >>
  `B.completion <> YulOutOfFuel` by
    (Cases_on `B.completion` >> gvs[]) >>
  strip_tac >>
  simp[] >>
  Cases_on `P.completion <> YulNormal`
  >- (`P.completion <> YulOutOfFuel` by (Cases_on `P.completion` >> gvs[Abbr `rp`]) >>
      gvs[Abbr `rp`]) >>
  Cases_on `n = 0` >> gvs[] >>
  drule_all yul_fuel_predecessor >> strip_tac >>
  simp[Abbr `rp`]
QED

Theorem eval_yul_fuel_stable:
  (∀n fns ss m k.
     (eval_yul_block n fns ss m).completion ≠ YulOutOfFuel ∧ n ≤ k ⇒
     eval_yul_block k fns ss m = eval_yul_block n fns ss m) ∧
  (∀n fns s m k.
     (eval_yul_stmt n fns s m).completion ≠ YulOutOfFuel ∧ n ≤ k ⇒
     eval_yul_stmt k fns s m = eval_yul_stmt n fns s m) ∧
  (∀n fns e m k.
     yul_running (eval_yul_expr n fns e m) ∧ n ≤ k ⇒
     eval_yul_expr k fns e m = eval_yul_expr n fns e m) ∧
  (∀n fns es m k.
     yul_running (eval_yul_args n fns es m) ∧ n ≤ k ⇒
     eval_yul_args k fns es m = eval_yul_args n fns es m) ∧
  (∀n fns cond post body m k.
     (eval_yul_loop n fns cond post body m).completion ≠ YulOutOfFuel ∧
     n ≤ k ⇒
     eval_yul_loop k fns cond post body m =
     eval_yul_loop n fns cond post body m) ∧
  (∀n fns v cases default m k.
     (eval_yul_cases n fns v cases default m).completion ≠ YulOutOfFuel ∧
     n ≤ k ⇒
     eval_yul_cases k fns v cases default m =
     eval_yul_cases n fns v cases default m) ∧
  (∀n fns name args m k.
     yul_running (invoke_yul n fns name args m) ∧ n ≤ k ⇒
     invoke_yul k fns name args m = invoke_yul n fns name args m)
Proof
  ho_match_mp_tac eval_yul_block_ind >> rpt conj_tac
  >- MATCH_ACCEPT_TAC yul_fuel_block_nil
  >- MATCH_ACCEPT_TAC yul_fuel_block_cons
  >- MATCH_ACCEPT_TAC yul_fuel_stmt_block
  >- MATCH_ACCEPT_TAC (cj 1 yul_fuel_stmt_base)
  >- MATCH_ACCEPT_TAC yul_fuel_stmt_let
  >- MATCH_ACCEPT_TAC yul_fuel_stmt_assign
  >- MATCH_ACCEPT_TAC yul_fuel_stmt_if
  >- MATCH_ACCEPT_TAC yul_fuel_stmt_switch
  >- MATCH_ACCEPT_TAC yul_fuel_stmt_for
  >- MATCH_ACCEPT_TAC (cj 2 yul_fuel_stmt_base)
  >- MATCH_ACCEPT_TAC (cj 3 yul_fuel_stmt_base)
  >- MATCH_ACCEPT_TAC (cj 4 yul_fuel_stmt_base)
  >- MATCH_ACCEPT_TAC yul_fuel_stmt_expr
  >- MATCH_ACCEPT_TAC (cj 1 yul_fuel_expr_base)
  >- MATCH_ACCEPT_TAC (cj 2 yul_fuel_expr_base)
  >- MATCH_ACCEPT_TAC yul_fuel_expr_builtin
  >- MATCH_ACCEPT_TAC yul_fuel_expr_apply
  >- MATCH_ACCEPT_TAC (cj 3 yul_fuel_expr_base)
  >- MATCH_ACCEPT_TAC yul_fuel_args_cons
  >- MATCH_ACCEPT_TAC yul_fuel_loop
  >- MATCH_ACCEPT_TAC yul_fuel_cases_nil
  >- MATCH_ACCEPT_TAC yul_fuel_cases_cons
  >> MATCH_ACCEPT_TAC yul_fuel_invoke
QED

(* One call's own form of the same fact, which is the shape a per-function
 * theorem's Yul side has: the run at a fuel large enough for it is the run at
 * any larger fuel.  A caller that has evaluated the body at a numeral fuel
 * has nothing left to say about the bound it chose. *)
Theorem invoke_yul_fuel_stable:
  ∀n fns name args m k. yul_running (invoke_yul n fns name args m) ∧ n ≤ k ⇒
  invoke_yul k fns name args m = invoke_yul n fns name args m
Proof
  MATCH_ACCEPT_TAC (List.last (CONJUNCTS eval_yul_fuel_stable))
QED

(* What a statement's result is handed on as: a block tests the result of one
 * statement and runs the rest of the body on it, and an expression's result is
 * what a statement branches on.  A body that has to be built once per outcome
 * rather than once per use of a bound name pushes the function it is being
 * handed to inside the case, which says the two are the same term.  The
 * distributions themselves are not stated here: `TypeBase.case_rand_of` has
 * them for every datatype, on the case the evaluator's own clauses leave
 * behind, and the conversion takes them from there. *)

(* A result the evaluator's own clauses do not decide, whose scrutinee is itself
 * a case: the outer case is pushed into the inner one, so that a branch the
 * inner case decides -- a lookup's NONE, which the evaluator answers with a
 * literal `YulInvalid` -- is decided here rather than left standing with the
 * rest of the body inside it.  Without this, a statement whose result is not
 * decided by one of its own equations leaves the body's continuation in the
 * branches of two nested cases, and neither branch is decided, so both survive
 * and a body of k such statements comes out at about 2^k times the size.
 *
 * The three inner cases are the ones the evaluator reaches: a lookup answers
 * with an `option`, `eval_yul_args` and the argument scanners case over a
 * `list`, and a statement over an expression's result cases on a
 * `yul_expr_result` again. *)
Theorem yul_expr_result_CASE_CASE:
  ∀X A B b1 b2.
    yul_expr_result_CASE (yul_expr_result_CASE X A B) b1 b2 =
    yul_expr_result_CASE X
      (λvs m. yul_expr_result_CASE (A vs m) b1 b2)
      (λc m. yul_expr_result_CASE (B c m) b1 b2)
Proof
  rw [] >> Cases_on `X` >> simp [yul_expr_result_case_def]
QED

Theorem yul_expr_result_CASE_option:
  ∀x n s b1 b2.
    yul_expr_result_CASE (option_CASE x n s) b1 b2 =
    option_CASE x (yul_expr_result_CASE n b1 b2)
      (λv. yul_expr_result_CASE (s v) b1 b2)
Proof
  rw [] >> Cases_on `x` >> simp [optionTheory.option_case_def]
QED

Theorem yul_expr_result_CASE_list:
  ∀l n c b1 b2.
    yul_expr_result_CASE (list_CASE l n c) b1 b2 =
    list_CASE l (yul_expr_result_CASE n b1 b2)
      (λh t. yul_expr_result_CASE (c h t) b1 b2)
Proof
  rw [] >> Cases_on `l` >> simp [listTheory.list_case_def]
QED

(* A case on a conditional, pushed into its branches.  At a symbolic fuel each
 * call the body makes is `if n = 0 then EvalAbrupt YulOutOfFuel m else
 * invoke_yul (n - 1) ...`, and the case on it reaches the call only once it
 * is inside the else branch. *)
Theorem yul_expr_result_CASE_if:
  ∀g t e b1 b2.
    yul_expr_result_CASE (if g then t else e) b1 b2 =
    if g then yul_expr_result_CASE t b1 b2
    else yul_expr_result_CASE e b1 b2
Proof
  rw []
QED

(* The case in a conditional's *test*, pushed in: the case comes to the top and
 * each of its branches carries the conditional, on what that branch holds.
 *
 * A statement whose own evaluation is a decision -- a guard the evaluator
 * cannot settle because the call in it is folded, `if <the call's value> then
 * <the invalid answer> else <the normal one>` -- leaves the case in the test,
 * which is the one place the continuation's push (`COND_RAND`) cannot reach:
 * the continuation goes into the conditional's two branches, both of which
 * keep it, and the branch the evaluator's own literal would have dropped is
 * only decided once the case is outside.  A body of k such guards is 2^k times
 * the size without this, and linear with it. *)
Theorem yul_expr_result_CASE_cond:
  ∀X b1 b2 t e.
    (if yul_expr_result_CASE X b1 b2 then t else e) =
    yul_expr_result_CASE X
      (λvs m. if b1 vs m then t else e)
      (λc m. if b2 c m then t else e)
Proof
  Cases_on `X` >> simp [yul_expr_result_case_def]
QED

(* A call that ends abruptly never ends `YulNormal`.  Read off the call's own
 * clause: the abrupt answers it can give are out of fuel, an unknown function,
 * a bad arity, and the callee's own completion, which it tests for `YulNormal`
 * (and for `YulLeave`) before it takes that branch. *)
Theorem invoke_yul_abrupt_neq_normal:
  invoke_yul n fns name args m = EvalAbrupt c m' ⇒ c ≠ YulNormal
Proof
  rw [eval_yul_block_def] >> BasicProvers.every_case_tac >> gvs []
QED

(* So the branch a caller's own continuation puts on a call's abrupt outcome is
 * dead, and a body handed to one -- `let r = <call> in if r.completion =
 * YulNormal then <the rest> else r` -- is just that outcome.  Stated on the
 * lifted case the block's clause leaves behind, with the continuation as a
 * function of the case's own variable and machine, which is the shape the
 * splitting conv hands it. *)
Theorem yul_expr_result_CASE_invoke_abrupt:
  ∀n fns name args m b1 T.
    yul_expr_result_CASE (invoke_yul n fns name args m) b1
      (λc m'. if (yul_abrupt c m').completion = YulNormal then T c m'
              else yul_abrupt c m') =
    yul_expr_result_CASE (invoke_yul n fns name args m) b1
      (λc m'. yul_abrupt c m')
Proof
  rw [] >> Cases_on `invoke_yul n fns name args m` >>
  imp_res_tac invoke_yul_abrupt_neq_normal >>
  gvs [yul_abrupt_def, yul_expr_result_case_def]
QED

(* The same, with the outcome written out as the record it is.  A compute set
 * that has the helper unfolded hands the branch the record itself, and the test
 * on it is still unreduced when the rule runs, so this is the shape the rule
 * sees for a call inside a converted body. *)
Theorem yul_expr_result_CASE_invoke_abrupt_lit:
  ∀n fns name args m b1 T.
    yul_expr_result_CASE (invoke_yul n fns name args m) b1
      (λc m'. if (<|completion := c; machine := m'|>).completion = YulNormal
              then T c m' else <|completion := c; machine := m'|>) =
    yul_expr_result_CASE (invoke_yul n fns name args m) b1
      (λc m'. <|completion := c; machine := m'|>)
Proof
  rw [] >> Cases_on `invoke_yul n fns name args m` >>
  imp_res_tac invoke_yul_abrupt_neq_normal >>
  gvs [yul_expr_result_case_def]
QED

(* The same again with the machine a function of the case's own variable and
 * machine rather than the branch's machine as it stands, which is what a branch
 * that has already written to it -- `yul_pop_result`, over a branch's block --
 * hands the record.  The test reads the completion alone, so the machine is
 * irrelevant to it and the branch is still the record itself; `_lit` is this
 * with `M` the second projection, kept as the statement a caller that has the
 * branch's own machine can rewrite with directly. *)
Theorem yul_expr_result_CASE_invoke_abrupt_record:
  ∀n fns name args m b1 T M.
    yul_expr_result_CASE (invoke_yul n fns name args m) b1
      (λc m'. if (<|completion := c; machine := M c m'|>).completion = YulNormal
              then T c m' else <|completion := c; machine := M c m'|>) =
    yul_expr_result_CASE (invoke_yul n fns name args m) b1
      (λc m'. <|completion := c; machine := M c m'|>)
Proof
  rw [] >> Cases_on `invoke_yul n fns name args m` >>
  imp_res_tac invoke_yul_abrupt_neq_normal >>
  gvs [yul_expr_result_case_def]
QED

(* The same again for a branch whose test is the completion alone, which is the
 * shape a case reaches once the field read above has taken the record apart. *)
Theorem yul_expr_result_CASE_invoke_abrupt_cond:
  ∀n fns name args m b1 T E.
    yul_expr_result_CASE (invoke_yul n fns name args m) b1
      (λc m'. if c = YulNormal then T c m' else E c m') =
    yul_expr_result_CASE (invoke_yul n fns name args m) b1
      (λc m'. E c m')
Proof
  rw [] >> Cases_on `invoke_yul n fns name args m` >>
  imp_res_tac invoke_yul_abrupt_neq_normal >>
  gvs [yul_expr_result_case_def]
QED

Theorem run_yul_fuel_stable:
  run_yul n code m = r ∧ r.completion ≠ YulOutOfFuel ∧ n ≤ k ⇒
  run_yul k code m = r
Proof
  rw[run_yul_def] >> metis_tac[eval_yul_fuel_stable]
QED

(* ---------------------------------------------------------------------------
   What a call hands back: the caller's own scope stack, and as many values as
   the callee declares results.

   A call's frame is the callee's alone, so the machine a call returns differs
   from the caller's only in the fields the callee itself wrote: its scope
   stack is the caller's, unchanged.  And the values it returns are the
   callee's result names read out of that frame, one apiece, so their number is
   the callee's -- known from the function table, and the reason a caller's
   binding of them can be resolved at all.
 ---------------------------------------------------------------------------*)

Theorem invoke_yul_scopes:
  (∀n fns name args m vals m'.
     invoke_yul n fns name args m = EvalValues vals m' ⇒ m'.scopes = m.scopes) ∧
  (∀n fns name args m c m'.
     invoke_yul n fns name args m = EvalAbrupt c m' ⇒ m'.scopes = m.scopes)
Proof
  conj_tac >> rpt gen_tac >> strip_tac >>
  pop_assum mp_tac >> simp [eval_yul_block_def] >>
  BasicProvers.every_case_tac >> rpt strip_tac >>
  gvs [yulStateTheory.yul_machine_accfupds]
QED

Theorem yul_lookup_names_length:
  ∀nms scopes vals. yul_lookup_names nms scopes = SOME vals ⇒
    LENGTH vals = LENGTH nms
Proof
  Induct_on `nms` >> rw [yul_lookup_names_def] >>
  rename1 `yul_lookup nm scopes` >>
  Cases_on `yul_lookup nm scopes` >> gvs [] >>
  Cases_on `yul_lookup_names nms scopes` >> gvs [] >> metis_tac []
QED

Theorem invoke_yul_values_length:
  ∀n fns name args m vals m' fd.
    FLOOKUP fns name = SOME fd ∧
    invoke_yul n fns name args m = EvalValues vals m' ⇒
    LENGTH vals = LENGTH fd.function_results
Proof
  rpt gen_tac >> strip_tac >>
  pop_assum mp_tac >> simp [eval_yul_block_def] >>
  BasicProvers.every_case_tac >> rpt strip_tac >>
  gvs [] >> imp_res_tac yul_lookup_names_length >> gvs []
QED

(* The spine a call's answer has, off the callee's own result names: a list of
 * a known length is still a variable, and `ZIP` and `list_CASE` match on `::`
 * and `[]`, so a caller binding the answer stays stuck on it however well its
 * length is known.  Taking the names' own shape turns the known length into
 * the constructors the match needs. *)
Definition yul_take_shape_def:
  (yul_take_shape ([] : string list) (vals : bytes32 list) = []) ∧
  (yul_take_shape (nm :: nms) vals = HD vals :: yul_take_shape nms (TL vals))
End

Theorem yul_take_shape_id:
  ∀nms vals. LENGTH nms = LENGTH vals ⇒ yul_take_shape nms vals = vals
Proof
  Induct_on `nms` >> rpt gen_tac >> Cases_on `vals` >>
  gvs [yul_take_shape_def]
QED

(* One rewrite that says both, on the case a caller's split leaves: a branch
 * that reads the answer's spine or the machine's scope stack sees the callee's
 * result names and the caller's own scopes instead.  The two antecedents are
 * what the caller can look up (the table's binding, and the arity the clause
 * itself tests), and the branch functions are arbitrary, so the rule reaches a
 * case wherever the continuation has been pushed into it. *)
(* Rewriting a machine's own scope stack back into it is the machine.  The
 * record package's own `_fupd` equations do the work; what this adds is the
 * single equation the conversion's rule below needs. *)
Theorem yul_machine_scopes_update_self:
  ∀m. m with scopes := m.scopes = m
Proof
  simp [yulStateTheory.yul_machine_component_equality,
        yulStateTheory.yul_machine_accfupds]
QED

Theorem yul_machine_scopes_update_eq:
  ∀m m'. m'.scopes = m.scopes ⇒ m' with scopes := m.scopes = m'
Proof
  rpt gen_tac >> strip_tac >>
  pop_assum (fn th => REWRITE_TAC [GSYM th]) >>
  simp [yul_machine_scopes_update_self]
QED

Theorem yul_expr_result_CASE_invoke_frame:
  ∀n fns name args m b1 b2 fd.
    FLOOKUP fns name = SOME fd ∧ LENGTH fd.function_params = LENGTH args ⇒
    yul_expr_result_CASE (invoke_yul n fns name args m) b1 b2 =
    yul_expr_result_CASE (invoke_yul n fns name args m)
      (λvals m'. b1 (yul_take_shape fd.function_results vals)
                   (m' with scopes := m.scopes))
      b2
Proof
  rw [] >> Cases_on `invoke_yul n fns name args m` >>
  imp_res_tac invoke_yul_values_length >> imp_res_tac invoke_yul_scopes >>
  gvs [yul_take_shape_id, yul_machine_scopes_update_eq]
QED


(* A memory write changes only the memory, whatever the bytes written.  Its
 * clauses recurse on the list, so a write of bytes the evaluator cannot list
 * -- the output a call returned, `TAKE n outcome.call_return` -- stays folded,
 * and these read the other fields through it. *)
Theorem yul_memory_write_fields:
  ∀bs m off.
    (yul_memory_write m off bs).accounts = m.accounts ∧
    (yul_memory_write m off bs).transient = m.transient ∧
    (yul_memory_write m off bs).logs = m.logs ∧
    (yul_memory_write m off bs).self_address = m.self_address ∧
    (yul_memory_write m off bs).caller_address = m.caller_address ∧
    (yul_memory_write m off bs).call_value = m.call_value ∧
    (yul_memory_write m off bs).call_data = m.call_data ∧
    (yul_memory_write m off bs).return_data = m.return_data ∧
    (yul_memory_write m off bs).immutables = m.immutables ∧
    (yul_memory_write m off bs).code = m.code ∧
    (yul_memory_write m off bs).objects = m.objects ∧
    (yul_memory_write m off bs).immutable_offsets = m.immutable_offsets ∧
    (yul_memory_write m off bs).memory_size = m.memory_size ∧
    (yul_memory_write m off bs).gas_limit = m.gas_limit ∧
    (yul_memory_write m off bs).scopes = m.scopes ∧
    (yul_memory_write m off bs).transaction_parameters = m.transaction_parameters ∧
    (yul_memory_write m off bs).original = m.original ∧
    (yul_memory_write m off bs).to_delete = m.to_delete ∧
    (yul_memory_write m off bs).band = m.band
Proof
  Induct >> simp [yul_memory_write_def]
QED

Theorem yul_memory_write_call_context:
  ∀bs m off.
    (yul_memory_write m off bs).static_context = m.static_context ∧
    (yul_memory_write m off bs).call_input = m.call_input
Proof
  Induct >> simp[yul_memory_write_def]
QED

Theorem yul_memory_read_mem:
  ∀k m offset. yul_memory_read m offset k = yul_mem_read m.memory offset k
Proof
  Induct >> simp [yul_memory_read_def, yul_mem_read_def, yul_memory_byte_def]
QED

Theorem yul_memory_write_mem:
  ∀bs m offset.
    yul_memory_write m offset bs = m with memory := yul_mem_write m.memory offset bs
Proof
  Induct >> simp [yul_memory_write_def, yul_mem_write_def,
                  yulStateTheory.yul_machine_component_equality]
QED

(* Inert bands are preserved, and replacing one changes only that field in
   the result. The preservation conjunct supplies the premise at recursive
   calls on an intermediate machine. *)
Overload result_band_replaced[local] =
  “λold new (r : yul_result) (s : yul_result).
     r.machine.band = old ∧
     s = r with machine updated_by (λm. m with band := new)”

Overload expr_band_replaced[local] =
  “λold new r s.
     case r of
       EvalValues vs m => m.band = old ∧ s = EvalValues vs (m with band := new)
     | EvalAbrupt c m => m.band = old ∧ s = EvalAbrupt c (m with band := new)”

Triviality yul_band_update_self[simp]:
  (m : yul_machine) with band := m.band = m
Proof
  simp[yulStateTheory.yul_machine_component_equality]
QED

Triviality yul_memory_region_zero_reserve:
  m.band.reserve = 0 ⇒
  yul_memory_region m p sz =
    (yul_memory_touch m p sz, yul_mem_read m.memory p sz)
Proof
  simp[yul_memory_region_def, yul_memory_touch_def, band_overlaps_def,
       yul_memory_read_mem]
QED

Triviality yul_memory_store_zero_reserve:
  m.band.reserve = 0 ⇒
  yul_memory_store m p sz bs =
    (yul_memory_touch m p sz) with memory := yul_mem_write m.memory p bs
Proof
  simp[yul_memory_store_def, yul_memory_touch_def, band_overlaps_def,
       yul_memory_write_mem]
QED

Theorem yul_call_concrete:
  m.call_input = NONE ⇒
  yul_call (m : yul_machine) (static : bool) (delegate : bool) (gas : bytes32)
           (callee : bytes32) (value : bytes32) (input : bytes32)
           (input_size : bytes32) (output : bytes32) (output_size : bytes32) =
    if yul_memory_in_bounds (w2n input) (w2n input_size) ∧
       yul_memory_in_bounds (w2n output) (w2n output_size) then
      UNCURRY (λm1 args.
        finish_yul_call m1 output output_size
          (if delegate then
             run_delegate_call m1.self_address m1.caller_address
               (w2n m1.call_value) (w2w callee) args m1.static_context
               (MIN (w2n gas) m1.gas_limit) m1.accounts m1.original
               m1.transient m1.transaction_parameters
           else
             run_external_call m1.self_address (w2w callee) args (w2n value)
               (static ∨ m1.static_context) (MIN (w2n gas) m1.gas_limit) m1.accounts m1.original
               m1.transient m1.transaction_parameters))
        (yul_memory_region m (w2n input) (w2n input_size))
    else EvalAbrupt (YulInvalid "unsupported: memory access at or past 2^64") m
Proof
  strip_tac >>
  ‘(FST (yul_memory_region m (w2n input) (w2n input_size))).call_input = NONE’
    by simp[yul_memory_region_def, yul_memory_touch_def] >>
  Cases_on ‘yul_memory_in_bounds (w2n input) (w2n input_size) ∧
            yul_memory_in_bounds (w2n output) (w2n output_size)’ >>
  Cases_on ‘delegate’ >> Cases_on ‘static’ >>
  simp[yul_call_with_result_def, pairTheory.UNCURRY,
       solidityStateTheory.select_source_call_def, solidityStateTheory.concrete_source_call_def] >>
  qmatch_goalsub_abbrev_tac ‘option_CASE result _ _’ >>
  Cases_on ‘result’ >> simp[finish_yul_call_def, pairTheory.UNCURRY] >>
  simp[yul_memory_store_def, yul_memory_touch_def, yul_memory_write_mem,
       yulStateTheory.yul_machine_component_equality]
QED

Theorem yul_create_concrete:
  m.call_input = NONE ⇒
  yul_create (m : yul_machine) salt value input input_size =
    if yul_memory_in_bounds (w2n input) (w2n input_size) then
      UNCURRY (λm1 initcode.
        case run_create_call m1.self_address salt initcode (w2n value)
               m1.gas_limit m1.accounts m1.original m1.transient
               m1.transaction_parameters of
          NONE => EvalAbrupt (YulInvalid "creation outside the model") m1
        | SOME r =>
            EvalValues [case r.create_address of NONE => 0w | SOME addr => w2w addr]
              (m1 with <| accounts := r.create_accounts;
                          transient := r.create_transient; logs := m1.logs ++ r.create_logs;
                          original := r.create_original; to_delete := m1.to_delete ++ r.create_to_delete;
                          return_data := r.create_return |>))
        (yul_memory_region m (w2n input) (w2n input_size))
    else EvalAbrupt (YulInvalid "unsupported: memory access at or past 2^64") m
Proof
  strip_tac >>
  ‘(FST (yul_memory_region m (w2n input) (w2n input_size))).call_input = NONE’
    by simp[yul_memory_region_def, yul_memory_touch_def] >>
  Cases_on ‘yul_memory_in_bounds (w2n input) (w2n input_size)’ >>
  simp[yul_create_def, pairTheory.UNCURRY, solidityStateTheory.select_source_create_def] >>
  qmatch_goalsub_abbrev_tac ‘option_CASE result _ _’ >>
  Cases_on ‘result’ >> simp[yulStateTheory.yul_machine_component_equality]
QED

Triviality yul_external_zero_reserve:
  (m.band.reserve = 0 ∧ b.reserve = 0 ⇒
   expr_band_replaced m.band b
     (yul_call m static delegate gas callee value inp insz out outsz)
     (yul_call (m with band := b) static delegate gas callee value
        inp insz out outsz)) ∧
  (m.band.reserve = 0 ∧ b.reserve = 0 ⇒
   expr_band_replaced m.band b
     (yul_call_code m gas callee value inp insz out outsz)
     (yul_call_code (m with band := b) gas callee value inp insz out outsz)) ∧
  (m.band.reserve = 0 ∧ b.reserve = 0 ⇒
   expr_band_replaced m.band b
     (yul_create m salt value inp insz)
     (yul_create (m with band := b) salt value inp insz))
Proof
  rpt strip_tac >>
  simp[yul_call_with_result_def, yul_call_code_def, yul_create_def,
       yul_memory_region_zero_reserve, yul_memory_touch_def,
       finish_yul_call_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >>
       gvs[yul_memory_store_zero_reserve, yul_memory_touch_def])
QED

local
  val external_band_simps = SIMP_RULE bool_ss [] yul_external_zero_reserve
in
Triviality eval_yul_builtin_zero_reserve:
  m.band.reserve = 0 ∧ b.reserve = 0 ⇒
  expr_band_replaced m.band b (eval_yul_builtin opc args m)
    (eval_yul_builtin opc args (m with band := b))
Proof
  (* Give each opcode its own tactic steps. *)
  strip_tac >> Cases_on `opc` >>~-
  ([`eval_yul_builtin _ _ _`],
   once_rewrite_tac[eval_yul_builtin_def] >>
   simp[yul_call_mode_ok_def] >>
   CONV_TAC (DEPTH_CONV BETA_CONV) >>
   CONV_TAC BasicProvers.CASE_SIMP_CONV >>
   gvs[yul_mload_def, yul_mstore_def, yul_memory_region_zero_reserve,
       yul_memory_store_zero_reserve, yul_memory_touch_def, external_band_simps,
       yul_sload_def, yul_sstore_def, yul_tload_def, yul_tstore_def,
       yul_return_data_copy_def, yul_self_destruct_def, pairTheory.UNCURRY] >>
   rpt (BasicProvers.CASE_TAC >> gvs[external_band_simps]))
QED
end

Triviality yul_mstore_foldl_zero_reserve:
  ∀offs m b pos v. m.band.reserve = 0 ∧ b.reserve = 0 ⇒
    (FOLDL (λst off. yul_mstore st (pos + off) (v : bytes32)) m offs).band =
      m.band ∧
    FOLDL (λst off. yul_mstore st (pos + off) v) (m with band := b) offs =
      (FOLDL (λst off. yul_mstore st (pos + off) v) m offs) with band := b
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`yul_mstore m (pos + h) v`, `b`, `pos`, `v`] mp_tac) >>
  simp[yul_mstore_def, yul_memory_store_zero_reserve, yul_memory_touch_def]
QED

Triviality yul_set_immutable_zero_reserve:
  m.band.reserve = 0 ∧ b.reserve = 0 ⇒
  (yul_set_immutable name position v m).band = m.band ∧
  yul_set_immutable name position v (m with band := b) =
    (yul_set_immutable name position v m) with band := b
Proof
  strip_tac >>
  mp_tac (Q.SPECL
    [`case FLOOKUP m.immutable_offsets name of NONE => [] | SOME os => os`,
     `m`, `b`, `w2n (position : bytes32)`, `v`] yul_mstore_foldl_zero_reserve) >>
  simp[yul_set_immutable_def] >> strip_tac >> simp[]
QED

Triviality eval_yul_builtin_call_zero_reserve:
  m.band.reserve = 0 ∧ b.reserve = 0 ⇒
  expr_band_replaced m.band b (eval_yul_builtin_call opc args vs m)
    (eval_yul_builtin_call opc args vs (m with band := b))
Proof
  strip_tac >> Cases_on `yul_call_budget opc args` >>
  gvs[eval_yul_builtin_call_def, SIMP_RULE bool_ss [] eval_yul_builtin_zero_reserve] >>
  Cases_on `opc` >> simp[SIMP_RULE bool_ss [] eval_yul_builtin_zero_reserve] >>
  rpt (BasicProvers.CASE_TAC >>
       gvs[SIMP_RULE bool_ss [] eval_yul_builtin_zero_reserve,
           yul_set_immutable_zero_reserve]) >>
  metis_tac[yul_set_immutable_zero_reserve]
QED

Triviality yul_binding_band:
  result_band_replaced m.band b (yul_bind names vs m)
    (yul_bind names vs (m with band := b)) ∧
  result_band_replaced m.band b (yul_assign names vs m)
    (yul_assign names vs (m with band := b))
Proof
  simp[yul_bind_def, yul_assign_def, yul_normal_def, yul_abrupt_def,
       yul_invalid_def] >>
  rpt (BasicProvers.CASE_TAC >> simp[])
QED

Triviality yul_builtin_call_band:
  m.band = old ∧ m.band.reserve = 0 ∧ b.reserve = 0 ⇒
  expr_band_replaced old b (eval_yul_builtin_call opc args vs m)
    (eval_yul_builtin_call opc args vs (m with band := b))
Proof
  simp[] >> metis_tac[eval_yul_builtin_call_zero_reserve]
QED

local
  val eval_band_simps = LIST_CONJ
    [yul_normal_def, yul_abrupt_def, yul_invalid_def,
     yul_pop_result_def, yul_push_scope_def, yul_pop_scope_def,
     yul_push_frame_def, SIMP_RULE bool_ss [] yul_binding_band,
     SIMP_RULE bool_ss [] yul_builtin_call_band]
in
Theorem eval_yul_zero_reserve:
  ∀b. b.reserve = 0 ⇒
    (∀n fns ss m. m.band.reserve = 0 ⇒
       result_band_replaced m.band b (eval_yul_block n fns ss m)
         (eval_yul_block n fns ss (m with band := b))) ∧
    (∀n fns s m. m.band.reserve = 0 ⇒
       result_band_replaced m.band b (eval_yul_stmt n fns s m)
         (eval_yul_stmt n fns s (m with band := b))) ∧
    (∀n fns e m. m.band.reserve = 0 ⇒
       expr_band_replaced m.band b (eval_yul_expr n fns e m)
         (eval_yul_expr n fns e (m with band := b))) ∧
    (∀n fns es m. m.band.reserve = 0 ⇒
       expr_band_replaced m.band b (eval_yul_args n fns es m)
         (eval_yul_args n fns es (m with band := b))) ∧
    (∀n fns cond post body m. m.band.reserve = 0 ⇒
       result_band_replaced m.band b (eval_yul_loop n fns cond post body m)
         (eval_yul_loop n fns cond post body (m with band := b))) ∧
    (∀n fns v cases default m. m.band.reserve = 0 ⇒
       result_band_replaced m.band b (eval_yul_cases n fns v cases default m)
         (eval_yul_cases n fns v cases default (m with band := b))) ∧
    (∀n fns name args m. m.band.reserve = 0 ⇒
       expr_band_replaced m.band b (invoke_yul n fns name args m)
         (invoke_yul n fns name args (m with band := b)))
Proof
  gen_tac >> disch_tac >> ho_match_mp_tac eval_yul_block_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt disch_tac >>
  once_rewrite_tac[eval_yul_block_def] >>
  gvs[eval_band_simps]
  >~ [‘eval_yul_loop (_ - 1) _ _ _ _ _’] >-
    (rpt (BasicProvers.TOP_CASE_TAC >> gvs[eval_band_simps])) >>
  rpt (BasicProvers.CASE_TAC >> gvs[eval_band_simps])
QED
end

Theorem run_yul_zero_reserve:
  m.band.reserve = 0 ⇒
  (run_yul fuel code m).completion =
    (run_yul fuel code (m with band := no_yul_band)).completion ∧
  (run_yul fuel code m).machine =
    (run_yul fuel code (m with band := no_yul_band)).machine with band := m.band
Proof
  strip_tac >>
  qspec_then `no_yul_band` mp_tac eval_yul_zero_reserve >>
  simp[yulStateTheory.no_yul_band_def] >>
  disch_then (mp_tac o cj 1) >>
  disch_then (qspecl_then
    [`fuel`, `yul_env code`, `code`, `yul_push_scope m`] mp_tac) >>
  simp[GSYM run_yul_def, yul_push_scope_def] >>
  strip_tac >> gvs[run_yul_def, yulStateTheory.yul_machine_component_equality]
QED

(* Replay retains the supplied caller and extends the history even if a step
   fails. Only an admitted completion with a checked history is compared. *)
Overload erase_yul_calls[local] =
  Term `λ(m : yul_machine). m with <|call_input := NONE; call_trace := []|>`

Overload yul_caller_matches[local] =
  Term `λ(fr : source_frame) (m : yul_machine).
     m.self_address = fr.self_address ∧ m.caller_address = fr.sender_address ∧
     w2n m.call_value = fr.call_value ∧ m.transaction_parameters = fr.tx_params`

Overload yul_call_bookkeeping[local] =
  Term `λfr hist (m : yul_machine).
     (∃rest. m.call_input = SOME (fr,rest)) ∧
     yul_caller_matches fr m ∧ (∃new. m.call_trace = new ++ hist)`

Overload yul_call_history_ok[local] =
  Term `EVERY (λsite. concrete_source_call site.caller site.caller_world site.request =
                 SOME site.outcome)`

Overload yul_result_replays[local] =
  Term `λfr hist (r : yul_result) (s : yul_result).
     yul_call_bookkeeping fr hist r.machine ∧
     (yul_call_history_ok r.machine.call_trace ∧
      (∀why. r.completion ≠ YulInvalid why) ⇒
      s = r with machine := erase_yul_calls r.machine)`

Overload yul_expr_replays[local] =
  Term `λfr hist r s.
     case r of
       EvalValues vs m => yul_call_bookkeeping fr hist m ∧
         (yul_call_history_ok m.call_trace ⇒ s = EvalValues vs (erase_yul_calls m))
     | EvalAbrupt c m => yul_call_bookkeeping fr hist m ∧
         (yul_call_history_ok m.call_trace ∧ (∀why. c ≠ YulInvalid why) ⇒
          s = EvalAbrupt c (erase_yul_calls m))`

Overload selector_replays[local] =
  Term `∀kind target data value limit fr w tape hist r left hist'.
     select_source_call kind target data value limit fr w (SOME tape) hist =
       INL (r,left,hist') ⇒
     (∃rest site. left = SOME rest ∧ hist' = site::hist) ∧
     (yul_call_history_ok hist' ⇒
      (∀fr' hist0.
         concrete_source_call fr' w (CallRequest kind target data value (SOME limit)) =
         concrete_source_call fr w (CallRequest kind target data value (SOME limit)) ⇒
         select_source_call kind target data value limit fr' w NONE hist0 =
           INL (r,NONE,hist0)) ∧
      (¬r.call_success ⇒
       r.call_accounts = w.accounts ∧ r.call_transient = w.transient ∧
       r.call_original = w.original ∧ r.call_logs = [] ∧ r.call_to_delete = []))`

Theorem yul_memory_read_band_agrees:
  ∀sz m1 m2 cur p.
    m1.band.base = m2.band.base ∧ m1.band.reserve = m2.band.reserve ∧
    m1.band.stream = m2.band.stream ∧
    (∀a. ¬(m1.band.base ≤ a ∧ a < m1.band.base + m1.band.reserve) ⇒
         yul_memory_byte m1 a = yul_memory_byte m2 a) ⇒
    yul_memory_read_band m1 cur p sz = yul_memory_read_band m2 cur p sz
Proof
  Induct >- simp[yul_memory_read_band_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `m1.band.base ≤ p ∧ p < m1.band.base + m1.band.reserve` >>
  simp[yul_memory_read_band_def]
QED

Triviality yul_memory_region_call_fields:
  yul_memory_region (erase_yul_calls m) p sz =
    (erase_yul_calls (FST (yul_memory_region m p sz)), SND (yul_memory_region m p sz)) ∧
  (FST (yul_memory_region m p sz)).static_context = m.static_context ∧
  (FST (yul_memory_region m p sz)).call_input = m.call_input ∧
  (FST (yul_memory_region m p sz)).call_trace = m.call_trace ∧
  (FST (yul_memory_region m p sz)).accounts = m.accounts ∧
  (FST (yul_memory_region m p sz)).transient = m.transient ∧
  (FST (yul_memory_region m p sz)).logs = m.logs ∧
  (FST (yul_memory_region m p sz)).original = m.original ∧
  (FST (yul_memory_region m p sz)).to_delete = m.to_delete ∧
  (FST (yul_memory_region m p sz)).gas_limit = m.gas_limit ∧
  (FST (yul_memory_region m p sz)).call_data = m.call_data ∧
  (FST (yul_memory_region m p sz)).self_address = m.self_address ∧
  (FST (yul_memory_region m p sz)).caller_address = m.caller_address ∧
  (FST (yul_memory_region m p sz)).call_value = m.call_value ∧
  (FST (yul_memory_region m p sz)).transaction_parameters = m.transaction_parameters
Proof
  simp[yul_memory_region_def, yul_memory_touch_def, yul_memory_read_mem,
       yulStateTheory.yul_machine_component_equality] >>
  IF_CASES_TAC >> simp[] >> irule yul_memory_read_band_agrees >>
  simp[yul_memory_byte_def]
QED

Triviality yul_memory_store_call_fields:
  yul_memory_store (erase_yul_calls m) p sz bs =
    erase_yul_calls (yul_memory_store m p sz bs) ∧
  (yul_memory_store m p sz bs).static_context = m.static_context ∧
  (yul_memory_store m p sz bs).call_input = m.call_input ∧
  (yul_memory_store m p sz bs).call_trace = m.call_trace ∧
  (yul_memory_store m p sz bs).self_address = m.self_address ∧
  (yul_memory_store m p sz bs).caller_address = m.caller_address ∧
  (yul_memory_store m p sz bs).call_value = m.call_value ∧
  (yul_memory_store m p sz bs).transaction_parameters = m.transaction_parameters
Proof
  simp[yul_memory_store_def, yul_memory_touch_def, yul_memory_write_mem,
       yulStateTheory.yul_machine_component_equality]
QED

Triviality finish_yul_call_replays:
  yul_call_bookkeeping fr hist m ⇒
  ∀out sz r. ∃m'. finish_yul_call m out sz (SOME r) = EvalValues [b2w r.call_success] m' ∧
    yul_call_bookkeeping fr hist m' ∧ m'.call_trace = m.call_trace ∧
    ((¬r.call_success ⇒
      r.call_accounts = m.accounts ∧ r.call_transient = m.transient ∧
      r.call_original = m.original ∧ r.call_logs = [] ∧ r.call_to_delete = []) ⇒
     finish_yul_call (erase_yul_calls m) out sz (SOME r) =
       EvalValues [b2w r.call_success] (erase_yul_calls m'))
Proof
  strip_tac >> rpt gen_tac >> Cases_on `r.call_success` >>
  gvs[finish_yul_call_def, yul_memory_store_call_fields] >>
  simp[yul_memory_store_def, yul_memory_touch_def, yul_memory_write_mem,
       yulStateTheory.yul_machine_component_equality]
QED

Triviality yul_call_replays:
  selector_replays ∧ fr.static_context = m.static_context ∧
  (∃tape. m.call_input = SOME (fr,tape)) ∧ yul_caller_matches fr m ⇒
  yul_expr_replays fr m.call_trace
    (yul_call m static delegate gas target value inp isz out osz)
    (yul_call (erase_yul_calls m) static delegate gas target value inp isz out osz)
Proof
  strip_tac >>
  Cases_on `yul_memory_in_bounds (w2n inp) (w2n isz) ∧
            yul_memory_in_bounds (w2n out) (w2n osz)` >>
  simp[yul_call_with_result_def, yul_memory_region_call_fields, pairTheory.UNCURRY]
  >- (qmatch_goalsub_abbrev_tac `select_source_call kind _ data _ limit fr w _ _` >>
      qmatch_goalsub_abbrev_tac `sum_CASE sel _ _` >>
      Cases_on `sel` >> gvs[]
      >- (rename1 `INL triple` >> PairCases_on `triple` >> gvs[] >>
          qpat_x_assum `selector_replays` (drule_then strip_assume_tac) >>
          gvs[] >> rename1 `INL (r,SOME rest,site::m.call_trace)` >>
          qmatch_goalsub_abbrev_tac `finish_yul_call next out osz (SOME r)` >>
          `yul_call_bookkeeping fr m.call_trace next` suffices_by
            (disch_then (mp_tac o MATCH_MP finish_yul_call_replays) >>
             disch_then (qspecl_then [`out`, `osz`, `r`] strip_assume_tac) >>
             `m'.call_trace = site::m.call_trace` by
               gvs[Abbr `next`, yul_memory_region_call_fields] >>
             simp[] >> strip_tac >>
             qmatch_goalsub_abbrev_tac `select_source_call kind _ data _ limit caller w NONE []` >>
             `concrete_source_call caller w (CallRequest kind (w2w target) data (w2n value) (SOME limit)) =
              concrete_source_call fr w (CallRequest kind (w2w target) data (w2n value) (SOME limit))` by
               (Cases_on `delegate` >> Cases_on `static` >> Cases_on `fr.static_context` >>
                gvs[Abbr `kind`, Abbr `caller`, solidityStateTheory.concrete_source_call_def]) >>
             simp[] >>
             qpat_x_assum `_ ⇒ finish_yul_call (erase_yul_calls next) _ _ _ = _` mp_tac >>
             simp[Abbr `next`, Abbr `w`, yul_memory_region_call_fields]) >>
          simp[Abbr `next`, yul_memory_region_call_fields] >> qexists `[]` >> simp[]) >>
      simp[yul_memory_region_call_fields] >> qexists `[]` >> simp[]) >>
  qexists `[]` >> simp[]
QED

Triviality yul_create_replays:
  (∃tape. m.call_input = SOME (fr,tape)) ∧ yul_caller_matches fr m ⇒
  yul_expr_replays fr m.call_trace (yul_create m salt value inp sz)
    (yul_create (erase_yul_calls m) salt value inp sz)
Proof
  strip_tac >> Cases_on `yul_memory_in_bounds (w2n inp) (w2n sz)` >>
  simp[yul_create_def, yul_memory_region_call_fields, pairTheory.UNCURRY] >>
  qmatch_goalsub_abbrev_tac `select_source_create salt data _ _ fr w _ _` >>
  qmatch_goalsub_abbrev_tac `sum_CASE selected _ _` >>
  Cases_on `selected`
  >- (rename1 `INL picked` >> PairCases_on `picked` >> gvs[] >>
      drule_then strip_assume_tac solidityEVMBoundaryPropsTheory.select_source_create_replay >>
      simp[yul_memory_region_call_fields] >>
      qmatch_goalsub_abbrev_tac `select_source_create salt data _ _ fr' w NONE []` >>
      `fr'.self_address = fr.self_address ∧ fr'.tx_params = fr.tx_params` by
        simp[Abbr `fr'`, yul_memory_region_call_fields] >>
      simp[] >> strip_tac >>
      first_x_assum drule >> simp[] >>
      simp[yul_memory_region_call_fields, yulStateTheory.yul_machine_component_equality]) >>
  simp[yul_memory_region_call_fields] >> qexists_tac `[]` >> simp[]
QED

Triviality eval_yul_builtin_replays:
  selector_replays ⇒
  ∀fr op m vs. (∃tape. m.call_input = SOME (fr,tape)) ∧ yul_caller_matches fr m ⇒
  yul_expr_replays fr m.call_trace (eval_yul_builtin op vs m)
    (eval_yul_builtin op vs (erase_yul_calls m))
Proof
  rpt strip_tac >> Cases_on `op` >>~-
  ([`eval_yul_builtin _ _ _`],
   once_rewrite_tac[eval_yul_builtin_def] >>
   simp[yul_call_mode_ok_def] >>
   CONV_TAC (DEPTH_CONV BETA_CONV) >>
   CONV_TAC BasicProvers.CASE_SIMP_CONV >>
   simp[yul_mload_def, yul_mstore_def, yul_memory_region_call_fields,
        yul_memory_store_call_fields, yul_sload_def, yul_sstore_def,
        yul_tload_def, yul_tstore_def, yul_return_data_copy_def,
        yul_call_code_def, yul_self_destruct_def,
        pairTheory.UNCURRY, GSYM rich_listTheory.IS_SUFFIX_APPEND,
        rich_listTheory.IS_SUFFIX_REFL] >>~-
   ([`yul_call (erase_yul_calls _) _ _ _ _ _ _ _ _ _`],
    rpt (qmatch_goalsub_rename_tac `list_CASE ws _ _` >> Cases_on `ws` >>
         gvs[rich_listTheory.IS_SUFFIX_REFL]) >>
    rpt (IF_CASES_TAC >> gvs[rich_listTheory.IS_SUFFIX_REFL]) >>
    irule (SIMP_RULE (srw_ss()) [GSYM rich_listTheory.IS_SUFFIX_APPEND] yul_call_replays) >>
    gvs[] >> first_assum ACCEPT_TAC) >>~-
   ([`yul_create (erase_yul_calls _) _ _ _ _`],
    rpt (qmatch_goalsub_rename_tac `list_CASE ws _ _` >> Cases_on `ws` >>
         gvs[rich_listTheory.IS_SUFFIX_REFL]) >>
    rpt (IF_CASES_TAC >> gvs[rich_listTheory.IS_SUFFIX_REFL]) >>
    irule (SIMP_RULE (srw_ss()) [GSYM rich_listTheory.IS_SUFFIX_APPEND] yul_create_replays) >>
    simp[]) >>
   rpt (BasicProvers.TOP_CASE_TAC >>
        gvs[pairTheory.UNCURRY, yul_memory_store_call_fields,
            yul_memory_region_call_fields, rich_listTheory.IS_SUFFIX_REFL]))
QED

Triviality yul_mstore_foldl_call_fields:
  ∀offs m p v.
    FOLDL (λst off. yul_mstore st (off + p) v) (erase_yul_calls m) offs =
      erase_yul_calls (FOLDL (λst off. yul_mstore st (off + p) v) m offs) ∧
    (FOLDL (λst off. yul_mstore st (off + p) v) m offs).call_input = m.call_input ∧
    (FOLDL (λst off. yul_mstore st (off + p) v) m offs).call_trace = m.call_trace ∧
    (FOLDL (λst off. yul_mstore st (off + p) v) m offs).self_address = m.self_address ∧
    (FOLDL (λst off. yul_mstore st (off + p) v) m offs).caller_address = m.caller_address ∧
    (FOLDL (λst off. yul_mstore st (off + p) v) m offs).call_value = m.call_value ∧
    (FOLDL (λst off. yul_mstore st (off + p) v) m offs).transaction_parameters =
      m.transaction_parameters
Proof
  Induct >> gs[yul_mstore_def, yul_memory_store_call_fields]
QED

Triviality eval_yul_builtin_call_replays:
  selector_replays ∧
  m.call_input = SOME (fr,tape) ∧ yul_caller_matches fr m ⇒
  yul_expr_replays fr m.call_trace (eval_yul_builtin_call op args vs m)
    (eval_yul_builtin_call op args vs (erase_yul_calls m))
Proof
  strip_tac >>
  Cases_on `yul_call_budget op args` >> simp[eval_yul_builtin_call_def] >>
  Cases_on `op` >>~-
  ([`yul_expr_replays _ _ _ _`],
   simp[GSYM rich_listTheory.IS_SUFFIX_APPEND, rich_listTheory.IS_SUFFIX_REFL] >>
   rpt (BasicProvers.TOP_CASE_TAC >>
        gvs[yul_set_immutable_def, SIMP_RULE (srw_ss()) [] yul_mstore_foldl_call_fields,
            GSYM rich_listTheory.IS_SUFFIX_APPEND, rich_listTheory.IS_SUFFIX_REFL]) >>~-
   ([`eval_yul_builtin _ _ _`],
    qpat_assum `selector_replays` (fn selector =>
      qpat_assum `eval_yul_builtin _ _ m = _` (fn eq =>
        let val (_, [b, ws, st]) = strip_comb (lhs (concl eq))
        in mp_tac (SPECL [b, st, ws] (Q.SPEC `fr`
                      (MATCH_MP eval_yul_builtin_replays selector)))
        end)) >>
    simp[GSYM rich_listTheory.IS_SUFFIX_APPEND]))
QED

Triviality checked_builtin_value_args:
  assembly_exprs_ok bad args ⇒ assembly_exprs_ok bad (yul_builtin_value_args b args)
Proof
  Cases_on `yul_call_budget b args`
  >- (Cases_on `args` >> simp[yul_builtin_value_args_def, assembly_expr_ok_def]) >>
  Cases_on `b` >>~-
  ([`yul_builtin_value_args _ _`],
   simp[yul_builtin_value_args_def] >>
   rpt (BasicProvers.TOP_CASE_TAC >> gvs[assembly_expr_ok_def]))
QED

Triviality checked_yul_env_lookup:
  ∀code name fd. assembly_stmts_ok bad code ∧ FLOOKUP (yul_env code) name = SOME fd ⇒
    assembly_stmts_ok bad fd.function_body
Proof
  Induct >> simp[yulASTTheory.yul_env_def, finite_mapTheory.FLOOKUP_EMPTY] >>
  Cases >> simp[yulASTTheory.yul_env_def, assembly_stmt_ok_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  rw[] >> gvs[] >> first_x_assum drule >> simp[]
QED

Triviality yul_scope_erase_calls:
  yul_push_scope (erase_yul_calls m) = erase_yul_calls (yul_push_scope m) ∧
  yul_pop_scope (erase_yul_calls m) = erase_yul_calls (yul_pop_scope m) ∧
  yul_push_frame params vals names (erase_yul_calls m) =
    erase_yul_calls (yul_push_frame params vals names m)
Proof
  simp[yul_push_scope_def, yul_pop_scope_def, yul_push_frame_def]
QED

Triviality yul_scope_call_fields:
  ((yul_push_scope m).call_input = m.call_input ∧
   (yul_push_scope m).self_address = m.self_address ∧
   (yul_push_scope m).caller_address = m.caller_address ∧
   (yul_push_scope m).call_value = m.call_value ∧
   (yul_push_scope m).transaction_parameters = m.transaction_parameters ∧
   (yul_push_scope m).call_trace = m.call_trace) ∧
  ((yul_pop_scope m).call_input = m.call_input ∧
   (yul_pop_scope m).self_address = m.self_address ∧
   (yul_pop_scope m).caller_address = m.caller_address ∧
   (yul_pop_scope m).call_value = m.call_value ∧
   (yul_pop_scope m).transaction_parameters = m.transaction_parameters ∧
   (yul_pop_scope m).call_trace = m.call_trace) ∧
  ((yul_push_frame params vals names m).call_input = m.call_input ∧
   (yul_push_frame params vals names m).self_address = m.self_address ∧
   (yul_push_frame params vals names m).caller_address = m.caller_address ∧
   (yul_push_frame params vals names m).call_value = m.call_value ∧
   (yul_push_frame params vals names m).transaction_parameters = m.transaction_parameters ∧
   (yul_push_frame params vals names m).call_trace = m.call_trace)
Proof
  simp[yul_push_scope_def, yul_pop_scope_def, yul_push_frame_def]
QED

Triviality yul_binding_call_fields:
  ((yul_bind names vs m).machine.call_input = m.call_input ∧
   yul_caller_matches fr (yul_bind names vs m).machine = yul_caller_matches fr m ∧
   (yul_bind names vs m).machine.call_trace = m.call_trace ∧
   yul_bind names vs (erase_yul_calls m) =
     (yul_bind names vs m) with machine := erase_yul_calls (yul_bind names vs m).machine) ∧
  ((yul_assign names vs m).machine.call_input = m.call_input ∧
   yul_caller_matches fr (yul_assign names vs m).machine = yul_caller_matches fr m ∧
   (yul_assign names vs m).machine.call_trace = m.call_trace ∧
   yul_assign names vs (erase_yul_calls m) =
     (yul_assign names vs m) with machine := erase_yul_calls (yul_assign names vs m).machine)
Proof
  simp[yul_bind_def, yul_assign_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >>
       gvs[yul_normal_def, yul_abrupt_def, yul_invalid_def])
QED

Overload yul_replay_input[local] =
  Term `λfr bad fns m.
    yul_call_bookkeeping fr m.call_trace m ∧
    (fr.static_context ⇒ ∀name fd. FLOOKUP fns name = SOME fd ⇒
       assembly_stmts_ok bad fd.function_body)`

local
  val yul_replay_fields = LIST_CONJ [yul_binding_call_fields, yul_pop_result_def,
                                   yul_scope_call_fields, yul_scope_erase_calls]
  fun split_yul_eval expr =
    qpat_x_assum `_ ⇒ yul_expr_replays _ _ _ _` mp_tac >>
    (impl_tac >- metis_tac[checked_builtin_value_args]) >>
    Cases_on expr >> simp[yul_replay_fields] >> strip_tac >> simp[yul_replay_fields]
  val split_yul_expression =
    rename1 `eval_yul_expr n fns e m` >> split_yul_eval `eval_yul_expr n fns e m`
  val take_single_value =
    rename1 `eval_yul_expr _ _ _ _ = EvalValues vals mid` >>
    Cases_on `vals` >> gvs[yul_replay_fields] >>
    rename1 `EvalValues (v::tail) mid` >>
    Cases_on `tail` >> gvs[yul_replay_fields]
  val take_result_ih =
    qpat_x_assum `(_ ⇒ ∀name fd. _ ⇒ _) ⇒ _` mp_tac >>
    (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac
  (* The final history contains the histories of the earlier subruns. *)
  val end_result_sequence =
    simp[yul_replay_fields] >>
    strip_tac >>
    qpat_x_assum `yul_call_history_ok _` mp_tac >> simp[yul_replay_fields] >>
    strip_tac >> simp[yul_replay_fields]
in
Triviality eval_yul_call_replay:
  ∀fr bad. selector_replays ⇒
  (∀n fns ss m. yul_replay_input fr bad fns m ∧
                (fr.static_context ⇒ assembly_stmts_ok bad ss) ⇒
    yul_result_replays fr m.call_trace (eval_yul_block n fns ss m)
      (eval_yul_block n fns ss (erase_yul_calls m))) ∧
  (∀n fns s m. yul_replay_input fr bad fns m ∧
               (fr.static_context ⇒ assembly_stmt_ok bad s) ⇒
    yul_result_replays fr m.call_trace (eval_yul_stmt n fns s m)
      (eval_yul_stmt n fns s (erase_yul_calls m))) ∧
  (∀n fns e m. yul_replay_input fr bad fns m ∧
               (fr.static_context ⇒ assembly_expr_ok bad e ∨ assembly_stmt_ok bad (YulExprStmt e)) ⇒
    yul_expr_replays fr m.call_trace (eval_yul_expr n fns e m)
      (eval_yul_expr n fns e (erase_yul_calls m))) ∧
  (∀n fns es m. yul_replay_input fr bad fns m ∧
                (fr.static_context ⇒ assembly_exprs_ok bad es) ⇒
    yul_expr_replays fr m.call_trace (eval_yul_args n fns es m)
      (eval_yul_args n fns es (erase_yul_calls m))) ∧
  (∀n fns cond post body m. yul_replay_input fr bad fns m ∧
      (fr.static_context ⇒ assembly_expr_ok bad cond ∧ assembly_stmts_ok bad post ∧
                           assembly_stmts_ok bad body) ⇒
    yul_result_replays fr m.call_trace (eval_yul_loop n fns cond post body m)
      (eval_yul_loop n fns cond post body (erase_yul_calls m))) ∧
  (∀n fns v cases default m. yul_replay_input fr bad fns m ∧
      (fr.static_context ⇒ assembly_cases_ok bad cases ∧ assembly_stmts_ok bad default) ⇒
    yul_result_replays fr m.call_trace (eval_yul_cases n fns v cases default m)
      (eval_yul_cases n fns v cases default (erase_yul_calls m))) ∧
  (∀n fns name args m. yul_replay_input fr bad fns m ⇒
    yul_expr_replays fr m.call_trace (invoke_yul n fns name args m)
      (invoke_yul n fns name args (erase_yul_calls m)))
Proof
  ntac 2 gen_tac >> strip_tac >> ho_match_mp_tac eval_yul_block_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt disch_tac >>
  once_rewrite_tac[eval_yul_block_def] >>
  gvs[LET_THM, assembly_stmt_ok_def, assembly_expr_ok_def,
      yul_scope_call_fields, yul_scope_erase_calls,
      yul_normal_def, yul_abrupt_def, yul_invalid_def]
  >~ [`if (eval_yul_stmt _ _ _ _).completion = YulNormal then _ else _`] >-
    (qpat_x_assum `_ ⇒ yul_result_replays _ _ (eval_yul_stmt _ _ _ _) _` mp_tac >>
     (impl_tac >- metis_tac[]) >> simp[] >> strip_tac >>
     Cases_on `(eval_yul_stmt n fns s m).completion = YulNormal` >> simp[] >>
     qpat_x_assum `_ ⇒ _ ⇒ yul_result_replays _ _ (eval_yul_block _ _ _ _) _` mp_tac >>
     simp[] >> (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
     conj_tac >- (simp[] >> metis_tac[listTheory.APPEND_ASSOC]) >>
     strip_tac >>
     `yul_call_history_ok (eval_yul_stmt n fns s m).machine.call_trace` by
       (qpat_x_assum `yul_call_history_ok (eval_yul_block _ _ _ _).machine.call_trace` mp_tac >> simp[]) >>
     simp[])
  >~ [`(yul_pop_result (eval_yul_block _ _ _ (yul_push_scope _))).machine`] >-
   (qpat_x_assum `_ ⇒ yul_result_replays _ _ _ _` mp_tac >>
    (impl_tac >- first_assum ACCEPT_TAC) >>
    simp[yul_pop_result_def, yul_scope_call_fields, yul_scope_erase_calls])
  >~ [`yul_bind _ (REPLICATE _ 0w) _`] >-
    (rename1 `option_CASE value (yul_bind _ _ _) _` >>
     Cases_on `value` >> gvs[assembly_stmt_ok_def, yul_binding_call_fields] >>
     split_yul_expression)
  >~ [`yul_assign _ _ _`] >- split_yul_expression
  >~ [`yul_expr_result_CASE (eval_yul_expr _ _ _ _) (λvs m. <|completion := YulNormal; machine := m|>) _`] >-
    split_yul_expression
  >~ [`yul_expr_result_CASE (eval_yul_expr n fns e m) _ _`, `"condition is not one value"`] >-
    (split_yul_expression >> take_single_value >>
     Cases_on `v = 0w` >> gvs[yul_replay_fields] >>
     take_result_ih >> end_result_sequence)
  >~ [`"case value is not one value"`] >-
    (split_yul_expression >> take_single_value >> take_result_ih >> end_result_sequence)
  >~ [`if (eval_yul_block _ _ _ (yul_push_scope _)).completion = YulNormal then _ else _`,
      `eval_yul_loop _ _ _ _ _ _`] >-
    (rename1 `eval_yul_block n fns init (yul_push_scope m)` >>
     qpat_x_assum `_ ⇒ yul_result_replays _ _ (eval_yul_block _ _ _ _) _` mp_tac >>
     (impl_tac >- metis_tac[]) >> simp[] >> strip_tac >>
     Cases_on `(eval_yul_block n fns init (yul_push_scope m)).completion = YulNormal` >>
     simp[yul_replay_fields] >>
     qpat_x_assum `_ ⇒ _ ⇒ yul_result_replays _ _ (eval_yul_loop _ _ _ _ _ _) _` mp_tac >>
     simp[] >> (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >> end_result_sequence)
  >~ [`yul_lookup _ _`] >-
    (rename1 `yul_lookup x m.scopes` >> Cases_on `yul_lookup x m.scopes` >> simp[])
  >~ [`"literal out of range"`] >-
    (rename1 `yul_literal_value lit` >> Cases_on `yul_literal_value lit` >> simp[])
  >~ [`"case value out of range"`] >-
    (rename1 `yul_literal_value lit` >> Cases_on `yul_literal_value lit` >> gvs[] >>
     rename1 `yul_literal_value lit = SOME w` >>
     rename1 `w = v` >> Cases_on `w = v` >> gvs[yul_replay_fields] >>
     take_result_ih >> simp[yul_replay_fields])
  >~ [`eval_yul_builtin_call _ _ _ _`] >-
    (rename1 `eval_yul_args n fns (yul_builtin_value_args b args) m` >>
     split_yul_eval `eval_yul_args n fns (yul_builtin_value_args b args) m` >>
     rename1 `eval_yul_args _ _ _ m = EvalValues vs mid` >>
     `yul_expr_replays fr mid.call_trace (eval_yul_builtin_call b args vs mid)
        (eval_yul_builtin_call b args vs (erase_yul_calls mid))` suffices_by
       (Cases_on `eval_yul_builtin_call b args vs mid` >> simp[] >>
        strip_tac >> end_result_sequence) >>
     irule eval_yul_builtin_call_replays >> simp[] >> metis_tac[])
  >~ [`invoke_yul (_ - 1) _ _ _ _`] >-
    (rename1 `eval_yul_args n fns args m` >> Cases_on `n = 0` >> gvs[] >>
     split_yul_eval `eval_yul_args n fns args m` >>
     rename1 `eval_yul_args _ _ _ m = EvalValues vs mid` >> gvs[] >> take_result_ih >>
     rename1 `invoke_yul (n - 1) fns name vs mid` >>
     Cases_on `invoke_yul (n - 1) fns name vs mid` >> gvs[] >> end_result_sequence)
  >~ [`"argument is not one value"`] >-
    (rename1 `eval_yul_args n fns args m` >> split_yul_eval `eval_yul_args n fns args m` >>
     rename1 `eval_yul_args _ _ _ m = EvalValues vs mid` >> gvs[] >> take_result_ih >>
     rename1 `eval_yul_expr n fns e mid` >>
     Cases_on `eval_yul_expr n fns e mid` >> gvs[]
     >- (rename1 `eval_yul_expr n fns e mid = EvalValues ws final` >>
         Cases_on `ws` >> gvs[] >>
         rename1 `eval_yul_expr n fns e mid = EvalValues (v::tail) final` >>
         Cases_on `tail` >> gvs[] >> end_result_sequence) >>
     end_result_sequence)
  >~ [`"unknown function"`] >-
    (rename1 `FLOOKUP fns name` >> rename1 `if n = 0 then _ else _` >>
     Cases_on `n = 0` >> gvs[] >> Cases_on `FLOOKUP fns name` >> gvs[] >>
     rename1 `FLOOKUP fns name = SOME fd` >>
     rename1 `LENGTH fd.function_params = LENGTH args` >>
     Cases_on `LENGTH fd.function_params = LENGTH args` >> gvs[] >>
     qpat_x_assum `_ ⇒ yul_result_replays _ _ _ _` mp_tac >>
     (impl_tac >- metis_tac[]) >> simp[] >> strip_tac >>
     qabbrev_tac `r = eval_yul_block (n - 1) fns fd.function_body
                        (yul_push_frame fd.function_params args fd.function_results m)` >>
     Cases_on `r.completion = YulNormal ∨ r.completion = YulLeave` >> simp[] >>
     `∀why. r.completion ≠ YulInvalid why` by metis_tac[yulStateTheory.yul_completion_distinct] >>
     Cases_on `yul_lookup_names fd.function_results r.machine.scopes` >> simp[])
  >~ [`(yul_pop_result (eval_yul_block _ _ _ (yul_push_scope _))).machine`,
      `"break or continue in loop post"`] >-
    (split_yul_expression >> take_single_value >>
     Cases_on `v = 0w` >> gvs[yul_replay_fields] >>
     take_result_ih >>
     qmatch_goalsub_abbrev_tac `if rb.completion = YulBreak then _ else _` >>
     Cases_on `rb.completion = YulBreak` >> gs[yul_replay_fields] >>
     Cases_on `rb.completion = YulNormal ∨ rb.completion = YulContinue` >> gs[yul_replay_fields] >>~-
     ([`yul_result_replays _ _
          (if _ then <|completion := YulInvalid "break or continue in loop post"; machine := _|> else _) _`],
         take_result_ih >>
         qmatch_goalsub_abbrev_tac `if rp.completion = YulBreak ∨ rp.completion = YulContinue then _ else _` >>
         Cases_on `rp.completion = YulBreak ∨ rp.completion = YulContinue` >>
         gs[yul_replay_fields] >>
         Cases_on `rp.completion = YulNormal`
         >- (gs[yul_replay_fields] >> Cases_on `n = 0`
             >- (gvs[] >>
                 qpat_assum `Abbrev (rb = _)` (assume_tac o SYM o REWRITE_RULE[markerTheory.Abbrev_def]) >>
                 qpat_assum `Abbrev (rp = _)` (assume_tac o SYM o REWRITE_RULE[markerTheory.Abbrev_def]) >>
                 gs[yul_replay_fields] >> end_result_sequence) >>
             gs[yul_replay_fields] >> take_result_ih >> end_result_sequence) >>
         gs[yul_replay_fields] >> end_result_sequence) >>
     end_result_sequence) >>
  qpat_x_assum `_ ⇒ yul_result_replays _ _ _ _` mp_tac >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  simp[yul_replay_fields]
QED
end

Theorem run_yul_checked_call_replay:
  selector_replays ∧
  (fr.static_context ⇒ assembly_stmts_ok bad code) ∧
  m.call_input = SOME (fr,tape) ∧ yul_caller_matches fr m ⇒
  yul_result_replays fr m.call_trace (run_yul n code m)
    (run_yul n code (erase_yul_calls m))
Proof
  strip_tac >>
  simp[run_yul_def, GSYM yul_push_scope_def, yul_scope_erase_calls] >>
  qspecl_then [`fr`, `bad`] mp_tac eval_yul_call_replay >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (mp_tac o CONJUNCT1) >>
  disch_then (qspecl_then [`n`, `yul_env code`, `code`, `yul_push_scope m`] mp_tac) >>
  simp[yul_scope_call_fields] >> metis_tac[checked_yul_env_lookup]
QED

Theorem run_yul_call_replay:
  selector_replays ∧
  (fr.static_context ⇒ MEM YCall bad ∧ MEM YDelegateCall bad) ∧
  (fr.static_context ⇒ assembly_stmts_ok bad code) ∧
  m.call_input = SOME (fr,tape) ∧ yul_caller_matches fr m ⇒
  yul_result_replays fr m.call_trace (run_yul n code m)
    (run_yul n code (erase_yul_calls m))
Proof
  disch_then (fn th =>
    MATCH_ACCEPT_TAC (MP run_yul_checked_call_replay
      (CONJ (CONJUNCT1 th) (CONJUNCT2 (CONJUNCT2 th)))))
QED

(* Bookkeeping does not depend on whether the supplied caller matches the
   machine context, or on whether the execution completes normally. *)
Overload yul_calls_retained[local] =
  Term `λfr hist (m : yul_machine).
          OPTION_MAP FST m.call_input = SOME fr ∧
          rich_list$IS_SUFFIX m.call_trace hist`

Overload yul_expr_machine[local] =
  Term `λr. case r of EvalValues vs m => m | EvalAbrupt c m => m`

Triviality finish_yul_call_fields:
  (yul_expr_machine (finish_yul_call m out sz r)).call_input = m.call_input ∧
  (yul_expr_machine (finish_yul_call m out sz r)).call_trace = m.call_trace
Proof
  Cases_on `r` >> simp[finish_yul_call_def] >>
  IF_CASES_TAC >> simp[yul_memory_store_call_fields]
QED

Triviality yul_call_retains_calls:
  IS_SOME m.call_input ⇒
  OPTION_MAP FST (yul_expr_machine
    (yul_call m static delegate gas target value inp isz out osz)).call_input =
    OPTION_MAP FST m.call_input ∧
  (∀hist. rich_list$IS_SUFFIX m.call_trace hist ⇒
    rich_list$IS_SUFFIX (yul_expr_machine
      (yul_call m static delegate gas target value inp isz out osz)).call_trace hist)
Proof
  Cases_on `m.call_input` >> simp[] >>
  rename1 `m.call_input = SOME input` >> PairCases_on `input` >>
  Cases_on `yul_memory_in_bounds (w2n inp) (w2n isz) ∧
            yul_memory_in_bounds (w2n out) (w2n osz)` >>
  simp[yul_call_with_result_def, yul_memory_region_call_fields, pairTheory.UNCURRY] >>
  qmatch_goalsub_abbrev_tac `sum_CASE selected _ _` >>
  Cases_on `selected`
  >- (rename1 `INL triple` >> PairCases_on `triple` >> gvs[] >>
      drule_then strip_assume_tac solidityEVMBoundaryPropsTheory.select_source_call_replay >>
      gvs[finish_yul_call_fields, rich_listTheory.IS_SUFFIX_CONS]) >>
  simp[yul_memory_region_call_fields]
QED

Triviality yul_create_retains_calls:
  IS_SOME m.call_input ⇒
  OPTION_MAP FST (yul_expr_machine (yul_create m salt value inp sz)).call_input =
    OPTION_MAP FST m.call_input ∧
  (∀hist. rich_list$IS_SUFFIX m.call_trace hist ⇒
    rich_list$IS_SUFFIX (yul_expr_machine (yul_create m salt value inp sz)).call_trace hist)
Proof
  Cases_on `m.call_input` >> simp[] >>
  rename1 `m.call_input = SOME input` >> PairCases_on `input` >>
  Cases_on `yul_memory_in_bounds (w2n inp) (w2n sz)` >>
  simp[yul_create_def, yul_memory_region_call_fields, pairTheory.UNCURRY] >>
  qmatch_goalsub_abbrev_tac `sum_CASE selected _ _` >>
  Cases_on `selected`
  >- (rename1 `INL picked` >> PairCases_on `picked` >> gvs[Excl "OPTION_MAP_EQ_SOME"] >>
      drule_then strip_assume_tac solidityEVMBoundaryPropsTheory.select_source_create_replay >>
      gvs[] >> metis_tac[GSYM rich_listTheory.IS_SUFFIX_APPEND, rich_listTheory.IS_SUFFIX_TRANS]) >>
  gvs[yul_memory_region_call_fields, Excl "OPTION_MAP_EQ_SOME"]
QED

Triviality eval_yul_builtin_retains_calls:
  IS_SOME m.call_input ⇒
  OPTION_MAP FST (yul_expr_machine (eval_yul_builtin op vs m)).call_input =
    OPTION_MAP FST m.call_input ∧
  (∀hist. rich_list$IS_SUFFIX m.call_trace hist ⇒
    rich_list$IS_SUFFIX (yul_expr_machine (eval_yul_builtin op vs m)).call_trace hist)
Proof
  strip_tac >> Cases_on `op` >>~-
  ([`eval_yul_builtin _ _ _`],
   once_rewrite_tac[eval_yul_builtin_def] >>
   simp[yul_call_mode_ok_def] >>
   CONV_TAC (DEPTH_CONV BETA_CONV) >>
   CONV_TAC BasicProvers.CASE_SIMP_CONV >>
   simp[yul_mload_def, yul_mstore_def, yul_memory_region_call_fields,
        yul_memory_store_call_fields, yul_sstore_def, yul_tstore_def,
        yul_return_data_copy_def, yul_call_code_def,
        yul_self_destruct_def, pairTheory.UNCURRY, yul_call_retains_calls, yul_create_retains_calls,
        Excl "OPTION_MAP_EQ_SOME"] >>
   Cases_on `m.call_input` >> gvs[Excl "OPTION_MAP_EQ_SOME"] >>
   rpt (BasicProvers.CASE_TAC >>
        gvs[pairTheory.UNCURRY, yul_memory_store_call_fields,
            yul_memory_region_call_fields, yul_call_retains_calls, yul_create_retains_calls,
            Excl "OPTION_MAP_EQ_SOME"]))
QED

Triviality eval_yul_builtin_call_retains_calls:
  ∀op args vs m. IS_SOME m.call_input ⇒
    OPTION_MAP FST (yul_expr_machine (eval_yul_builtin_call op args vs m)).call_input =
      OPTION_MAP FST m.call_input ∧
    (∀hist. rich_list$IS_SUFFIX m.call_trace hist ⇒
      rich_list$IS_SUFFIX
        (yul_expr_machine (eval_yul_builtin_call op args vs m)).call_trace hist)
Proof
  rpt gen_tac >> strip_tac >> Cases_on `yul_call_budget op args`
  >- simp[eval_yul_builtin_call_def, eval_yul_builtin_retains_calls] >>
  Cases_on `op` >>~-
  ([`eval_yul_builtin_call _ _ _ _`],
   simp[eval_yul_builtin_call_def, eval_yul_builtin_retains_calls] >>
   rpt (BasicProvers.CASE_TAC >>
        gvs[yul_set_immutable_def, yul_mstore_foldl_call_fields,
            eval_yul_builtin_retains_calls]))
QED

local
  val yul_retention_fields = LIST_CONJ
    [yul_binding_call_fields, yul_pop_result_def, yul_scope_call_fields,
     yul_normal_def, yul_abrupt_def, yul_invalid_def]
in
Triviality eval_yul_retains_calls:
  ∀fr hist.
  (∀n fns ss m. yul_calls_retained fr hist m ⇒
    yul_calls_retained fr hist (eval_yul_block n fns ss m).machine) ∧
  (∀n fns s m. yul_calls_retained fr hist m ⇒
    yul_calls_retained fr hist (eval_yul_stmt n fns s m).machine) ∧
  (∀n fns e m. yul_calls_retained fr hist m ⇒
    yul_calls_retained fr hist (yul_expr_machine (eval_yul_expr n fns e m))) ∧
  (∀n fns es m. yul_calls_retained fr hist m ⇒
    yul_calls_retained fr hist (yul_expr_machine (eval_yul_args n fns es m))) ∧
  (∀n fns c post body m. yul_calls_retained fr hist m ⇒
    yul_calls_retained fr hist (eval_yul_loop n fns c post body m).machine) ∧
  (∀n fns v cases default m. yul_calls_retained fr hist m ⇒
    yul_calls_retained fr hist (eval_yul_cases n fns v cases default m).machine) ∧
  (∀n fns name args m. yul_calls_retained fr hist m ⇒
    yul_calls_retained fr hist (yul_expr_machine (invoke_yul n fns name args m)))
Proof
  ntac 2 gen_tac >> ho_match_mp_tac eval_yul_block_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt disch_tac >>
  once_rewrite_tac[eval_yul_block_def] >>
  gvs[yul_retention_fields, eval_yul_builtin_call_retains_calls]
  >~ [`"break or continue in loop post"`] >-
    (rename1 `eval_yul_expr n fns c m` >>
     Cases_on `eval_yul_expr n fns c m` >> gvs[yul_retention_fields] >>
     rename1 `eval_yul_expr n fns c m = EvalValues vals mid` >>
     Cases_on `vals` >> gvs[yul_retention_fields] >>
     rename1 `EvalValues (v::vs) mid` >>
     Cases_on `vs` >> gvs[yul_retention_fields] >>
     Cases_on `v = 0w` >> gvs[yul_retention_fields] >>
     qmatch_goalsub_abbrev_tac `if rb.completion = YulBreak then _ else _` >>
     Cases_on `rb.completion = YulBreak` >> gvs[yul_retention_fields] >>
     Cases_on `rb.completion = YulNormal ∨ rb.completion = YulContinue` >>
     gvs[yul_retention_fields] >>
     qmatch_goalsub_abbrev_tac `if rp.completion = YulBreak ∨ rp.completion = YulContinue then _ else _` >>
     Cases_on `rp.completion = YulBreak ∨ rp.completion = YulContinue` >>
     gvs[yul_retention_fields] >>
     Cases_on `rp.completion = YulNormal` >> gvs[yul_retention_fields] >>
     Cases_on `n = 0` >> gvs[yul_retention_fields]) >>
  rpt (BasicProvers.CASE_TAC >>
       gvs[yul_retention_fields, eval_yul_builtin_call_retains_calls]) >>
  rename1 `eval_yul_builtin_call b args vs mid = _` >>
  qspecl_then [`b`,`args`,`vs`,`mid`] mp_tac eval_yul_builtin_call_retains_calls >>
  simp[]
QED
end

Theorem run_yul_retains_calls:
  ∀n code m fr tape. m.call_input = SOME (fr,tape) ⇒
    (∃pre. (run_yul n code m).machine.call_trace = pre ++ m.call_trace) ∧
    (∃rest. (run_yul n code m).machine.call_input = SOME (fr,rest))
Proof
  rpt strip_tac >>
  qspecl_then [`fr`, `m.call_trace`] (mp_tac o CONJUNCT1) eval_yul_retains_calls >>
  disch_then (qspecl_then [`n`, `yul_env code`, `code`, `yul_push_scope m`] mp_tac) >>
  simp[GSYM run_yul_def, yul_push_scope_def, rich_listTheory.IS_SUFFIX_APPEND,
       rich_listTheory.IS_SUFFIX_REFL] >>
  Cases_on `(run_yul n code m).machine.call_input` >> gvs[] >>
  rename1 `_ = SOME pair` >> PairCases_on `pair` >> simp[]
QED

Overload yul_world[local] =
  Term `λ(m : yul_machine). (m.static_context,m.accounts,m.transient,m.logs,m.original,m.to_delete)`

Triviality yul_static_call_world:
  yul_call_mode_ok m ∧ ((static ∧ ¬delegate) ∨ m.static_context) ∧ (delegate ∨ value = 0w) ⇒
  yul_world (yul_expr_machine (yul_call m static delegate gas target value inp isz out osz)) =
    yul_world m
Proof
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  Cases_on `yul_memory_in_bounds (w2n inp) (w2n isz) ∧
            yul_memory_in_bounds (w2n out) (w2n osz)` >>
  simp[yul_call_with_result_def, pairTheory.UNCURRY, yul_memory_region_call_fields] >>
  qmatch_goalsub_abbrev_tac `sum_CASE selected _ _` >>
  Cases_on `selected` >> simp[yul_memory_region_call_fields] >>
  rename1 `Abbrev (INL triple = _)` >> PairCases_on `triple` >>
  qpat_x_assum `Abbrev (INL _ = _)`
    (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule solidityEVMBoundaryPropsTheory.select_source_call_static >>
  (impl_tac >-
    (Cases_on `m.call_input`
     >- (Cases_on `delegate` >> Cases_on `static` >> gvs[]) >>
     rename1 `m.call_input = SOME pair` >> PairCases_on `pair` >>
     Cases_on `delegate` >> Cases_on `static` >> gvs[yul_call_mode_ok_def])) >>
  strip_tac >>
  simp[finish_yul_call_def, yul_memory_store_def, yul_memory_write_mem,
       yul_memory_touch_def, yul_memory_region_call_fields] >>
  IF_CASES_TAC >> gvs[yul_memory_region_call_fields]
QED

Triviality yul_static_call_code_world:
  m.static_context ⇒
  yul_world (yul_expr_machine (yul_call_code m gas target value inp isz out osz)) =
    yul_world m
Proof
  strip_tac >>
  simp[yul_call_code_def, pairTheory.UNCURRY, yul_memory_region_call_fields] >>
  rpt (IF_CASES_TAC >> simp[yul_memory_region_call_fields]) >>
  qmatch_goalsub_abbrev_tac `finish_yul_call mid _ _ outcome` >>
  Cases_on `outcome` >> simp[finish_yul_call_def, Abbr `mid`, yul_memory_region_call_fields] >>
  qpat_x_assum `Abbrev (SOME _ = _)`
    (mp_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  disch_then (mp_tac o MATCH_MP
    (SIMP_RULE (srw_ss()) [] (Q.INST [`w` |-> `<|accounts := m.accounts; transient := m.transient; logs := m.logs;
                       original := m.original; to_delete := m.to_delete|>`]
     solidityEVMBoundaryPropsTheory.static_call_code_preserves_world))) >>
  strip_tac >> IF_CASES_TAC >>
  simp[yul_memory_store_def, yul_memory_write_mem, yul_memory_touch_def,
       yul_memory_region_call_fields]
QED

Triviality eval_yul_builtin_world:
  (MEM op assembly_state_writes ⇒ m.static_context) ⇒
  yul_world (yul_expr_machine (eval_yul_builtin op vs m)) = yul_world m
Proof
  strip_tac >> Cases_on `op` >> (
    gvs[assembly_state_writes_def] >>
    once_rewrite_tac[eval_yul_builtin_def] >>
    CONV_TAC (DEPTH_CONV BETA_CONV) >>
    CONV_TAC BasicProvers.CASE_SIMP_CONV >>
    simp[yul_mload_def, yul_mstore_def, yul_memory_region_call_fields,
         yul_memory_store_def, yul_memory_write_mem, yul_memory_touch_def,
         yul_return_data_copy_def, pairTheory.UNCURRY] >>
    rpt (BasicProvers.CASE_TAC >>
         gvs[yul_memory_store_def, yul_memory_touch_def,
             yul_memory_write_mem, yul_memory_region_call_fields, pairTheory.UNCURRY]) >>
    FIRST [qpat_x_assum `yul_call_code _ _ _ _ _ _ _ _ = _`
             (mp_tac o AP_TERM “λr. yul_world (yul_expr_machine r)”),
           qpat_x_assum `yul_call _ _ _ _ _ _ _ _ _ _ = _`
             (mp_tac o AP_TERM “λr. yul_world (yul_expr_machine r)”)] >>
    simp[yul_static_call_world, yul_static_call_code_world])
QED

Triviality eval_yul_builtin_call_world:
  (MEM op assembly_state_writes ⇒ m.static_context) ∧ ¬MEM op assembly_unsupported ⇒
  yul_world (yul_expr_machine (eval_yul_builtin_call op args vs m)) = yul_world m
Proof
  strip_tac >> Cases_on `yul_call_budget op args`
  >- simp[eval_yul_builtin_call_def, SIMP_RULE (srw_ss()) [] eval_yul_builtin_world] >>
  Cases_on `op` >>~- ([`eval_yul_builtin_call _ _ _ _`],
    gvs[assembly_state_writes_def, assembly_unsupported_def] >>
    simp[eval_yul_builtin_call_def, SIMP_RULE (srw_ss()) [] eval_yul_builtin_world,
         assembly_state_writes_def] >>
    rpt (BasicProvers.CASE_TAC >>
         gvs[SIMP_RULE (srw_ss()) [] eval_yul_builtin_world, assembly_state_writes_def]))
QED

Triviality yul_scope_world:
  yul_world (yul_push_scope m) = yul_world m ∧
  yul_world (yul_pop_scope m) = yul_world m ∧
  yul_world (yul_pop_result r).machine = yul_world r.machine ∧
  yul_world (yul_push_frame params vals names m) = yul_world m
Proof
  simp[yul_push_scope_def, yul_pop_scope_def, yul_pop_result_def, yul_push_frame_def]
QED

Triviality yul_result_world:
  yul_world (yul_normal m).machine = yul_world m ∧
  yul_world (yul_abrupt c m).machine = yul_world m ∧
  yul_world (yul_invalid reason m).machine = yul_world m ∧
  yul_world (yul_bind ns vs m).machine = yul_world m ∧
  yul_world (yul_assign ns vs m).machine = yul_world m
Proof
  simp[yul_normal_def, yul_abrupt_def, yul_invalid_def, yul_bind_def, yul_assign_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[yul_normal_def, yul_abrupt_def, yul_invalid_def])
QED

local
  val world_facts = [yul_result_world, yul_scope_world, eval_yul_builtin_call_world]
  val world_simps = Excl "PAIR_EQ" :: world_facts @
    map (SIMP_RULE (srw_ss()) []) world_facts
  fun loop_world_case tac =
    Q.SELECT_GOALS_LT_THEN [`"break or continue in loop post"`] (tac >> gvs world_simps)
in
Triviality eval_yul_world:
  (∀b. MEM b assembly_unsupported ⇒ MEM b bad) ⇒
  ((∀n fns ss m.
      (∀b. MEM b assembly_state_writes ⇒ m.static_context ∨ MEM b bad) ∧
      (∀name fd. FLOOKUP fns name = SOME fd ⇒ assembly_stmts_ok bad fd.function_body) ∧
      assembly_stmts_ok bad ss ⇒
      yul_world (eval_yul_block n fns ss m).machine = yul_world m) ∧
   (∀n fns s m.
      (∀b. MEM b assembly_state_writes ⇒ m.static_context ∨ MEM b bad) ∧
      (∀name fd. FLOOKUP fns name = SOME fd ⇒ assembly_stmts_ok bad fd.function_body) ∧
      assembly_stmt_ok bad s ⇒
      yul_world (eval_yul_stmt n fns s m).machine = yul_world m) ∧
   (∀n fns e m.
      (∀b. MEM b assembly_state_writes ⇒ m.static_context ∨ MEM b bad) ∧
      (∀name fd. FLOOKUP fns name = SOME fd ⇒ assembly_stmts_ok bad fd.function_body) ∧
      (assembly_expr_ok bad e ∨ assembly_stmt_ok bad (YulExprStmt e)) ⇒
      yul_world (yul_expr_machine (eval_yul_expr n fns e m)) = yul_world m) ∧
   (∀n fns es m.
      (∀b. MEM b assembly_state_writes ⇒ m.static_context ∨ MEM b bad) ∧
      (∀name fd. FLOOKUP fns name = SOME fd ⇒ assembly_stmts_ok bad fd.function_body) ∧
      assembly_exprs_ok bad es ⇒
      yul_world (yul_expr_machine (eval_yul_args n fns es m)) = yul_world m) ∧
   (∀n fns cond post body m.
      (∀b. MEM b assembly_state_writes ⇒ m.static_context ∨ MEM b bad) ∧
      (∀name fd. FLOOKUP fns name = SOME fd ⇒ assembly_stmts_ok bad fd.function_body) ∧
      assembly_expr_ok bad cond ∧ assembly_stmts_ok bad post ∧
      assembly_stmts_ok bad body ⇒
      yul_world (eval_yul_loop n fns cond post body m).machine = yul_world m) ∧
   (∀n fns v cases default m.
      (∀b. MEM b assembly_state_writes ⇒ m.static_context ∨ MEM b bad) ∧
      (∀name fd. FLOOKUP fns name = SOME fd ⇒ assembly_stmts_ok bad fd.function_body) ∧
      assembly_cases_ok bad cases ∧ assembly_stmts_ok bad default ⇒
      yul_world (eval_yul_cases n fns v cases default m).machine = yul_world m) ∧
   (∀n fns name args m.
      (∀b. MEM b assembly_state_writes ⇒ m.static_context ∨ MEM b bad) ∧
      (∀name fd. FLOOKUP fns name = SOME fd ⇒ assembly_stmts_ok bad fd.function_body) ⇒
      yul_world (yul_expr_machine (invoke_yul n fns name args m)) = yul_world m))
Proof
  strip_tac >> ho_match_mp_tac eval_yul_block_ind >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >>
  once_rewrite_tac[eval_yul_block_def] >>
  gvs (assembly_stmt_ok_def :: assembly_expr_ok_def :: world_simps)
  THEN_LT loop_world_case
    (rename1 `eval_yul_expr n fns c m` >> Cases_on `eval_yul_expr n fns c m`)
  THEN_LT loop_world_case
    (rename1 `eval_yul_expr n fns c m = EvalValues vals mid` >> Cases_on `vals`)
  THEN_LT loop_world_case (rename1 `EvalValues (v::vs) mid` >> Cases_on `vs`)
  THEN_LT loop_world_case (Cases_on `v = 0w`)
  THEN_LT loop_world_case
    (qmatch_goalsub_abbrev_tac `if rb.completion = YulBreak then _ else _` >>
     Cases_on `rb.completion = YulBreak`)
  THEN_LT loop_world_case (Cases_on `rb.completion = YulNormal ∨ rb.completion = YulContinue`)
  THEN_LT loop_world_case
    (qmatch_goalsub_abbrev_tac `if rp.completion = YulBreak ∨ rp.completion = YulContinue then _ else _` >>
     Cases_on `rp.completion = YulBreak ∨ rp.completion = YulContinue`)
  THEN_LT loop_world_case (Cases_on `rp.completion = YulNormal`)
  THEN_LT loop_world_case (Cases_on `n = 0`)
  >>~- ([`_ = _`],
   rpt (BasicProvers.CASE_TAC >>
        gvs (assembly_stmt_ok_def :: assembly_expr_ok_def :: world_simps)) >>
   rpt (disch_then strip_assume_tac) >>
   imp_res_tac checked_builtin_value_args >>
   gvs world_simps >>
   rpt (qpat_x_assum `eval_yul_builtin_call _ _ _ _ = _`
     (mp_tac o AP_TERM “λr. yul_world (yul_expr_machine r)”)) >>
   gvs world_simps >>
   rpt (qpat_x_assum `(∀name fd. FLOOKUP _ name = SOME fd ⇒ _) ⇒ _`
      (fn ih => first_assum (strip_assume_tac o MATCH_MP ih)) >> gvs world_simps) >>
   FIRST [qmatch_goalsub_rename_tac `eval_yul_builtin_call op args vs mid` >>
          `yul_world (yul_expr_machine (eval_yul_builtin_call op args vs mid)) = yul_world mid`
            by (irule eval_yul_builtin_call_world >> metis_tac[]) >>
          gvs[],
          metis_tac[]])
QED
end

Theorem run_yul_read_only_world:
  (∀b. MEM b assembly_unsupported ⇒ MEM b bad) ∧
  (∀b. MEM b assembly_state_writes ⇒ m.static_context ∨ MEM b bad) ∧
  assembly_stmts_ok bad code ⇒
  (run_yul n code m).machine.accounts = m.accounts ∧
  (run_yul n code m).machine.transient = m.transient ∧
  (run_yul n code m).machine.logs = m.logs ∧
  (run_yul n code m).machine.original = m.original ∧
  (run_yul n code m).machine.to_delete = m.to_delete
Proof
  strip_tac >>
  drule eval_yul_world >>
  disch_then (mp_tac o CONJUNCT1) >>
  disch_then (qspecl_then [`n`,`yul_env code`,`code`,`yul_push_scope m`] mp_tac) >>
  simp[GSYM run_yul_def, yul_push_scope_def] >>
  metis_tac[checked_yul_env_lookup]
QED

Theorem run_yul_static_world:
  assembly_stmts_ok (assembly_unsupported ++ assembly_state_writes ++ extra) code ⇒
  (run_yul n code m).machine.accounts = m.accounts ∧
  (run_yul n code m).machine.transient = m.transient ∧
  (run_yul n code m).machine.logs = m.logs ∧
  (run_yul n code m).machine.original = m.original ∧
  (run_yul n code m).machine.to_delete = m.to_delete
Proof
  strip_tac >> drule_at Any run_yul_read_only_world >> simp[]
QED

Theorem run_yul_static_frame_world:
  m.static_context ∧ assembly_stmts_ok (assembly_unsupported ++ extra) code ⇒
  (run_yul n code m).machine.accounts = m.accounts ∧
  (run_yul n code m).machine.transient = m.transient ∧
  (run_yul n code m).machine.logs = m.logs ∧
  (run_yul n code m).machine.original = m.original ∧
  (run_yul n code m).machine.to_delete = m.to_delete
Proof
  strip_tac >> drule_at Any run_yul_read_only_world >> simp[]
QED
