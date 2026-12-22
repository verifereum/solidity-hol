Theory solidityElabStmt
Ancestors solidityImport solidityEvaluator solidityElabBase solidityElabExpr solidityElabStmtRules
Libs cv_transLib wordsLib solidityElabLib

val elab_size_ss = elab_size_ss ();

(* The caught operation of a try statement: an external call, through a
 * declaration or a function value, or a creation, elaborated as it is
 * outside a try and caught. Kept out of elab_stmt, whose termination proof
 * the case split on the call's form would multiply. *)
Definition try_operation_def:
  try_operation ctx n id call =
    case call of
      SrcExternalCall _ _ _ _ _ _ => caught_call id (elab_expr ctx n call)
    | SrcExternalFunctionCall _ _ _ _ _ => caught_call id (elab_expr ctx n call)
    | SrcCreate _ _ _ _ _ _ => caught_call id (elab_expr ctx n call)
    | _ => INR [(id, "unsupported try statement")]
End

Definition elab_stmts_def:
  (elab_stmts ctx n [] = INL (([], ctx), n)) ∧
  (elab_stmts ctx n (st :: ss) =
    let head = elab_stmt ctx n st in
    let tail = elab_stmts (statement_context (after_failure ctx st) head)
                (elab_after n head) ss in
    prepend_statement head tail) ∧
  (elab_stmt ctx n (SrcBlock info ss) =
    statement_scope ctx (elab_stmts (ctx with scope := info.node_id) n ss)) ∧
  (elab_stmt ctx n (SrcUncheckedBlock info ss) =
    statement_scope ctx (elab_stmts (ctx with <| mode := UncheckedArithmetic;
                                                scope := info.node_id |>) n ss)) ∧
  (elab_stmt ctx n (SrcExpressionStatement _ e) =
    expression_statement ctx (elab_expr ctx n e)) ∧
  (elab_stmt ctx n (SrcTryStatement info call ok ps body handlers) =
    let call = try_operation ctx n info.node_id call in
    let prep = try_success ctx info.node_id ps (try_call info.node_id ok.node_id ps body call) in
    let success = elab_stmt (handler_context ctx ps prep) (elab_after n prep) body in
    let catches = elab_catches ctx (elab_after (elab_after n prep) success)
                    (try_failure_data prep) T handlers in
    try_statement ctx prep success catches) ∧
  (elab_stmt ctx n (SrcVariableDeclarationStatement info assigned decls NONE) =
    default_declaration ctx n info.node_id assigned decls) ∧
  (elab_stmt ctx n (SrcVariableDeclarationStatement info assigned decls (SOME e)) =
    declaration_statement ctx info.node_id assigned decls (elab_values ctx n e)) ∧
  (elab_stmt ctx n (SrcIfStatement info c t e) =
    let cond = elab_condition ctx n (SOME c) in
    let th = elab_stmt ctx (elab_after n cond) t in
    let el = elab_for_init ctx (elab_after (elab_after n cond) th) e in
    if_statement ctx info.node_id t e cond th el) ∧
  (elab_stmt ctx n (SrcWhileStatement info c bd) =
    let cond = elab_condition ctx n (SOME c) in
    let body = elab_stmt (ctx with in_loop := T) (elab_after n cond) bd in
    while_statement ctx info.node_id F bd cond body) ∧
  (elab_stmt ctx n (SrcDoWhileStatement info bd c) =
    let body = elab_stmt (ctx with in_loop := T) n bd in
    let cond = elab_condition ctx (elab_after n body) (SOME c) in
    while_statement ctx info.node_id T bd cond body) ∧
  (elab_stmt ctx n (SrcForStatement info ini c nx bd) =
    let scope = ctx with scope := info.node_id in
    let init = elab_for_init scope n ini in
    let scope = statement_context (optional_after_failure scope ini) init in
    let ni = elab_after n init in
    let cond = elab_condition scope ni c in
    let nc = elab_after ni cond in
    let next = elab_for_init scope nc nx in
    let body = elab_stmt (scope with in_loop := T) (elab_after nc next) bd in
    for_statement ctx info.node_id ini nx bd init cond next body) ∧
  (elab_stmt ctx n (SrcPlaceholder info) = placeholder_statement ctx n info.node_id) ∧
  (elab_stmt ctx n (SrcBreak info) = loop_control ctx n info.node_id BreakStmt) ∧
  (elab_stmt ctx n (SrcContinue info) = loop_control ctx n info.node_id ContinueStmt) ∧
  (elab_stmt ctx n (SrcReturn info returns_id NONE) =
    return_statement ctx n info.node_id returns_id) ∧
  (elab_stmt ctx n (SrcReturn info returns_id (SOME e)) =
    return_values ctx info.node_id returns_id e (elab_values ctx n e)) ∧
  (elab_stmt ctx n (SrcEmit info ev args order) =
    emit_statement ctx info.node_id ev (expr_ids args) order (elab_arg_values ctx n args)) ∧
  (elab_stmt ctx n (SrcRevertError info err args order) =
    revert_statement ctx info.node_id err (expr_ids args) order (elab_arg_values ctx n args)) ∧
  (elab_stmt ctx n (SrcInlineAssembly info code refs) =
    assembly_statement ctx info.node_id code refs (elab_assembly_references ctx n info.node_id refs)) ∧
  (elab_stmt ctx n (SrcUnsupportedStmt info msg es ss) =
    let expressions = operand_values (elab_arg_values ctx n es) in
    let statements = elab_stmts ctx (elab_after n expressions) ss in
    unsupported_statement info.node_id msg expressions statements) ∧
  (elab_for_init ctx n NONE = INL (([], ctx), n)) ∧
  (elab_for_init ctx n (SOME st) = elab_stmt ctx n st) ∧
  (elab_catches ctx n failure write_selector [] = INL (([RevertStmt failure], ctx), n)) ∧
  (elab_catches ctx n failure write_selector (SrcCatchClause info kind ps body :: rest) =
    let prep = catch_parameters ctx n failure write_selector info kind ps in
    let handler = elab_stmt (handler_context ctx ps prep) (elab_after n prep) body in
    let tail = elab_catches ctx (elab_after (elab_after n prep) handler) failure F rest in
    catch_clause ctx prep handler tail)
Termination
  qexists_tac ‘measure (λx. case x of
     INL (ctx, n, ss) => list_size src_stmt_size ss
   | INR (INL (ctx, n, st)) => src_stmt_size st
   | INR (INR (INL (ctx, n, st))) => option_size src_stmt_size st
   | INR (INR (INR (ctx, n, failure, write_selector, cs))) =>
       list_size src_catch_size cs)’ >>
  conj_tac >- simp[prim_recTheory.WF_measure] >>
  rpt conj_tac >>
  FIRST [rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
         ASM_SIMP_TAC elab_size_ss []]
End

val () = cv_auto_trans try_operation_def;

val elab_stmts_pre_def = cv_auto_trans_pre_rec
  "elab_stmts_pre elab_stmt_pre elab_for_init_pre elab_catches_pre" elab_stmts_def (
  WF_REL_TAC ‘measure (λx. case x of
     INL (ctx, n, ss) => cv_size ss
   | INR (INL (ctx, n, st)) => cv_size st
   | INR (INR (INL (ctx, n, st))) => cv_size st
   | INR (INR (INR (ctx, n, failure, write_selector, cs))) => cv_size cs)’ >>
  cv_termination_tac
);

val unfold_elab_stmts_pre_tac = PURE_ONCE_REWRITE_TAC [elab_stmts_pre_def];

(* By the size of the syntax, so that each hypothesis is for every context;
 * the precondition is unfolded once before splitting on the statement. *)
Theorem elab_stmts_pre_bounded[local]:
  !b.
  (!ctx n ss. list_size src_stmt_size ss < b ==> elab_stmts_pre ctx n ss) /\
  (!ctx n st. src_stmt_size st < b ==> elab_stmt_pre ctx n st) /\
  (!ctx n st. option_size src_stmt_size st < b ==> elab_for_init_pre ctx n st) /\
  (!ctx n failure write_selector cs.
      list_size src_catch_size cs < b ==>
      elab_catches_pre ctx n failure write_selector cs)
Proof
  completeInduct_on ‘b’ >> rpt conj_tac >> rpt gen_tac >> disch_tac >>
  qpat_x_assum ‘!m. m < b ==> _’ (drule_then strip_assume_tac) >>
  FIRST [unfold_elab_stmts_pre_tac >> rpt conj_tac >>
         FIRST [rpt gen_tac >> rpt (disch_then strip_assume_tac) >>
                rpt BasicProvers.VAR_EQ_TAC >>
                ASM_SIMP_TAC elab_size_ss
                  [elab_expr_pre, elab_arg_values_pre, declare_values_pre,
                   elab_assembly_references_pre, bind_failed_pre]]]
QED

Theorem elab_stmts_pre[cv_pre]:
  (∀ctx n ss. elab_stmts_pre ctx n ss) ∧
  (∀ctx n st. elab_stmt_pre ctx n st) ∧
  (∀ctx n st. elab_for_init_pre ctx n st) ∧
  (∀ctx n failure write_selector cs.
      elab_catches_pre ctx n failure write_selector cs)
Proof
  rpt conj_tac >> rpt gen_tac >| [
    irule (cj 1 elab_stmts_pre_bounded) >>
    qexists_tac ‘list_size src_stmt_size ss + 1’,
    irule (cj 2 elab_stmts_pre_bounded) >>
    qexists_tac ‘src_stmt_size st + 1’,
    irule (cj 3 elab_stmts_pre_bounded) >>
    qexists_tac ‘option_size src_stmt_size st + 1’,
    irule (cj 4 elab_stmts_pre_bounded) >>
    qexists_tac ‘list_size src_catch_size cs + 1’] >>
  FIRST [simp[]]
QED
