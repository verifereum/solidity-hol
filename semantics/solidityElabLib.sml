structure solidityElabLib :> solidityElabLib =
struct
open HolKernel Parse boolLib bossLib simpLib cv_transLib

val shared_rules = Susp.delay (fn () =>
  let
    val rule_case_rators = map
      (DatatypeSimps.mk_case_rator_thm_tyinfo o valOf o TypeBase.fetch)
      [“:destination”, “:core_atom”, “:scalar”, “:sol_type”, “:data_location”, “:elab_type”, “:access”, “:variable_binding_kind”,
       “:index_plan”, “:α + β”, “:α option”, “:α # β”, “:α list”];
  in
    rule_case_rators @ [COND_RATOR, LET_RATOR, pairTheory.UNCURRY] @
    map (DB.fetch "solidityElabBase")
      ["with1_def", "with2_def", "with3_def", "require_def",
       "with_type_name_def", "argument_statement_def", "run_rule_def", "rule_return_def",
       "rule_bind_def", "rule_ignore_def", "rule_fail_def", "rule_splice_def",
       "rule_reserve_def", "rule_bind_at_def", "rule_fresh_def", "rule_flag_def",
       "rule_fresh_binding_def", "rule_components_def", "rule_parameters_def", "rule_keep_def",
       "rule_coerce_def", "rule_at_def", "rule_read_def", "rule_capture_def",
       "rule_write_def", "rule_assign_converted_def", "assignment_value_def", "rule_call_def"] @ [LET_THM]
  end)

fun rule_ss () = Susp.force shared_rules
fun cv_rule th = cv_auto_trans (SIMP_RULE std_ss (rule_ss ()) th)

fun elab_size_ss () = boss_ss () &&
  [prim_recTheory.measure_thm, solidityImportTheory.src_expr_size_def,
   solidityImportTheory.src_stmt_size_def, listTheory.list_size_def,
   basicSizeTheory.option_size_def];
end
