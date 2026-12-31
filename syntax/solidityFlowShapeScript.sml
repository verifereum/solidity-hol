Theory solidityFlowShape
Ancestors option[qualified,ignore_grammar]
  solidityAST solidityCore solidityCoreFlow solidityCoreSafety solidityCoreWf alist list

Definition core_flow_anchored_def:
  (core_flow_anchored (shells : (ast_id # core_shell) list) live (CoreShell x) ⇔ IS_SOME (ALOOKUP shells x)) ∧
  (core_flow_anchored shells live (CoreShellSlot x _) ⇔ IS_SOME (ALOOKUP shells x)) ∧
  (core_flow_anchored shells live (CoreProduct values) ⇔ core_flow_anchored_values shells live values) ∧
  (core_flow_anchored shells live (CoreSuccessFlag x) ⇔ live x) ∧
  (core_flow_anchored shells live (CoreOnSuccess x) ⇔ live x) ∧
  (core_flow_anchored _ _ _ ⇔ T) ∧
  (core_flow_anchored_values shells live [] ⇔ T) ∧
  (core_flow_anchored_values shells live (v::vs) ⇔
    core_flow_anchored shells live v ∧ core_flow_anchored_values shells live vs)
End

Definition core_flow_shape_def:
  core_flow_shape ctx flow ⇔
    (∀x. IS_SOME (ALOOKUP flow.values x) ⇔ core_flow_live ctx x) ∧
    (∀t. IS_SOME (ALOOKUP flow.captured t) ⇔ IS_SOME (ALOOKUP ctx.targets t)) ∧
    ALL_DISTINCT (MAP FST flow.captured) ∧
    (∀x. IS_SOME (ALOOKUP flow.shells x) ⇒ core_flow_live ctx x) ∧
    EVERY (core_flow_live ctx) flow.succeeded ∧
    (∀x value. ALOOKUP flow.values x = SOME value ⇒ core_flow_anchored flow.shells (core_flow_live ctx) value) ∧
    ∀t cap. ALOOKUP flow.captured t = SOME cap ⇒
      case cap of
        CoreBindingTarget x => core_flow_live ctx x
      | CoreValueTarget (CoreReference _) => T
      | CoreValueTarget (CoreShellSlot x _) => IS_SOME (ALOOKUP flow.shells x)
      | _ => F
End

Definition core_flow_retains_shape_def:
  core_flow_retains_shape ctx old next ⇔
    (∀x. core_flow_live ctx x ⇒
      OPTION_MAP (λshell. shell.shell_slots) (ALOOKUP old.shells x) =
      OPTION_MAP (λshell. shell.shell_slots) (ALOOKUP next.shells x)) ∧
    ∀t. IS_SOME (ALOOKUP ctx.targets t) ⇒ ALOOKUP old.captured t = ALOOKUP next.captured t
End

Definition core_flow_exit_shape_def:
  core_flow_exit_shape ctx next old exits ⇔
    (∀flow. exits.flow_normal = SOME flow ⇒
       core_flow_shape next flow ∧ core_flow_retains_shape ctx old flow) ∧
    (∀flow. exits.flow_break = SOME flow ⇒
       core_flow_shape ctx flow ∧ core_flow_retains_shape ctx old flow) ∧
    (∀flow. exits.flow_continue = SOME flow ⇒
       core_flow_shape ctx flow ∧ core_flow_retains_shape ctx old flow)
End

Theorem anchored_mono:
  (∀shells live v other live'.
     core_flow_anchored shells live v ∧
     (∀x. IS_SOME (ALOOKUP shells x) ⇒ IS_SOME (ALOOKUP other x)) ∧
     (∀x. live x ⇒ live' x) ⇒
     core_flow_anchored other live' v) ∧
  (∀shells live vs other live'.
     core_flow_anchored_values shells live vs ∧
     (∀x. IS_SOME (ALOOKUP shells x) ⇒ IS_SOME (ALOOKUP other x)) ∧
     (∀x. live x ⇒ live' x) ⇒
     core_flow_anchored_values other live' vs)
Proof
  ho_match_mp_tac core_flow_anchored_ind >>
  rw[core_flow_anchored_def] >> metis_tac[]
QED

Theorem anchored_values_every:
  core_flow_anchored_values shells live vs ⇔ EVERY (core_flow_anchored shells live) vs
Proof
  Induct_on `vs` >> simp[core_flow_anchored_def]
QED

Theorem flow_shape_atom:
  core_flow_shape ctx flow ⇒ core_flow_anchored flow.shells (core_flow_live ctx) (core_flow_atom flow a)
Proof
  Cases_on `a` >> simp[core_flow_atom_def, core_flow_anchored_def] >>
  rename1 `ALOOKUP flow.values x` >> Cases_on `ALOOKUP flow.values x` >>
  simp[core_flow_anchored_def, core_flow_shape_def] >> metis_tac[]
QED

Theorem flow_forget_lookup[simp]:
  ALOOKUP (core_flow_forget x entries) y =
  if y = x then NONE else ALOOKUP entries y
Proof
  Cases_on `y = x` >> simp[core_flow_forget_def, pairTheory.LAMBDA_PROD, ALOOKUP_FILTER]
QED

Theorem flow_retains_refl[simp]:
  core_flow_retains_shape ctx flow flow
Proof
  simp[core_flow_retains_shape_def]
QED

Theorem flow_retains_trans:
  core_flow_retains_shape ctx old mid ∧ core_flow_retains_shape ctx mid next ⇒
  core_flow_retains_shape ctx old next
Proof
  simp[core_flow_retains_shape_def] >> metis_tac[]
QED

Theorem flow_retains_weaken:
  core_context_extends ctx inner ∧ core_flow_retains_shape inner old out ⇒
  core_flow_retains_shape ctx old out
Proof
  rw[core_flow_retains_shape_def, core_context_extends_def, core_flow_live_def] >>
  metis_tac[optionTheory.IS_SOME_EXISTS]
QED

Theorem flow_shape_loop[simp]:
  core_flow_shape (ctx with in_loop := b) flow ⇔ core_flow_shape ctx flow
Proof
  `core_flow_live (ctx with in_loop := b) = core_flow_live ctx` by
    simp[FUN_EQ_THM, core_flow_live_def] >>
  simp[core_flow_shape_def, core_flow_live_def]
QED

Theorem flow_retains_loop[simp]:
  core_flow_retains_shape (ctx with in_loop := b) old out ⇔
  core_flow_retains_shape ctx old out
Proof
  simp[core_flow_retains_shape_def, core_flow_live_def]
QED

Theorem flow_live_extends:
  core_context_extends ctx inner ∧ core_flow_live ctx x ⇒ core_flow_live inner x
Proof
  rw[core_context_extends_def, core_flow_live_def, optionTheory.IS_SOME_EXISTS] >>
  metis_tac[]
QED

Theorem flow_live_loop[simp]:
  core_flow_live (ctx with in_loop := b) x ⇔ core_flow_live ctx x
Proof
  simp[core_flow_live_def]
QED

Theorem flow_shape_true[simp]:
  core_flow_shape ctx (core_flow_true flow a) ⇔ core_flow_shape ctx flow
Proof
  mp_tac flow_shape_atom >>
  Cases_on `core_flow_atom flow a` >>
  simp[core_flow_true_def, core_flow_shape_def, core_flow_anchored_def] >> metis_tac[]
QED

Theorem flow_retains_true[simp]:
  (core_flow_retains_shape ctx (core_flow_true flow a) out ⇔
     core_flow_retains_shape ctx flow out) ∧
  (core_flow_retains_shape ctx old (core_flow_true flow a) ⇔
     core_flow_retains_shape ctx old flow)
Proof
  Cases_on `core_flow_atom flow a` >> simp[core_flow_true_def, core_flow_retains_shape_def]
QED

Theorem leave_value_anchored:
  (∀ctx flow v shells out live.
    core_flow_anchored flow.shells live v ∧
    (∀x. core_flow_live ctx x ⇒ ALOOKUP shells x = ALOOKUP flow.shells x) ∧
    core_flow_leave_value ctx flow v = SOME out ⇒ core_flow_anchored shells (core_flow_live ctx) out) ∧
  (∀ctx flow vs shells outs live.
    core_flow_anchored_values flow.shells live vs ∧
    (∀x. core_flow_live ctx x ⇒ ALOOKUP shells x = ALOOKUP flow.shells x) ∧
    core_flow_leave_values ctx flow vs = SOME outs ⇒ core_flow_anchored_values shells (core_flow_live ctx) outs)
Proof
  ho_match_mp_tac core_flow_leave_value_ind >>
  rw[core_flow_leave_value_def, AllCaseEqs(), core_flow_anchored_def] >>
  gvs[AllCaseEqs(), core_flow_anchored_def] >> metis_tac[]
QED

Theorem leave_bindings_lookup:
  ∀bs ctx flow out. core_flow_leave_bindings ctx flow bs = SOME out ⇒
    ∀x. if core_flow_live ctx x then
       (IS_SOME (ALOOKUP out x) ⇔ IS_SOME (ALOOKUP bs x)) ∧
       ALOOKUP out x = OPTION_BIND (ALOOKUP bs x) (core_flow_leave_value ctx flow)
     else ALOOKUP out x = NONE
Proof
  Induct >> simp[core_flow_leave_bindings_def] >>
  Cases >> simp[core_flow_leave_bindings_def, AllCaseEqs()] >>
  rw[] >> gvs[] >> first_x_assum drule >> disch_then (qspec_then `x` mp_tac) >>
  rw[] >> gvs[]
QED

Theorem leave_captures_lookup:
  ∀cs ctx flow out. core_flow_leave_captures ctx flow cs = SOME out ⇒
    (∀x. ALOOKUP out x =
       if IS_SOME (ALOOKUP ctx.targets x) then
         OPTION_BIND (ALOOKUP cs x) (core_flow_leave_target ctx flow)
       else NONE) ∧
    (ALL_DISTINCT (MAP FST cs) ⇒ ALL_DISTINCT (MAP FST out))
Proof
  Induct >> simp[core_flow_leave_captures_def] >>
  Cases >> simp[core_flow_leave_captures_def, AllCaseEqs(), optionTheory.IS_NONE_EQ_NONE] >>
  rpt gen_tac >> strip_tac >> gvs[]
  >- (first_x_assum drule >> strip_tac >> conj_tac >> rw[] >> gvs[]) >>
  first_x_assum drule >> strip_tac >> conj_tac
  >- (rw[] >> gvs[]) >>
  strip_tac >> gvs[] >>
  simp[GSYM ALOOKUP_NONE] >> Cases_on `ALOOKUP ctx.targets q` >> gvs[ALOOKUP_NONE]
QED

Theorem scope_projection_lookups:
  core_flow_leave_scope ctx flow = SOME out ⇒
    (∀x. ALOOKUP out.values x =
       if core_flow_live ctx x then
         OPTION_BIND (ALOOKUP flow.values x) (core_flow_leave_value ctx flow)
       else NONE) ∧
    (∀x. core_flow_live ctx x ⇒
       (IS_SOME (ALOOKUP out.values x) ⇔ IS_SOME (ALOOKUP flow.values x))) ∧
    (∀x. ALOOKUP out.captured x =
       if IS_SOME (ALOOKUP ctx.targets x) then
         OPTION_BIND (ALOOKUP flow.captured x) (core_flow_leave_target ctx flow)
       else NONE) ∧
    (ALL_DISTINCT (MAP FST flow.captured) ⇒ ALL_DISTINCT (MAP FST out.captured)) ∧
    (∀x. ALOOKUP out.shells x = if core_flow_live ctx x then ALOOKUP flow.shells x else NONE) ∧
    out.succeeded = FILTER (core_flow_live ctx) flow.succeeded
Proof
  simp[core_flow_leave_scope_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule leave_bindings_lookup >> drule leave_captures_lookup >> strip_tac >> strip_tac >>
  simp[combinTheory.o_DEF, pairTheory.LAMBDA_PROD, ALOOKUP_FILTER] >>
  rpt conj_tac >> gen_tac
  >- (qpat_x_assum `∀x. if core_flow_live _ x then _ else _` (qspec_then `x` mp_tac) >>
      Cases_on `core_flow_live ctx x` >> simp[])
  >- (qpat_x_assum `∀x. if core_flow_live _ x then _ else _` (qspec_then `x` mp_tac) >>
      Cases_on `core_flow_live ctx x` >> simp[])
  >- (Cases_on `ALOOKUP ctx.targets x` >> simp[]) >>
  Cases_on `core_flow_live ctx x` >> simp[]
QED

Theorem flow_retains_shell_present:
  core_flow_retains_shape ctx old flow ∧ core_flow_live ctx x ⇒
  (IS_SOME (ALOOKUP old.shells x) ⇔ IS_SOME (ALOOKUP flow.shells x))
Proof
  strip_tac >> fs[core_flow_retains_shape_def] >>
  first_x_assum drule >>
  Cases_on `ALOOKUP old.shells x` >> Cases_on `ALOOKUP flow.shells x` >> simp[]
QED

Theorem leave_target_unchanged:
  core_flow_shape ctx old ∧ ALOOKUP old.captured t = SOME cap ⇒
  core_flow_leave_target ctx flow cap = SOME cap
Proof
  simp[core_flow_shape_def] >> strip_tac >> first_x_assum drule >>
  Cases_on `cap` >> simp[core_flow_leave_target_def] >>
  rename1 `core_flow_leave_value ctx flow v` >> Cases_on `v` >>
  simp[core_flow_leave_value_def] >> metis_tac[]
QED

Theorem scope_projection_capture:
  core_flow_shape ctx old ∧ core_flow_retains_shape ctx old flow ∧
  core_flow_leave_scope ctx flow = SOME out ⇒
  ALOOKUP out.captured t = ALOOKUP old.captured t
Proof
  strip_tac >> drule scope_projection_lookups >> strip_tac >> simp[] >>
  Cases_on `ALOOKUP ctx.targets t` >> gvs[]
  >- (fs[core_flow_shape_def] >>
      qpat_x_assum `∀t. IS_SOME (ALOOKUP old.captured t) ⇔ _` (qspec_then `t` mp_tac) >>
      Cases_on `ALOOKUP old.captured t` >> simp[]) >>
  `ALOOKUP flow.captured t = ALOOKUP old.captured t` by
    fs[core_flow_retains_shape_def] >>
  Cases_on `ALOOKUP old.captured t` >> gvs[] >>
  drule_all leave_target_unchanged >> simp[]
QED

Theorem scope_projection_shape:
  core_flow_shape ctx old ∧ core_flow_shape inner flow ∧
  (∀x. core_flow_live ctx x ⇒ core_flow_live inner x) ∧
  core_flow_retains_shape ctx old flow ∧
  core_flow_leave_scope ctx flow = SOME out ⇒
  core_flow_shape ctx out ∧ core_flow_retains_shape ctx old out
Proof
  strip_tac >>
  `∀t. ALOOKUP out.captured t = ALOOKUP old.captured t` by
    metis_tac[scope_projection_capture] >>
  drule scope_projection_lookups >> strip_tac >>
  qpat_x_assum `∀x. ALOOKUP out.captured x = if _ then _ else _` kall_tac >>
  `∀x. core_flow_live ctx x ⇒ ALOOKUP out.shells x = ALOOKUP flow.shells x` by simp[] >>
  `∀x. IS_SOME (ALOOKUP old.shells x) ⇒ IS_SOME (ALOOKUP out.shells x)` by
    (rpt strip_tac >>
     `core_flow_live ctx x` by metis_tac[core_flow_shape_def] >>
     drule_all flow_retains_shell_present >> simp[]) >>
  reverse conj_tac
  >- (fs[core_flow_retains_shape_def] >> metis_tac[]) >>
  fs[core_flow_shape_def] >> rpt conj_tac
  >- (gen_tac >> Cases_on `core_flow_live ctx x` >> fs[] >> metis_tac[])
  >- (gen_tac >> Cases_on `core_flow_live ctx x` >> simp[])
  >- simp[EVERY_FILTER, EVERY_MEM]
  >- (rpt strip_tac >> irule (CONJUNCT1 leave_value_anchored) >>
      metis_tac[]) >>
  rpt strip_tac >>
  qpat_x_assum `∀t cap. ALOOKUP old.captured t = SOME cap ⇒ _` drule >>
  Cases_on `cap` >> simp[] >>
  qmatch_asmsub_rename_tac `SOME (CoreValueTarget v)` >> Cases_on `v` >> simp[] >>
  metis_tac[]
QED

Theorem project_flow_shape:
  core_flow_shape ctx old ∧
  (∀x. core_flow_live ctx x ⇒ core_flow_live inner x) ∧
  (∀flow. opt = SOME flow ⇒ core_flow_shape inner flow ∧ core_flow_retains_shape ctx old flow) ∧
  core_flow_project ctx opt = SOME projected ⇒
  ∀out. projected = SOME out ⇒ core_flow_shape ctx out ∧ core_flow_retains_shape ctx old out
Proof
  Cases_on `opt` >> simp[core_flow_project_def] >>
  simp[optionTheory.OPTION_MAP_EQ_SOME] >> metis_tac[scope_projection_shape]
QED

Theorem project_exits_shape:
  core_flow_shape ctx old ∧ core_flow_exit_shape ctx inner old exits ∧
  (∀x. core_flow_live ctx x ⇒ core_flow_live inner x) ∧
  core_flow_project_exits ctx exits = SOME projected ⇒
  core_flow_exit_shape ctx ctx old projected
Proof
  simp[core_flow_project_exits_def, AllCaseEqs(), core_flow_exit_shape_def] >>
  strip_tac >> gvs[] >> rpt conj_tac >> rpt strip_tac >>
  metis_tac[project_flow_shape]
QED

Theorem join_shells_lookup:
  ALOOKUP (core_flow_join left right).shells x =
    OPTION_MAP (λshell. shell with initialized :=
      case ALOOKUP right.shells x of
        SOME other => FILTER (λs. MEM s other.initialized) shell.initialized
      | NONE => []) (ALOOKUP left.shells x)
Proof
  simp[core_flow_join_def, ALOOKUP_MAP_2]
QED

Theorem join_values_lookup:
  ALOOKUP (core_flow_join left right).values x =
    OPTION_MAP (λv. core_flow_join_value left right v
                    (core_flow_atom right (BoundAtom x))) (ALOOKUP left.values x)
Proof
  simp[core_flow_join_def, ALOOKUP_MAP_2]
QED

Theorem join_shell_presence[simp]:
  IS_SOME (ALOOKUP (core_flow_join left right).shells x) ⇔ IS_SOME (ALOOKUP left.shells x)
Proof
  Cases_on `ALOOKUP left.shells x` >> simp[join_shells_lookup]
QED

Theorem join_value_anchored:
  core_flow_anchored left.shells live v ⇒
  core_flow_anchored (core_flow_join left right).shells live (core_flow_join_value left right v w)
Proof
  rw[core_flow_join_value_def] >>
  simp[core_flow_anchored_def, AllCaseEqs()] >>
  TRY (irule (CONJUNCT1 anchored_mono) >> qexistsl_tac [`live`,`left.shells`] >> simp[] >> NO_TAC) >>
  Cases_on `v` >> Cases_on `w` >> simp[core_flow_anchored_def]
QED

Theorem join_captured[simp]:
  (core_flow_join left right).captured = left.captured
Proof
  simp[core_flow_join_def]
QED

Theorem join_shape:
  core_flow_shape ctx left ⇒ core_flow_shape ctx (core_flow_join left right)
Proof
  simp[core_flow_shape_def, join_values_lookup, optionTheory.IS_SOME_MAP] >>
  strip_tac >> rpt conj_tac
  >- (fs[core_flow_join_def, MEM_FILTER, EVERY_MEM] >> metis_tac[])
  >- (rpt gen_tac >> Cases_on `ALOOKUP left.values x` >>
      simp[] >> strip_tac >> irule join_value_anchored >> metis_tac[]) >>
  rpt strip_tac >> first_x_assum drule >>
  Cases_on `cap` >> simp[] >>
  qmatch_asmsub_rename_tac `SOME (CoreValueTarget v)` >> Cases_on `v` >> simp[]
QED

Theorem join_retains:
  core_flow_retains_shape ctx left (core_flow_join left right)
Proof
  simp[core_flow_retains_shape_def, join_shells_lookup] >>
  gen_tac >> Cases_on `ALOOKUP left.shells x` >> simp[]
QED

Theorem merge_flow_shape:
  (∀f. l = SOME f ⇒ core_flow_shape next f ∧ core_flow_retains_shape ctx old f) ∧
  (∀f. r = SOME f ⇒ core_flow_shape next f ∧ core_flow_retains_shape ctx old f) ∧
  core_flow_merge l r = SOME out ⇒
  core_flow_shape next out ∧ core_flow_retains_shape ctx old out
Proof
  Cases_on `l` >> Cases_on `r` >> simp[core_flow_merge_def] >>
  metis_tac[join_shape, join_retains, flow_retains_trans]
QED

Theorem merge_exits_shape:
  core_flow_exit_shape ctx next old l ∧ core_flow_exit_shape ctx next old r ⇒
  core_flow_exit_shape ctx next old (core_flow_merge_exits l r)
Proof
  rw[core_flow_merge_exits_def, core_flow_exit_shape_def] >>
  metis_tac[merge_flow_shape]
QED

Theorem flow_navigate_target:
  core_flow_anchored flow.shells (core_flow_live ctx) (core_flow_atom flow a) ∧
  core_flow_navigate ctx flow a nav = SOME v ⇒
  (case v of
     CoreReference _ => T
   | CoreShellSlot x _ => IS_SOME (ALOOKUP flow.shells x)
   | _ => F)
Proof
  Cases_on `core_flow_atom flow a` >>
  rw[core_flow_navigate_def, core_flow_anchored_def, AllCaseEqs()] >> simp[]
QED

Theorem flow_navigate_anchored:
  core_flow_anchored flow.shells (core_flow_live ctx) (core_flow_atom flow a) ∧
  core_flow_navigate ctx flow a nav = SOME v ⇒ core_flow_anchored flow.shells (core_flow_live ctx) v
Proof
  strip_tac >> drule_all flow_navigate_target >>
  Cases_on `v` >> simp[core_flow_anchored_def]
QED

Theorem flow_product_component_anchored:
  core_flow_anchored shells live (CoreProduct vs) ∧ oEL n vs = SOME v ⇒
  core_flow_anchored shells live v
Proof
  rw[core_flow_anchored_def, anchored_values_every, oEL_EQ_EL, EVERY_EL]
QED

Theorem default_flow_anchored[simp]:
  core_flow_anchored shells live (core_default_flow ty)
Proof
  simp[core_default_flow_def] >> rpt (CASE_TAC >> simp[core_flow_anchored_def])
QED

Theorem core_procedure_initial_flow_shape:
  core_flow_shape (procedure_check_context p) (core_procedure_initial_flow p)
Proof
  simp[core_flow_shape_def, core_flow_live_def, core_procedure_initial_flow_def,
       procedure_check_context_def, MAP_APPEND, ALOOKUP_APPEND, ALOOKUP_MAP, ALOOKUP_MAP_2] >>
  conj_tac >> gen_tac >>
  Cases_on `ALOOKUP p.parameters x` >> Cases_on `ALOOKUP p.return_bindings x` >>
  simp[core_flow_anchored_def]
QED

Theorem try_flow_anchored[simp]:
  live x ⇒ core_flow_anchored shells live (core_try_flow x tys)
Proof
  simp[core_try_flow_def, core_flow_anchored_def, anchored_values_every, EVERY_MAP, EVERY_MEM] >>
  rpt strip_tac >> IF_CASES_TAC >> simp[core_flow_anchored_def]
QED

Theorem flow_define_shape_cases:
  core_flow_shape ctx flow ∧ core_flow_define env ctx x ann oper flow = SOME (v, mid) ⇒
    (mid = flow ∧ core_flow_anchored flow.shells (λy. y = x ∨ core_flow_live ctx y) v) ∨
    (∃shell. v = CoreShell x ∧
       mid = flow with shells := (x, shell)::core_flow_forget x flow.shells)
Proof
  strip_tac >>
  `∀a. core_flow_anchored flow.shells (λy. y = x ∨ core_flow_live ctx y) (core_flow_atom flow a)` by
    (gen_tac >> irule (cj 1 anchored_mono) >>
     qexistsl_tac [`core_flow_live ctx`,`flow.shells`] >> simp[flow_shape_atom]) >>
  Cases_on `oper` >>
  gvs[core_flow_define_def, AllCaseEqs(), optionTheory.OPTION_MAP_EQ_SOME,
      core_flow_anchored_def, anchored_values_every, EVERY_MAP, EVERY_MEM]
  >- metis_tac[flow_product_component_anchored]
  >- (disj1_tac >> irule (cj 1 anchored_mono) >>
      qexistsl_tac [`core_flow_live ctx`,`flow.shells`] >>
      simp[] >> metis_tac[flow_navigate_anchored, flow_shape_atom]) >>
  disj2_tac >> metis_tac[]
QED

Theorem set_value_shape:
  core_flow_shape ctx flow ∧ core_flow_anchored flow.shells (core_flow_live next) v ∧
  next.targets = ctx.targets ∧ (∀y. core_flow_live next y ⇔ y = x ∨ core_flow_live ctx y) ⇒
  core_flow_shape next (core_flow_set_value x v flow)
Proof
  simp[core_flow_shape_def, core_flow_set_value_def] >> strip_tac >> rpt conj_tac
  >- (qx_gen_tac `y` >> Cases_on `x = y` >> simp[] >> metis_tac[])
  >- (fs[EVERY_MEM] >> metis_tac[])
  >- (rpt gen_tac >> rename1 `ALOOKUP flow.values y` >> Cases_on `x = y` >> simp[] >>
      strip_tac >> gvs[] >> irule (cj 1 anchored_mono) >>
      qexistsl_tac [`core_flow_live ctx`,`flow.shells`] >> simp[] >> metis_tac[])
  >> rpt strip_tac >> first_x_assum drule >>
  Cases_on `cap` >> simp[] >> metis_tac[]
QED

Theorem set_value_retains[simp]:
  core_flow_retains_shape ctx old (core_flow_set_value x v flow) ⇔
  core_flow_retains_shape ctx old flow
Proof
  simp[core_flow_set_value_def, core_flow_retains_shape_def]
QED

Theorem change_shells_shape:
  core_flow_shape ctx flow ∧
  (∀y. IS_SOME (ALOOKUP flow.shells y) ⇒ IS_SOME (ALOOKUP shells y)) ∧
  (∀y. IS_SOME (ALOOKUP shells y) ⇒ core_flow_live ctx y) ⇒
  core_flow_shape ctx (flow with shells := shells)
Proof
  simp[core_flow_shape_def] >> strip_tac >> conj_tac
  >- (rpt strip_tac >> irule (CONJUNCT1 anchored_mono) >> metis_tac[]) >>
  rpt strip_tac >> first_x_assum drule >> Cases_on `cap` >> simp[] >>
  qmatch_asmsub_rename_tac `SOME (CoreValueTarget v)` >> Cases_on `v` >> simp[] >>
  metis_tac[]
QED

Theorem update_shell_lookup[simp]:
  ALOOKUP ((x,shell)::core_flow_forget x shells) y =
    if x = y then SOME shell else ALOOKUP shells y
Proof
  Cases_on `x = y` >> simp[] >> metis_tac[]
QED

Theorem update_shell_shape:
  core_flow_shape ctx flow ∧ core_flow_live ctx x ⇒
  core_flow_shape ctx (flow with shells := (x,shell)::core_flow_forget x flow.shells)
Proof
  strip_tac >> irule change_shells_shape >> simp[] >>
  fs[core_flow_shape_def] >> rw[] >> Cases_on `x = y` >> gvs[]
QED

Theorem update_shell_retains:
  (core_flow_live ctx x ⇒
     OPTION_MAP (λs. s.shell_slots) (ALOOKUP flow.shells x) = SOME shell.shell_slots) ⇒
  core_flow_retains_shape ctx flow
    (flow with shells := (x,shell)::core_flow_forget x flow.shells)
Proof
  simp[core_flow_retains_shape_def] >> strip_tac >>
  qx_gen_tac `y` >> Cases_on `x = y` >> gvs[]
QED

Theorem live_bind_core_id[simp]:
  core_flow_live (bind_core_id x ty ctx) y ⇔ y = x ∨ core_flow_live ctx y
Proof
  Cases_on `x = y` >> simp[bind_core_id_def, core_flow_live_def]
QED

Theorem set_value_overwrite:
  core_flow_set_value x v (core_flow_set_value x w flow) = core_flow_set_value x v flow
Proof
  simp[core_flow_set_value_def, core_flow_forget_def, rich_listTheory.FILTER_IDEM]
QED

Theorem define_shape:
  core_flow_shape ctx flow ∧ fresh_core_id ctx x ∧
  core_flow_define env ctx x ty oper flow = SOME (v, mid) ⇒
  core_flow_shape (bind_core_id x ty ctx) (core_flow_set_value x v mid) ∧
  core_flow_retains_shape ctx flow (core_flow_set_value x v mid)
Proof
  strip_tac >> drule_all flow_define_shape_cases >> strip_tac >> gvs[]
  >- (`core_flow_live (bind_core_id x ty ctx) = (λy. y = x ∨ core_flow_live ctx y)` by
        simp[FUN_EQ_THM] >>
      irule set_value_shape >> simp[bind_core_id_def] >> qexists_tac `ctx` >> simp[]) >>
  reverse conj_tac >- (irule update_shell_retains >> fs[core_flow_live_def, fresh_core_id_def]) >>
  `core_flow_shape (bind_core_id x ty ctx) (core_flow_set_value x CoreReady flow)` by
    (irule set_value_shape >> simp[bind_core_id_def, core_flow_anchored_def] >>
     qexists_tac `ctx` >> simp[]) >>
  `core_flow_shape (bind_core_id x ty ctx) (core_flow_set_value x CoreReady
       (flow with shells := (x,shell)::core_flow_forget x flow.shells))` by
    (drule update_shell_shape >>
     disch_then (qspecl_then [`x`, `shell`] mp_tac) >>
     simp[core_flow_set_value_def, core_flow_fupdcanon]) >>
  `core_flow_shape (bind_core_id x ty ctx) (core_flow_set_value x (CoreShell x)
       (core_flow_set_value x CoreReady
          (flow with shells := (x,shell)::core_flow_forget x flow.shells)))` by
    (irule set_value_shape >> simp[core_flow_set_value_def, core_flow_anchored_def] >>
     qexists_tac `bind_core_id x ty ctx` >> fs[core_flow_set_value_def] >> metis_tac[]) >>
  fs[set_value_overwrite]
QED

Theorem forget_not_found:
  ALOOKUP entries t = NONE ⇒ core_flow_forget t entries = entries
Proof
  simp[core_flow_forget_def, FILTER_EQ_ID, EVERY_MEM, ALOOKUP_NONE, MEM_MAP] >>
  metis_tac[]
QED

Theorem capture_shape:
  core_flow_shape ctx flow ∧ fresh_core_id ctx t ∧
  (case cap of
     CoreBindingTarget x => core_flow_live ctx x
   | CoreValueTarget (CoreReference _) => T
   | CoreValueTarget (CoreShellSlot x _) => IS_SOME (ALOOKUP flow.shells x)
   | _ => F) ⇒
  core_flow_shape (capture_core_target t ty ctx) (core_flow_capture t cap flow) ∧
  core_flow_retains_shape ctx flow (core_flow_capture t cap flow)
Proof
  simp[core_flow_capture_def, capture_core_target_def, core_flow_live_def,
       core_flow_shape_def, fresh_core_id_def, core_flow_retains_shape_def] >>
  strip_tac >>
  `ALOOKUP flow.captured t = NONE` by
    (qpat_x_assum `∀t. IS_SOME (ALOOKUP flow.captured t) ⇔ _` (qspec_then `t` mp_tac) >>
     Cases_on `ALOOKUP flow.captured t` >> simp[]) >>
  `core_flow_live (ctx with targets := (t,ty)::ctx.targets) = core_flow_live ctx` by
    simp[FUN_EQ_THM, core_flow_live_def] >>
  drule forget_not_found >> strip_tac >> simp[GSYM ALOOKUP_NONE] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
  >- (qx_gen_tac `u` >> Cases_on `t = u` >> simp[])
  >- (qx_gen_tac `u` >> gen_tac >> Cases_on `t = u` >> rw[] >> metis_tac[]) >>
  qx_gen_tac `u` >> Cases_on `t = u` >> gvs[]
QED

Theorem write_shape:
  core_flow_shape ctx flow ∧ core_flow_anchored flow.shells (core_flow_live ctx) v ∧
  core_flow_write creation t v flow = SOME out ⇒
  core_flow_shape ctx out ∧ core_flow_retains_shape ctx flow out
Proof
  simp[core_flow_write_def, AllCaseEqs()] >> strip_tac >> gvs[]
  >> TRY (rename1 `flow with shells := (x,_)::core_flow_forget x flow.shells` >>
          `core_flow_live ctx x` by (fs[core_flow_shape_def] >> metis_tac[optionTheory.IS_SOME_DEF]) >>
          conj_tac >- (irule update_shell_shape >> simp[]) >>
          irule update_shell_retains >> simp[] >> NO_TAC)
  >> qmatch_goalsub_rename_tac `core_flow_set_value x _ flow`
  >> `core_flow_live ctx x` by
       (fs[core_flow_shape_def] >> first_x_assum drule >> simp[])
  >> irule set_value_shape >> simp[] >> qexists_tac `ctx` >> simp[]
  >> gen_tac >> Cases_on `y = x` >> gvs[]
QED

Theorem capture_navigation_shape:
  core_flow_shape ctx flow ∧ fresh_core_id ctx t ∧ core_flow_navigate ctx flow a nav = SOME v ⇒
  core_flow_shape (capture_core_target t ty ctx) (core_flow_capture t (CoreValueTarget v) flow) ∧
  core_flow_retains_shape ctx flow (core_flow_capture t (CoreValueTarget v) flow)
Proof
  strip_tac >> irule capture_shape >> simp[] >>
  `core_flow_anchored flow.shells (core_flow_live ctx) (core_flow_atom flow a)` by metis_tac[flow_shape_atom] >>
  drule_all flow_navigate_target >> Cases_on `v` >> simp[]
QED

Theorem leaf_shape:
  core_flow_shape ctx flow ∧ check_core_stmts env ctx [stmt] = SOME next ∧
  core_flow_check_leaf env creation ctx flow stmt = SOME exits ⇒
  core_flow_exit_shape ctx next flow exits
Proof
  Cases_on `stmt` >>
  simp[check_core_stmts_def, core_flow_check_leaf_def, AllCaseEqs(), optionTheory.OPTION_MAP_EQ_SOME] >>
  strip_tac >> gvs[core_flow_exit_shape_def, core_flow_normal_def]

  >- (drule_all define_shape >> strip_tac >>
      qmatch_asmsub_rename_tac `core_flow_define _ _ _ _ oper _` >>
      Cases_on `oper` >> simp[])
  >- (irule capture_shape >> simp[core_flow_live_def])
  >- (irule capture_shape >> simp[] >> metis_tac[flow_shape_atom, core_flow_anchored_def])
  >- (irule capture_shape >> simp[])
  >- (irule capture_shape >> simp[] >> metis_tac[flow_shape_atom, core_flow_anchored_def])
  >- (irule capture_shape >> simp[])
  >- (qmatch_asmsub_rename_tac `CaptureReferenceFieldStmt dst src navig` >>
      Cases_on `navig` >> gvs[check_core_stmts_def, AllCaseEqs()] >>
      drule_all capture_navigation_shape >> simp[]) >>
  irule write_shape >>
  metis_tac[flow_shape_atom, core_flow_anchored_def]
QED

(* Composition of exits in statement lists, branches, and loops. *)
Theorem exit_shape_normal[simp]:
  (core_flow_exit_shape ctx next old (core_flow_normal (SOME flow)) ⇔
     core_flow_shape next flow ∧ core_flow_retains_shape ctx old flow) ∧
  core_flow_exit_shape ctx next old (core_flow_normal NONE)
Proof
  simp[core_flow_exit_shape_def, core_flow_normal_def]
QED

Theorem exit_shape_no_normal:
  core_flow_exit_shape ctx mid old exits ∧ exits.flow_normal = NONE ⇒
  core_flow_exit_shape ctx next old exits
Proof
  simp[core_flow_exit_shape_def]
QED

Theorem exit_shape_true[simp]:
  core_flow_exit_shape ctx next (core_flow_true flow a) exits ⇔
  core_flow_exit_shape ctx next flow exits
Proof
  simp[core_flow_exit_shape_def]
QED

Theorem exit_shape_loop[simp]:
  core_flow_exit_shape (ctx with in_loop := b) next old exits ⇔
  core_flow_exit_shape ctx next old exits
Proof
  simp[core_flow_exit_shape_def]
QED

Theorem exit_shape_normal_some:
  core_flow_exit_shape ctx next old exits ∧ exits.flow_normal = SOME flow ⇒
  core_flow_shape next flow ∧ core_flow_retains_shape ctx old flow
Proof
  simp[core_flow_exit_shape_def]
QED

Theorem sequence_projected_exits_shape:
  core_flow_shape ctx old ∧ core_context_extends ctx mid ∧
  core_flow_exit_shape ctx mid old step ∧ step.flow_normal = SOME out ∧
  core_flow_exit_shape mid next out later ∧
  core_flow_project ctx later.flow_break = SOME breaks ∧
  core_flow_project ctx later.flow_continue = SOME continues ⇒
  core_flow_exit_shape ctx next old (later with <| flow_break := breaks; flow_continue := continues |>)
Proof
  rw[] >> fs[core_flow_exit_shape_def] >>
  `∀f. core_flow_retains_shape mid out f ⇒ core_flow_retains_shape ctx old f` by
    metis_tac[flow_retains_trans, flow_retains_weaken] >>
  `∀x. core_flow_live ctx x ⇒ core_flow_live mid x` by metis_tac[flow_live_extends] >>
  rpt conj_tac >> rpt strip_tac >> metis_tac[project_flow_shape]
QED

Theorem sequence_exits_shape:
  core_flow_shape ctx old ∧ core_context_extends ctx mid ∧
  core_flow_exit_shape ctx mid old step ∧ step.flow_normal = SOME out ∧
  core_flow_exit_shape mid next out later ∧
  core_flow_project ctx later.flow_break = SOME breaks ∧
  core_flow_project ctx later.flow_continue = SOME continues ⇒
  core_flow_exit_shape ctx next old
    (core_flow_merge_exits (step with flow_normal := NONE)
       (later with <| flow_break := breaks; flow_continue := continues |>))
Proof
  strip_tac >> drule_all sequence_projected_exits_shape >> strip_tac >>
  irule merge_exits_shape >> fs[core_flow_exit_shape_def]
QED

(* When a loop reaches its condition, that projected flow supplies the
   layout of the normal exit; a break only contributes facts to the join. *)
Theorem flow_loop_values_lookup[simp]:
  ALOOKUP (core_flow_loop_head flow).values x =
    OPTION_MAP (λv. core_flow_loop_value flow v) (ALOOKUP flow.values x)
Proof
  simp[core_flow_loop_head_def, ALOOKUP_MAP_2]
QED

Theorem flow_shape_loop_head:
  core_flow_shape ctx flow ⇒ core_flow_shape ctx (core_flow_loop_head flow)
Proof
  simp[core_flow_shape_def, core_flow_loop_head_def, ALOOKUP_MAP_2,
       optionTheory.IS_SOME_MAP, optionTheory.OPTION_MAP_EQ_SOME] >>
  strip_tac >> rpt conj_tac >> rpt (gen_tac ORELSE disch_then strip_assume_tac) >> gvs[]
  >- (rename1 `ALOOKUP flow.values x = SOME fact` >> res_tac >>
      Cases_on `fact` >> gvs[core_flow_loop_value_def, core_flow_anchored_def] >>
      IF_CASES_TAC >> gvs[core_flow_anchored_def]) >>
  metis_tac[]
QED

Theorem flow_retains_loop_head[simp]:
  (core_flow_retains_shape ctx (core_flow_loop_head flow) out ⇔
     core_flow_retains_shape ctx flow out) ∧
  (core_flow_retains_shape ctx old (core_flow_loop_head flow) ⇔
     core_flow_retains_shape ctx old flow)
Proof
  simp[core_flow_loop_head_def, core_flow_retains_shape_def]
QED

Theorem exit_shape_loop_head[simp]:
  core_flow_exit_shape ctx next (core_flow_loop_head flow) exits ⇔
  core_flow_exit_shape ctx next flow exits
Proof
  simp[core_flow_exit_shape_def]
QED

Theorem close_loop_shape:
  core_flow_shape ctx old ∧ core_flow_shape inner pre ∧
  core_flow_retains_shape ctx old pre ∧
  (∀x. core_flow_live ctx x ⇒ core_flow_live inner x) ∧
  core_flow_close_loop ctx old pre body = SOME exits ⇒
  core_flow_exit_shape ctx ctx old exits
Proof
  simp[core_flow_close_loop_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  `core_flow_shape ctx condition_exit ∧ core_flow_retains_shape ctx old condition_exit` by
    metis_tac[scope_projection_shape] >>
  Cases_on `body_exit.flow_break` >> simp[core_flow_merge_def] >>
  metis_tac[join_shape, join_retains, flow_retains_trans]
QED

Theorem check_core_flow_shape:
  (∀env creation ctx flow stmts next exits.
     core_flow_shape ctx flow ∧
     check_core_stmts env ctx stmts = SOME next ∧
     check_core_flow env creation ctx flow stmts = SOME exits ⇒
     core_flow_exit_shape ctx next flow exits) ∧
  (∀env creation ctx flow stmt next exits.
     core_flow_shape ctx flow ∧
     check_core_stmts env ctx [stmt] = SOME next ∧
     check_core_flow_stmt env creation ctx flow stmt = SOME exits ⇒
     core_flow_exit_shape ctx next flow exits)
Proof
  ho_match_mp_tac check_core_flow_ind >> rpt conj_tac
  >- simp[check_core_stmts_def, check_core_flow_def]
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      qpat_x_assum `check_core_stmts _ _ (_::_) = SOME _`
        (mp_tac o ONCE_REWRITE_RULE [check_core_stmts_cons]) >>
      simp[] >> strip_tac >>
      qpat_x_assum `check_core_flow _ _ _ _ (_::_) = SOME _`
        (mp_tac o ONCE_REWRITE_RULE [check_core_flow_def]) >>
      simp[AllCaseEqs()] >> strip_tac >> gvs[]
      >- metis_tac[exit_shape_no_normal] >>
      drule_all exit_shape_normal_some >> strip_tac >> gvs[] >>
      drule check_core_stmt_extends >> strip_tac >>
      metis_tac[sequence_exits_shape])
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >>
      simp[check_core_stmts_def, Once check_core_flow_def, AllCaseEqs(),
           optionTheory.IS_SOME_EXISTS] >> strip_tac >> gvs[] >>
      irule merge_exits_shape >> conj_tac >> irule project_exits_shape >>
      metis_tac[check_core_stmts_extends, flow_live_extends])
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >>
      simp[check_core_stmts_def, Once check_core_flow_def, AllCaseEqs(),
           optionTheory.IS_SOME_EXISTS] >> strip_tac >> gvs[]
      >- (irule project_exits_shape >>
          metis_tac[check_core_stmts_extends, flow_live_extends, flow_live_loop, flow_shape_loop_head]) >>
      `core_flow_exit_shape ctx body_ctx flow pre_exit` by metis_tac[flow_shape_loop_head] >>
      drule_all exit_shape_normal_some >> strip_tac >>
      `core_flow_exit_shape ctx ctx (core_flow_loop_head flow) exits` suffices_by simp[] >>
      irule close_loop_shape >> simp[flow_shape_loop_head] >>
      qexistsl_tac [`body_exit`, `body_ctx`, `pre`] >> simp[] >>
      qpat_x_assum `check_core_stmts _ (_ with in_loop := F) _ = SOME _`
        (assume_tac o MATCH_MP check_core_stmts_extends) >>
      gen_tac >> strip_tac >> irule flow_live_extends >>
      qexists_tac `ctx with in_loop := F` >> simp[])
  >> simp[Once check_core_flow_def] >> metis_tac[leaf_shape]
QED
