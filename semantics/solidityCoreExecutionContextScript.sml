Theory solidityCoreExecutionContext
Ancestors
  solidityEvaluator solidityEvaluatorProps solidityImmutableSafety solidityMemory solidityState
  yulEvaluator

Definition core_flow_phase_typed_def:
  core_flow_phase_typed env creation st ⇔
    if creation then creation_immutables_typed env st
    else ∃imm. st.immutables = SOME imm ∧ deployed_immutables_typed env imm
End

Definition core_execution_context_typed_def:
  core_execution_context_typed env creation reserve st ⇔
    core_flow_phase_typed env creation st ∧ LENGTH st.frame.call_data < 2 ** 64 ∧
    st.band.reserve = reserve ∧ (st.band.violated ⇒ reserve ≠ 0)
End

Theorem creation_phase:
  core_execution_context_typed env creation reserve st ⇒ creation = IS_NONE st.immutables
Proof
  Cases_on ‘creation’ >>
  simp[core_execution_context_typed_def, core_flow_phase_typed_def, creation_immutables_typed_def] >>
  strip_tac >> simp[]
QED

Theorem push_scope_execution_context[simp]:
  core_execution_context_typed env creation reserve (push_scope st) ⇔
  core_execution_context_typed env creation reserve st
Proof
  simp[core_execution_context_typed_def, core_flow_phase_typed_def,
       push_scope_def, creation_immutables_typed_def, solidityMemoryTheory.memory_load_def,
       solidityMemoryTheory.memory_read_def, pairTheory.ELIM_UNCURRY] >>
  Cases_on ‘creation’ >> simp[]
QED

Theorem pop_result_execution_context[simp]:
  core_execution_context_typed env creation reserve (pop_result r).state ⇔
  core_execution_context_typed env creation reserve r.state
Proof
  simp[core_execution_context_typed_def, core_flow_phase_typed_def,
       pop_result_def, creation_immutables_typed_def, solidityMemoryTheory.memory_load_def,
       solidityMemoryTheory.memory_read_def, pairTheory.ELIM_UNCURRY] >>
  Cases_on ‘creation’ >> simp[]
QED

Theorem enter_procedure_execution_context[simp]:
  core_execution_context_typed env creation reserve (enter_procedure st scope) ⇔
  core_execution_context_typed env creation reserve st
Proof
  simp[core_execution_context_typed_def, core_flow_phase_typed_def,
       enter_procedure_def, creation_immutables_typed_def, solidityMemoryTheory.memory_load_def,
       solidityMemoryTheory.memory_read_def, pairTheory.ELIM_UNCURRY] >>
  Cases_on ‘creation’ >> simp[]
QED

Definition core_execution_context_after_def:
  core_execution_context_after env creation reserve st r ⇔
    r.state.frame = st.frame ∧
    case r.completion of
      NormalCompletion => core_execution_context_typed env creation reserve r.state
    | ContinueCompletion => core_execution_context_typed env creation reserve r.state
    | BreakCompletion => core_execution_context_typed env creation reserve r.state
    | ReturnCompletion _ => core_execution_context_typed env creation reserve r.state
    | _ => T
End

Definition core_execution_context_preserved_def:
  core_execution_context_preserved env creation reserve st r ⇔
    core_execution_context_after env creation reserve st r ∧
    r.state.band.reserve = reserve ∧ (r.state.band.violated ⇒ reserve ≠ 0)
End

Theorem core_execution_context_frame:
  core_execution_context_preserved env creation reserve st r ⇒ r.state.frame = st.frame
Proof
  simp[core_execution_context_preserved_def, core_execution_context_after_def]
QED

Theorem core_execution_context_normal:
  core_execution_context_preserved env creation reserve st r ∧ r.completion = NormalCompletion ⇒
  core_execution_context_typed env creation reserve r.state
Proof
  rw[core_execution_context_preserved_def, core_execution_context_after_def] >> fs[]
QED

Theorem core_execution_context_return:
  core_execution_context_preserved env creation reserve st r ∧ r.completion = ReturnCompletion vs ⇒
  core_execution_context_typed env creation reserve r.state
Proof
  rw[core_execution_context_preserved_def, core_execution_context_after_def] >> fs[]
QED

Theorem core_execution_context_follow:
  core_execution_context_preserved env creation reserve st r ∧
  core_execution_context_preserved env creation reserve r.state next ⇒
  core_execution_context_preserved env creation reserve st next
Proof
  rw[core_execution_context_preserved_def, core_execution_context_after_def] >> fs[]
QED

Theorem core_execution_context_push[simp]:
  core_execution_context_preserved env creation reserve (push_scope st) r ⇔
  core_execution_context_preserved env creation reserve st r
Proof
  simp[core_execution_context_preserved_def, core_execution_context_after_def, push_scope_def]
QED

Theorem core_execution_context_pop[simp]:
  core_execution_context_preserved env creation reserve st (pop_result r) ⇔
  core_execution_context_preserved env creation reserve st r
Proof
  simp[core_execution_context_preserved_def, core_execution_context_after_def, pop_result_def,
       core_execution_context_typed_def, core_flow_phase_typed_def, creation_immutables_typed_def,
       memory_load_def, memory_read_def, pairTheory.ELIM_UNCURRY] >>
  Cases_on ‘creation’ >> Cases_on ‘r.completion’ >> simp[]
QED

Theorem core_execution_context_enter[simp]:
  core_execution_context_preserved env creation reserve (enter_procedure st scope) r ⇔
  core_execution_context_preserved env creation reserve st r
Proof
  simp[core_execution_context_preserved_def, core_execution_context_after_def, enter_procedure_def]
QED

Theorem core_execution_context_normal_result[simp]:
  core_execution_context_typed env creation reserve st ⇒
  core_execution_context_preserved env creation reserve st (normal_result st gas)
Proof
  simp[core_execution_context_preserved_def, core_execution_context_after_def,
       normal_result_def, core_execution_context_typed_def]
QED

Theorem core_execution_context_abrupt:
  core_execution_context_typed env creation reserve st ⇒
  core_execution_context_preserved env creation reserve st (abrupt_result c st gas)
Proof
  Cases_on ‘c’ >>
  simp[core_execution_context_typed_def, core_execution_context_preserved_def,
       core_execution_context_after_def, abrupt_result_def, completion_memory_def,
       memory_write_def, memory_touch_def, band_overlaps_def] >> rw[] >> gvs[]
QED

Theorem core_execution_context_bind_call:
  core_execution_context_preserved env creation reserve st r ⇒
  core_execution_context_preserved env creation reserve st (bind_call_result x ty r)
Proof
  Cases_on ‘r.completion’ >>
  simp[bind_call_result_def, core_execution_context_preserved_def, core_execution_context_after_def] >>
  simp[core_execution_context_typed_def, core_flow_phase_typed_def, creation_immutables_typed_def,
       normal_result_def, abrupt_result_def, completion_memory_def, define_binding_def,
       memory_load_def, memory_read_def, pairTheory.ELIM_UNCURRY] >>
  Cases_on ‘creation’ >> rw[] >> gvs[]
QED

Theorem core_execution_context_loop_exit:
  r.completion = BreakCompletion ∧ core_execution_context_preserved env creation reserve st r ⇒
  core_execution_context_preserved env creation reserve st (r with completion := NormalCompletion)
Proof
  rw[core_execution_context_preserved_def, core_execution_context_after_def] >> gvs[]
QED

Theorem core_execution_context_stop:
  (case c of
     NormalCompletion => F | BreakCompletion => F
   | ContinueCompletion => F | ReturnCompletion _ => F | _ => T) ∧
  core_execution_context_preserved env creation reserve st r ⇒
  core_execution_context_preserved env creation reserve st (r with completion := c)
Proof
  Cases_on ‘c’ >> simp[core_execution_context_preserved_def, core_execution_context_after_def]
QED

Triviality restore_caller_execution_context[simp]:
  core_execution_context_typed env creation reserve (restore_caller st next) ⇔
  core_execution_context_typed env creation reserve next
Proof
  Cases_on ‘creation’ >>
  simp[core_execution_context_typed_def, core_flow_phase_typed_def,
       restore_caller_def, creation_immutables_typed_def, memory_load_def,
       memory_read_def, pairTheory.ELIM_UNCURRY]
QED

Triviality restore_caller_context_fields[simp]:
  (restore_caller st next).frame = next.frame ∧
  (restore_caller st next).band = next.band
Proof
  simp[restore_caller_def]
QED

Theorem core_execution_context_call_finish:
  core_execution_context_preserved env creation reserve st r ⇒
  core_execution_context_preserved env creation reserve st (call_finish p st r)
Proof
  Cases_on ‘r.completion’ >>
  simp[call_finish_def, procedure_completion_def, core_execution_context_preserved_def,
       core_execution_context_after_def, abrupt_result_def, completion_memory_def]
  >- (Cases_on ‘read_returns r.state.scopes p.return_bindings’ >> simp[]) >>
  simp[memory_write_def, memory_touch_def, band_overlaps_def] >>
  rw[] >> gvs[]
QED

Theorem core_execution_context_loop_next:
  core_execution_context_preserved env creation reserve st r ∧
  loop_after_body r.completion = LoopNext ⇒
  core_execution_context_typed env creation reserve r.state
Proof
  Cases_on ‘r.completion’ >>
  simp[loop_after_body_def, core_execution_context_preserved_def, core_execution_context_after_def]
QED
