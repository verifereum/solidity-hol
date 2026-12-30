Theory solidityABISafety
Ancestors
  solidityABI solidityCoreWf solidityScalar contractABI integer

Triviality abi_signed_scalar_range:
  int_bits_bound i n ⇒ integer_in_range T n i
Proof
  Cases_on ‘i’ >>
  simp[int_bits_bound_def, integer_in_range_def, int_calculate, arithmeticTheory.PRE_SUB1] >>
  IF_CASES_TAC >> gvs[int_calculate] >> decide_tac
QED

Theorem abi_runtime_scalar_typed:
  abi_scalar_type ty ∧ has_type (abi_type env 0 ty) value ⇒
  ∃s. abi_runtime_value ty value = SOME (ScalarValue s) ∧
      ((∀id. ty ≠ EnumT id) ⇒ scalar_has_type env ty s)
Proof
  Cases_on ‘ty’ >> simp[abi_scalar_type_def, Once abi_type_def] >>
  Cases_on ‘value’ >>
  simp[abi_runtime_value_def,
       scalar_has_type_def, elementary_scalar_has_type_def] >>
  rpt strip_tac >>
  gvs[AllCaseEqs(), abi_runtime_value_def, scalar_has_type_def,
      listTheory.LENGTH_DROP, abi_signed_scalar_range] >>
  gvs[integer_in_range_def]
QED

(* Decoding produces a tree before its objects are laid out in memory. *)
Definition decoded_memory_typed_def:
  (decoded_memory_typed env (fuel : num) (ArrayT element len) v ⇔
    ∃vs. v = TupleValue vs ∧ (∀n. len = SOME n ⇒ LENGTH vs = n) ∧
         decoded_memory_elements_typed env fuel element vs) ∧
  (decoded_memory_typed env fuel (StructT id) v ⇔
    if fuel = 0 then F else
      ∃fields vs. lookup_struct env id = SOME fields ∧ v = TupleValue vs ∧
        decoded_memory_fields_typed env (fuel - 1) (MAP SND fields) vs) ∧
  (decoded_memory_typed env fuel ty v ⇔
    ∃s. v = ScalarValue s ∧
        if byte_sequence_type ty then ∃bs. s = BytesValue bs
        else scalar_has_type env ty s) ∧
  (decoded_memory_elements_typed env fuel element [] ⇔ T) ∧
  (decoded_memory_elements_typed env fuel element (v :: vs) ⇔
    decoded_memory_typed env fuel element v ∧
    decoded_memory_elements_typed env fuel element vs) ∧
  (decoded_memory_fields_typed env fuel [] [] ⇔ T) ∧
  (decoded_memory_fields_typed env fuel (ty :: tys) (v :: vs) ⇔
    decoded_memory_typed env fuel ty v ∧
    decoded_memory_fields_typed env fuel tys vs) ∧
  (decoded_memory_fields_typed env fuel _ _ ⇔ F)
Termination
  WF_REL_TAC ‘inv_image ($< LEX $< LEX $<) (λx. case x of
    INL (_, fuel, ty, _) => (fuel, sol_type_size ty, 0)
  | INR (INL (_, fuel, ty, vs)) => (fuel, sol_type_size ty, LENGTH vs + 1)
  | INR (INR (_, fuel, tys, _)) => (fuel, list_size sol_type_size tys, 0))’ >>
  rw[solidityASTTheory.sol_type_size_def, listTheory.list_size_def]
End

Definition decode_memory_result_typed_def:
  decode_memory_result_typed free value_typed result ⇔
    case result of
      INL (v, next, _) => free ≤ next ∧ value_typed v
    | INR c => c = RevertCompletion [] ∨ c = PanicCompletion 65
End
