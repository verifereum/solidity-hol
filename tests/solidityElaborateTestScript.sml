(* testdata/frontend/pure_core.sol through import, elaboration, the core
 * checker and the evaluator. Expected results are worked out from the
 * language definition; solidityDifferentialTest compares them against the
 * compiled bytecode.
 *)
Theory solidityElaborateTest
Ancestors
  solidityElaborate solidityElabBase solidityElabExpr solidityElabStmt
  solidityElabAccess solidityElabCalls solidityElabOperators solidityElabStmtRules
  solidityImportTest
Libs
  cv_transLib intLib wordsLib solidityImportLib

fun holbuild_extra_deps (_ : string list) = ()
val () = holbuild_extra_deps [
  "../testdata/differential/expected/constant_conversions.json",
  "../testdata/differential/expected/pointer_only_structs.json",
  "../testdata/frontend/expected/modifier_return_assign.json"
]

val elaborated = cv_eval “elaborate_unit pure_core”;

Definition pure_core_program_def:
  pure_core_program = ^(elaborated |> concl |> rhs |> optionSyntax.dest_some)
End

val () = cv_auto_trans pure_core_program_def;

Theorem pure_core_elaborates:
  elaborate_unit pure_core = SOME pure_core_program
Proof
  simp[elaborated, pure_core_program_def]
QED

Theorem pure_core_program_wf:
  wf_core_program (core_program_environment pure_core_program)
    pure_core_program
Proof
  EVAL_TAC
QED

Definition constant_conversions_def:
  constant_conversions = ^(import_artifact
    "../testdata/differential/expected/constant_conversions.json"
    "testdata/differential/constant_conversions.sol")
End

val () = cv_auto_trans constant_conversions_def;
val conversions_elaborated = cv_eval “elaborate_unit constant_conversions”;

Definition constant_conversions_program_def:
  constant_conversions_program =
    ^(conversions_elaborated |> concl |> rhs |> optionSyntax.dest_some)
End

val () = cv_auto_trans constant_conversions_program_def;

Theorem constant_conversions_elaborate:
  elaborate_unit constant_conversions = SOME constant_conversions_program
Proof
  simp[conversions_elaborated, constant_conversions_program_def]
QED

(* Partial admission must not hide a rejected conversion from the core check. *)
Theorem constant_conversions_all_admitted:
  MAP (λf. f.fn_name) (HD constant_conversions.unit_contracts).contract_functions =
    ["addressToUint"; "addressToBytes"; "assignmentToInt";
     "assignmentToBytes"; "lengthToBytes"; "lengthToUint8"] ∧
  EVERY (λf. MEM (AstId f.fn_info.node_id)
                (MAP (λp. p.procedure_id) constant_conversions_program.procedures))
    (HD constant_conversions.unit_contracts).contract_functions ∧
  constant_conversions_program.unsupported_procedures = []
Proof
  EVAL_TAC
QED

Theorem constant_conversions_program_wf:
  wf_core_program (core_program_environment constant_conversions_program)
    constant_conversions_program
Proof
  CONV_TAC cv_eval
QED

Overload iv = “λi. ScalarValue (IntegerValue i)”
Overload bv = “λb. ScalarValue (BoolValue b)”

Definition initial_state_def:
  initial_state = <|
    world := <| accounts := empty_accounts;
                transient := empty_transient_storage;
                logs := []; original := empty_accounts; to_delete := [] |>;
    frame := <| self_address := 0w; code_address := 0w; sender_address := 0w;
                call_value := 0; call_data := []; static_context := F;
                tx_params := <| origin := 0w; gasPrice := 0; baseFeePerGas := 0;
                  baseFeePerBlobGas := 0; blockNumber := 0; blockTimeStamp := 0;
                  blockCoinBase := 0w; blockGasLimit := 0; prevRandao := 0w;
                  prevHashes := []; blobHashes := []; chainId := 0;
                  authRefund := 0 |> |>;
    scopes := [];
    (* the free memory pointer at 0x40 holds 0x80, as the prologue leaves it *)
    memory := FEMPTY |+ (0x5F, 0x80w); memory_size := 96;
    immutables := SOME FEMPTY;
    targets := FEMPTY; return_data := SOME []; band := no_source_band;
    call_outcomes := NONE; call_trace := []
  |>
End

(* The procedure of a function of the fixture, by name. *)
Definition function_id_def:
  function_id name =
    case pure_core.unit_contracts of
      c :: _ =>
        (case FILTER (λf. f.fn_name = name) c.contract_functions of
           f :: _ => AstId f.fn_info.node_id
         | [] => AstId 0)
    | [] => AstId 0
End

Definition run_function_def:
  run_function fuel name args =
    (invoke_source fuel (core_program_environment pure_core_program)
       (function_id name) (MAP iv args) initial_state []).completion
End

val () = cv_auto_trans run_function_def;

Theorem add_returns:
  run_function 50 "add" [2; 3] = ReturnCompletion [iv 5]
Proof
  CONV_TAC cv_eval
QED

Theorem add_overflow_panics:
  run_function 50 "add" [200; 100] = PanicCompletion 0x11
Proof
  CONV_TAC cv_eval
QED

Theorem unchecked_add_wraps:
  run_function 50 "wrappingAdd" [200; 100] = ReturnCompletion [iv 44]
Proof
  CONV_TAC cv_eval
QED

Theorem while_prelude_continue_exit:
  run_function 50 "count" [5] = ReturnCompletion [iv 2; iv 5]
Proof
  CONV_TAC cv_eval
QED

Theorem while_break:
  run_function 50 "count" [100] = ReturnCompletion [iv 3; iv 6]
Proof
  CONV_TAC cv_eval
QED

(* The for loop skips 2 by continue, which still runs i++. *)
Theorem for_continue_increments:
  run_function 50 "sum" [5] = ReturnCompletion [iv 8]
Proof
  CONV_TAC cv_eval
QED

Theorem do_while_runs_once:
  run_function 50 "doubleUntil" [0] = ReturnCompletion [iv 2]
Proof
  CONV_TAC cv_eval
QED

Theorem do_while_loops:
  run_function 50 "doubleUntil" [7] = ReturnCompletion [iv 8]
Proof
  CONV_TAC cv_eval
QED

Theorem recursion:
  run_function 50 "fact" [5] = ReturnCompletion [iv 120]
Proof
  CONV_TAC cv_eval
QED

Theorem multiple_returns:
  run_function 50 "divmod" [17; 5] = ReturnCompletion [iv 3; iv 2]
Proof
  CONV_TAC cv_eval
QED

Theorem division_by_zero_panics:
  run_function 50 "divmod" [1; 0] = PanicCompletion 0x12
Proof
  CONV_TAC cv_eval
QED

Theorem tuple_assignment:
  run_function 50 "swap" [] = ReturnCompletion [iv 2; iv 3]
Proof
  CONV_TAC cv_eval
QED

Theorem locals_and_tuple_declarations:
  run_function 50 "locals" [10] = ReturnCompletion [iv 10]
Proof
  CONV_TAC cv_eval
QED

Theorem narrowing_conversion:
  run_function 50 "narrow" [300] = ReturnCompletion [iv 44; bv F]
Proof
  CONV_TAC cv_eval
QED

Theorem negate_overflow_panics:
  run_function 50 "negate" [-128] = PanicCompletion 0x11
Proof
  CONV_TAC cv_eval
QED

Theorem negate_returns:
  run_function 50 "negate" [5] = ReturnCompletion [iv (-5)]
Proof
  CONV_TAC cv_eval
QED

Theorem and_skips_division:
  run_function 50 "guardedDivide" [0] = ReturnCompletion [bv F]
Proof
  CONV_TAC cv_eval
QED

Theorem and_evaluates_division:
  run_function 50 "guardedDivide" [5] = ReturnCompletion [bv T]
Proof
  CONV_TAC cv_eval
QED

Theorem and_division_panics:
  run_function 50 "badDivide" [0] = PanicCompletion 0x12
Proof
  CONV_TAC cv_eval
QED

Theorem or_skips_increment:
  run_function 50 "shortCircuit" [10] = ReturnCompletion [bv T; iv 0]
Proof
  CONV_TAC cv_eval
QED

Theorem or_runs_increment:
  run_function 50 "shortCircuit" [1] = ReturnCompletion [bv T; iv 1]
Proof
  CONV_TAC cv_eval
QED

Theorem left_operand_panics_first:
  run_function 50 "panicOrder" [0] = PanicCompletion 0x11
Proof
  CONV_TAC cv_eval
QED

Theorem left_argument_panics_first:
  run_function 50 "argumentOrder" [0] = PanicCompletion 0x11
Proof
  CONV_TAC cv_eval
QED

Theorem compound_assignment_reads_after_rhs:
  run_function 50 "compoundOrder" [1] = ReturnCompletion [iv 10]
Proof
  CONV_TAC cv_eval
QED

Definition missing_struct_layout_unit_def:
  missing_struct_layout_unit =
    case struct_unit.unit_contracts of
      c :: cs =>
        struct_unit with unit_contracts :=
          (c with contract_structs :=
            MAP (λs. s with struct_layout := NONE) c.contract_structs) :: cs
    | [] => struct_unit
End
val () = cv_auto_trans missing_struct_layout_unit_def;

Theorem missing_struct_layouts_computed_for_execution:
  IS_SOME (elaborate_unit struct_unit) ∧
  valid_src_unit missing_struct_layout_unit ∧
  case elaborate_unit missing_struct_layout_unit of
    SOME p => wf_core_program (core_program_environment p) p
  | NONE => F
Proof
  rpt conj_tac >- CONV_TAC cv_eval >- CONV_TAC cv_eval >>
  CONV_TAC cv_eval
QED

Theorem computed_struct_layouts_match_solc:
  elaborate_unit missing_struct_layout_unit = elaborate_unit struct_unit ∧
  elab_struct_layouts (REVERSE (HD missing_struct_layout_unit.unit_contracts).contract_structs) =
    OPTION_MAP REVERSE (elab_struct_layouts (HD struct_unit.unit_contracts).contract_structs)
Proof
  conj_tac >- CONV_TAC cv_eval >>
  (* CV needs the fixture to have a head contract. *)
  ‘missing_struct_layout_unit.unit_contracts ≠ []’ by
    (REWRITE_TAC [GSYM listTheory.NULL_EQ] >> CONV_TAC cv_eval) >>
  pop_assum (fn nonempty =>
    CONV_TAC (LAND_CONV (fn tm => MP (cv_eval tm) nonempty))) >>
  EVAL_TAC >>
  simp[solidityCoreTheory.core_struct_layout_component_equality,
       solidityCoreTheory.core_state_variable_component_equality]
QED

Definition unlayoutable_structs_def:
  unlayoutable_structs =
    case struct_unit.unit_contracts of
      c :: _ =>
        (case c.contract_structs of
           s :: _ => [s with <| struct_layout := NONE;
             struct_members := MAP (λv. v with var_location := SOME MemoryLoc)
               s.struct_members |>]
         | [] => [])
    | [] => []
End
val () = cv_auto_trans unlayoutable_structs_def;

Theorem unlayoutable_struct_still_omitted:
  LENGTH unlayoutable_structs = 1 ∧
  elab_struct_layouts unlayoutable_structs = SOME []
Proof
  CONV_TAC cv_eval
QED

Definition pointer_only_structs_unit_def:
  pointer_only_structs_unit = ^(import_artifact
    "../testdata/differential/expected/pointer_only_structs.json"
    "testdata/differential/pointer_only_structs.sol")
End
val () = cv_auto_trans pointer_only_structs_unit_def;

Definition pointer_only_layouts_def:
  pointer_only_layouts =
    case pointer_only_structs_unit.unit_contracts of
      c :: _ => computed_struct_layouts (LENGTH c.contract_structs) c.contract_structs
    | [] => []
End
val () = cv_auto_trans pointer_only_layouts_def;

Definition pointer_only_layout_summary_def:
  pointer_only_layout_summary =
    (EVERY (λs. s.struct_layout = NONE)
       (FLAT (MAP (λc. c.contract_structs) pointer_only_structs_unit.unit_contracts)),
     MAP (λs. (s.struct_slots,
       MAP (λv. (w2n v.state_slot, v.state_offset)) s.struct_fields)) pointer_only_layouts)
End
val () = cv_auto_trans pointer_only_layout_summary_def;

(* The outer struct's fixed uint24[11] uses two slots, not one; its nested
 * struct is declared later. Neither has a compiler-provided layout. *)
Theorem pointer_only_packing:
  LENGTH pointer_only_layouts = 3 ∧
  FST pointer_only_layout_summary ∧
  MEM (11, [(0, 0); (0, 16); (1, 0); (2, 0); (4, 0); (5, 0);
            (7, 0); (8, 0); (9, 0); (10, 0)])
    (SND pointer_only_layout_summary)
Proof
  CONV_TAC cv_eval
QED

val info0 = “<| node_id := 0;
                node_location := <| loc_start := 0; loc_length := 0;
                                    loc_source := 0 |> |>”;
fun at id = “^info0 with node_id := ^(numSyntax.term_of_int id)”;
val ctx0 = “<| functions := []; static_functions := [];
               structs := []; enums := [];
               events := []; variables := []; state := []; locations := [];
               immutables := []; constants := []; returns := [];
               placeholder := NONE; mode := CheckedArithmetic;
               scope := 0; returns_id := 0; in_loop := F; bad_ids := [] |>”;

Theorem no_exponent_assignment:
  compound_operator (SOME SrcExp) = NONE ∧
  compound_operator (SOME SrcAdd) = SOME AddOp
Proof
  EVAL_TAC
QED

val local_declaration =
  “SrcVariableDeclarationStatement ^info0 [SOME 1]
     [SOME <| var_info := ^(at 1); var_name := "x"; var_scope := 0;
              var_type_name := SrcElementaryTypeName ^info0 "uint256" NONE;
              var_type_id := "t_uint256"; var_transient := F; var_location := NONE |>]
     NONE”;
val true_condition = “SrcLiteral ^info0 BoolLiteral "true" "t_bool"”;

(* A declaration in a branch or loop must be a statement of a block. *)
Theorem declaration_as_body_rejected:
  ISL (elab_stmt ^ctx0 2 ^local_declaration) ∧
  elab_stmt ^ctx0 2 (SrcIfStatement ^info0 ^true_condition ^local_declaration NONE) =
    INR [(0, "declaration as a body")] ∧
  elab_stmt ^ctx0 2 (SrcWhileStatement ^info0 ^true_condition ^local_declaration) =
    INR [(0, "declaration as a body")]
Proof
  EVAL_TAC
QED

val bytes_context =
  “^ctx0 with variables := [(1, LocatedT MemoryLoc BytesT); (2, FixedBytesT 32)]”;
fun to_bytes16 e =
  “SrcTypeConversion ^info0 (SrcElementaryTypeName ^info0 "bytes16" NONE) ^e "t_bytes16"”;

(* Dynamic bytes and fixed bytes both convert to a fixed-size prefix. *)
Theorem bytes_to_fixed_bytes_admitted:
  ISL (elab_expr ^bytes_context 3
    ^(to_bytes16 “SrcIdentifier ^info0 "b" 1 "t_bytes_memory_ptr"”)) ∧
  ISL (elab_expr ^bytes_context 3
    ^(to_bytes16 “SrcIdentifier ^info0 "w" 2 "t_bytes32"”))
Proof
  EVAL_TAC
QED

val array_context =
  “^ctx0 with variables := [(1, LocatedT CalldataLoc (ArrayT (UintT 256) NONE))]”;
fun to_uint_array tid =
  “SrcTypeConversion ^info0
     (SrcDynamicArrayTypeName ^info0 (SrcElementaryTypeName ^info0 "uint256" NONE))
     (SrcIdentifier ^info0 "x" 1 "t_array$_t_uint256_$dyn_calldata_ptr") ^tid”;

(* A conversion to an array type is the identity on the operand's reference;
 * one whose result would change the operand's type is refused. *)
Theorem array_conversion_is_identity:
  ISL (elab_expr ^array_context 3
    ^(to_uint_array “"t_array$_t_uint256_$dyn_calldata_ptr"”)) ∧
  elab_expr ^array_context 3
    ^(to_uint_array “"t_array$_t_uint256_$dyn_memory_ptr"”) =
    INR [(0, "unsupported type conversion")]
Proof
  EVAL_TAC
QED

(* Rejection reasons: a list of statements reports every statement that
 * fails, and a statement after a failed declaration only its own blockers.
 * The declared variable is bound if its type is supported, and otherwise
 * a reference to it adds no blocker, the declaration having reported it. *)
fun local_y tn = “<| var_info := ^(at 4); var_name := "y"; var_scope := 0;
                     var_type_name := ^tn; var_type_id := "t_uint256";
                     var_transient := F; var_location := NONE |>”;
val supported_y = local_y “SrcElementaryTypeName ^(at 7) "uint256" NONE”;
val unsupported_y = local_y “SrcUnsupportedTypeName ^(at 7) "function type"”;
val read_y = “SrcExpressionStatement ^(at 5) (SrcIdentifier ^(at 6) "y" 4 "t_uint256")”;

(* A storage or calldata reference local declared without a value starts as
 * a placeholder reference, which solc rejects reading before an assignment;
 * a storage location holding no object has no default. *)
Theorem reference_locals_default_to_placeholders:
  default_operation (LocatedT StorageLoc (ArrayT (UintT 256) NONE)) =
    SOME (DefaultReferenceOperation StorageLoc (ArrayT (UintT 256) NONE)) ∧
  default_operation (LocatedT StorageLoc (MappingT (UintT 256) (UintT 256))) =
    SOME (DefaultReferenceOperation StorageLoc (MappingT (UintT 256) (UintT 256))) ∧
  default_operation (LocatedT StorageLoc (StructT (AstId 7))) =
    SOME (DefaultReferenceOperation StorageLoc (StructT (AstId 7))) ∧
  default_operation (LocatedT CalldataLoc BytesT) =
    SOME (DefaultReferenceOperation CalldataLoc BytesT) ∧
  default_operation (LocatedT StorageLoc (UintT 256)) = NONE
Proof
  EVAL_TAC
QED

Theorem storage_pointer_declared_without_value:
  let p = <| var_info := ^(at 4); var_name := "p"; var_scope := 0;
             var_type_name := SrcElementaryTypeName ^(at 7) "bytes" NONE;
             var_type_id := "t_bytes_storage_ptr"; var_transient := F;
             var_location := SOME StorageLoc |> in
    elab_stmt ^ctx0 10
      (SrcVariableDeclarationStatement ^(at 3) [SOME 4] [SOME p] NONE) =
    INL (([DefineStmt (AstId 4) (SingleType (LocatedT StorageLoc BytesT))
             (DefaultReferenceOperation StorageLoc BytesT)],
          ^ctx0 with variables := [(4, LocatedT StorageLoc BytesT)]), 10)
Proof
  EVAL_TAC
QED

Theorem independent_failures_all_report:
  elab_stmts ^ctx0 10 [SrcBreak ^(at 1); SrcContinue ^(at 2)] =
  INR [(1, "break outside a loop"); (2, "continue outside a loop")]
Proof
  EVAL_TAC
QED

Theorem failed_declaration_reference_adds_no_blocker:
  elab_stmts ^ctx0 10
    [SrcVariableDeclarationStatement ^(at 3) [SOME 4] [SOME ^unsupported_y]
       (SOME (SrcLiteral ^(at 8) NumberLiteral "1" "t_rational_1_by_1"));
     ^read_y] =
  INR [(7, "function type")] ∧
  elab_stmts ^ctx0 10
    [SrcVariableDeclarationStatement ^(at 3) [SOME 4] [SOME ^supported_y]
       (SOME (SrcLiteral ^(at 8) NumberLiteral "" "t_rational_1_by_2"));
     ^read_y] =
  INR [(4, "rational number value")]
Proof
  EVAL_TAC
QED

(* A function whose parameter or return variable fails still reports its
 * body's blockers; a reference to the failed parameter, or a return of a
 * value for the failed return variable, adds none. *)
val empty_contract =
  “<| contract_info := ^info0; contract_name := "C"; contract_is_library := F;
      contract_scope := 0;
      contract_bases := []; contract_state_variables := [];
      contract_immutables := []; contract_initializers := [];
      contract_libraries := []; contract_constants := [];
      contract_base_arguments := [];
      contract_static_calls := []; contract_storage := [];
      contract_structs := []; contract_enums := []; contract_events := [];
      contract_modifiers := []; contract_functions := [];
      contract_library_functions := []; contract_getters := [];
      contract_function_ids := [] |>”;
fun function_of ps rs ss =
  “<| fn_info := ^(at 1); fn_name := "f"; fn_scope := 0;
      fn_kind := FunctionKind; fn_visibility := InternalVisibility;
      fn_mutability := NonpayableMut; fn_selector := NONE;
      fn_base_functions := []; fn_parameters_id := 2; fn_parameters := ^ps;
      fn_returns_id := 3; fn_returns := ^rs; fn_modifiers := [];
      fn_static_calls := []; fn_body := SrcBlock ^(at 9) ^ss;
      fn_unsupported := NONE |>”;
val break_11 = “SrcBreak ^(at 11)”;
val return_1 = “SrcReturn ^(at 12) 3
                  (SOME (SrcLiteral ^(at 13) NumberLiteral "1" "t_rational_1_by_1"))”;

val failed_parameter = function_of “[^unsupported_y]” “[] : src_variable list” “[^read_y; ^break_11]”;
val failed_return = function_of “[] : src_variable list” “[^unsupported_y]” “[^return_1; ^break_11]”;

Theorem failed_variables_keep_body_blockers:
  elab_function ^ctx0 ^empty_contract F 10 ^failed_parameter =
  INR [(7, "function type"); (11, "break outside a loop")] ∧
  elab_function ^ctx0 ^empty_contract F 10 ^failed_return =
  INR [(7, "function type"); (11, "break outside a loop")]
Proof
  EVAL_TAC
QED

(* A try statement of a call that elaborates but is not an external call
 * still reports both clauses' blockers. *)
Theorem unsupported_try_keeps_clause_blockers:
  elab_stmt ^ctx0 10
    (SrcTryStatement ^(at 19) (SrcLiteral ^(at 20) BoolLiteral "true" "t_bool")
       ^(at 21) [] (SrcBreak ^(at 11))
       [SrcCatchClause ^(at 22) GenericCatch [] (SrcContinue ^(at 12))]) =
  INR [(19, "unsupported try statement"); (11, "break outside a loop");
       (12, "continue outside a loop")]
Proof
  EVAL_TAC
QED

val success_n = “^supported_y with <| var_scope := 21; var_name := "n" |>”;
val success_b = “^success_n with
  <| var_info := ^(at 5); var_name := "";
     var_type_name := SrcElementaryTypeName ^(at 8) "bool" NONE;
     var_type_id := "t_bool" |>”;
val success_call = “SrcExternalCall ^(at 30)
  <| ext_selector := [0w; 0w; 0w; 0w]; ext_mutability := NonpayableMut; ext_kind := ExternalCall; ext_bound := F;
     ext_signature := FunctionSignature [] [^success_n; ^success_b] |>
  [] [SrcIdentifier ^(at 31) "target" 40 "t_address"] []
  "t_tuple$_t_uint256_$_t_bool_$"”;
val success_body = “SrcBlock ^(at 22) []”;
val success_value =
  “INL (([], BoundAtom (AstId 10), ElabProduct [UintT 256; BoolT]), 11) :
    (core_atom # elab_type) elab_result”;

Theorem try_success_requires_all_types_and_scope:
  ISR (try_call 19 21 [^success_n] ^success_body ^success_value) ∧
  ISR (try_call 19 21 [^success_n; ^success_n] ^success_body ^success_value) ∧
  ISR (try_call 19 21 [^success_n; ^success_b with var_scope := 0] ^success_body ^success_value)
Proof
  EVAL_TAC
QED

Theorem try_success_omitted_keeps_failure_position:
  case try_call 19 21 [] ^success_body ^success_value of
    INL ((ss, _, [], BoundAtom x), _) =>
      LAST ss = DefineStmt x RevertDataType (TupleComponentOperation 3 (BoundAtom (AstId 10)))
  | _ => F
Proof
  EVAL_TAC
QED

Theorem try_success_only_named_components_bound:
  case elab_stmt
         (^ctx0 with variables := [(40, AddressT NonpayableAddress)]) 10
         (SrcTryStatement ^(at 19) ^success_call ^(at 21)
            [^success_n; ^success_b] ^success_body
            [SrcCatchClause ^(at 23) GenericCatch [] (SrcBlock ^(at 24) [])]) of
    INL ((ss, _), _) =>
      (case LAST ss of
         IfStmt _ ds _ =>
           ds = [DefineStmt (AstId 4) (SingleType (UintT 256))
                   (ConvertOperation (UintT 256) (BoundAtom (AstId 12)))]
       | _ => F)
  | _ => F
Proof
  EVAL_TAC
QED

(* Two independently bad operands of each operand list are both reported,
 * each under its own id, beside the node's own blocker if it has one: string
 * literals that convert to no number, number literals that a packed encoding
 * rejects, and unsupported expressions. *)
fun string_at id = “SrcLiteral ^(at id) StringLiteral "a" "t_stringliteral_a"”;
fun one_at id = “SrcLiteral ^(at id) NumberLiteral "1" "t_rational_1_by_1"”;
fun bad_at id = “SrcUnsupportedExpr ^(at id) "bad" []”;
fun reports r bs =
  list_mk_conj (map (fn b => “MEM ^b (blockers ^r)”) bs);
val string_32_33 = [“(32, "string literal conversion")”, “(33, "string literal conversion")”];
val bad_32_33 = [“(32, "bad")”, “(33, "bad")”];

val two_values =
  “SrcTupleExpression ^(at 31) [SOME ^(one_at 32); SOME ^(one_at 33)]
     "t_tuple$_t_rational_1_by_1_$_t_rational_1_by_1_$"”;
val two_destinations =
  “SrcTupleExpression ^(at 36)
     [SOME (SrcIdentifier ^(at 37) "y" 4 "t_uint256"); NONE]
     "t_tuple$_t_uint256_$__$"”;

Theorem index_reports_invalid_root_and_index:
  elab_expr (^ctx0 with variables := [(4, UintT 256)]) 40
    (SrcIndexAccess ^(at 30) (SrcIdentifier ^(at 31) "y" 4 "t_uint256")
       ^(bad_at 32) "t_uint256") =
    INR [(30, "index access on this type"); (32, "bad")]
Proof
  EVAL_TAC
QED

Theorem tuple_scalar_and_assignment_guards:
  elab_expr ^ctx0 40
    (SrcTypeConversion ^(at 30) (SrcElementaryTypeName ^(at 34) "uint256" NONE)
       ^two_values "t_uint256") = INR [(31, "tuple used as a value")] ∧
  elab_args ^ctx0 40 30 0 [] [ValueOf (UintT 256)] [^two_values] =
    INR [(31, "tuple used as a value")] ∧
  elab_expr (^ctx0 with variables := [(4, UintT 256)]) 40
    (SrcAssignment ^(at 30) (SOME SrcAdd) ^two_destinations ^two_values "t_tuple$__$") =
    INR [(30, "unsupported tuple assignment")] ∧
  elab_expr ^ctx0 40
    (SrcAssignment ^(at 30) NONE ^(bad_at 31) ^(bad_at 32) "t_uint256") =
    INR [(31, "bad"); (32, "bad")] ∧
  elab_expr ^ctx0 40
    (SrcAssignment ^(at 30) NONE ^(one_at 31) ^(one_at 32) "t_uint256") =
    INR [(31, "assignment to this target")] ∧
  elab_expr (^ctx0 with variables := [(4, UintT 256)]) 40
    (SrcAssignment ^(at 30) NONE ^two_destinations ^(one_at 32) "t_tuple$__$") =
    INR [(30, "unsupported tuple assignment")]
Proof
  EVAL_TAC
QED

Theorem tuple_count_guards:
  elab_stmt ^ctx0 40
    (SrcVariableDeclarationStatement ^(at 30) [SOME 4] [SOME ^supported_y]
       (SOME ^two_values)) = INR [(30, "declaration count differs from values")] ∧
  elab_args ^ctx0 40 30 0 [] [ValueOf (UintT 256)] [] =
    INR [(30, "call with this argument count")] ∧
  elab_expr ^ctx0 40 (SrcConditional ^(at 30) ^true_condition ^two_values ^two_values
    "t_tuple$_t_uint256_$_t_uint256_$_t_uint256_$") = INR [(30, "value count mismatch")] ∧
  elab_expr ^ctx0 40 (SrcConditional ^(at 30) ^true_condition ^two_values ^two_values
    "t_tuple$_t_uint256_$_invalid_$") = INR [(30, "unsupported conditional type")]
Proof
  EVAL_TAC
QED

Theorem tuple_conditional_operands_all_report:
  elab_expr ^ctx0 40
    (SrcConditional ^(at 30) ^(bad_at 31) ^(bad_at 32) ^(bad_at 33)
       "t_tuple$_t_uint256_$_t_uint256_$") =
    INR [(31, "bad"); (32, "bad"); (33, "bad")] ∧
  elab_expr ^ctx0 40
    (SrcConditional ^(at 30) ^(one_at 31) ^(bad_at 32) ^(bad_at 33)
       "t_tuple$_t_uint256_$_t_uint256_$") =
    INR [(31, "condition not a bool"); (32, "bad"); (33, "bad")]
Proof
  EVAL_TAC
QED

Theorem conditional_mixed_arm_failures_report:
  elab_expr ^ctx0 40
    (SrcConditional ^(at 30) ^true_condition ^(string_at 32) ^(bad_at 33)
       "t_uint256") = INR [(32, "string literal conversion"); (33, "bad")] ∧
  elab_expr ^ctx0 40
    (SrcConditional ^(at 30) ^true_condition ^(bad_at 32) ^(string_at 33)
       "t_uint256") = INR [(32, "bad"); (33, "string literal conversion")]
Proof
  EVAL_TAC
QED

Theorem tuple_conditional_mixed_arm_failures_report:
  elab_expr ^ctx0 40
    (SrcConditional ^(at 30) ^true_condition
       (SrcTupleExpression ^(at 31)
          [SOME ^(one_at 32);
           SOME (SrcTupleExpression ^(at 33)
             [SOME ^(string_at 34); SOME ^(one_at 35)]
             "t_tuple$_t_stringliteral_a_$_t_rational_1_by_1_$")]
          "t_tuple$_t_rational_1_by_1_$_t_tuple$_t_stringliteral_a_$_t_rational_1_by_1_$_$")
       ^(bad_at 36)
       "t_tuple$_t_uint256_$_t_tuple$_t_uint256_$_t_uint256_$_$") =
    INR [(31, "string literal conversion"); (36, "bad")]
Proof
  EVAL_TAC
QED

Theorem tuple_conditional_conversion_failures_follow_arm_order:
  elab_expr ^ctx0 40
    (SrcConditional ^(at 30) ^true_condition
       (SrcTupleExpression ^(at 31)
          [SOME ^(one_at 32); SOME ^(string_at 33)]
          "t_tuple$_t_rational_1_by_1_$_t_stringliteral_a_$")
       (SrcTupleExpression ^(at 34)
          [SOME ^(string_at 35); SOME ^(one_at 36)]
          "t_tuple$_t_stringliteral_a_$_t_rational_1_by_1_$")
       "t_tuple$_t_uint256_$_t_uint256_$") =
    INR [(31, "string literal conversion"); (34, "string literal conversion")]
Proof
  EVAL_TAC
QED

Theorem binary_operand_conversion_count:
  convert_operands n id [l; r] [lt; rt] [lv; rv] = INL (cs, tys, atoms, next) ⇒
  ∃a b. atoms = [a; b]
Proof
  simp[convert_operands_def] >>
  Cases_on ‘convert_operand_at n l lt lv’ >>
  simp[prepend_converted_def, with2_def, rule_splice_def] >>
  rename1 ‘convert_operand_at n l lt lv = INL left’ >>
  PairCases_on ‘left’ >> gvs[elab_after_def] >>
  Cases_on ‘convert_operand_at left3 r rt rv’ >>
  gvs[elab_after_def] >>
  rename1 ‘convert_operand_at left3 r rt rv = INL right’ >>
  PairCases_on ‘right’ >> rw[elab_after_def]
QED

Theorem modular_operands_all_report:
  ^(reports “elab_expr ^ctx0 10
               (SrcModular ^(at 30) ^(at 31) AddModOp
                  [^(string_at 32); ^(string_at 33); ^(one_at 34)] "t_uint256")”
     string_32_33)
Proof
  EVAL_TAC
QED

Theorem ecrecover_operands_all_report:
  ^(reports “elab_expr ^ctx0 10
               (SrcBuiltinOperation ^(at 30) (SOME ^(at 31)) EcrecoverBuiltin
                  [SrcLiteral ^(at 32) StringLiteral
                     "0123456789abcdef0123456789abcdef0" "t_stringliteral_x";
                   ^(one_at 34);
                   SrcLiteral ^(at 33) StringLiteral
                     "0123456789abcdef0123456789abcdef0" "t_stringliteral_x";
                   ^(one_at 35)]
                  "t_address")”
     string_32_33)
Proof
  EVAL_TAC
QED

Theorem abi_encode_operands_all_report:
  ^(reports “elab_expr ^ctx0 10
               (SrcAbiEncode ^(at 30) ^(at 31) AbiPacked [^(one_at 32); ^(one_at 33)]
                  "t_bytes_memory_ptr")”
     [“(32, "packed encoding of a number literal")”,
      “(33, "packed encoding of a number literal")”])
Proof
  EVAL_TAC
QED

Theorem abi_encode_function_array_refused:
  elab_expr (^ctx0 with variables :=
      [(40, LocatedT MemoryLoc (ArrayT
             (FunctionT InternalFn PureMut [UintT 256] [UintT 256]) NONE))]) 10
    (SrcAbiEncode ^(at 30) ^(at 31) AbiPlain
      [SrcIdentifier ^(at 32) "fns" 40
         "t_array$_t_function_internal_pure$_t_uint256_$returns$_t_uint256_$_$dyn_memory_ptr"]
      "t_bytes_memory_ptr") =
  INR [(30, "abi encoding of this type")]
Proof
  EVAL_TAC
QED

Theorem abi_encode_function_fixed_array_packed_refused:
  elab_expr (^ctx0 with variables :=
      [(40, LocatedT MemoryLoc (ArrayT
             (FunctionT InternalFn PureMut [UintT 256] [UintT 256]) (SOME 2)))]) 10
    (SrcAbiEncode ^(at 30) ^(at 31) AbiPacked
      [SrcIdentifier ^(at 32) "fns" 40
         "t_array$_t_function_internal_pure$_t_uint256_$returns$_t_uint256_$_$2_memory_ptr"]
      "t_bytes_memory_ptr") =
  INR [(32, "abi encoding of this type")]
Proof
  EVAL_TAC
QED

(* A memory object with a mapping is unsupported even when referenced only
 * by a function signature in a struct field. A signature pointing back to
 * its own struct does not make the struct's memory layout recursive, and a
 * struct recursing through a dynamic array is a memory object. *)
Theorem struct_function_signatures_checked:
  contract_type_blockers
    [(AstId 40, StructDeclaration [(AstId 41, MappingT (UintT 256) (UintT 256))]);
     (AstId 42, StructDeclaration [(AstId 43,
       FunctionT InternalFn PureMut [LocatedT MemoryLoc (StructT (AstId 40))] [])]);
     (AstId 44, StructDeclaration [(AstId 45,
       FunctionT InternalFn PureMut [LocatedT MemoryLoc (StructT (AstId 44))] [])]);
     (AstId 46, StructDeclaration [(AstId 47, ArrayT (StructT (AstId 46)) NONE)]);
     (AstId 48, StructDeclaration [(AstId 49,
       FunctionT InternalFn PureMut [LocatedT MemoryLoc (StructT (AstId 46))] [])])]
    [] [] [] = [(42, "unsupported type declaration")]
Proof
  EVAL_TAC
QED

val uses_missing_struct =
  “"t_function_external_view$_t_struct$_S_$40_memory_ptr_$returns$__$"”;

Theorem external_function_value_signature_checked:
  IS_SOME (function_type_identifier ^uses_missing_struct) ∧
  elab_expr ^ctx0 10
    (SrcExternalFunction ^(at 30) (SrcEnvironment ^(at 31) SelfAddress "t_address")
       [1w; 2w; 3w; 4w] ^uses_missing_struct) =
  INR [(30, "unsupported external function signature")]
Proof
  EVAL_TAC
QED

Theorem binary_operands_all_report:
  ^(reports “elab_expr ^ctx0 10
               (SrcBinaryOperation ^(at 30) SrcAdd ^(string_at 32) ^(string_at 33)
                  "t_uint256" "t_uint256")”
     string_32_33) ∧
  ^(reports “elab_expr ^ctx0 10
               (SrcBinaryOperation ^(at 30) SrcAnd ^(string_at 32) ^(string_at 33)
                  "t_bool" "t_bool")”
     string_32_33)
Proof
  EVAL_TAC
QED

Theorem expression_node_and_child_blockers:
  elab_expr ^ctx0 10
    (SrcBinaryOperation ^(at 30) SrcAdd ^(one_at 32) ^(bad_at 33)
       "invalid" "t_uint256") =
    INR [(30, "unsupported operator type"); (33, "bad")] ∧
  elab_expr ^ctx0 10
    (SrcStructConstructor ^(at 30) 40 [^(bad_at 32)] []
       "t_struct$_S_$40_memory_ptr") =
    INR [(30, "unsupported struct constructor"); (32, "bad")] ∧
  elab_expr (^ctx0 with structs := [<| struct_info := ^(at 40);
      struct_scope := 0; struct_members := [^supported_y]; struct_layout := NONE |>]) 10
    (SrcStructConstructor ^(at 30) 40 [^(bad_at 32); ^(bad_at 33)] []
       "t_struct$_S_$40_memory_ptr") =
    INR [(30, "unsupported struct constructor"); (32, "bad"); (33, "bad")] ∧
  elab_expr ^ctx0 10
    (SrcAbiDecode ^(at 30) ^(at 31) ^(bad_at 32)
       [SrcUnsupportedTypeName ^(at 33) "bad type"] "t_uint256") =
    INR [(32, "bad"); (33, "bad type")]
Proof
  EVAL_TAC
QED

Theorem expression_annotation_and_child_blockers:
  elab_expr ^ctx0 10
    (SrcBuiltinOperation ^(at 30) NONE Keccak256Builtin [^(bad_at 32)] "t_uint256") =
    INR [(30, "type annotation mismatch"); (32, "bad")] ∧
  elab_expr ^ctx0 10
    (SrcModular ^(at 30) ^(at 31) AddModOp
       [^(bad_at 32); ^(one_at 33); ^(one_at 34)] "t_bool") =
    INR [(30, "type annotation mismatch"); (32, "bad")] ∧
  elab_expr ^ctx0 10
    (SrcAbiEncode ^(at 30) ^(at 31) AbiPlain [^(bad_at 32)] "t_uint256") =
    INR [(30, "type annotation mismatch"); (32, "bad")] ∧
  elab_expr ^ctx0 10
    (SrcSelector ^(at 30) [] (SOME ^(bad_at 32)) "t_uint256") =
    INR [(30, "unsupported selector"); (32, "bad")] ∧
  elab_expr ^ctx0 10
    (SrcBinaryOperation ^(at 30) SrcAdd ^(one_at 32) ^(string_at 33)
       "t_uint256" "t_bool") =
    INR [(30, "type annotation mismatch"); (33, "string literal conversion")] ∧
  elab_expr ^ctx0 10
    (SrcBinaryOperation ^(at 30) SrcAdd ^(one_at 32) ^(bad_at 33)
       "t_uint256" "t_bool") =
    INR [(30, "type annotation mismatch"); (33, "bad")] ∧
  elab_expr ^ctx0 10
    (SrcAbiDecode ^(at 30) ^(at 31) ^(bad_at 32)
       [SrcElementaryTypeName ^(at 33) "uint256" NONE] "t_bool") =
    INR [(32, "bad"); (30, "abi decoding of these types")] ∧
  elab_expr ^ctx0 10
    (SrcNew ^(at 30) (SrcElementaryTypeName ^(at 31) "uint256" NONE)
       ^(bad_at 32) "t_uint256") =
    INR [(32, "bad"); (30, "unsupported new expression")] ∧
  elab_expr ^ctx0 10
    (SrcTypeConversion ^(at 30) (SrcElementaryTypeName ^(at 31) "uint256" NONE)
       ^(bad_at 32) "invalid") =
    INR [(32, "bad"); (30, "unsupported conversion result type")] ∧
  elab_expr ^ctx0 10
    (SrcUnaryOperation ^(at 30) SrcNegate T ^(bad_at 32) "invalid") =
    INR [(30, "unsupported operator type"); (32, "bad")] ∧
  elab_expr ^ctx0 10
    (SrcTypeConversion ^(at 30) (SrcElementaryTypeName ^(at 31) "uint256" NONE)
       ^(bad_at 32) "t_bool") =
    INR [(32, "bad"); (30, "unsupported type conversion")] ∧
  elab_expr ^ctx0 10
    (SrcAbiDecode ^(at 30) ^(at 31) ^(one_at 32)
       [SrcElementaryTypeName ^(at 33) "uint256" NONE] "t_bool") =
    INR [(32, "number literal conversion"); (30, "abi decoding of these types")] ∧
  elab_expr ^ctx0 10
    (SrcAbiDecode ^(at 30) ^(at 31) ^(one_at 32)
       [SrcUnsupportedTypeName ^(at 33) "bad type"] "t_uint256") =
    INR [(32, "number literal conversion"); (33, "bad type")]
Proof
  EVAL_TAC
QED

Theorem builtin_operands_all_report:
  ^(reports “elab_expr ^ctx0 10
               (SrcBuiltinCall ^(at 30) ^(at 31) RequireBuiltin
                  (SOME ^(bad_at 32)) (SOME ^(bad_at 33)) "t_bool")”
     (“(30, "unsupported builtin call")” :: bad_32_33))
Proof
  EVAL_TAC
QED

val two_parameters = function_of “[^supported_y; ^supported_y]” “[] : src_variable list” “[] : src_stmt list”;

Theorem internal_call_operands_all_report:
  ^(reports “elab_expr (^ctx0 with functions := [(1, ^two_parameters)]) 10
               (SrcFunctionCall ^(at 30) F (SrcIdentifier ^(at 31) "f" 1 "t_function")
                  [^(string_at 32); ^(string_at 33)] [] "t_tuple$__$")”
     string_32_33)
Proof
  EVAL_TAC
QED

Theorem external_call_operands_all_report:
  ^(reports “elab_expr ^ctx0 10
               (SrcExternalCall ^(at 30)
                  <| ext_selector := [0w; 0w; 0w; 0w]; ext_mutability := NonpayableMut; ext_kind := ExternalCall; ext_bound := F;
                     ext_signature := FunctionSignature [] [] |>
                  [] [^(bad_at 32); ^(bad_at 33)] [] "t_tuple$__$")”
     (“(30, "unsupported external call")” :: bad_32_33))
Proof
  EVAL_TAC
QED

Theorem statement_operands_all_report:
  ^(reports “elab_stmt ^ctx0 10 (SrcEmit ^(at 30) 5 [^(bad_at 32); ^(bad_at 33)] [])”
     (“(30, "unknown event")” :: bad_32_33)) ∧
  ^(reports “elab_stmt ^ctx0 10
               (SrcRevertError ^(at 30)
                  <| error_selector := [0w; 0w; 0w; 0w]; error_parameters := [] |>
                  [^(bad_at 32); ^(bad_at 33)] [])”
     (“(30, "revert does not match the error")” :: bad_32_33)) ∧
  ^(reports “elab_stmt (^ctx0 with <| returns := [(1, UintT 256); (2, UintT 256)];
                                      returns_id := 3 |>) 10
                (SrcReturn ^(at 30) 3
                   (SOME (SrcTupleExpression ^(at 31)
                            [SOME ^(string_at 32); SOME ^(string_at 33)]
                            "t_tuple$_t_uint256_$_t_uint256_$")))”
     string_32_33) ∧
  elab_stmt ^ctx0 10
    (SrcIfStatement ^(at 30) ^(bad_at 32) ^local_declaration NONE) =
    INR [(30, "declaration as a body"); (32, "bad")] ∧
  elab_stmt ^ctx0 10
    (SrcReturn ^(at 30) 999 (SOME ^(bad_at 32))) =
    INR [(30, "return of another function"); (32, "bad")] ∧
  elab_stmt ^ctx0 10
    (SrcWhileStatement ^(at 30) ^(bad_at 32) ^local_declaration) =
    INR [(30, "declaration as a body"); (32, "bad")] ∧
  elab_stmt ^ctx0 10
    (SrcDoWhileStatement ^(at 30) ^local_declaration ^(bad_at 32)) =
    INR [(30, "declaration as a body"); (32, "bad")] ∧
  elab_stmt ^ctx0 10
    (SrcForStatement ^(at 30) (SOME (SrcBlock ^(at 31) []))
       (SOME ^(bad_at 32)) NONE (SrcBlock ^(at 33) [])) =
    INR [(30, "unsupported for statement"); (32, "bad")] ∧
  elab_stmt ^ctx0 10
    (SrcVariableDeclarationStatement ^(at 30) [SOME 4; SOME 5]
      [SOME ^unsupported_y; SOME (^supported_y with <| var_info := ^(at 5); var_name := "z" |>)]
      (SOME (SrcTupleExpression ^(at 31) [SOME ^(one_at 32); SOME ^(string_at 33)]
        "t_tuple$_t_rational_1_by_1_$_t_stringliteral_a_$"))) =
    INR [(7, "function type"); (5, "string literal conversion")] ∧
  elab_stmt (^ctx0 with events := [(40, <| event_info := ^(at 40);
    event_selector := REPLICATE 32 0w; event_anonymous := F;
    event_parameters := [(^supported_y, F); (^supported_y, F)] |>)]) 10
    (SrcEmit ^(at 30) 40 [^(string_at 32); ^(bad_at 33)] [1; 0]) =
    INR [(32, "string literal conversion"); (33, "bad")] ∧
  elab_stmt ^ctx0 10
    (SrcRevertError ^(at 30)
      <| error_selector := [0w;0w;0w;0w]; error_parameters := [^supported_y; ^supported_y] |>
      [^(string_at 32); ^(bad_at 33)] [1; 0]) =
    INR [(32, "string literal conversion"); (33, "bad")]
Proof
  EVAL_TAC
QED

(* A node whose sibling operands fail differently still reports both: one
 * operand fails to elaborate (32 or 33), another elaborates and fails to
 * convert. *)
val mixed_string = [“(32, "string literal conversion")”, “(33, "bad")”];

Theorem modular_mixed_operands_report:
  ^(reports “elab_expr ^ctx0 10
               (SrcModular ^(at 30) ^(at 31) AddModOp
                  [^(string_at 32); ^(bad_at 33); ^(one_at 34)] "t_uint256")”
     mixed_string)
Proof
  EVAL_TAC
QED

Theorem ecrecover_mixed_operands_report:
  ^(reports “elab_expr ^ctx0 10
               (SrcBuiltinOperation ^(at 30) (SOME ^(at 31)) EcrecoverBuiltin
                  [SrcLiteral ^(at 32) StringLiteral
                     "0123456789abcdef0123456789abcdef0" "t_stringliteral_x";
                   ^(one_at 34); ^(bad_at 33); ^(one_at 35)]
                  "t_address")”
     mixed_string)
Proof
  EVAL_TAC
QED

Theorem abi_encode_mixed_operands_report:
  ^(reports “elab_expr ^ctx0 10
               (SrcAbiEncode ^(at 30) ^(at 31) AbiPacked [^(one_at 32); ^(bad_at 33)]
                  "t_bytes_memory_ptr")”
     [“(32, "packed encoding of a number literal")”, “(33, "bad")”])
Proof
  EVAL_TAC
QED

Theorem abi_selector_mixed_operands_report:
  ^(reports “elab_expr ^ctx0 10
               (SrcAbiEncode ^(at 30) ^(at 31) AbiWithSelector
                  [SrcLiteral ^(at 32) StringLiteral
                     "0123456789abcdef0123456789abcdef0" "t_stringliteral_x";
                   ^(bad_at 33)]
                  "t_bytes_memory_ptr")”
     [“(32, "selector not a bytes4")”, “(33, "bad")”])
Proof
  EVAL_TAC
QED

(* A literal signature's selector is computed when elaborating, as the
 * compiler does; a signature that is not a string is reported with the
 * arguments' blockers, and one that is missing is reported on the node. *)
Theorem abi_signature_literal_is_constant_selector:
  elab_expr ^ctx0 10
    (SrcAbiEncode ^(at 30) ^(at 31) AbiWithSignature
       [SrcLiteral ^(at 32) StringLiteral "f()" "t_stringliteral_f"]
       "t_bytes_memory_ptr") =
  INL (([DefineStmt (AstId 10) (SingleType (LocatedT MemoryLoc BytesT))
           (AbiEncodeOperation
              (SOME (ConstantAtom (BytesValue (TAKE 4 (Keccak_256_w64
                 (MAP (n2w o ORD) "f()")))))) [] [])],
        BoundAtom (AstId 10), ElabType (LocatedT MemoryLoc BytesT)), 11)
Proof
  CONV_TAC (computeLib.RESTR_EVAL_CONV [“Keccak_256_w64”])
QED

Theorem abi_signature_not_string_reports:
  ^(reports “elab_expr ^ctx0 10
               (SrcAbiEncode ^(at 30) ^(at 31) AbiWithSignature
                  [^(one_at 32); ^(bad_at 33)] "t_bytes_memory_ptr")”
     [“(32, "signature not a string")”, “(33, "bad")”]) ∧
  ^(reports “elab_expr ^ctx0 10
               (SrcAbiEncode ^(at 30) ^(at 31) AbiWithSignature [] "t_bytes_memory_ptr")”
     [“(30, "missing signature")”])
Proof
  EVAL_TAC
QED

(* A selector that fails to elaborate next to an argument that fails to
 * convert: both are reported. *)
Theorem abi_selector_failure_reports_arguments:
  ^(reports “elab_expr ^ctx0 10
               (SrcAbiEncode ^(at 30) ^(at 31) AbiWithSelector
                  [^(bad_at 32);
                   SrcLiteral ^(at 33) NumberLiteral "0.5" "t_rational_1_by_2"]
                  "t_bytes_memory_ptr")”
     [“(32, "bad")”, “(33, "abi encoding of this type")”]) ∧
  ^(reports “elab_expr ^ctx0 10
               (SrcAbiEncode ^(at 30) ^(at 31) (AbiCall ["t_bool"])
                  [^(bad_at 32); ^(string_at 33)] "t_bytes_memory_ptr")”
     [“(32, "bad")”, “(33, "string literal conversion")”])
Proof
  EVAL_TAC
QED

(* A call that names its arguments converts each to its own parameter's type:
 * with the parameters (uint256, bytes1) taken in the order [1; 0], the string
 * literal is converted to uint256 in the first call and to bytes1 in the
 * second, where it converts. *)
Theorem named_call_mixed_operands_report:
  elab_args ^ctx0 10 30 0 [1; 0] [ValueOf (UintT 256); ValueOf (FixedBytesT 1)]
    [^(bad_at 32); ^(string_at 33)] =
      INR [(32, "bad"); (33, "string literal conversion")] ∧
  elab_args ^ctx0 10 30 0 [1; 0] [ValueOf (UintT 256); ValueOf (FixedBytesT 1)]
    [^(string_at 32); ^(bad_at 33)] = INR [(33, "bad")] ∧
  elab_args ^ctx0 10 30 0 [1; 0] [ValueOf (UintT 256); ValueOf (FixedBytesT 1)]
    [^(bad_at 32); ^(bad_at 33)] = INR [(32, "bad"); (33, "bad")]
Proof
  EVAL_TAC
QED

Theorem expression_blockers_follow_source_order:
  elab_expr (^ctx0 with structs := [<| struct_info := ^(at 40);
      struct_scope := 0; struct_members := [^supported_y;
        ^supported_y with <| var_info := ^(at 41); var_name := "z" |>];
      struct_layout := NONE |>]) 10
    (SrcStructConstructor ^(at 30) 40 [^(string_at 32); ^(string_at 33)] [1; 0]
       "t_struct$_S_$40_memory_ptr") =
    INR [(32, "string literal conversion"); (33, "string literal conversion")] ∧
  elab_expr ^ctx0 10
    (SrcRequireError ^(at 30) ^(at 31)
       (SrcLiteral ^(at 34) BoolLiteral "true" "t_bool")
       <| error_selector := [0w;0w;0w;0w]; error_parameters := [^supported_y;
          ^supported_y with <| var_info := ^(at 41); var_name := "z" |>] |>
       [^(string_at 32); ^(string_at 33)] [1;0] "t_tuple$__$") =
    INR [(32, "string literal conversion"); (33, "string literal conversion")] ∧
  elab_expr ^ctx0 10
    (SrcNew ^(at 30) (SrcUnsupportedTypeName ^(at 31) "bad type")
       ^(bad_at 32) "t_uint256") = INR [(31, "bad type"); (32, "bad")] ∧
  elab_expr ^ctx0 10
    (SrcTypeConversion ^(at 30) (SrcUnsupportedTypeName ^(at 31) "bad type")
       ^(bad_at 32) "t_uint256") = INR [(31, "bad type"); (32, "bad")] ∧
  elab_expr ^ctx0 10 (SrcArrayMember ^(at 30) "push" ^(bad_at 32) "t_function") =
    INR [(30, "array member as a value"); (32, "bad")]
Proof
  EVAL_TAC
QED

Theorem abi_call_mixed_operands_report:
  ^(reports “elab_expr ^ctx0 10
               (SrcAbiEncode ^(at 30) ^(at 31) (AbiCall ["t_bad"])
                  [^(string_at 32); ^(bad_at 33)] "t_bytes_memory_ptr")”
     [“(30, "abi encoding of this type")”, “(33, "bad")”])
Proof
  EVAL_TAC
QED

(* The arguments after an attached one, whose elaboration (first) or
 * conversion (second) fails. *)
Theorem attached_call_mixed_operands_report:
  ^(reports “elab_args ^ctx0 10 30 1 [] [ValueOf (UintT 256); ValueOf (UintT 256)]
               [^(bad_at 32); ^(string_at 33)]”
     [“(32, "bad")”, “(33, "string literal conversion")”]) ∧
  ^(reports “elab_args ^ctx0 10 30 1 [] [ValueOf (UintT 256); ValueOf (UintT 256)]
               [^(string_at 32); ^(bad_at 33)]”
     [“(32, "string literal conversion")”, “(33, "bad")”])
Proof
  EVAL_TAC
QED

(* A call whose argument order isn't a permutation, or that has more
 * arguments than parameters, still reports every failing argument. *)
Theorem malformed_call_operands_report:
  ^(reports “elab_args ^ctx0 10 30 0 [0; 0] [ValueOf (UintT 256); ValueOf (UintT 256)]
               [^(string_at 32); ^(bad_at 33)]”
     [“(32, "string literal conversion")”, “(33, "bad")”]) ∧
  ^(reports “elab_args ^ctx0 10 30 0 [0; 0] [ValueOf (UintT 256); ValueOf (UintT 256)]
               [^(one_at 32); ^(bad_at 33)]”
     [“(33, "bad")”]) ∧
  ^(reports “elab_args ^ctx0 10 30 2 [] [ValueOf (UintT 256)]
               [^(bad_at 32); ^(bad_at 33)]”
     bad_32_33) ∧
  ^(reports “elab_args ^ctx0 10 30 1 [1; 0] [ValueOf (UintT 256); ValueOf (UintT 256)]
               [^(bad_at 32); ^(bad_at 33)]”
     (“(30, "argument order")” :: bad_32_33))
Proof
  EVAL_TAC
QED

Theorem internal_call_mixed_operands_report:
  ^(reports “elab_expr (^ctx0 with functions := [(1, ^two_parameters)]) 10
               (SrcFunctionCall ^(at 30) F (SrcIdentifier ^(at 31) "f" 1 "t_function")
                  [^(string_at 32); ^(bad_at 33)] [] "t_tuple$__$")”
     mixed_string)
Proof
  EVAL_TAC
QED

Theorem external_call_mixed_operands_report:
  ^(reports “elab_expr ^ctx0 10
               (SrcExternalCall ^(at 30)
                  <| ext_selector := [0w; 0w; 0w; 0w]; ext_mutability := NonpayableMut; ext_kind := ExternalCall; ext_bound := F;
                     ext_signature := FunctionSignature [^supported_y; ^supported_y] [] |>
                  [] [^(bad_at 33); ^(string_at 32); ^(one_at 34)] [] "t_tuple$__$")”
     mixed_string)
Proof
  EVAL_TAC
QED

(* The members of a dynamic storage array that the elaborator doesn't take
 * still report their arguments. *)
val array_ctx = “^ctx0 with state := [(5, ArrayT (UintT 256) NONE)]”;
val array_receiver =
  “SrcIdentifier ^(at 35) "a" 5 "t_array$_t_uint256_$dyn_storage"”;
fun array_call member receiver args order tid =
  “SrcFunctionCall ^(at 30) F
     (SrcArrayMember ^(at 31) ^member ^receiver "t_function")
     ^args ^order ^tid”;
val void_annotation = “"t_tuple$__$"”;
val array_reports = [“(30, "unsupported array member call")”, “(32, "bad")”];

Theorem array_member_arguments_report:
  ^(reports “elab_expr ^array_ctx 10
               ^(array_call “"pop"” array_receiver “[^(bad_at 32)]” “[] : num list” void_annotation)”
     array_reports) ∧
  ^(reports “elab_expr ^array_ctx 10
               ^(array_call “"push"” array_receiver “[^(bad_at 32); ^(bad_at 33)]” “[] : num list” void_annotation)”
     (“(33, "bad")” :: array_reports)) ∧
  ^(reports “elab_expr ^array_ctx 10
               ^(array_call “"push"” array_receiver “[^(bad_at 32)]” “[0]” void_annotation)”
     array_reports)
Proof
  EVAL_TAC
QED

Theorem call_shape_and_operand_blockers:
  elab_expr ^ctx0 10
    (SrcTransfer ^(at 30) ^(at 31) T ^(bad_at 32) ^(bad_at 33) "t_bool") =
    INR [(30, "type annotation mismatch"); (32, "bad"); (33, "bad")] ∧
  elab_expr ^ctx0 10
    (SrcTransfer ^(at 30) ^(at 31) F ^(bad_at 32) ^(one_at 33) ^void_annotation) =
    INR [(30, "type annotation mismatch"); (32, "bad")] ∧
  elab_expr ^ctx0 10
    (SrcLowLevelCall ^(at 30) ^(at 31) LowLevelCall [] [^(bad_at 32); ^(bad_at 33)] "t_bool") =
    INR [(30, "unsupported low-level call"); (32, "bad"); (33, "bad")] ∧
  elab_expr ^array_ctx 10
    ^(array_call “"push"” array_receiver “[^(bad_at 32)]” “[] : num list” “"t_bool"”) =
    INR [(30, "type annotation mismatch"); (32, "bad")] ∧
  elab_expr ^ctx0 10
    (SrcCallOptions ^(at 30) ^(one_at 31) [GasOption] [^(bad_at 32)]) =
    INR [(30, "call options on a non-external function"); (32, "bad")]
Proof
  REPEAT CONJ_TAC >> EVAL_TAC
QED

val view_function =
  “SrcExternalFunction ^(at 31) (SrcEnvironment ^(at 34) SelfAddress "t_address")
     [1w; 2w; 3w; 4w] "t_function_external_view$__$returns$__$"”;

Theorem call_option_and_conversion_blockers:
  elab_expr ^ctx0 10
    (SrcCallOptions ^(at 30) ^view_function [ValueOption] [^(bad_at 32)]) =
    INR [(30, "unsupported call options"); (32, "bad")] ∧
  elab_expr (^ctx0 with variables := [(5, AddressT PayableAddress)]) 10
    (SrcTransfer ^(at 30) ^(at 31) T
       (SrcIdentifier ^(at 32) "target" 5 "t_address_payable") ^(string_at 33) "t_bool") =
    INR [(30, "type annotation mismatch"); (33, "string literal conversion")] ∧
  elab_expr ^array_ctx 10
    ^(array_call “"push"” array_receiver “[^(string_at 32)]” “[] : num list” “"t_bool"”) =
    INR [(30, "type annotation mismatch"); (32, "string literal conversion")]
Proof
  REPEAT CONJ_TAC >> EVAL_TAC
QED

(* Each level of a deep nesting of rejected operand lists reports its own
 * failing operand, and the innermost one is reported once. The operands are
 * elaborated in one pass: elaborating a rejected list's operands again to
 * report them would visit the innermost one 2^30 times. *)
fun nested_modular 0 = bad_at 1000
  | nested_modular k =
      “SrcModular ^(at (1000 + 4 * k)) ^(at (1001 + 4 * k)) AddModOp
         [^(nested_modular (k - 1)); ^(string_at (1002 + 4 * k)); ^(one_at (1003 + 4 * k))]
         "t_uint256"”;
val nested_reports =
  listSyntax.mk_list
    (“(1000, "bad")” ::
     List.tabulate (30, fn k =>
       “(^(numSyntax.term_of_int (1006 + 4 * k)), "string literal conversion")”),
     “:num # string”);

val nested_reported = EVAL “blockers (elab_expr ^ctx0 10 ^(nested_modular 30))”;

Theorem nested_rejected_operands_report:
  blockers (elab_expr ^ctx0 10 ^(nested_modular 30)) = ^nested_reports
Proof
  REWRITE_TAC [nested_reported]
QED

(* The unit elaborates, so nothing in it fails. *)
Theorem pure_core_has_no_failures:
  unit_elaboration_failures T pure_core = []
Proof
  CONV_TAC cv_eval
QED

Theorem literal_bytes_width_checked:
  coerce 0 (FixedBytesT 2) (ConstantAtom (BytesValue [0x61w; 0x62w; 0x63w]))
    ElabBytesLiteral = INR "string literal conversion" ∧
  coerce 0 (FixedBytesT 0) (ConstantAtom (BytesValue [])) ElabBytesLiteral = INR "string literal conversion" ∧
  coerce 0 (FixedBytesT 33) (ConstantAtom (BytesValue [])) ElabBytesLiteral = INR "string literal conversion" ∧
  coerce 0 (FixedBytesT 0) (ConstantAtom (IntegerValue 0)) ElabLiteral = INR "number literal conversion" ∧
  coerce 0 (FixedBytesT 33) (ConstantAtom (IntegerValue 0)) ElabLiteral = INR "number literal conversion"
Proof
  EVAL_TAC
QED

(* Edited units of solidityImportTest that pass valid_src_unit but whose
 * edited function fails elaboration, which checks it against the compiler's
 * annotations: preparation marks it unsupported. *)

(* an identifier naming no declaration *)
Theorem dangling_reference_fails_elaboration:
  unit_elaboration_failures T dangling_reference ≠ []
Proof
  CONV_TAC cv_eval
QED

(* an identifier annotated with another type than its variable's *)
Theorem identifier_type_mismatch_fails_elaboration:
  unit_elaboration_failures T identifier_type_mismatch ≠ []
Proof
  CONV_TAC cv_eval
QED

(* a comparison annotated with another type than bool *)
Theorem comparison_type_mismatch_fails_elaboration:
  unit_elaboration_failures T comparison_type_mismatch ≠ []
Proof
  CONV_TAC cv_eval
QED

(* a function used as a value *)
Theorem function_as_value_fails_elaboration:
  unit_elaboration_failures T function_as_value ≠ []
Proof
  CONV_TAC cv_eval
QED

(* a declaration statement whose assignments do not list its declaration *)
Theorem unlinked_declaration_fails_elaboration:
  unit_elaboration_failures T unlinked_declaration ≠ []
Proof
  CONV_TAC cv_eval
QED

(* a call with fewer arguments than parameters *)
Theorem call_arity_fails_elaboration:
  unit_elaboration_failures T call_arity ≠ []
Proof
  CONV_TAC cv_eval
QED

(* a pure function using a state variable *)
Theorem pure_writes_state_fails_elaboration:
  unit_elaboration_failures T pure_writes_state ≠ []
Proof
  CONV_TAC cv_eval
QED

(* a mapping read annotated with another value type *)
Theorem mapping_leaf_metadata_mismatch_fails_elaboration:
  unit_elaboration_failures T mapping_leaf_metadata_mismatch ≠ []
Proof
  CONV_TAC cv_eval
QED

(* an array read annotated with another element type *)
Theorem array_leaf_mismatch_fails_elaboration:
  unit_elaboration_failures T array_leaf_mismatch ≠ []
Proof
  CONV_TAC cv_eval
QED

(* a require message that is not a literal *)
Theorem nonliteral_builtin_message_fails_elaboration:
  unit_elaboration_failures T nonliteral_builtin_message ≠ []
Proof
  CONV_TAC cv_eval
QED

(* a struct member naming no member *)
Theorem struct_field_identity_mismatch_fails_elaboration:
  unit_elaboration_failures T struct_field_identity_mismatch ≠ []
Proof
  CONV_TAC cv_eval
QED

(* a struct member annotated with another type *)
Theorem struct_field_type_mismatch_fails_elaboration:
  unit_elaboration_failures T struct_field_type_mismatch ≠ []
Proof
  CONV_TAC cv_eval
QED

(* a call reaching no implemented function *)
Theorem unresolved_override_fails_elaboration:
  unit_elaboration_failures T unresolved_override ≠ []
Proof
  CONV_TAC cv_eval
QED

(* a conditional over storage references *)
Theorem storage_conditional_fails_elaboration:
  unit_elaboration_failures T storage_conditional ≠ []
Proof
  CONV_TAC cv_eval
QED

(* a conditional over stored bytes *)
Theorem stored_bytes_conditional_fails_elaboration:
  unit_elaboration_failures T stored_bytes_conditional ≠ []
Proof
  CONV_TAC cv_eval
QED

(* a conditional over tuples *)
Theorem tuple_conditional_fails_elaboration:
  unit_elaboration_failures T tuple_conditional ≠ []
Proof
  CONV_TAC cv_eval
QED

(* a conditional over calldata references *)
Theorem calldata_conditional_fails_elaboration:
  unit_elaboration_failures T calldata_conditional ≠ []
Proof
  CONV_TAC cv_eval
QED

(* a conditional over functions *)
Theorem function_conditional_fails_elaboration:
  unit_elaboration_failures T function_conditional ≠ []
Proof
  CONV_TAC cv_eval
QED

Theorem address_literal_bounds_checked:
  elab_expr ^ctx0 10
    (SrcLiteral ^(at 30) NumberLiteral
       "1461501637330902918203684832716283019655932542976" "t_address") =
    INR [(30, "unsupported literal")] ∧
  elab_expr ^ctx0 10
    (SrcLiteral ^(at 30) NumberLiteral "-1" "t_address") =
    INR [(30, "unsupported literal")]
Proof
  EVAL_TAC
QED

Theorem delete_readonly_and_storage_pointer_fail_in_elaboration:
  EVERY (λty. ISR (finish_delete ctx 1 [] (LocalDestination 2 ty) 3))
    [LocatedT CalldataLoc BytesT; LocatedT StorageLoc BytesT;
     MappingT (UintT 256) (UintT 256)]
Proof
  EVAL_TAC
QED

(* A modifier argument reads the function's return variable (reads), and one
 * may write it (assigns): both elaborate, the write as the compiler's modifier
 * frame keeps it (the differential suite modifier_return_arguments runs it). *)
Definition modifier_return_assign_unit_def:
  modifier_return_assign_unit = ^(import_artifact
    "../testdata/frontend/expected/modifier_return_assign.json"
    "testdata/frontend/modifier_return_assign.sol")
End
val () = cv_auto_trans modifier_return_assign_unit_def;

Theorem modifier_argument_assigning_return_elaborates:
  unit_elaboration_failures T modifier_return_assign_unit = []
Proof
  CONV_TAC (LAND_CONV cv_eval) >> REFL_TAC
QED

(* A fixed-point value is declared, copied and read, as the compiler does, and
 * the uses its code generator does not implement fail closed: a store to
 * storage, a delete or pop there, indexing a mapping by a fixed-point key, and
 * any conversion to or from one other than the identity. *)
val ufixed = “FixedPointT F 64 10”;
val fixed_ctx =
  “^ctx0 with <| variables := [(1, ^ufixed); (2, UintT 64); (3, FixedPointT F 128 18)];
                 state := [(5, ^ufixed); (6, ArrayT ^ufixed NONE);
                           (7, MappingT (FixedPointT F 128 18) (UintT 256))] |>”;
fun fixed_id id x n = “SrcIdentifier ^(at id) ^(stringSyntax.fromMLstring x)
                         ^(numSyntax.term_of_int n) "t_ufixed64x10"”;
fun convert_to name tid e =
  “SrcTypeConversion ^(at 30) (SrcElementaryTypeName ^(at 31) ^name NONE) ^e ^tid”;

Theorem fixed_point_conversions_only_identity:
  ISL (elab_expr ^fixed_ctx 10
         ^(convert_to “"ufixed64x10"” “"t_ufixed64x10"” (fixed_id 32 "p" 1))) ∧
  elab_expr ^fixed_ctx 10 ^(convert_to “"uint64"” “"t_uint64"” (fixed_id 32 "p" 1)) =
    INR [(30, "unsupported type conversion")] ∧
  elab_expr ^fixed_ctx 10
    ^(convert_to “"ufixed64x10"” “"t_ufixed64x10"”
        “SrcIdentifier ^(at 32) "u" 2 "t_uint64"”) =
    INR [(30, "unsupported type conversion")] ∧
  elab_expr ^fixed_ctx 10
    ^(convert_to “"ufixed64x10"” “"t_ufixed64x10"” (one_at 32)) =
    INR [(30, "unsupported type conversion")]
Proof
  EVAL_TAC
QED

Theorem fixed_point_reads_and_local_writes_admitted:
  ISL (elab_expr ^fixed_ctx 10 ^(fixed_id 32 "x" 5)) ∧
  ISL (elab_expr ^fixed_ctx 10
         (SrcAssignment ^(at 30) NONE ^(fixed_id 31 "p" 1) ^(fixed_id 32 "x" 5)
            "t_ufixed64x10")) ∧
  ISL (elab_expr ^fixed_ctx 10
         (SrcUnaryOperation ^(at 30) SrcDelete T ^(fixed_id 31 "p" 1) "t_tuple$__$"))
Proof
  EVAL_TAC
QED

Theorem fixed_point_stores_refused:
  ^(reports “elab_expr ^fixed_ctx 10
               (SrcAssignment ^(at 30) NONE ^(fixed_id 31 "x" 5) ^(fixed_id 32 "p" 1)
                  "t_ufixed64x10")”
     [“(32, "store of a fixed-point value")”]) ∧
  ^(reports “elab_expr ^fixed_ctx 10
               (SrcAssignment ^(at 30) NONE
                  (SrcTupleExpression ^(at 31) [SOME ^(fixed_id 32 "x" 5); SOME ^(fixed_id 33 "p" 1)]
                     "t_tuple$_t_ufixed64x10_$_t_ufixed64x10_$")
                  (SrcTupleExpression ^(at 34) [SOME ^(fixed_id 35 "p" 1); SOME ^(fixed_id 36 "x" 5)]
                     "t_tuple$_t_ufixed64x10_$_t_ufixed64x10_$")
                  "t_tuple$__$")”
     [“(31, "store of a fixed-point value")”]) ∧
  ^(reports “elab_expr ^fixed_ctx 10
               (SrcUnaryOperation ^(at 30) SrcDelete T ^(fixed_id 31 "x" 5) "t_tuple$__$")”
     [“(30, "store of a fixed-point value")”]) ∧
  ^(reports “elab_expr ^fixed_ctx 10
               (SrcFunctionCall ^(at 30) F
                  (SrcArrayMember ^(at 31) "pop"
                     (SrcIdentifier ^(at 35) "a" 6 "t_array$_t_ufixed64x10_$dyn_storage")
                     "t_function") [] [] "t_tuple$__$")”
     [“(30, "store of a fixed-point value")”])
Proof
  EVAL_TAC
QED

Theorem fixed_point_mapping_key_index_refused:
  ^(reports “elab_expr ^fixed_ctx 10
               (SrcIndexAccess ^(at 30)
                  (SrcIdentifier ^(at 31) "m" 7 "t_mapping$_t_ufixed128x18_$_t_uint256_$")
                  (SrcIdentifier ^(at 32) "k" 3 "t_ufixed128x18") "t_uint256")”
     [“(30, "index by a fixed-point key")”])
Proof
  EVAL_TAC
QED

Theorem shape_and_conversion_blockers:
  elab_expr (^ctx0 with structs := [<| struct_info := ^(at 40);
      struct_scope := 0; struct_members := [^supported_y]; struct_layout := NONE |>]) 10
    (SrcStructConstructor ^(at 30) 40 [^(string_at 32)] [] "t_bool") =
    INR [(30, "unsupported struct constructor"); (32, "string literal conversion")] ∧
  elab_expr ^ctx0 10
    (SrcInlineArray ^(at 30) [^(string_at 32)] "t_array$_t_uint256_$2_memory_ptr") =
    INR [(30, "unsupported inline array"); (32, "string literal conversion")] ∧
  elab_stmt (^ctx0 with <| returns := [(1, UintT 256)]; returns_id := 3 |>) 10
    (SrcReturn ^(at 30) 999 (SOME ^(string_at 32))) =
    INR [(30, "return of another function"); (32, "string literal conversion")]
Proof
  REPEAT CONJ_TAC >> EVAL_TAC
QED

(* A signed fixed-point value packed beside another keeps its bits as stored,
 * with no sign extension, and a write replaces only its bytes. *)
Theorem fixed_point_storage_keeps_bits:
  read_storage_word env (n2w (0xFF * 2 ** 64 + 5)) 8 (FixedPointT T 8 0) =
    SOME (IntegerValue 255) ∧
  write_storage_word env (n2w 5) 8 (FixedPointT T 8 0) (IntegerValue 255) =
    SOME (n2w (0xFF * 2 ** 64 + 5))
Proof
  EVAL_TAC
QED

(* Operators on a fixed-point value, a literal for one, its ABI encoding and
 * a memory array of them fail at their node. *)
Theorem fixed_point_uses_refused:
  ^(reports “elab_expr ^fixed_ctx 10
               (SrcBinaryOperation ^(at 30) SrcAdd ^(fixed_id 31 "p" 1) ^(fixed_id 32 "p" 1)
                  "t_ufixed64x10" "t_ufixed64x10")”
     [“(30, "unsupported operator type")”]) ∧
  ^(reports “elab_expr ^fixed_ctx 10
               (SrcBinaryOperation ^(at 30) SrcEq ^(fixed_id 31 "p" 1) ^(fixed_id 32 "x" 5)
                  "t_ufixed64x10" "t_bool")”
     [“(30, "unsupported binary operator")”]) ∧
  ^(reports “elab_expr ^fixed_ctx 10
               (SrcUnaryOperation ^(at 30) SrcNegate T ^(fixed_id 31 "p" 1) "t_ufixed64x10")”
     [“(30, "unsupported operator type")”]) ∧
  ^(reports “elab_expr ^fixed_ctx 10
               (SrcUnaryOperation ^(at 30) SrcIncrement T ^(fixed_id 31 "p" 1) "t_ufixed64x10")”
     [“(30, "unsupported operator type")”]) ∧
  ^(reports “elab_expr ^fixed_ctx 10
               (SrcAssignment ^(at 30) (SOME SrcAdd) ^(fixed_id 31 "p" 1) ^(fixed_id 32 "p" 1)
                  "t_ufixed64x10")”
     [“(30, "unsupported operator type")”]) ∧
  ^(reports “elab_expr ^fixed_ctx 10
               (SrcAssignment ^(at 30) NONE ^(fixed_id 31 "p" 1) ^(one_at 32) "t_ufixed64x10")”
     [“(32, "number literal conversion")”]) ∧
  ^(reports “elab_expr ^fixed_ctx 10
               (SrcAbiEncode ^(at 30) ^(at 31) AbiPlain [^(fixed_id 32 "p" 1)]
                  "t_bytes_memory_ptr")”
     [“(32, "abi encoding of this type")”]) ∧
  ^(reports “elab_expr ^fixed_ctx 10
               (SrcNew ^(at 30)
                  (SrcDynamicArrayTypeName ^(at 31) (SrcElementaryTypeName ^(at 32) "ufixed64x10" NONE))
                  ^(one_at 33) "t_array$_t_ufixed64x10_$dyn_memory_ptr")”
     [“(30, "unsupported new expression")”])
Proof
  EVAL_TAC
QED

val assembly_guard_ctx =
  “^ctx0 with <| variables := [(1, LocatedT MemoryLoc (UintT 256));
                               (2, LocatedT CalldataLoc BytesT);
                               (3, FunctionT ExternalFn PureMut [] []);
                               (4, LocatedT CalldataLoc (ArrayT (UintT 256) (SOME 1)))];
                 constants := [(5, LiveConstant StringT 6);
                                (7, RefusedConstant [(8, "refused initializer")])] |>”;

Theorem invalid_assembly_references_refused:
  EVERY (λr. elab_assembly_reference ^assembly_guard_ctx 10 40 r =
             INR [(40, "assembly reference of this type")])
    [SrcAssemblyValue 1; SrcAssemblyValue 2; SrcAssemblyValue 3; SrcAssemblyValue 5] ∧
  EVERY (λr. elab_assembly_reference ^assembly_guard_ctx 10 40 r =
             INR [(40, "unsupported assembly reference")])
    [SrcAssemblyValue 6; SrcAssemblySlot 2; SrcAssemblyOffset 4; SrcAssemblyLength 4] ∧
  elab_assembly_reference ^assembly_guard_ctx 10 40 (SrcAssemblyValue 7) =
    INR [(8, "refused initializer")]
Proof
  EVAL_TAC
QED

(* No operator has a fixed-point signature. The ABI and memory object rules
 * exclude fixed-point leaves, and public getters reject them as keys or results. *)
Theorem fixed_point_operations_refused:
  (∀op. scalar_operator_signature op ^ufixed = NONE) ∧
  ¬abi_scalar_type ^ufixed ∧
  ¬memory_type_ok env n seen ^ufixed ∧
  getter_shape [] ^ufixed = NONE ∧
  getter_shape [] (MappingT ^ufixed (UintT 256)) = NONE ∧
  getter_shape [] (MappingT (UintT 256) ^ufixed) = NONE
Proof
  conj_tac >- (Cases >> simp[solidityCoreWfTheory.scalar_operator_signature_def]) >>
  EVAL_TAC
QED

Theorem getter_refusals_collect:
  elab_getters [] [] [(1, ^ufixed); (2, UintT 256);
                      (3, MappingT ^ufixed (UintT 256))] [] 10 [1; 2; 3; 4] =
    INR [(1, "unsupported getter"); (3, "unsupported getter"); (4, "unsupported getter")] ∧
  ISL (elab_getters [] [] [(2, UintT 256)] [] 10 [2])
Proof
  EVAL_TAC
QED
