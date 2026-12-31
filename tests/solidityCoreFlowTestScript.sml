Theory solidityCoreFlowTest
Ancestors
  solidityCore solidityCoreFlow solidityCoreWf solidityDifferential solidityElaborate
  solidityEntry solidityEntrySafety solidityImmutableSafety solidityMemory
Libs
  solidityPrepareLib cv_transLib wordsLib

fun holbuild_extra_deps (_ : string list) = ()
val () = holbuild_extra_deps [
  "../profiles/ce47f2c8e97779e7df8b844648d3c14f6e4af292/unoptimized.json",
  "../testdata/differential/expected/try_success.json",
  "../testdata/differential/expected/library_storage_returns.json",
  "../testdata/differential/expected/reference_forms.json",
  "../testdata/differential/expected/inline_arrays.json",
  "../testdata/differential/expected/immutables_creation.json",
  "../testdata/differential/expected/uninitialized_storage_pointers.json",
  "../testdata/differential/expected/function_values.json",
  "../profiles/e1c1dafd1e6d72a1381810a75912492fea602ea1/unoptimized.json",
  "../testdata/core-flow/uninitialized_storage_pointers_0_9.json"
];

val differential_dir = "testdata/differential/";
val compatibility_pin = "ce47f2c8e97779e7df8b844648d3c14f6e4af292";
val primary_pin = "e1c1dafd1e6d72a1381810a75912492fea602ea1";

fun prepare_fixture pin path fixture contract =
  let
    val artifact = solidityPrepareLib.read_artifact_for_pin
      {root = "..", path = "../" ^ path, pin = pin}
    val template = solidityPrepareLib.prepare_contract_template
      artifact (differential_dir ^ fixture ^ ".sol") (SOME contract)
    val addresses = case solidityPrepareLib.link_keys template of
        [] => []
      | [key] => [(key, “0x3000w : address”)]
      | _ => raise Fail "unexpected libraries"
  in
    solidityPrepareLib.prepare_bound template addresses
  end;

fun prepare fixture =
  prepare_fixture compatibility_pin (differential_dir ^ "expected/" ^ fixture ^ ".json") fixture;

fun program (prepared : solidityPrepareLib.prepared) = lhs (concl (#program_def prepared));

fun named_entry (prepared : solidityPrepareLib.prepared) name =
  case List.find (fn f => #name f = name) (#functions prepared) of
    SOME {id, reason = NONE, ...} =>
      let val id_tm = numSyntax.term_of_int id in “SOME (AstId ^id_tm)” end
  | _ => raise Fail ("entry has no admitted procedure: " ^ name);

fun safe_named_entry prepared name =
  let
    val prog = program prepared
    val entry = named_entry prepared name
  in
    “safe_core_entry (core_program_environment ^prog) ^prog F ^entry”
  end;

val storage_pointers = prepare "uninitialized_storage_pointers" "UninitializedStoragePointers";
val sort_compat = safe_named_entry storage_pointers "sort";
val add_to_each_compat = safe_named_entry storage_pointers "addToEach";

Theorem storage_pointer_flow_on_0_8_39:
  ^sort_compat ∧ ^add_to_each_compat
Proof
  conj_tac >- CONV_TAC cv_eval >> CONV_TAC cv_eval
QED

(* The 0.9.0 artifact differs in source only by the version pragma. *)
val storage_pointers_primary =
  prepare_fixture primary_pin "testdata/core-flow/uninitialized_storage_pointers_0_9.json"
    "uninitialized_storage_pointers" "UninitializedStoragePointers";
val sort_primary = safe_named_entry storage_pointers_primary "sort";
val add_to_each_primary = safe_named_entry storage_pointers_primary "addToEach";

Theorem storage_pointer_flow_on_0_9_0:
  ^sort_primary ∧ ^add_to_each_primary
Proof
  conj_tac >- CONV_TAC cv_eval >> CONV_TAC cv_eval
QED

val function_values = prepare "function_values" "FunctionValues";
val memory_aggregates = safe_named_entry function_values "memoryAggregates";
val higher_order = safe_named_entry function_values "higherOrder";

Theorem internal_function_values_are_admitted:
  ^memory_aggregates ∧ ^higher_order
Proof
  conj_tac >- CONV_TAC cv_eval >> CONV_TAC cv_eval
QED

Theorem terminal_root_is_admitted:
  (root = NONE ∨ ∃f. root = SOME f ∧ MEM f prog.unsupported_procedures) ⇒
  safe_core_entry env prog creation root
Proof
  rw[] >> simp[safe_core_entry_def]
QED

val try_named = prepare "try_success" "TrySuccess";
val try_named_program = program try_named;
val try_named_entry = named_entry try_named "structNamed";

(* The projected struct reference is used inside the successful branch. *)
Theorem try_struct_result_is_ready_on_success:
  safe_core_entry (core_program_environment ^try_named_program)
    ^try_named_program F ^try_named_entry
Proof
  CONV_TAC cv_eval
QED

val try_storage = prepare "library_storage_returns" "LibraryStorageReturns";
val try_storage_program = program try_storage;
val try_storage_entry = named_entry try_storage "tryStorageReturn";

(* The caught storage reference may be left unused on either path. *)
Theorem ignored_try_storage_result_is_admitted:
  safe_core_entry (core_program_environment ^try_storage_program)
    ^try_storage_program F ^try_storage_entry
Proof
  CONV_TAC cv_eval
QED

val tuple_join = prepare "reference_forms" "ReferenceForms";
val tuple_join_program = program tuple_join;
val tuple_join_entry = named_entry tuple_join "pickPair";

Theorem storage_references_survive_tuple_join:
  safe_core_entry (core_program_environment ^tuple_join_program)
    ^tuple_join_program F ^tuple_join_entry
Proof
  CONV_TAC cv_eval
QED

val inline_array = prepare "inline_arrays" "InlineArrays";
val inline_array_program = program inline_array;
val inline_array_entry = named_entry inline_array "structs";

Theorem inline_array_and_struct_slots_are_initialized:
  safe_core_entry (core_program_environment ^inline_array_program)
    ^inline_array_program F ^inline_array_entry
Proof
  CONV_TAC cv_eval
QED

val constructor = prepare "immutables_creation" "ImmutableCreation";
val constructor_program = program constructor;

Theorem constructor_immutable_operations_are_admitted:
  IS_SOME (^constructor_program).creation_procedure ∧
  safe_core_entry (core_program_environment ^constructor_program)
    ^constructor_program T (OPTION_MAP FST (^constructor_program).creation_procedure)
Proof
  CONV_TAC cv_eval
QED

Definition immutable_constructor_frame_def:
  immutable_constructor_frame =
    differential_frame (n2w 0x1212) 0
      (word_to_bytes (64w : bytes32) T ++ REPLICATE 64 0w)
End

val () = cv_auto_trans immutable_constructor_frame_def;

Theorem constructor_context_has_a_successful_entry:
  wf_core_program (core_program_environment ^constructor_program) ^constructor_program ∧
  128 + 32 * LENGTH (core_program_environment ^constructor_program).immutables < 2 ** 64 ∧
  LENGTH immutable_constructor_frame.call_data < 2 ** 64 ∧
  ∃imm w. deploy_contract 1000 ^constructor_program 0 immutable_constructor_frame
    (differential_world empty_accounts) = ContractCreated imm w
Proof
  rpt conj_tac
  >- CONV_TAC cv_eval
  >- CONV_TAC cv_eval
  >- CONV_TAC cv_eval >>
  CONV_TAC (QUANT_CONV (QUANT_CONV (LAND_CONV cv_eval))) >> simp[]
QED

Definition immutable_sizes_frame_def:
  immutable_sizes_frame = differential_frame (n2w 0x1212) 0 [0xe4w; 0xdaw; 0x41w; 0xa7w]
End

val () = cv_auto_trans immutable_sizes_frame_def;
val () = cv_auto_trans call_entry_id_def;

Theorem deployed_context_has_a_successful_entry:
  wf_core_program (core_program_environment ^constructor_program) ^constructor_program ∧
  safe_core_entry (core_program_environment ^constructor_program) ^constructor_program F
    (call_entry_id ^constructor_program immutable_sizes_frame) ∧
  deployed_immutables_typed (core_program_environment ^constructor_program) FEMPTY ∧
  LENGTH immutable_sizes_frame.call_data < 2 ** 64 ∧
  ∃w. call_contract 1000 ^constructor_program 0 FEMPTY immutable_sizes_frame
    (differential_world empty_accounts) = ContractReturned (REPLICATE 64 0w) w
Proof
  rpt conj_tac
  >- CONV_TAC cv_eval
  >- CONV_TAC cv_eval
  >- (simp[deployed_immutables_typed_def, #program_def constructor,
           core_program_environment_def, alistTheory.ALOOKUP_def] >>
      rw[AllCaseEqs()] >> gvs[default_elementary_def, core_immutable_value_typed_def,
                              scalar_has_type_def, elementary_scalar_has_type_def,
                              integer_in_range_def])
  >- CONV_TAC cv_eval >>
  CONV_TAC (QUANT_CONV (LAND_CONV cv_eval)) >> simp[] >> EVAL_TAC
QED

val loop_reference_type = “LocatedT MemoryLoc (ArrayT (UintT 256) (SOME 1))”;
val ready_loop_context = “
  <| bindings := [(AstId 1, SingleType ^loop_reference_type);
                   (AstId 2, SingleType ^loop_reference_type);
                   (AstId 3, SingleType ^loop_reference_type);
                   (AstId 4, SingleType BoolT)];
     targets := []; returns := []; in_loop := F |>”;
val ready_loop_flow = “
  <| values := [(AstId 1, CoreShell (AstId 1)); (AstId 2, CoreOnSuccess (AstId 4));
                 (AstId 3, CoreReady); (AstId 4, CoreSuccessFlag (AstId 4))];
     captured := []; succeeded := [AstId 4];
     shells := [(AstId 1, <|shell_slots := CoreArraySlots 1;
                           initialized := [CoreIndex 0]|>)] |>”;
val ready_loop_stmt = “
  WhileStmt [] (BoundAtom (AstId 4))
    [CaptureBindingStmt (AstId 5) (AstId 1);
     BindReferenceStmt (AstId 5) ^loop_reference_type (BoundAtom (AstId 3));
     CaptureBindingStmt (AstId 6) (AstId 2);
     BindReferenceStmt (AstId 6) ^loop_reference_type (BoundAtom (AstId 3))]”;

Theorem initialized_references_can_be_reassigned_in_loops:
  IS_SOME (check_core_stmts (core_program_environment ^constructor_program) ^ready_loop_context
    [^ready_loop_stmt]) ∧
  IS_SOME (check_core_flow_stmt (core_program_environment ^constructor_program) F
    ^ready_loop_context ^ready_loop_flow ^ready_loop_stmt)
Proof
  conj_tac >> EVAL_TAC
QED

val terminating_if_context = “
  <| bindings := [(AstId 1, SingleType ^loop_reference_type);
                   (AstId 2, SingleType ^loop_reference_type);
                   (AstId 3, SingleType BoolT);
                   (AstId 4, SingleType (AddressT PayableAddress))];
     targets := []; returns := []; in_loop := F |>”;
val terminating_if_flow = “
  <| values := [(AstId 1, CoreUnassigned); (AstId 2, CoreReady);
                 (AstId 3, CoreReady); (AstId 4, CoreReady)];
     captured := []; succeeded := []; shells := [] |>”;
val terminating_if_stmt = “
  IfStmt (BoundAtom (AstId 3))
    [DefineStmt (AstId 5) (ProductType []) (SelfDestructOperation (BoundAtom (AstId 4)))]
    [CaptureBindingStmt (AstId 6) (AstId 1);
     BindReferenceStmt (AstId 6) ^loop_reference_type (BoundAtom (AstId 2))]”;

Theorem selfdestruct_arm_leaves_initializing_arm_as_only_successor:
  IS_SOME (check_core_stmts (core_program_environment ^constructor_program)
    ^terminating_if_context [^terminating_if_stmt]) ∧
  (case check_core_flow_stmt (core_program_environment ^constructor_program) F
     ^terminating_if_context ^terminating_if_flow ^terminating_if_stmt of
     NONE => NONE
   | SOME exits => OPTION_MAP (λflow. core_flow_atom flow (BoundAtom (AstId 1))) exits.flow_normal) =
  SOME CoreReady
Proof
  conj_tac >> EVAL_TAC
QED
