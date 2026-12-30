Theory solidityCoreFlowTest
Ancestors
  solidityCoreFlow solidityElaborate
Libs
  solidityPrepareLib cv_transLib wordsLib

fun holbuild_extra_deps (_ : string list) = ()
val () = holbuild_extra_deps [
  "../profiles/ce47f2c8e97779e7df8b844648d3c14f6e4af292/unoptimized.json",
  "../testdata/differential/expected/try_success.json",
  "../testdata/differential/expected/library_storage_returns.json",
  "../testdata/differential/expected/reference_forms.json",
  "../testdata/differential/expected/inline_arrays.json",
  "../testdata/differential/expected/immutables_creation.json"
];

fun prepare fixture contract =
  let
    val directory = "testdata/differential/"
    val artifact = solidityPrepareLib.read_artifact_for_pin
      {root = "..", path = "../" ^ directory ^ "expected/" ^ fixture ^ ".json",
       pin = "ce47f2c8e97779e7df8b844648d3c14f6e4af292"}
    val template = solidityPrepareLib.prepare_contract_template
      artifact (directory ^ fixture ^ ".sol") (SOME contract)
    val addresses = case solidityPrepareLib.link_keys template of
        [] => []
      | [key] => [(key, “0x3000w : address”)]
      | _ => raise Fail "unexpected libraries"
  in
    solidityPrepareLib.prepare_bound template addresses
  end;

fun program (prepared : solidityPrepareLib.prepared) = lhs (concl (#program_def prepared));

fun named_entry (prepared : solidityPrepareLib.prepared) name =
  case List.find (fn f => #name f = name) (#functions prepared) of
    SOME {id, reason = NONE, ...} =>
      let val id_tm = numSyntax.term_of_int id in “SOME (AstId ^id_tm)” end
  | _ => raise Fail ("entry has no admitted procedure: " ^ name);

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
