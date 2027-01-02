Theory solidityOpenLibraryTest
Ancestors solidityDifferential solidityLink solidityElaborate solidityScalar solidityEntryProps arithmetic
Libs solidityPrepareLib wordsLib cv_transLib

fun holbuild_extra_deps (_ : string list) = ()
val () = holbuild_extra_deps [
  "../profiles/ce47f2c8e97779e7df8b844648d3c14f6e4af292/unoptimized.json",
  "../profiles/ce47f2c8e97779e7df8b844648d3c14f6e4af292/optimized.json",
  "../testdata/differential/expected/open_library.json",
  "../testdata/differential/expected/open_library_chain.json"
];

val artifact = solidityPrepareLib.read_artifact_for_pin
  {root = "..", path = "../testdata/differential/expected/open_library.json",
   pin = "ce47f2c8e97779e7df8b844648d3c14f6e4af292"};
val template = solidityPrepareLib.prepare_contract_template
  artifact "testdata/differential/open_library.sol" (SOME "User");
val key = “LibraryKey "testdata/differential/open_library.sol" "Dbl"”;
val () =
  case solidityPrepareLib.link_keys template of
    [k] => if aconv key k then () else raise Fail "the selected program must bind Dbl"
  | _ => raise Fail "the selected program must bind exactly one library";
val a = “a : address”;
val linked = solidityPrepareLib.specialize template [(key, a)];

Definition open_user_program_def:
  open_user_program ^a = ^(#program linked)
End

Definition linked_where_world_def:
  linked_where_world = differential_world empty_accounts
End

Triviality address_abi_bytes:
  word_to_bytes (n2w (w2n (a : address)) : bytes32) T = num_to_bytes 32 (w2n a)
Proof
  ‘∀k n. bytes_of_num k (n MOD 256 ** k) = bytes_of_num k n’ by
    (Induct >> simp[byteTheory.bytes_of_num_def, EXP, wordsTheory.dimword_8,
                    MOD_MULT_MOD, GSYM DIV_MOD_MOD_DIV]) >>
  qpat_x_assum ‘∀k n. _’ (qspec_then ‘32’ mp_tac) >>
  simp[GSYM byteTheory.word_to_bytes_be_def, cv_stdTheory.word_to_bytes_be_eq_bytes_of_num,
       num_to_bytes_def, wordsTheory.w2n_n2w, wordsTheory.dimword_def]
QED

Theorem linked_where_returns_address:
  ∀(a : address).
    call_contract 64 (open_user_program a) 0 FEMPTY
      (differential_frame 0w 0 [0xEDw; 0x97w; 0x38w; 0xF8w])
      linked_where_world =
    ContractReturned (num_to_bytes 32 (w2n a)) linked_where_world
Proof
  rw[open_user_program_def, linked_where_world_def] >>
  PURE_REWRITE_TAC [GSYM address_abi_bytes] >> EVAL_TAC
QED

Definition linked_failed_call_def:
  linked_failed_call =
    <| call_success := F; call_return := [];
       call_accounts := empty_accounts; call_transient := linked_where_world.transient;
       call_original := empty_accounts; call_logs := []; call_to_delete := [] |>
End

val go_arguments = rhs (concl (EVAL “num_to_bytes 32 3”));

Triviality decode_go_arguments:
  decode_arguments env [UintT 256] ^go_arguments arg_base free rb =
    INL [ScalarValue (IntegerValue 3)]
Proof
  mp_tac (Q.INST [‘args’ |-> ‘[(UintT 256, NumV 3, IntegerValue 3)]’,
    ‘suffix’ |-> ‘[]’] solidityEntryPropsTheory.decode_arguments_elementary) >>
  simp[solidityABITheory.abi_type_def] >>
  computeLib.RESTR_EVAL_TAC [“decode_arguments”]
QED

Triviality encode_go_arguments:
  encoded_runtime_values env st [UintT 256] [ScalarValue (IntegerValue 3)] =
    (INL (^go_arguments, []), st)
Proof
  computeLib.RESTR_EVAL_TAC [“memory_load”] >> simp[]
QED

fun abbrev_call theory name arity variable (goal as (_, conclusion)) =
  let
    val call = prim_mk_const {Thy = theory, Name = name}
    val execution = find_term (fn tm =>
      let val (head, args) = strip_comb tm
      in head ~~ call andalso length args = arity end) conclusion
    val equation = mk_eq (mk_var (variable, type_of execution), execution)
  in Q.ABBREV_TAC ‘^equation’ goal end;

val eval_go = computeLib.compset_conv (computeLib.the_compset ())
  [computeLib.Defs [finite_mapTheory.FLOOKUP_FUNION, encode_go_arguments]];

Theorem linked_go_targets_address:
  ∀(a : address).
    MAP (λsite. case site.request of
        CallRequest kind target _ _ _ => SOME (kind, target)
      | _ => NONE)
      (SND (call_contract_with_outcomes 64 (open_user_program a) 0 FEMPTY
        (differential_frame 0w 0 ([0xB2w; 0x0Ew; 0x73w; 0x44w] ++ num_to_bytes 32 3))
        linked_where_world [] [linked_failed_call] F)) =
    [SOME (ExternalDelegateCall, a)]
Proof
  PURE_REWRITE_TAC [open_user_program_def, linked_where_world_def, linked_failed_call_def] >>
  gen_tac >>
  PURE_REWRITE_TAC [solidityEntryTheory.call_contract_with_outcomes_def, LET_THM] >>
  computeLib.RESTR_EVAL_TAC [“run_entry_frame_with_calls”, “decode_arguments”] >>
  PURE_REWRITE_TAC [decode_go_arguments] >>
  simp[] >>
  computeLib.RESTR_EVAL_TAC [“invoke_source”, “finish_source_frame”,
    “entry_output”, “memory_image”] >>
  abbrev_call "solidityEvaluator" "invoke_source" 6 "result" >>
  qpat_x_assum ‘Abbrev (result = _)’ mp_tac >>
  PURE_REWRITE_TAC [markerTheory.Abbrev_def] >>
  CONV_TAC (LAND_CONV (RAND_CONV (computeLib.RESTR_EVAL_CONV [“call_external_mode”]))) >>
  abbrev_call "solidityEvaluator" "call_external_mode" 14 "external" >>
  qpat_x_assum ‘Abbrev (external = _)’ mp_tac >>
  PURE_REWRITE_TAC [markerTheory.Abbrev_def] >>
  CONV_TAC (LAND_CONV (RAND_CONV
    (PURE_REWRITE_CONV [Once solidityEvaluatorTheory.call_external_mode_def]))) >>
  CONV_TAC (LAND_CONV (RAND_CONV (computeLib.RESTR_EVAL_CONV
    [“encoded_runtime_values”, “select_source_call”, “memory_load”,
     “call_output”, “forward_revert”, “write_call_data”]))) >>
  PURE_REWRITE_TAC [encode_go_arguments] >>
  CONV_TAC (LAND_CONV (RAND_CONV (computeLib.RESTR_EVAL_CONV
    [“select_source_call”, “call_output”, “forward_revert”, “write_call_data”]))) >>
  CONV_TAC (LAND_CONV (RAND_CONV eval_go)) >>
  disch_then SUBST1_TAC >>
  CONV_TAC (LAND_CONV (RAND_CONV EVAL)) >>
  disch_then SUBST1_TAC >>
  EVAL_TAC >> simp[]
QED

val () = let
  val artifact = solidityPrepareLib.read_artifact_for_pin
    {root = "..", path = "../testdata/differential/expected/open_library_chain.json",
     pin = "ce47f2c8e97779e7df8b844648d3c14f6e4af292"}
  val source = "testdata/differential/open_library_chain.sol"
  val template = solidityPrepareLib.prepare_contract_template artifact source (SOME "User")
  val chain = “LibraryKey ^(stringSyntax.fromMLstring source) "Chain"”
  val dbl = “LibraryKey ^(stringSyntax.fromMLstring source) "Dbl"”
  val bound = solidityPrepareLib.specialize template
    [(chain, “chain_address : address”), (dbl, “dbl_address : address”)]
  val _ = save_thm ("open_chain_program_wf", #core_wf bound)
in () end;
