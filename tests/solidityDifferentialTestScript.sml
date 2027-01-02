(* The comparison itself: deliberately altered expectations and a mismatching
 * fixture are detected, and diagnostics are never agreement. The corpus
 * witnesses are in the per-suite solidityDifferentialCorpus theories.
 *)
Theory solidityDifferentialTest
Ancestors
  solidityDifferential solidityBytecode
  solidityDifferentialCorpus_pure_core solidityDifferentialCorpus_storage
  solidityDifferentialCorpus_mappings solidityDifferentialCorpus_token
  solidityDifferentialCorpus_transient_values solidityDifferentialCorpus_gas_invalid
  solidityDifferentialCorpus_library_target solidityDifferentialCorpus_assembly_delegate
  solidityDifferentialCorpus_assembly_calls solidityDifferentialCorpus_assembly_constants
  externalCall
Libs
  solidityImportLib solidityDifferentialLib solidityBytecodeLib cv_transLib wordsLib intLib

(* Read by holbuild's dependency scanner, which stages the fixture. *)
fun holbuild_extra_deps (_ : string list) = ()
val () = holbuild_extra_deps [
  "../testdata/differential/profile-specific/assembly_msize.sol",
  "../testdata/differential/profile-specific/assembly_msize.json",
  "../testdata/differential/profile-specific/assembly_msize_expected.json",
  "../testdata/differential/profile-specific/solc09.json",
  "../testdata/differential/profile-specific/solc09_declarations_expected.json",
  "../testdata/differential/profile-specific/solc09_stack_depth_expected.json",
  "../profiles/e1c1dafd1e6d72a1381810a75912492fea602ea1/unoptimized.json",
  "../profiles/e1c1dafd1e6d72a1381810a75912492fea602ea1/optimized.json",
  "../testdata/differential/expected/mutant.json",
  "../testdata/differential/negative/bridge.json",
  "../testdata/differential/negative/memory_size.json",
  "../testdata/differential/expected/memory_images.json",
  "../testdata/differential/expected/library_target.json",
  "../testdata/differential/expected/storage.json",
  "../testdata/differential/storage.sol", "../SOLIDITY_PIN",
  "../testdata/differential/expected/gas_invalid.json",
  "../testdata/differential/gas_invalid.sol",
  "../profiles/ce47f2c8e97779e7df8b844648d3c14f6e4af292/unoptimized.json"]

(* Solc rejects msize when the Yul optimizer is enabled. *)
val () = solidityDifferentialLib.run_corpus_for_pin
  {root = "..", corpus = "testdata/differential/profile-specific/assembly_msize.json",
   pin = "ce47f2c8e97779e7df8b844648d3c14f6e4af292"}

val () = solidityDifferentialLib.run_corpus
  {root = "..", corpus = "testdata/differential/profile-specific/solc09.json"}

(* testdata/differential/mutant.sol: PureCore.add, but wrapping. *)
Definition mutant_code_def:
  mutant_code = REVERSE $ hex_to_rev_bytes [] $
    ^(stringSyntax.fromMLstring
        (artifact_deployed_bytecode
           "../testdata/differential/expected/mutant.json"
           "testdata/differential/mutant.sol" "Mutant"))
End

val () = cv_trans_deep_embedding EVAL mutant_code_def;

(* testdata/differential/mutant.sol: Token.mint, logging a different Transfer. *)
Definition log_mutant_code_def:
  log_mutant_code = REVERSE $ hex_to_rev_bytes [] $
    ^(stringSyntax.fromMLstring
        (artifact_deployed_bytecode
           "../testdata/differential/expected/mutant.json"
           "testdata/differential/mutant.sol" "LogMutant"))
End

val () = cv_trans_deep_embedding EVAL log_mutant_code_def;

(* A call of a named function from the default sender, without value, that
 * logs nothing. *)
Definition named_call_def:
  named_call name args storage expect final =
    <| case_sender := 0x2000w; case_value := 0; case_input := NamedCall name args;
       case_storage := storage; case_peer_code := []; case_peer_storage := []; case_libraries := [];
       case_expect := expect; case_final := final; case_gas := []; case_logs := [];
       case_immutables := []; case_immutable_refs := []; case_memory_size := NONE;
       case_memory_image := F |>
End

val () = cv_auto_trans named_call_def;

(* Evaluates the one call of the named function, so that the bytecode run,
 * the evaluator run and the comparison are separate proof steps.
 *)
fun cv_eval_call name =
  ONCE_DEPTH_CONV (fn t =>
    let val (f, _) = strip_comb t in
      if is_const f andalso fst (dest_const f) = name then cv_eval t
      else NO_CONV t
    end)

val library_target_address = “address_for_create (0x2000w : address) 0”;

val library_target_installed =
  let
    val artifact = solidityBytecodeLib.read_bytecode_artifact
      "../testdata/differential/expected/library_target.json"
  in
    solidityBytecodeLib.deployed_code_constant "installed_library_target_code" []
      artifact "testdata/differential/library_target.sol" "LibraryTarget"
      library_target_address
  end;

Theorem library_creation_installs_runtime:
  case run_transaction (Collect empty_domain) F differential_chain_id
         (test_block_hashes differential_block.number) differential_block
         (differential_accounts [] [] 0x2000w)
         (differential_tx 0x2000w 0 corpus_library_target_initcode with to := NONE) of
    SOME (receipt, accounts) =>
      receipt.result = NONE ∧
      (lookup_account ^library_target_address accounts).code = ^library_target_installed
  | NONE => F
Proof
  CONV_TAC cv_eval
QED

Theorem altered_expectation_detected:
  differential_verdict corpus_pure_core_code corpus_pure_core_unit
    corpus_pure_core_program 1000 (named_call "add" [IntArg 2; IntArg 3] []
    (ExpectReturn [IntArg 6]) []) =
  Unexpected (returned [Uint 8] [NumV 5]) (returned [Uint 8] [NumV 6])
Proof
  simp_tac std_ss [differential_verdict_def, LET_THM] >>
  CONV_TAC (cv_eval_call "observed_slots") >>
  CONV_TAC cv_eval
QED

Theorem altered_panic_code_detected:
  differential_verdict corpus_pure_core_code corpus_pure_core_unit
    corpus_pure_core_program 1000 (named_call "add" [IntArg 200; IntArg 100] []
    (ExpectPanic 0x12) []) =
  Unexpected (Reverted (panic_data 0x11)) (Reverted (panic_data 0x12))
Proof
  simp_tac std_ss [differential_verdict_def, LET_THM] >>
  CONV_TAC (cv_eval_call "observed_slots") >>
  CONV_TAC cv_eval
QED

Theorem altered_final_storage_detected:
  differential_verdict corpus_storage_code corpus_storage_unit
    corpus_storage_program 1000 (named_call "setTotal" [IntArg 7] []
    (ExpectReturn []) [(0, 8)]) =
  StorageUnexpected [(1, 0); (2, 0); (3, 0); (0, 7)]
    [(1, 0); (2, 0); (3, 0); (0, 8)]
Proof
  simp_tac std_ss [differential_verdict_def, LET_THM] >>
  CONV_TAC (cv_eval_call "observed_slots") >>
  CONV_TAC cv_eval
QED

Theorem mismatching_fixture_detected:
  differential_verdict mutant_code corpus_pure_core_unit
    corpus_pure_core_program 1000 (named_call "add" [IntArg 200; IntArg 100] []
    (ExpectPanic 0x11) []) =
  Mismatch (returned [Uint 8] [NumV 44]) (Reverted (panic_data 0x11))
Proof
  simp_tac std_ss [differential_verdict_def, LET_THM] >>
  CONV_TAC (cv_eval_call "observed_slots") >>
  CONV_TAC cv_eval
QED

(* The mutant agrees where it behaves like the source. *)
Theorem mismatching_fixture_agrees_in_range:
  differential_agrees mutant_code corpus_pure_core_unit
    corpus_pure_core_program 1000 (named_call "add" [IntArg 2; IntArg 3] []
    (ExpectReturn [IntArg 5]) [])
Proof
  simp_tac std_ss [differential_agrees_def, differential_verdict_def, LET_THM] >>
  CONV_TAC (cv_eval_call "observed_slots") >>
  CONV_TAC cv_eval
QED

Theorem fuel_exhaustion_inconclusive:
  differential_verdict corpus_pure_core_code corpus_pure_core_unit
    corpus_pure_core_program 1 (named_call "fact" [IntArg 5] []
    (ExpectReturn [IntArg 120]) []) =
  Inconclusive (returned [Uint 256] [NumV 120]) (Diagnostic OutOfFuel)
Proof
  simp_tac std_ss [differential_verdict_def, LET_THM] >>
  CONV_TAC (cv_eval_call "observed_slots") >>
  CONV_TAC cv_eval
QED

(* Equal diagnostics on both sides are still not agreement. *)
Theorem unknown_function_inconclusive:
  differential_verdict corpus_pure_core_code corpus_pure_core_unit
    corpus_pure_core_program 1000 (named_call "missing" [] [] (ExpectReturn []) []) =
  Inconclusive (Diagnostic UnknownFunction) (Diagnostic UnknownFunction)
Proof
  simp_tac std_ss [differential_verdict_def, LET_THM] >>
  CONV_TAC (cv_eval_call "observed_slots") >>
  CONV_TAC cv_eval
QED

Theorem argument_out_of_range_inconclusive:
  differential_verdict corpus_pure_core_code corpus_pure_core_unit
    corpus_pure_core_program 1000 (named_call "add" [IntArg 256; IntArg 0] []
    (ExpectReturn [IntArg 0]) []) =
  Inconclusive (Diagnostic UnencodableArguments)
    (Diagnostic UnencodableArguments)
Proof
  simp_tac std_ss [differential_verdict_def, LET_THM] >>
  CONV_TAC (cv_eval_call "observed_slots") >>
  CONV_TAC cv_eval
QED

(* The source-only mutant writes an unlisted mapping key. Both runs return zero
 * and agree on every old observed slot; their complete storage differs.
 *)
val unlisted_write = rhs (concl (EVAL
  “corpus_mappings_program with procedures :=
    MAP (λproc. if proc.procedure_id = AstId 41 then
      proc with body :=
        [DefineStmt (AstId 900000) (ReferenceType (MappingT (UintT 256) (UintT 8)))
           (StateReferenceOperation (AstId 5));
         DefineStmt (AstId 900001) (ReferenceType (UintT 8))
           (NavigateOperation (UintT 8) (BoundAtom (AstId 900000))
             (IndexNavigation (ConstantAtom (IntegerValue 987654321))));
         CaptureValueStmt (AstId 900002) (BoundAtom (AstId 900001));
         WriteScalarStmt (AstId 900002) (UintT 8)
           (ConstantAtom (IntegerValue 17))] ++ proc.body
      else proc) corpus_mappings_program.procedures”));

Definition unlisted_write_program_def:
  unlisted_write_program = ^unlisted_write
End

val () = cv_auto_trans unlisted_write_program_def;

Theorem unlisted_write_program_wf:
  wf_core_program (core_program_environment unlisted_write_program) unlisted_write_program
Proof
  CONV_TAC cv_eval
QED

Theorem unlisted_mapping_write_escaped_slot_projection:
  evm_observation corpus_mappings_code corpus_mappings_unit
      (named_call "read" [IntArg 0] [] (ExpectReturn [IntArg 0]) [])
      (observed_slots unlisted_write_program [] []) =
  source_observation corpus_mappings_code corpus_mappings_unit
      unlisted_write_program 1000
      (named_call "read" [IntArg 0] [] (ExpectReturn [IntArg 0]) [])
      (observed_slots unlisted_write_program [] [])
Proof
  CONV_TAC (cv_eval_call "observed_slots") >>
  CONV_TAC (cv_eval_call "evm_observation") >>
  CONV_TAC (cv_eval_call "source_observation") >> REFL_TAC
QED

Theorem unlisted_mapping_write_old_comparison_agrees:
  compare_observations
    (expected_outcome corpus_mappings_unit (NamedCall "read" [IntArg 0]) (ExpectReturn [IntArg 0]), [(0,0); (1,0); (2,0); (3,0); (4,0); (5,0); (6,0)])
    (evm_observation corpus_mappings_code corpus_mappings_unit
      (named_call "read" [IntArg 0] [] (ExpectReturn [IntArg 0]) [])
      (observed_slots unlisted_write_program [] []))
    (source_observation corpus_mappings_code corpus_mappings_unit
      unlisted_write_program 1000
      (named_call "read" [IntArg 0] [] (ExpectReturn [IntArg 0]) [])
      (observed_slots unlisted_write_program [] [])) = Agree (expected_outcome corpus_mappings_unit (NamedCall "read" [IntArg 0]) (ExpectReturn [IntArg 0]))
Proof
  CONV_TAC (cv_eval_call "observed_slots") >>
  CONV_TAC (cv_eval_call "evm_observation") >>
  CONV_TAC (cv_eval_call "source_observation") >> CONV_TAC cv_eval
QED

Theorem unlisted_mapping_write_detected:
  differential_verdict corpus_mappings_code corpus_mappings_unit
    unlisted_write_program 1000 (named_call "read" [IntArg 0] []
    (ExpectReturn [IntArg 0]) []) =
  StorageMismatch [(0,0); (1,0); (2,0); (3,0); (4,0); (5,0); (6,0)]
                  [(0,0); (1,0); (2,0); (3,0); (4,0); (5,0); (6,0)]
Proof
  (* Unfolding the verdict's lets would copy each run into every comparison
   * and evaluate it once per copy; evaluating the verdict runs each once. *)
  CONV_TAC cv_eval
QED

(* Logs: a call that agrees on outcome and storage but logs differently is a
 * mismatch, and logs other than the case expects are unexpected. mint(0x3000,
 * 5) writes the supply (slot 2) and balances[0x3000] (keccak256 of the key and
 * slot 0).
 *)
Definition mint_call_def:
  mint_call logs =
    <| case_sender := 0x2000w; case_value := 0;
       case_input := NamedCall "mint" [IntArg 0x3000; IntArg 5];
       case_storage := []; case_peer_code := []; case_peer_storage := []; case_libraries := [];
       case_expect := ExpectReturn [];
       case_final :=
         [(2, 5);
          (68113724183316182233052564790125915752421945217496801851705428207216635038832,
           5)];
       case_gas := []; case_logs := logs; case_immutables := []; case_immutable_refs := [];
       case_memory_size := NONE;
       case_memory_image := F |>
End

val () = cv_auto_trans mint_call_def;

Definition is_log_mismatch_def:
  is_log_mismatch v = case v of LogMismatch _ _ => T | _ => F
End

Definition is_log_unexpected_def:
  is_log_unexpected v = case v of LogUnexpected _ _ => T | _ => F
End

val () = cv_auto_trans is_log_mismatch_def;
val () = cv_auto_trans is_log_unexpected_def;

Theorem different_logs_detected:
  is_log_mismatch (differential_verdict log_mutant_code corpus_token_unit
    corpus_token_program 1000 (mint_call []))
Proof
  simp_tac std_ss [differential_verdict_def, LET_THM] >>
  CONV_TAC (cv_eval_call "observed_slots") >>
  CONV_TAC cv_eval
QED

Theorem unexpected_logs_detected:
  is_log_unexpected (differential_verdict corpus_token_code corpus_token_unit
    corpus_token_program 1000 (mint_call []))
Proof
  simp_tac std_ss [differential_verdict_def, LET_THM] >>
  CONV_TAC (cv_eval_call "observed_slots") >>
  CONV_TAC cv_eval
QED

(* What run prints, with its result. *)
fun printed run =
  let
    val path = OS.FileSys.tmpName ()
    val output = TextIO.openOut path
    val saved = TextIO.getOutstream TextIO.stdOut
    fun restore () =
      (TextIO.flushOut TextIO.stdOut;
       TextIO.setOutstream (TextIO.stdOut, saved);
       TextIO.closeOut output)
    val () = TextIO.flushOut TextIO.stdOut
    val () = TextIO.setOutstream (TextIO.stdOut, TextIO.getOutstream output)
    val result = run ()
      handle e => (restore (); OS.FileSys.remove path; raise e)
    val () = restore ()
    val input = TextIO.openIn path
    val text = TextIO.inputAll input
    val () = TextIO.closeIn input
    val () = OS.FileSys.remove path
  in (result, text) end

(* The lines with prefix in text that contain all of fields. *)
fun reported prefix text fields = List.exists
  (fn line => String.isPrefix prefix line andalso
     List.all (fn field => String.isSubstring field line) fields)
  (String.tokens (fn c => c = #"\n") text)

val () = let
  val corpus = "testdata/differential/profile-specific/assembly_msize.json"
  val primary = "e1c1dafd1e6d72a1381810a75912492fea602ea1"
  val compatibility = "ce47f2c8e97779e7df8b844648d3c14f6e4af292"
  fun run pin yul_root = solidityDifferentialLib.run_three_way_for_pin
    {root = "..", corpus = corpus, yul_root = yul_root, pin = pin}
  val conflict = (run primary ""; false)
    handle HOL_ERR err => String.isSubstring "differs from profile" (Feedback.message_of err)
  val () = if conflict then () else raise Fail "three-way corpus pin conflict was not refused"
  val dir = "yul-stage-pin-test"
  val stage = dir ^ "/assembly_msize.ir.json"
  val () = OS.FileSys.mkDir dir
  val out = TextIO.openOut stage
  val () = TextIO.output (out,
    "{\"format\":\"solidity-hol-solc-artifact-v1\",\"compiler\":{\"pin\":\"" ^ primary ^ "\"}}")
  val () = TextIO.closeOut out
  val (rejected, report) = printed (fn () =>
    (run compatibility dir; false) handle HOL_ERR _ => true)
  val () = OS.FileSys.remove stage
  val () = OS.FileSys.rmDir dir
in
  if rejected andalso reported "yul-differential-result: " report
      ["\"suite\":\"assembly_msize\"", "\"status\":\"error\"",
       "compiler pin differs from selected profile"]
  then () else raise Fail ("three-way stage pin conflict: " ^ report)
end

(* Exercise the runner, including its reported diagnostics, rather than only
 * differential_verdict: these paths previously hid an input mismatch or
 * replaced UnknownFunction with a generic bridge error. *)
local
  val (rejected, report) = printed (fn () =>
    (solidityDifferentialLib.run_suite_file_for_pin
       {root = "..", suite_file = "testdata/differential/negative/bridge.json",
        pin = "ce47f2c8e97779e7df8b844648d3c14f6e4af292",
        fuel = 1000, bytecode_theory = "solidityBytecodeCorpus_storage"}; false)
    handle HOL_ERR _ => true)
  val reported = reported "differential-result: " report
in
  val () = if rejected andalso
      reported ["\"case\":\"set_total\"", "\"status\":\"error\"",
                "prepared EVM input differs", "transaction"] andalso
      reported ["\"case\":\"get_total_reads_storage\"",
                "\"status\":\"inconclusive\"", "UnknownFunction"]
    then () else raise Fail ("bridge regression: " ^ report)
end

(* The bytecode side proves a case's memory size: memory_forwarding's
 * forward_create agrees with its true memory size and fails as a bytecode
 * case with the same outcome but a memory size one word too large. *)
local
  val (rejected, report) = printed (fn () =>
    (solidityBytecodeLib.run_suite_file
       {root = "..", suite_file = "testdata/differential/negative/memory_size.json"}; false)
    handle solidityBytecodeLib.CorpusError _ => true)
in
  val () = if rejected andalso
      reported "differential-result: " report
        ["\"case\":\"forward_create\"", "\"side\":\"bytecode\"", "\"status\":\"agree\""] andalso
      reported "differential-result: " report
        ["\"case\":\"forward_create_wrong_size\"", "\"side\":\"bytecode\"", "\"status\":\"error\"",
         "bytecode differs from the expectation"]
    then () else raise Fail ("memory size regression: " ^ report)
end

(* The expectations replay on a call that aborts (INVALID): it fails with no
 * data, as the bytecode run does, and its storage writes are rolled back. *)
local
  val sender = "\"sender\":\"0x1212121212121212121212121212120000000012\""
  fun call index function =
    "{\"index\":" ^ Int.toString index ^ ",\"deploy\":false,\"value\":0," ^
    sender ^ ",\"calldata\":\"0x\",\"signature\":\"" ^ function ^
    "\",\"events\":[]}"
  val manifest = OS.FileSys.tmpName ()
  val out = TextIO.openOut manifest
  val () = TextIO.output (out, String.concat
    ["{\"compiler_pin\":\"ce47f2c8e97779e7df8b844648d3c14f6e4af292\",",
     "\"tests\":[{\"test\":\"bad_binding\",\"preparation_error\":\"unresolved library directive: Missing\"},",
     "{\"test\":\"abort\",",
     "\"artifact\":\"../testdata/differential/expected/gas_invalid.json\",",
     "\"source\":\"testdata/differential/gas_invalid.sol\",",
     "\"contract\":\"GasInvalid\",\"verify_bytecode\":true,\"calls\":[",
     "{\"index\":0,\"deploy\":true,\"value\":0,", sender,
     ",\"calldata\":\"0x\",\"events\":[]},",
     call 1 "abortNow()", ",", call 2 "stored()", "]}]}"])
  val () = TextIO.closeOut out
  val ((), report) = printed (fn () =>
    solidityDifferentialLib.run_expectations {root = "..", manifest = manifest})
    handle e => (OS.FileSys.remove manifest; raise e)
  val () = OS.FileSys.remove manifest
  val reported = reported "expectation-result: " report
in
  val () = if
      reported ["\"test\":\"bad_binding\"", "\"kind\":\"preparation\"",
                "\"status\":\"malformed-input\"", "unresolved library directive: Missing"] andalso
      reported ["\"index\":1,", "\"bytecode\":{\"reverted\":\"0x\"}",
                "\"status\":\"executed\"", "\"actual\":{\"reverted\":\"0x\"}"] andalso
      reported ["\"index\":2,", "\"actual\":{\"returned\":\"0x" ^
                StringCvt.padLeft #"0" 64 "" ^ "\"}"] andalso
      reported ["\"test\":\"abort\"", "\"kind\":\"complete\""]
    then () else raise Fail ("aborted call replay: " ^ report)
end

(* call_contract is a frame entry. The transaction driver supplies a fresh
 * transient map, while another call in the same transaction keeps it. *)
Definition enter_transient_guard_def:
  enter_transient_guard world =
    case input_call corpus_transient_values_unit (NamedCall "enter" []) of
      INR (data, _) => call_contract 1000 corpus_transient_values_program 0 FEMPTY
        (differential_frame 0x2000w 0 data) world
    | INL _ => ContractInvalid "test calldata"
End

val () = cv_auto_trans enter_transient_guard_def;

Theorem transient_guard_lives_for_one_transaction:
  case enter_transient_guard (differential_world empty_accounts) of
    ContractReturned data world =>
      data = num_to_bytes 32 11 ∧
      (case enter_transient_guard world of
         ContractReverted [] _ => T | _ => F) ∧
      (case enter_transient_guard (differential_world world.accounts) of
         ContractReturned next _ => next = data | _ => F)
  | _ => F
Proof
  CONV_TAC cv_eval
QED

(* Enter the same proxy in both machines with a static frame. The proxy's
 * slot 0 is 7, the implementation's is 91. read() must see the former.
 * silent(5) writes the same slot and the proxy bubbles the failed call. *)
Definition proxy_accounts_def:
  proxy_accounts total =
    case_accounts corpus_assembly_delegate_code [(0,total); (1,w2n peer_address)]
      0x2000w corpus_assembly_calls_peer_code [(0,91)] []
End

val () = cv_auto_trans proxy_accounts_def;

Definition proxy_call_matches_def:
  proxy_call_matches static data success bytes slot =
    let accounts = proxy_accounts 7 in
    let fr = differential_frame 0x2000w 0 data with static_context := static in
    let start = differential_world accounts in
    let expected = start with accounts := proxy_accounts slot in
    let source = call_contract 1000 corpus_assembly_delegate_program 0 FEMPTY fr start in
    let evm = run_external_call fr.sender_address contract_address data 0 static 10000000
                accounts accounts empty_transient_storage fr.tx_params in
    source = (if success then ContractReturned bytes expected else ContractReverted bytes expected) ∧
    case evm of
      SOME r => r.call_success = success ∧ r.call_return = bytes ∧
                r.call_accounts = expected.accounts ∧ r.call_transient = expected.transient ∧
                r.call_logs = [] ∧ r.call_to_delete = [] ∧ r.call_original = accounts
    | NONE => F
End

val () = cv_auto_trans proxy_call_matches_def;

val proxy_write = “([0x8fw; 0x5aw; 0xe8w; 0xefw] : byte list) ++ num_to_bytes 32 5”;

Theorem static_assembly_proxy_matches_bytecode:
  proxy_call_matches T [0x57w; 0xdew; 0x26w; 0xa4w] T (num_to_bytes 32 7) 7 ∧
  proxy_call_matches T ^proxy_write F [] 7 ∧
  proxy_call_matches F ^proxy_write T [] 12
Proof
  CONV_TAC cv_eval
QED

(* Check the halt itself. A failed call alone would also match a revert. *)
Theorem static_assembly_store_matches_bytecode:
  case input_call corpus_assembly_constants_unit (NamedCall "locationsInFunction" []) of
    INR (data,_) =>
      let accounts = differential_accounts corpus_assembly_constants_code [] 0x2000w in
      let fr = differential_frame 0x2000w 0 data with static_context := T in
      let w = differential_world accounts in
      let entry = external_call_state fr.sender_address contract_address data 0 T 10000000
                    accounts accounts empty_transient_storage fr.tx_params in
      call_contract 1000 corpus_assembly_constants_program 0 FEMPTY fr w = ContractAborted w ∧
      (case run_call entry of
         SOME (INR (SOME WriteInStaticContext),_) => T
       | _ => F)
  | INL _ => F
Proof
  CONV_TAC cv_eval
QED

Definition library_slot_observation_def:
  library_slot_observation bs accounts =
    (bs, storage_values (lookup_account peer_address accounts).storage [7],
         storage_values (lookup_account contract_address accounts).storage [7])
End

val () = cv_auto_trans library_slot_observation_def;

Definition delegated_library_slot_observations_def:
  delegated_library_slot_observations =
    let accounts = case_accounts corpus_library_target_code_deployed
                                 [(7,13)] 0x2000w [] [(7,1)] [] in
    let data = [0xB3w; 0x9Fw; 0x04w; 0x39w] ++
               num_to_bytes 32 7 ++ num_to_bytes 32 42 in
    let fr = differential_frame 0x2000w 0 data with self_address := peer_address in
    let source = call_contract 1000 corpus_library_target_program 0 FEMPTY fr
                               (differential_world accounts) in
    let evm = run_delegate_call peer_address fr.sender_address fr.call_value
                fr.code_address data F 10000000 accounts accounts
                empty_transient_storage fr.tx_params in
    ((case source of
        ContractReturned bs w => SOME (library_slot_observation bs w.accounts)
      | _ => NONE),
     (case evm of
        SOME r => if r.call_success
                  then SOME (library_slot_observation r.call_return r.call_accounts)
                  else NONE
      | NONE => NONE))
End

val () = cv_auto_trans delegated_library_slot_observations_def;

Theorem delegated_library_slot_entry:
  delegated_library_slot_observations =
    (SOME (num_to_bytes 32 7 ++ num_to_bytes 32 42, [(7,42)], [(7,13)]),
     SOME (num_to_bytes 32 7 ++ num_to_bytes 32 42, [(7,42)], [(7,13)]))
Proof
  CONV_TAC cv_eval
QED

val oversized_library_argument = “differential_frame 0x2000w 0
  ([0xC7w; 0x6Fw; 0x06w; 0x35w] ++ num_to_bytes 32 32 ++
   num_to_bytes 32 (2 ** 64))”;

Theorem library_dispatch_lookup_and_decode_order:
  dispatch ((core_program_environment corpus_library_target_program) with
      procedures := []) corpus_library_target_program (runtime_band 0)
      ^oversized_library_argument =
    DispatchInvalid "unknown procedure" ∧
  dispatch (core_program_environment corpus_library_target_program)
    corpus_library_target_program (runtime_band 0)
    (^oversized_library_argument with self_address := peer_address) =
    DispatchPanic 65
Proof
  CONV_TAC cv_eval
QED

(* A gas observation is independent evidence: the bytecode trace checks it,
 * and the source must consume it completely. *)
Theorem missing_gas_evidence_is_diagnostic:
  source_execution corpus_gas_invalid_code corpus_gas_invalid_unit
    corpus_gas_invalid_program 1000
    (named_call "difference" [] [] (ExpectReturn [IntArg 0]) []) =
    (Diagnostic InvalidCompletion, NONE, [])
Proof
  CONV_TAC cv_eval
QED

Theorem invented_gas_evidence_is_diagnostic:
  evm_execution corpus_gas_invalid_code corpus_gas_invalid_unit
    ((named_call "difference" [] [] (ExpectReturn [IntArg 0]) []) with
       case_gas := [1; 0]) =
    (Diagnostic InvalidGasEvidence, NONE, [])
Proof
  CONV_TAC cv_eval
QED

(* The source reads gasleft() into a local, then passes it to assembly CALL.
 * solc emits GAS; CALL, so the budget filter removes the concrete 9978304
 * reading. The empty trace assertion detects removal of that filter. *)
Definition explicit_gas_budget_case_def:
  explicit_gas_budget_case =
    (named_call "explicitBudget" [IntArg 0x5000] []
       (ExpectReturn [BoolArg T]) []) with case_gas := [9978304]
End

val () = cv_auto_trans explicit_gas_budget_case_def;

Theorem source_gas_as_call_budget_is_inconclusive:
  (case prepared_evm_input corpus_gas_invalid_code corpus_gas_invalid_unit
      explicit_gas_budget_case of
     INR input => bytecode_gas_observations input = SOME [] ∧
       FST (bytecode_execution input) = returned [Bool] [NumV 1]
   | INL _ => F) ∧
  evm_execution corpus_gas_invalid_code corpus_gas_invalid_unit
    explicit_gas_budget_case = (Diagnostic InvalidGasEvidence, NONE, []) ∧
  FST (source_execution corpus_gas_invalid_code corpus_gas_invalid_unit
    corpus_gas_invalid_program 1000 explicit_gas_budget_case) =
    returned [Bool] [NumV 1] ∧
  ¬differential_agrees corpus_gas_invalid_code corpus_gas_invalid_unit
    corpus_gas_invalid_program 1000 explicit_gas_budget_case
Proof
  CONV_TAC cv_eval
QED

Theorem budget_gas_scan_handles_push0_and_dup:
  is_call_budget_gas 16
    (FEMPTY |+ (1, Push 0 []) |+ (2, Swap 0) |+ (3, Call)) 1 0 ∧
  ¬is_call_budget_gas 16 (FEMPTY |+ (1, Dup 0) |+ (2, Call)) 1 0 ∧
  ¬is_call_budget_gas 16 (FEMPTY |+ (1, Create)) 1 0
Proof
  EVAL_TAC
QED

Theorem only_invalid_opcode_is_aborted:
  FST (bytecode_execution
    (case_accounts [0xfew] [] 0x2000w [] [] [],
     differential_tx 0x2000w 0 [], [])) = Aborted ∧
  FST (bytecode_execution
    (case_accounts [0x5fw; 0x56w] [] 0x2000w [] [] [],
     differential_tx 0x2000w 0 [], [])) = Diagnostic ExceptionalHalt
Proof
  CONV_TAC cv_eval
QED
