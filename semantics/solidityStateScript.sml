(* Source-facing state blueprint. EVM correspondence beyond this observable
 * projection is deliberately not claimed; see docs/implementation-blueprint.md.
 *)
Theory solidityState
Ancestors
  solidityCoreWf finite_map externalCall
Libs
  cv_transLib

(* original and to_delete are the transaction's EVM bookkeeping that
 * SELFDESTRUCT needs (EIP-6780): the original accounts are the world at the
 * transaction's start, with the accounts created since marked empty, and
 * to_delete lists the accounts the transaction's calls left pending deletion,
 * deleted when it settles (settle_source_world). The source never reads them;
 * it threads them through the message calls it hands to Verifereum. *)
Datatype:
  source_world = <|
    accounts : evm_accounts;
    transient : transient_storage;
    logs : event list;
    original : evm_accounts;
    to_delete : address list
  |>
End

(* Any single-typed binding may be captured and written (the checker's
 * convention), so a binding records no assignability.
 *)
Datatype:
  source_binding = <|
    binding_type : core_value_type;
    binding_value : runtime_value
  |>
End

Datatype:
  source_frame = <|
    self_address : address;
    code_address : address;
    sender_address : address;
    call_value : num;
    call_data : byte list;
    static_context : bool;
    tx_params : transaction_parameters
  |>
End

(* The reserved band [base, base + reserve) sits below the heap, which starts
 * at base + reserve. A run that reads or writes it sets violated, which stays
 * set, and is unsupported. *)
Datatype:
  source_band = <| base : num; reserve : num; violated : bool |>
End

Definition no_source_band_def:
  no_source_band = <| base := 0; reserve := 0; violated := F |>
End

(* Scopes and targets are num-keyed finite maps (keyed by the ast_id's
 * number), which cv encodes as sptrees. Memory is the frame's EVM memory, a
 * byte per address (absent bytes are zero) with its active size, as the
 * compiled code sees it: the free memory pointer is the word at 0x40, and
 * memory references are addresses in it. Scopes are innermost
 * first. The immutables are the values of the contract's immutables the
 * deployed code holds, keyed by their declarations (one not there is zero);
 * NONE during creation, where they are words in the frame's reserved memory
 * instead, as the compiled constructor keeps them. The return
 * data is the frame's return data buffer, the last message call's return or
 * revert bytes, where the source knows it: NONE after a call whose return data
 * the source computes no bytes for (the ecrecover precompile).
 *)
Datatype:
  bytecode_request
  = CallRequest external_kind address (byte list) num (num option)
  | CreateRequest (byte list) num (num option) (bytes32 option)
End

Datatype:
  source_call_observation = <|
    request : bytecode_request;
    caller : source_frame;
    caller_world : source_world;
    outcome : call_outcome
  |>
End

Datatype:
  source_state = <|
    world : source_world;
    frame : source_frame;
    immutables : (num |-> scalar) option;
    scopes : (num |-> source_binding) list;
    memory : num |-> word8;
    memory_size : num;
    targets : num |-> captured_target;
    return_data : byte list option;
    band : source_band;
    call_outcomes : call_outcome list option;
    call_trace : source_call_observation list
  |>
End

(* Execution evidence is separate from persistent world and rollback state.
 * These tags reserve query-specific observations; call/create meanings are NOT
 * settled. An authoritative gas projection must follow Vyper-HOL issue #98.
 *)
Datatype:
  gas_observation
  = GasLeftObservation num
  | CallGasObservation num
  | CreateGasObservation num
End

Datatype:
  source_result = <|
    completion : source_completion;
    state : source_state;
    unused_gas_evidence : gas_observation list
  |>
End

Definition project_evm_world_def:
  project_evm_world (es : execution_state) =
    case es.contexts of
      [] => NONE
    | (ctxt, checkpoint)::rest => SOME <|
        accounts := es.rollback.accounts;
        transient := es.rollback.tStorage;
        logs := ctxt.logs;
        original := es.originalAccounts;
        to_delete := es.rollback.toDelete
      |>
End

(* Raw results retain provisional state. Commit policy does not treat invalid
 * input/fuel exhaustion as either success or a Solidity revert.
 *)
Datatype:
  frame_observation
  = FrameSuccess (runtime_value list) source_world
  | FrameRevert (byte list) source_world
  | FrameAbort source_world
  | FrameHalt (byte list) source_world
  | FramePanic num source_world
  | FrameInvalid string
  | FrameResourceLimit
End

Definition finish_source_frame_def:
  finish_source_frame initial final completion =
    case completion of
      NormalCompletion => FrameSuccess [] final
    | ReturnCompletion values => FrameSuccess values final
    | RevertCompletion data => FrameRevert data initial
    | AbortCompletion => FrameAbort initial
    | HaltCompletion data => FrameHalt data final
    | PanicCompletion code => FramePanic code initial
    | FuelExhausted => FrameResourceLimit
    | InvalidCompletion reason => FrameInvalid reason
    | BreakCompletion => FrameInvalid "break escaped frame"
    | ContinueCompletion => FrameInvalid "continue escaped frame"
End

Theorem source_revert_restores_world:
  finish_source_frame initial final (RevertCompletion data) =
    FrameRevert data initial
Proof
  simp[finish_source_frame_def]
QED

Theorem source_exhaustion_does_not_commit:
  finish_source_frame initial final FuelExhausted = FrameResourceLimit
Proof
  simp[finish_source_frame_def]
QED

Definition source_call_world_def:
  source_call_world (w : source_world) result =
    if result.call_success then
      w with <| accounts := result.call_accounts;
                transient := result.call_transient;
                logs := w.logs ++ result.call_logs;
                original := result.call_original;
                to_delete := w.to_delete ++ result.call_to_delete |>
    else w
End

Definition source_call_admitted_def:
  source_call_admitted kind (fr : source_frame) (w : source_world) result ⇔
    ((kind = ExternalStaticCall ∨ fr.static_context) ∧ result.call_success ⇒
     result.call_accounts = w.accounts ∧
     result.call_transient = w.transient ∧
     result.call_original = w.original ∧
     result.call_logs = [] ∧ result.call_to_delete = [])
End

Definition addressed_create_request_def:
  addressed_create_request caller accounts request =
    case request of
      CreateRequest initcode _ _ (SOME salt) =>
        SOME (address_for_create2 caller salt initcode)
    | CreateRequest _ _ _ NONE =>
        let nonce = (lookup_account caller accounts).nonce in
        if nonce = 0 then NONE
        else SOME (address_for_create caller (nonce - 1))
    | _ => NONE
End

Definition source_create_address_def:
  source_create_address (site : source_call_observation) =
    addressed_create_request site.caller.self_address site.caller_world.accounts site.request
End

Definition create_result_outcome_def:
  create_result_outcome r =
    <| call_success := IS_SOME r.create_address; call_return := r.create_return;
       call_accounts := r.create_accounts; call_transient := r.create_transient;
       call_original := r.create_original; call_logs := r.create_logs;
       call_to_delete := r.create_to_delete |>
End

Definition concrete_source_call_def:
  concrete_source_call (fr : source_frame) (w : source_world) request =
    case request of
      CallRequest kind target data value (SOME limit) =>
        let static = (kind = ExternalStaticCall ∨ fr.static_context) in
        if kind = ExternalDelegateCall then
          run_delegate_call fr.self_address fr.sender_address fr.call_value
            target data static limit w.accounts w.original w.transient fr.tx_params
        else
          run_external_call fr.self_address target data value static limit
            w.accounts w.original w.transient fr.tx_params
    | CreateRequest initcode value (SOME limit) salt =>
        (case addressed_create_request fr.self_address w.accounts request of
           NONE => NONE
         | SOME addr =>
             OPTION_MAP create_result_outcome
               (run_create_frame fr.self_address addr initcode value limit
                 w.accounts w.original w.transient fr.tx_params))
    | _ => NONE
End

Definition select_source_call_def:
  select_source_call kind target data value limit (fr : source_frame) w outcomes sites =
    let request = CallRequest kind target data value (SOME limit) in
    case outcomes of
      NONE =>
        (case concrete_source_call fr w request of
           NONE => INR "call outside the model"
         | SOME r => INL (r,NONE,sites))
    | SOME [] => INR "missing call outcome"
    | SOME (r::rest) =>
        if source_call_admitted kind fr w r then
          INL (r,SOME rest,<| request := request; caller := fr;
                             caller_world := w; outcome := r |> :: sites)
        else INR "inconsistent static call outcome"
End

Definition select_source_create_def:
  select_source_create salt initcode value limit (fr : source_frame)
                       (w : source_world) outcomes sites =
    case outcomes of
      NONE =>
        (case run_create_call fr.self_address salt initcode value limit
                w.accounts w.original w.transient fr.tx_params of
           NONE => INR "creation outside the model"
         | SOME r =>
             INL (r.create_address,r.create_return,
                  w with <| accounts := r.create_accounts;
                            transient := r.create_transient;
                            logs := w.logs ++ r.create_logs;
                            original := r.create_original;
                            to_delete := w.to_delete ++ r.create_to_delete |>,
                  NONE,sites))
    | SOME tape =>
        case create_prelude fr.self_address salt initcode value w.accounts of
          NONE => INR "creation outside the model"
        | SOME (INL accounts) => INL (NONE,[],w with accounts := accounts,outcomes,sites)
        | SOME (INR (addr,accounts)) =>
            case tape of
              [] => INR "missing call outcome"
            | r::rest =>
                let w1 = w with accounts := accounts;
                    site = <| request := CreateRequest initcode value (SOME limit) salt;
                              caller := fr; caller_world := w1; outcome := r |> in
                INL (if r.call_success then SOME addr else NONE,
                     if r.call_success then [] else r.call_return,
                     source_call_world w1 r,SOME rest,site::sites)
End

Theorem source_call_failed_world:
  ¬result.call_success ⇒ source_call_world w result = w
Proof
  simp[source_call_world_def]
QED

Theorem source_call_static_world:
  source_call_admitted kind fr w result ∧
  (kind = ExternalStaticCall ∨ fr.static_context) ⇒
  source_call_world w result = w
Proof
  Cases_on ‘result.call_success’ >>
  simp[source_call_admitted_def, source_call_world_def, theorem "source_world_component_equality"] >>
  metis_tac[]
QED

val () = cv_auto_trans source_call_world_def;
val () = cv_auto_trans source_call_admitted_def;
val () = cv_auto_trans concrete_source_call_def;
val () = cv_auto_trans select_source_call_def;

val () = List.app cv_auto_trans [source_create_address_def, select_source_create_def];
