Theory solidityExternalCallEval
Ancestors
  externalCall solidityEVMCallTest
Libs
  wordsLib

(* The first callee CALLs another account, whose LOG0 reaches the adapter. *)
Definition external_nested_accounts_def:
  external_nested_accounts =
    update_account 0x300w (empty_account_state with code :=
      [0x5fw; 0x5fw; 0xa0w; 0w]) $
    update_account 0x200w (empty_account_state with code :=
      [0x5fw; 0x5fw; 0x5fw; 0x5fw; 0x5fw; 0x61w; 3w; 0w;
       0x61w; 0x80w; 0w; 0xf1w; 0w]) empty_accounts
End

Theorem nested_external_call_eval:
  (case run_external_call 0x1001w 0x200w [] 0 F 100000
      external_nested_accounts external_nested_accounts empty_transient_storage
      fixture_tx_params of
     NONE => NONE
   | SOME r => SOME (r.call_success, r.call_logs)) =
    SOME (T, [<|logger := 0x300w; topics := []; data := []|>])
Proof
  EVAL_TAC
QED
