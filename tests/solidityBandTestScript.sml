(* The reserved band [base, base + reserve) below the heap: a run that reads
 * or writes it is unsupported on each path that can end the frame.
 * With reserve 0, only the memory bound applies. *)
Theory solidityBandTest
Ancestors
  solidityEvaluatorTest
Libs
  cv_transLib wordsLib intLib

Overload band_failure = “InvalidCompletion "unsupported: reserved or out-of-range memory"”

Definition banded_def:
  banded base reserve (st : source_state) =
    st with band := <| base := base; reserve := reserve; violated := F |>
End

val () = cv_auto_trans banded_def;

Definition touch_flags_def:
  touch_flags =
    MAP (λ(a, n, reserve). (memory_touch a n (banded 0x80 reserve initial_state)).band.violated)
      [(0x9F, 1, 0x20); (0xA0, 32, 0x20); (0x60, 32, 0x20); (0x60, 33, 0x20);
       (0x80, 0, 0x20); (0x80, 32, 0); (2 ** 256 + 0x80, 1, 0x20)]
End

val () = cv_auto_trans touch_flags_def;

Theorem memory_touch_flags_band:
  touch_flags = [T; F; F; T; F; F; T]
Proof
  CONV_TAC cv_eval
QED

(* The band's word at 0x80 holds 2, out of range for the enum and the
 * index. A static array's index check reads no memory. *)
Definition read_then_panic_def:
  read_then_panic reserve =
    let st = banded 0x80 reserve (memory_store 0x80 2 initial_state) in
    (read_result (read_memory_word static_copy_env (EnumT (AstId 500)) 0x80 st),
     memory_array_element (ArrayT u256 NONE) 0x80 2 st,
     memory_array_element (ArrayT u256 (SOME 1)) 0x80 1 st,
     memory_byte_element 0x80 2 st)
End

val () = cv_auto_trans read_then_panic_def;

Theorem read_then_panic_band:
  read_then_panic 0x20 =
    (INR band_failure, INR band_failure, INR (PanicCompletion 50), INR band_failure) ∧
  read_then_panic 0 =
    (INR (PanicCompletion 33), INR (PanicCompletion 50), INR (PanicCompletion 50),
     INR (PanicCompletion 50))
Proof
  CONV_TAC cv_eval
QED

(* The band is the first object's place at the free memory pointer,
 * 2^64 - 64, so the allocation after the first write passes 2^64. *)
Definition error_data_def:
  error_data =
    [0x08w; 0xc3w; 0x79w; 0xa0w] ++ num_to_bytes 32 32 ++ num_to_bytes 32 32 ++
    REPLICATE 32 0x41w
End

Definition write_then_panic_def:
  write_then_panic reserve =
    let p = 2 ** 64 - 64;
        st = banded p reserve (memory_store 64 p initial_state);
        empty = [ScalarValue (BytesValue []); ScalarValue (BytesValue [])] in
    (zero_words static_copy_env 1 [u256; ArrayT u256 (SOME 2)] p st,
     zero_elements static_copy_env 1 (ArrayT u256 (SOME 1)) p 2 st,
     materialize_words static_copy_env [BytesT; BytesT] empty 0x80 st,
     materialize_arguments static_copy_env
       [LocatedT MemoryLoc BytesT; LocatedT MemoryLoc BytesT] empty st,
     try_decode_error ErrorCatch F error_data st,
     (allocate_encoding (AstId 9) (SingleType (LocatedT MemoryLoc BytesT)) []
        (REPLICATE 64 0w) [] st st []).completion)
End

val () = cv_auto_trans error_data_def;
val () = cv_auto_trans write_then_panic_def;

Theorem write_then_panic_band:
  write_then_panic 0x20 =
    (INR band_failure, INR band_failure, INR band_failure, INR band_failure,
     INR band_failure, band_failure) ∧
  write_then_panic 0 =
    (INR (PanicCompletion 65), INR (PanicCompletion 65), INR band_failure,
     INR band_failure, INR band_failure, band_failure)
Proof
  CONV_TAC cv_eval
QED

(* With the band at [0x80, 0xa0), decoders allocating a uint256[] and a
 * bytes at 0x80, and at the heap start 0xa0. *)
Definition decoder_allocations_def:
  decoder_allocations free =
    let band = <| base := 0x80; reserve := 0x20; violated := F |> in
    (decode_arguments static_copy_env [LocatedT MemoryLoc (ArrayT u256 NONE)]
       (num_to_bytes 32 32 ++ num_to_bytes 32 1 ++ num_to_bytes 32 5) 0 free band,
     copy_calldata_array static_copy_env [0x41w] BytesT 0 1 free band)
End

val () = cv_auto_trans decoder_allocations_def;

Theorem decoder_allocations_band:
  decoder_allocations 0x80 = (INR band_failure, INR band_failure) ∧
  decoder_allocations 0xa0 =
    (INL [TupleValue [ScalarValue (IntegerValue 5)]],
     INL (ScalarValue (BytesValue [0x41w])))
Proof
  CONV_TAC cv_eval
QED

(* Decoding a bytes at 0x60, below the band, zeroes the word past its data,
 * [0x80, 0xa0), as the compiler's copy does, before the next argument, a
 * bool holding 2, reverts. *)
Definition decoder_cleanup_def:
  decoder_cleanup reserve =
    let band = <| base := 0x80; reserve := reserve; violated := F |> in
    (decode_arguments static_copy_env [LocatedT MemoryLoc BytesT; BoolT]
       (num_to_bytes 32 64 ++ num_to_bytes 32 2 ++ num_to_bytes 32 0) 0 0x60 band,
     copy_calldata_array static_copy_env [] BytesT 0 0 0x60 band)
End

val () = cv_auto_trans decoder_cleanup_def;

Theorem decoder_cleanup_band:
  decoder_cleanup 0x20 = (INR band_failure, INR band_failure) ∧
  decoder_cleanup 0 = (INR (RevertCompletion []), INL (ScalarValue (BytesValue [])))
Proof
  CONV_TAC cv_eval
QED

(* abi.decode of memory bytes at 0x60 whose payload, a bool word holding 2,
 * lies in the band, so the decoder reverts after reading it. *)
Definition decode_band_read_def:
  decode_band_read reserve =
    let st = banded 0x80 reserve
          (memory_store 0x80 2 (memory_store 0x60 32 (memory_store 64 0x100
             (initial_state with
                scopes := [FEMPTY
                  |+ (1, <| binding_type := SingleType (LocatedT MemoryLoc BytesT);
                            binding_value :=
                              ReferenceValue (MemoryReference 0x60 BytesT) |>)])))) in
    (simple_stmt 10 static_copy_env
       (DefineStmt (AstId 3) (ProductType [SingleType BoolT])
          (AbiDecodeOperation [BoolT] (BoundAtom (AstId 1))))
       st []).completion
End

val () = cv_auto_trans decode_band_read_def;

Theorem decode_band_read_band:
  decode_band_read 0x20 = band_failure ∧
  decode_band_read 0 = RevertCompletion []
Proof
  CONV_TAC cv_eval
QED

(* f(uint256[] memory) at selector 01020304, a constructor taking a
 * uint256, and a block writing the band before a loop that never ends. *)
Definition band_program_def:
  band_program = <|
    unsupported_procedures := [];
    procedures := [
      <| procedure_id := AstId 600;
         parameters := [(AstId 601, LocatedT MemoryLoc (ArrayT u256 NONE))];
         return_bindings := []; body := [] |>;
      <| procedure_id := AstId 610; parameters := [(AstId 611, u256)];
         return_bindings := []; body := [] |>;
      <| procedure_id := AstId 620; parameters := []; return_bindings := [];
         body := [AssemblyStmt [ymstore (ylit 0x80w) (ylit 1w)] [];
                  WhileStmt [] (ConstantAtom (BoolValue T)) []] |>];
    struct_layouts := [];
    function_ids := [];
    creation_function_ids := [];
    type_declarations := [];
    state_variables := [];
    immutables := [];
    entry_procedure := AstId 600;
    external_functions := [<|
      selector := [0x01w; 0x02w; 0x03w; 0x04w];
      external_procedure := AstId 600;
      payable := T; delegate_only := F |>];
    receive_procedure := NONE;
    fallback_procedure := NONE;
    creation_procedure := SOME (AstId 610, T) |>
End

val () = cv_auto_trans band_program_def;

(* Inline assembly writing or reading the band, then ending the frame:
 * invalid(), revert, return, and a normal exit. *)
Definition assembly_band_runs_def:
  assembly_band_runs r =
    MAP (λcode. run_entry 20 (asm_env code) (asm_proc code)
                  [ScalarValue (IntegerValue 7)] initial_state.frame
                  initial_state.world (SOME FEMPTY) (runtime_band r) NONE CallEntry)
      [[ymstore (ylit 0x80w) (ylit 1w); YulExprStmt (YulBuiltin YInvalid [])];
       [ymstore (ylit 0x80w) (ylit 1w);
        YulExprStmt (YulBuiltin YRevert [ylit 0w; ylit 0w])];
       [ymstore (ylit 0x80w) (ylit 1w);
        YulExprStmt (YulBuiltin YReturn [ylit 0w; ylit 0w])];
       [YulAssign ["x"] (YulBuiltin YMLoad [ylit 0x80w])]]
End

(* Running out of fuel stays out of fuel after a band write. *)
Definition spin_band_run_def:
  spin_band_run =
    let env = core_program_environment band_program in
    case lookup_procedure env (AstId 620) of
      SOME p =>
        SOME (run_entry 20 env p [] initial_state.frame initial_state.world
                (SOME FEMPTY) (runtime_band 0x20) NONE CallEntry)
    | NONE => NONE
End

val () = cv_auto_trans assembly_band_runs_def;
val () = cv_auto_trans spin_band_run_def;

Theorem assembly_band_runs_band:
  assembly_band_runs 0x20 = REPLICATE 4 (ContractInvalid "unsupported: reserved or out-of-range memory") ∧
  assembly_band_runs 0 =
    [ContractAborted initial_state.world;
     ContractReverted [] initial_state.world;
     ContractReturned [] (settle_source_world initial_state.world);
     ContractReturned (REPLICATE 32 0w) (settle_source_world initial_state.world)] ∧
  spin_band_run = SOME ContractOutOfFuel
Proof
  CONV_TAC cv_eval
QED

(* A constructor's assembly sets the destination of the implicit code copy. *)
Definition deploy_code_band_def:
  deploy_code_band r word =
    deploy_contract 50
      (band_program with procedures :=
         MAP (λp. if p.procedure_id = AstId 610 then
                    p with body := [AssemblyStmt [ymstore (ylit 0x40w) (ylit word)] []]
                  else p) band_program.procedures)
      r (initial_state.frame with call_data := num_to_bytes 32 7) initial_state.world
End

val () = cv_auto_trans deploy_code_band_def;

Theorem deploy_code_band_band:
  deploy_code_band 0x20 0x80w = ContractInvalid "unsupported: reserved or out-of-range memory" ∧
  deploy_code_band 0 0x80w = ContractCreated FEMPTY (settle_source_world initial_state.world) ∧
  deploy_code_band 0 (n2w (2 ** 64 - max_code_size)) =
    ContractInvalid "unsupported: reserved or out-of-range memory" ∧
  deploy_code_band 0 (n2w (2 ** 64 - max_code_size - 1)) =
    ContractCreated FEMPTY (settle_source_world initial_state.world)
Proof
  CONV_TAC cv_eval
QED

(* The array length word makes the decoder's allocation end at 2^64 when the
 * heap starts at 0xa0 and 32 bytes short of it at 0x80: with r = 0x20 the
 * decoder panics with 0x41, with r = 0 its data span check reverts empty. *)
Definition long_array_call_def:
  long_array_call r =
    call_contract 50 band_program r FEMPTY
      (initial_state.frame with call_data :=
         [0x01w; 0x02w; 0x03w; 0x04w] ++ num_to_bytes 32 32 ++
         num_to_bytes 32 (2 ** 59 - 6))
      initial_state.world
End

val () = cv_auto_trans long_array_call_def;

Theorem long_array_call_heap_start:
  long_array_call 0x20 = ContractReverted (panic_data 65) initial_state.world ∧
  long_array_call 0 = ContractReverted [] initial_state.world
Proof
  CONV_TAC cv_eval
QED

(* A creation with no immutables and r = 0x20 copies its argument to 0xa0,
 * past the band, and starts the free memory pointer past the copy. *)
Definition creation_memory_def:
  creation_memory =
    case SND (deploy_contract_frame 50 band_program 0x20
                (initial_state.frame with call_data := num_to_bytes 32 7)
                initial_state.world []) of
      SOME image => SOME (TAKE 32 (DROP 0x40 image), TAKE 32 (DROP 0xa0 image))
    | NONE => NONE
End

val () = cv_auto_trans creation_memory_def;

Theorem creation_memory_heap_start:
  creation_memory = SOME (num_to_bytes 32 0xc0, num_to_bytes 32 7)
Proof
  CONV_TAC cv_eval
QED
