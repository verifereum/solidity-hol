(* Dispatch, call prologue and elementary ABI properties. *)
Theory solidityEntryProps
Ancestors
  solidityEntry solidityEvaluator solidityABI solidityCoreWf solidityMemory solidityScalar
  yulEvaluator vfmConstants contractABI arithmetic list byte words solidityEvaluatorProps rich_list
Libs
  wordsLib

val _ = augment_srw_ss [rewrites
  [SIMP_CONV (srw_ss()) [yul_memory_in_bounds_def] “yul_memory_in_bounds p 0”,
   EVAL “yul_memory_in_bounds 0 32”, EVAL “yul_memory_in_bounds 0 36”,
   EVAL “yul_memory_in_bounds 64 32”, EVAL “yul_memory_in_bounds 96 32”]];


Theorem dispatch_accepted_transport:
  4 ≤ LENGTH fr.call_data ∧
  lookup_external (TAKE 4 fr.call_data) prog.external_functions = SOME e ∧
  (e.payable ∨ fr.call_value = 0) ∧
  entry_context_ok e fr ∧
  lookup_procedure env e.external_procedure = SOME p ∧
  decode_arguments env (MAP (external_abi_type o SND) p.parameters)
    (DROP 4 fr.call_data) 4 (rb.base + rb.reserve) rb = INL args ⇒
  dispatch env prog rb fr = DispatchCall p args CallEntry
Proof
  rw[dispatch_def] >> fs[]
QED

(* With no receive or fallback, every accepted dispatch is an external entry. *)
Theorem selected_external_entry_transport:
  prog.receive_procedure = NONE ∧ prog.fallback_procedure = NONE ∧
  dispatch env prog rb fr = DispatchCall p args kind ⇒
  ∃entry. MEM entry prog.external_functions ∧
    lookup_procedure env entry.external_procedure = SOME p ∧
    decode_arguments env (MAP (external_abi_type o SND) p.parameters)
      (DROP 4 fr.call_data) 4 (rb.base + rb.reserve) rb =
      INL args ∧ kind = CallEntry
Proof
  ‘∀entries sel e. lookup_external sel entries = SOME e ⇒ MEM e entries’ by
    (Induct >> simp[lookup_external_def] >> rw[] >> gvs[] >> metis_tac[]) >>
  strip_tac >>
  fs[dispatch_def] >>
  gvs[AllCaseEqs()] >>
  metis_tac[]
QED

Theorem selected_external_arguments_transport:
  prog.receive_procedure = NONE ∧ prog.fallback_procedure = NONE ∧
  dispatch env prog rb fr = DispatchCall p args kind ⇒
  decode_arguments env (MAP (external_abi_type o SND) p.parameters)
    (DROP 4 fr.call_data) 4 (rb.base + rb.reserve) rb = INL args ∧ kind = CallEntry
Proof
  metis_tac[selected_external_entry_transport]
QED

Theorem call_contract_dispatch_call:
  dispatch (core_program_environment prog) prog (runtime_band r) fr =
    DispatchCall p args kind ⇒
  call_contract fuel prog r imm fr w =
  run_entry fuel (core_program_environment prog) p args fr w (SOME imm)
    (runtime_band r) NONE kind
Proof
  simp[call_contract_def, call_contract_with_gas_thm, run_entry_def]
QED

(* The frame form exposes the final memory image as well as the source result. *)
Theorem call_contract_dispatch_call_frame:
  dispatch (core_program_environment prog) prog (runtime_band r) fr =
    DispatchCall p args kind ⇒
  call_contract_frame fuel prog r imm fr w gas =
    (FST (run_entry_frame fuel (core_program_environment prog) p args fr w
      (SOME imm) (runtime_band r) NONE kind gas),
     SOME (SND (run_entry_frame fuel (core_program_environment prog) p args fr w
      (SOME imm) (runtime_band r) NONE kind gas)) )
Proof
  simp[call_contract_frame_def, pairTheory.UNCURRY]
QED

Theorem entry_output_types:
  MAP SND p.return_bindings = return_types ⇒
  entry_output env p kind st vs = entry_output_types env return_types kind st vs
Proof
  strip_tac >> simp[entry_output_def]
QED

Theorem call_contract_accepted_transport:
  4 ≤ LENGTH fr.call_data ∧
  lookup_external (TAKE 4 fr.call_data) prog.external_functions = SOME e ∧
  (e.payable ∨ fr.call_value = 0) ∧
  entry_context_ok e fr ∧
  lookup_procedure (core_program_environment prog) e.external_procedure = SOME p ∧
  decode_arguments (core_program_environment prog)
    (MAP (external_abi_type o SND) p.parameters)
    (DROP 4 fr.call_data) 4 (128 + r) (runtime_band r) = INL args ⇒
  call_contract fuel prog r imm fr w =
  run_entry fuel (core_program_environment prog) p args fr w (SOME imm)
    (runtime_band r) NONE CallEntry
Proof
  strip_tac >> irule call_contract_dispatch_call >>
  irule dispatch_accepted_transport >>
  gvs[runtime_band_def, ADD_COMM]
QED

Theorem run_entry_frame_return_settled[local]:
  FST (FST (run_entry_frame_with_calls fuel env p args fr w imm rb copy kind
                gas outcomes F)) = ContractReturned data out ⇒ out.to_delete = []
Proof
  PURE_REWRITE_TAC [run_entry_frame_with_calls_def, LET_THM] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [pairTheory.FST] >>
  qmatch_goalsub_abbrev_tac ‘finish_source_frame w r.state.world r.completion’ >>
  pop_assum kall_tac >>
  qabbrev_tac ‘fin = finish_source_frame w r.state.world r.completion’ >>
  pop_assum kall_tac >>
  qmatch_goalsub_abbrev_tac ‘contract_result_CASE raw _ _ _ _ _ _’ >>
  Cases_on ‘raw’ >> simp[CaseEq "bool"] >>
  strip_tac >>
  qpat_x_assum ‘Abbrev (ContractReturned _ _ = _)’ mp_tac >>
  simp[markerTheory.Abbrev_def, CaseEq "bool", CaseEq "frame_observation",
       CaseEq "sum", CaseEq "option", CaseEq "source_completion"] >>
  strip_tac >> gvs[settle_source_world_def]
QED

Theorem call_contract_with_outcomes_settled:
  call_contract_with_outcomes fuel prog reserve imm fr w gas outcomes F =
    (ContractReturned data out,sites) ⇒ out.to_delete = []
Proof
  simp[call_contract_with_outcomes_def] >>
  Cases_on ‘dispatch (core_program_environment prog) prog (runtime_band reserve) fr’ >>
  simp[unconsumed_call_result_def, unconsumed_gas_result_def] >>
  rpt (COND_CASES_TAC >> simp[]) >>
  metis_tac[run_entry_frame_return_settled]
QED

Theorem call_contract_with_outcomes_out_of_fuel:
  FST (call_contract_with_outcomes fuel prog reserve imm fr w gas outcomes nested) =
    ContractOutOfFuel ⇒
  call_contract_with_outcomes fuel prog reserve imm fr w gas outcomes nested =
    (ContractOutOfFuel, [])
Proof
  simp[call_contract_with_outcomes_def] >>
  Cases_on `dispatch (core_program_environment prog) prog (runtime_band reserve) fr` >>
  simp[unconsumed_call_result_def, unconsumed_gas_result_def, CaseEq "bool"]
  >- (PURE_REWRITE_TAC [run_entry_frame_with_calls_def, LET_THM] >>
      CONV_TAC (DEPTH_CONV BETA_CONV) >>
      PURE_REWRITE_TAC [pairTheory.FST, pairTheory.SND, pairTheory.PAIR_EQ] >>
      qmatch_goalsub_abbrev_tac `if result = ContractOutOfFuel then [] else REVERSE _` >>
      pop_assum kall_tac >> simp[])
QED

Theorem call_entry_frame_return:
  entry_memory NONE
    <| world := w; frame := fr; immutables := imm; scopes := [];
       memory := FEMPTY; memory_size := 0;
       targets := FEMPTY; return_data := SOME []; band := rb;
       call_outcomes := NONE; call_trace := [] |> = INL st0 ∧
  materialize_arguments env (MAP SND p.parameters) args st0 =
    INL (values, st1) ∧
  invoke_source fuel env p.procedure_id values st1 gas = r ∧
  finish_source_frame w r.state.world r.completion = FrameSuccess vs w' ∧
  r.unused_gas_evidence = [] ∧
  entry_output env p CallEntry r.state vs = (INL data, st') ∧
  ¬st'.band.violated ⇒
  run_entry_frame fuel env p args fr w imm rb NONE CallEntry gas =
    (ContractReturned data (settle_source_world w'), memory_image st')
Proof
  strip_tac >> simp[run_entry_frame_def, run_entry_frame_with_calls_def]
QED

(* A successful call-entry prologue followed by source evaluation has the
 * same result as the source completion/frame model. *)
Theorem run_entry_invoke_source:
  entry_memory NONE
    <| world := w; frame := fr; immutables := SOME imm; scopes := [];
       memory := FEMPTY; memory_size := 0;
       targets := FEMPTY; return_data := SOME []; band := rb;
       call_outcomes := NONE; call_trace := [] |> = INL st0 ∧
  materialize_arguments env (MAP SND p.parameters) args st0 =
    INL (values, st1) ∧
  invoke_source fuel env p.procedure_id values st1 [] = r ∧
  r.unused_gas_evidence = [] ∧
  (r.completion ≠ FuelExhausted ⇒ ¬r.state.band.violated) ∧
  (∀vs w'. finish_source_frame w r.state.world r.completion = FrameSuccess vs w' ⇒
           ¬(SND (entry_output env p CallEntry r.state vs)).band.violated) ⇒
  run_entry fuel env p args fr w (SOME imm) rb NONE CallEntry =
    (case finish_source_frame w r.state.world r.completion of
       FrameSuccess vs w' =>
         (case FST (entry_output env p CallEntry r.state vs) of
            INL data => ContractReturned data (settle_source_world w')
          | INR (PanicCompletion code) => ContractReverted (panic_data code) w
          | INR (RevertCompletion data) => ContractReverted data w
          | INR (InvalidCompletion reason) => ContractInvalid reason
          | INR _ => ContractInvalid "unencodable return values")
     | FrameRevert data w' => ContractReverted data w'
     | FrameAbort w' => ContractAborted w'
     | FrameHalt data w' => ContractReturned data (settle_source_world w')
     | FramePanic code w' => ContractReverted (panic_data code) w'
     | FrameInvalid reason => ContractInvalid reason
     | FrameResourceLimit => ContractOutOfFuel)
Proof
  strip_tac >>
  PURE_REWRITE_TAC [run_entry_def, run_entry_with_gas_def, run_entry_frame_def,
                    run_entry_frame_with_calls_def, LET_THM] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  simp_tac bool_ss [pairTheory.FST, optionTheory.option_CLAUSES,
                    entry_kind_distinct] >>
  gs[pairTheory.UNCURRY] >>
  Cases_on ‘r.completion’ >>
  simp_tac bool_ss [solidityStateTheory.finish_source_frame_def,
     solidityCoreTheory.source_completion_case_def,
     solidityStateTheory.frame_observation_case_def, pairTheory.FST, pairTheory.SND] >>
  fs[solidityStateTheory.finish_source_frame_def] >>
  qmatch_goalsub_abbrev_tac ‘contract_result_CASE raw _ _ _ _ _ _’ >>
  Cases_on ‘raw’ >> simp[markerTheory.Abbrev_def]
QED

Theorem call_contract_nonpayable:
  4 ≤ LENGTH fr.call_data ∧
  lookup_external (TAKE 4 fr.call_data) prog.external_functions = SOME e ∧
  ¬e.payable ∧ fr.call_value ≠ 0 ⇒
  call_contract fuel prog r imm fr w = ContractReverted [] w
Proof
  rw[call_contract_def, call_contract_with_gas_thm, dispatch_def,
     unconsumed_gas_result_def]
QED

Theorem call_contract_selector_miss:
  (4 ≤ LENGTH fr.call_data ⇒
   lookup_external (TAKE 4 fr.call_data) prog.external_functions = NONE) ∧
  prog.receive_procedure = NONE ∧ prog.fallback_procedure = NONE ⇒
  call_contract fuel prog r imm fr w = ContractReverted [] w
Proof
  rw[call_contract_def, call_contract_with_gas_thm, dispatch_def,
     unconsumed_gas_result_def] >>
  Cases_on ‘fr.call_data’ >> gvs[unconsumed_gas_result_def]
QED

Theorem call_contract_accepted_transport_decode_panic:
  4 ≤ LENGTH fr.call_data ∧
  lookup_external (TAKE 4 fr.call_data) prog.external_functions = SOME e ∧
  (e.payable ∨ fr.call_value = 0) ∧
  entry_context_ok e fr ∧
  lookup_procedure (core_program_environment prog) e.external_procedure = SOME p ∧
  decode_arguments (core_program_environment prog)
    (MAP (external_abi_type o SND) p.parameters)
    (DROP 4 fr.call_data) 4 (128 + r) (runtime_band r) = INR (PanicCompletion n) ⇒
  call_contract fuel prog r imm fr w = ContractReverted (panic_data n) w
Proof
  rw[call_contract_def, call_contract_with_gas_thm, dispatch_def,
     runtime_band_def, unconsumed_gas_result_def] >>
  gvs[runtime_band_def, ADD_COMM, unconsumed_gas_result_def]
QED

(* The call prologue writes the free-memory pointer, at the heap start,
 * before argument materialization. From empty memory its size is 96 bytes. *)
Theorem entry_memory_call:
  96 ≤ (st : source_state).band.base ∧
  st.band.base + st.band.reserve < 2 ** 256 ⇒
  entry_memory NONE st =
    INL (st with <|
      memory := yul_mem_write st.memory 64
        (word_to_bytes_be (n2w (st.band.base + st.band.reserve) : bytes32));
      memory_size := MAX st.memory_size 96 |>)
Proof
  strip_tac >>
  ‘∀k n. bytes_of_num k (n MOD 256 ** k) = bytes_of_num k n’ by
    (Induct >> simp[bytes_of_num_def, EXP, dimword_8, MOD_MULT_MOD,
                    GSYM DIV_MOD_MOD_DIV]) >>
  ‘∀n. word_to_bytes_be (n2w n : bytes32) = num_to_bytes 32 n’ by
    (qpat_x_assum ‘∀k n. _’ (qspec_then ‘32’ mp_tac) >>
     simp[cv_stdTheory.word_to_bytes_be_eq_bytes_of_num, num_to_bytes_def,
          w2n_n2w, dimword_def]) >>
  ‘∀n. num_to_bytes 32 n ≠ []’ by
    (gen_tac >> disch_then (mp_tac o AP_TERM “LENGTH : word8 list -> num”) >>
     simp[num_to_bytes_length]) >>
  fs[entry_memory_def, NOT_LESS_EQUAL, memory_store_def, memory_write_def,
     memory_touch_def, num_to_bytes_length, touched_size_def, word_size_def,
     band_overlaps_def, NOT_LESS, yul_memory_in_bounds_def]
QED

Triviality run_entry_heap_start_overflow:
  2 ** 256 ≤ rb.base + rb.reserve ⇒
  run_entry fuel env p args fr w imm rb copy kind =
    ContractInvalid "unsupported: reserved or out-of-range memory"
Proof
  strip_tac >>
  fs[run_entry_def, run_entry_with_gas_def, run_entry_frame_def,
     run_entry_frame_with_calls_def, entry_memory_def, abrupt_result_def,
     completion_memory_def, solidityStateTheory.finish_source_frame_def]
QED

Theorem call_contract_heap_start_overflow:
  2 ** 256 ≤ 128 + r ∧
  dispatch (core_program_environment prog) prog (runtime_band r) fr =
    DispatchCall p args kind ⇒
  call_contract fuel prog r imm fr w =
    ContractInvalid "unsupported: reserved or out-of-range memory"
Proof
  strip_tac >> gvs[call_contract_def, call_contract_with_gas_thm, GSYM run_entry_def] >>
  irule run_entry_heap_start_overflow >> fs[runtime_band_def]
QED

Theorem deploy_contract_heap_start_overflow:
  rb = <| base := 128 + 32 * LENGTH prog.immutables; reserve := r; violated := F |> ∧
  2 ** 256 ≤ rb.base + rb.reserve ∧
  prog.creation_procedure = SOME (f, payable) ∧
  (payable ∨ fr.call_value = 0) ∧
  lookup_procedure (core_program_environment prog) f = SOME p ∧
  decode_arguments (core_program_environment prog) (MAP SND p.parameters)
    fr.call_data 0 (rb.base + rb.reserve +
      (if p.parameters = [] then 0 else 32 * ((LENGTH fr.call_data + 31) DIV 32)))
    rb = INL args ⇒
  deploy_contract fuel prog r fr w =
    ContractInvalid "unsupported: reserved or out-of-range memory"
Proof
  strip_tac >>
  gvs[deploy_contract_def, deploy_contract_with_gas_thm, GSYM run_entry_def] >>
  irule run_entry_heap_start_overflow >> simp[]
QED

(* Elementary decoded arguments are already scalar values, so the source
 * prologue can pass them through without allocating or changing its state. *)
Theorem materialize_arguments_elementary:
  EVERY (λ(ty,s). is_elementary_type ty) args ⇒
  materialize_arguments env (MAP FST args)
    (MAP (λ(ty,s). ScalarValue s) args) st =
    INL (MAP (λ(ty,s). ScalarValue s) args, st)
Proof
  Induct_on ‘args’ >> simp[materialize_arguments_def] >>
  gen_tac >> PairCases_on ‘h’ >> Cases_on ‘h0’ >>
  simp[materialize_arguments_def, call_result_value_def, is_elementary_type_def]
QED

(* Shape of successful decoding for addresses, unsigned integers, enums, and bools. *)
Definition decoded_scalar_argument_def:
  (decoded_scalar_argument (AddressT p) v ⇔ ∃a. v = ScalarValue (AddressValue a)) ∧
  (decoded_scalar_argument (UintT n) v ⇔ ∃i. v = ScalarValue (IntegerValue (&i))) ∧
  (decoded_scalar_argument (EnumT e) v ⇔ ∃i. v = ScalarValue (IntegerValue (&i))) ∧
  (decoded_scalar_argument BoolT v ⇔ ∃b. v = ScalarValue (BoolValue b)) ∧
  (decoded_scalar_argument _ _ ⇔ F)
End

Definition abi_scalar_argument_type_def:
  (abi_scalar_argument_type (AddressT p) ⇔ T) ∧
  (abi_scalar_argument_type (UintT n) ⇔ T) ∧
  (abi_scalar_argument_type (EnumT e) ⇔ T) ∧
  (abi_scalar_argument_type BoolT ⇔ T) ∧
  (abi_scalar_argument_type _ ⇔ F)
End

Theorem decode_abi_argument_shape:
  abi_scalar_argument_type ty ∧
  decode_abi_argument env ty bs len bound pos arg_base free rb reach =
    INL (v, next, reach') ⇒
  decoded_scalar_argument ty v
Proof
  Cases_on ‘ty’ >> simp[abi_scalar_argument_type_def] >>
  simp[decode_abi_argument_def] >>
  simp[Once (CONJUNCT1 decode_memory_value_def), byte_sequence_type_def] >>
  rpt (gen_tac ORELSE strip_tac) >>
  gvs[AllCaseEqs(), abi_type_def, abi_runtime_value_def, decoded_scalar_argument_def,
      LET_THM]
QED

Theorem decode_abi_arguments_shape:
  ∀tys args pos free reach reach'.
    EVERY abi_scalar_argument_type tys ∧
    decode_abi_arguments env tys bs len bound pos arg_base free rb reach =
      INL (args, reach') ⇒
    LIST_REL decoded_scalar_argument tys args
Proof
  Induct >> simp[decode_abi_arguments_def] >>
  rpt gen_tac >> strip_tac >>
  fs[AllCaseEqs()] >>
  metis_tac[decode_abi_argument_shape]
QED

Theorem decode_arguments_shape:
  EVERY abi_scalar_argument_type tys ∧
  decode_arguments env tys bs arg_base free rb = INL args ⇒
  LIST_REL decoded_scalar_argument tys args
Proof
  simp[decode_arguments_def, decode_input_def] >>
  rw[AllCaseEqs()] >>
  metis_tac[decode_abi_arguments_shape]
QED

Theorem elementary_abi_layout:
  is_elementary_type ty ⇒
  abi_type env fuel ty = abi_type env 0 ty ∧
  ¬is_dynamic (abi_type env 0 ty) ∧
  static_length (abi_type env 0 ty) = 32 ∧
  abi_stride env ty = 32
Proof
  Cases_on ‘ty’ >>
  simp[abi_type_def, abi_stride_def]
QED

Triviality elementary_abi_word:
  is_elementary_type ty ∧ has_type (abi_type env 0 ty) a ⇒
  LENGTH (enc (abi_type env 0 ty) a) = 32 ∧
  valid_enc (abi_type env 0 ty) (enc (abi_type env 0 ty) a) ∧
  dec (abi_type env 0 ty) (enc (abi_type env 0 ty) a) = a
Proof
  strip_tac >>
  drule elementary_abi_layout >> strip_tac >>
  ‘LENGTH (enc (abi_type env 0 ty) a) = 32’ by
    metis_tac[CONJUNCT1 enc_has_static_length] >>
  ‘LENGTH (enc (abi_type env 0 ty) a) < dimword(:256)’ by
    simp[dimword_def] >>
  simp[] >>
  metis_tac[CONJUNCT1 enc_valid, CONJUNCT1 dec_enc, APPEND_NIL]
QED

Triviality decode_elementary_word:
  is_elementary_type ty ∧ a = abi_type env 0 ty ∧
  abi_runtime_value ty (dec a word) = SOME (ScalarValue s) ∧
  valid_enc a word ∧ pos + 32 ≤ input_len ∧ input_bytes bs pos 32 = word ⇒
  decode_abi_argument env ty bs input_len bound pos arg_base free rb reach =
    INL (ScalarValue s, free, MAX reach (pos + 32))
Proof
  strip_tac >> Cases_on ‘ty’ >> fs[] >>
  simp[decode_abi_argument_def] >>
  simp[Once (CONJUNCT1 decode_memory_value_def), byte_sequence_type_def] >>
  gvs[abi_type_def]
QED

Triviality input_bytes_word:
  LENGTH word = 32 ⇒ input_bytes (prefix ++ word ++ suffix) (LENGTH prefix) 32 = word
Proof
  rw[input_bytes_def, DROP_APPEND, TAKE_APPEND1, TAKE_LENGTH_ID_rwt]
QED

(* The cumulative head bound and decoder position grow by one word per
 * elementary argument. The input may have trailing bytes. *)
Triviality decode_elementary_arguments:
  ∀args prefix suffix reach.
    EVERY (λ(ty,a,s). is_elementary_type ty ∧
      has_type (abi_type env 0 ty) a ∧ abi_runtime_value ty a = SOME (ScalarValue s)) args ∧
    LENGTH prefix + 32 * LENGTH args ≤ input_len ⇒
    ∃reach'.
      decode_abi_arguments env (MAP FST args)
        (prefix ++ FLAT (MAP (λ(ty,a,s). enc (abi_type env 0 ty) a) args) ++ suffix)
        input_len bound (LENGTH prefix) arg_base free rb reach =
      INL (MAP (λ(ty,a,s). ScalarValue s) args, reach')
Proof
  Induct_on ‘args’ >>
  simp[decode_abi_arguments_def] >>
  gen_tac >> PairCases_on ‘h’ >> rw[] >>
  drule_all elementary_abi_word >> strip_tac >>
  drule elementary_abi_layout >> strip_tac >>
  rewrite_tac[GSYM APPEND_ASSOC] >>
  qabbrev_tac ‘word = enc (abi_type env 0 h0) h1’ >>
  qabbrev_tac ‘rest = FLAT (MAP (λ(ty,a,s). enc (abi_type env 0 ty) a) args) ++ suffix’ >>
  ‘LENGTH prefix + 32 + 32 * LENGTH args ≤ input_len’ by
    (fs[MULT_CLAUSES] >> decide_tac) >>
  ‘LENGTH prefix + 32 ≤ input_len’ by decide_tac >>
  ‘decode_abi_argument env h0 (prefix ++ (word ++ rest)) input_len bound
      (LENGTH prefix) arg_base free rb reach =
    INL (ScalarValue h2, free, MAX reach (LENGTH prefix + 32))’ by
    (irule decode_elementary_word >> simp[APPEND_ASSOC, input_bytes_word]) >>
  simp[] >>
  first_x_assum (qspecl_then
    [‘prefix ++ word’, ‘suffix’, ‘MAX reach (LENGTH prefix + 32)’] mp_tac) >>
  simp[APPEND_ASSOC, Abbr‘rest’] >>
  strip_tac >> simp[]
QED

Triviality elementary_head_lengths:
  ∀tys offset.
    EVERY is_elementary_type tys ⇒
    head_lengths (abi_types env fuel tys) offset = offset + 32 * LENGTH tys
Proof
  Induct >> simp[CONJUNCT2 abi_type_def, head_lengths_def] >>
  rw[] >> drule elementary_abi_layout >> strip_tac >>
  simp[MULT_CLAUSES]
QED

Theorem decode_arguments_elementary:
  EVERY (λ(ty, a, s). is_elementary_type ty ∧
    has_type (abi_type env 0 ty) a ∧ abi_runtime_value ty a = SOME (ScalarValue s)) args ⇒
  decode_arguments env (MAP FST args)
    (FLAT (MAP (λ(ty,a,s). enc (abi_type env 0 ty) a) args) ++ suffix) arg_base free rb =
  INL (MAP (λ(ty,a,s). ScalarValue s) args)
Proof
  strip_tac >>
  ‘EVERY is_elementary_type (MAP FST args) ∧
   LENGTH (FLAT (MAP (λ(ty,a,s). enc (abi_type env 0 ty) a) args)) =
     32 * LENGTH args’ by
    (pop_assum mp_tac >> Induct_on ‘args’ >> simp[] >>
     gen_tac >> PairCases_on ‘h’ >> rw[] >> drule_all elementary_abi_word >>
     simp[MULT_CLAUSES]) >>
  simp[decode_arguments_def, decode_input_def, elementary_head_lengths] >>
  qmatch_goalsub_abbrev_tac ‘decode_abi_arguments _ _ _ input_len’ >>
  mp_tac (Q.INST [‘input_len’ |-> ‘input_len’, ‘bound’ |-> ‘input_len’]
    (Q.SPECL [‘args’, ‘[]’, ‘suffix’, ‘0’] decode_elementary_arguments)) >>
  simp[Abbr‘input_len’] >> strip_tac >> simp[]
QED

Triviality runtime_abi_value_elementary:
  is_elementary_type ty ∧ abi_value ty (ScalarValue s) = SOME a ⇒
  runtime_abi_value env reach st ty (ScalarValue s) =
    (INL (a, enc (abi_type env 0 ty) a, []), reach, st)
Proof
  Cases_on ‘ty’ >>
  simp[runtime_abi_value_def, value_abi_value_def, abi_type_def] >>
  Cases_on ‘a’ >> simp[abi_spill_def]
QED

Triviality runtime_abi_values_elementary:
  ∀args.
    EVERY (λ(ty,a,s). is_elementary_type ty ∧ abi_value ty (ScalarValue s) = SOME a) args ⇒
    runtime_abi_values env reach st (MAP FST args) (MAP (λ(ty,a,s). ScalarValue s) args) =
      (INL (MAP (λ(ty,a,s). (abi_type env 0 ty, enc (abi_type env 0 ty) a)) args, NONE),
       reach, st)
Proof
  Induct >> simp[runtime_abi_values_def] >>
  gen_tac >> PairCases_on ‘h’ >> rw[] >>
  drule_all runtime_abi_value_elementary >> strip_tac >>
  drule elementary_abi_layout >> strip_tac >>
  simp[later_spill_def, writes_abi_tail_def]
QED

Triviality encoded_elementary_parts:
  ∀args hl tl.
    EVERY (is_elementary_type o FST) args ⇒
    encoded_abi_parts hl tl
      (MAP (λ(ty,a,s). (abi_type env 0 ty, enc (abi_type env 0 ty) a)) args) =
    (FLAT (MAP (λ(ty,a,s). enc (abi_type env 0 ty) a) args), [])
Proof
  Induct >> simp[encoded_abi_parts_def] >>
  gen_tac >> PairCases_on ‘h’ >> rw[] >>
  drule elementary_abi_layout >> strip_tac >> simp[encoded_abi_parts_def]
QED

Theorem memory_write_empty:
  memory_write p [] st = st
Proof
  simp[solidityStateTheory.source_state_component_equality, memory_write_def,
       memory_touch_def, touched_size_def, yul_mem_write_def, band_overlaps_def,
       MAX_0]
QED

(* No elementary value reads memory during encoding or writes a spill.
 * The returned bytes are written at the free-memory pointer. *)
Theorem entry_output_types_elementary:
  EVERY (λ(ty,a,s). is_elementary_type ty ∧ abi_value ty (ScalarValue s) = SOME a) args ⇒
  entry_output_types env (MAP FST args) CallEntry st (MAP (λ(ty,a,s). ScalarValue s) args) =
    (INL (FLAT (MAP (λ(ty,a,s). enc (abi_type env 0 ty) a) args)),
     memory_write (FST (memory_load 64 st))
       (FLAT (MAP (λ(ty,a,s). enc (abi_type env 0 ty) a) args)) st)
Proof
  strip_tac >>
  ‘EVERY (is_elementary_type o FST) args’ by
    (qpat_x_assum ‘EVERY _ args’ mp_tac >>
     simp[EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]) >>
  ‘∀args : (sol_type # abi_value # scalar) list.
      EVERY (is_elementary_type o FST) args ⇒
      MAP external_abi_type (MAP FST args) = MAP FST args ∧
      entry_return_values st.frame.self_address (MAP FST args)
        (MAP (λ(ty,a,s). ScalarValue s) args) =
      SOME (MAP (λ(ty,a,s). ScalarValue s) args)’ by
    (Induct >> simp[entry_return_values_def] >>
     gen_tac >> PairCases_on ‘h’ >> Cases_on ‘h0’ >>
     simp[external_abi_type_def, entry_return_values_def, is_elementary_type_def]) >>
  first_x_assum drule >> strip_tac >>
  simp[entry_output_types_def, encoded_runtime_values_def, runtime_abi_values_elementary,
       encoder_state_def, encoded_abi_tuple_def, encoded_elementary_parts,
       memory_write_empty]
QED

Theorem entry_output_elementary:
  MAP SND p.return_bindings = MAP FST args ∧
  EVERY (λ(ty,a,s). is_elementary_type ty ∧ abi_value ty (ScalarValue s) = SOME a) args ⇒
  entry_output env p CallEntry st (MAP (λ(ty,a,s). ScalarValue s) args) =
    (INL (FLAT (MAP (λ(ty,a,s). enc (abi_type env 0 ty) a) args)),
     memory_write (FST (memory_load 64 st))
       (FLAT (MAP (λ(ty,a,s). enc (abi_type env 0 ty) a) args)) st)
Proof
  strip_tac >>
  ‘entry_output env p CallEntry st (MAP (λ(ty,a,s). ScalarValue s) args) =
     entry_output_types env (MAP FST args) CallEntry st
       (MAP (λ(ty,a,s). ScalarValue s) args)’ by
    (irule entry_output_types >> first_assum ACCEPT_TAC) >>
  rw[] >>
  irule entry_output_types_elementary >>
  first_assum ACCEPT_TAC
QED

(* These rules provide the ABI value for either direction of the codec and
 * the exact bytes for one slot of the elementary argument or return list. *)
Theorem abi_address_word:
  has_type Address (NumV (w2n (a : address))) ∧
  abi_runtime_value (AddressT m) (NumV (w2n a)) = SOME (ScalarValue (AddressValue a)) ∧
  abi_value (AddressT m) (ScalarValue (AddressValue a)) = SOME (NumV (w2n a)) ∧
  enc Address (NumV (w2n a)) = word_to_bytes_be (w2w a : bytes32)
Proof
  simp[abi_runtime_value_def, abi_value_def, word_to_bytes_be_def, w2w_def] >>
  mp_tac (ISPEC “a : address” w2n_lt) >> simp[dimword_def]
QED

Theorem abi_uint_word:
  valid_int_bound n ∧ v < 2 ** n ⇒
  has_type (Uint n) (NumV v) ∧
  abi_runtime_value (UintT n) (NumV v) = SOME (ScalarValue (IntegerValue (&v))) ∧
  abi_value (UintT n) (ScalarValue (IntegerValue (&v))) = SOME (NumV v) ∧
  enc (Uint n) (NumV v) = word_to_bytes_be (n2w v : bytes32)
Proof
  simp[abi_runtime_value_def, abi_value_def, word_to_bytes_be_def]
QED

Theorem abi_int_word:
  valid_int_bound n ∧ int_bits_bound i n ⇒
  has_type (Int n) (IntV i) ∧
  abi_runtime_value (IntT n) (IntV i) = SOME (ScalarValue (IntegerValue i)) ∧
  abi_value (IntT n) (ScalarValue (IntegerValue i)) = SOME (IntV i) ∧
  enc (Int n) (IntV i) = word_to_bytes_be (i2w i : bytes32)
Proof
  simp[abi_runtime_value_def, abi_value_def, word_to_bytes_be_def]
QED

Theorem abi_bool_word:
  has_type Bool (NumV (if b then 1 else 0)) ∧
  abi_runtime_value BoolT (NumV (if b then 1 else 0)) = SOME (ScalarValue (BoolValue b)) ∧
  abi_value BoolT (ScalarValue (BoolValue b)) = SOME (NumV (if b then 1 else 0)) ∧
  enc Bool (NumV (if b then 1 else 0)) = word_to_bytes_be (b2w b : bytes32)
Proof
  Cases_on ‘b’ >> simp[abi_runtime_value_def, abi_value_def, word_to_bytes_be_def]
QED

Theorem abi_fixed_bytes_word:
  0 < n ∧ n ≤ 32 ∧ LENGTH bs = n ⇒
  has_type (Bytes (SOME n)) (BytesV bs) ∧
  abi_runtime_value (FixedBytesT n) (BytesV bs) = SOME (ScalarValue (BytesValue bs)) ∧
  abi_value (FixedBytesT n) (ScalarValue (BytesValue bs)) = SOME (BytesV bs) ∧
  enc (Bytes (SOME n)) (BytesV bs) = bs ++ REPLICATE (32 - n) 0w
Proof
  rw[abi_runtime_value_def, abi_value_def, TAKE_LENGTH_TOO_LONG, dimword_def]
QED

Overload entry_erase_calls[local] =
  Term `λ(st : source_state). st with <|call_outcomes := NONE; call_trace := []|>`

Overload entry_erase_result_calls[local] =
  Term `λ(r : source_result). r with state := entry_erase_calls r.state`

Overload entry_call_history_ok[local] =
  Term `EVERY (λsite. concrete_source_call site.caller site.caller_world site.request =
                    SOME site.outcome)`

Triviality entry_output_call_transport:
  entry_output env p kind (entry_erase_calls st) vs =
    (I ## entry_erase_calls) (entry_output env p kind st vs)
Proof
  simp[entry_output_def, entry_output_types_def, pairTheory.UNCURRY] >>
  Cases_on `kind = FallbackEntry` >> simp[]
  >- (Cases_on `vs` >- simp[fallback_output_def] >>
      rename1 `fallback_output st (v::vs)` >> Cases_on `vs`
      >- (Cases_on `v` >> simp[fallback_output_def] >>
          simp[SIMP_RULE bool_ss [combinTheory.I_THM] byte_contents_transport,
               completion_memory_transport] >>
          rename1 `byte_contents st ref` >> Cases_on `byte_contents st ref`
          >- (rename1 `byte_contents _ _ = INL contents` >> PairCases_on `contents` >>
              gvs[pairTheory.UNCURRY, pairTheory.PAIR_MAP]) >>
          gvs[pairTheory.PAIR_MAP]) >>
      Cases_on `v` >> simp[fallback_output_def]) >>
  Cases_on `entry_return_values st.frame.self_address (MAP SND p.return_bindings) vs` >> simp[] >>
  simp[SIMP_RULE bool_ss [combinTheory.I_THM] encoded_runtime_values_transport] >>
  rename1 `entry_return_values _ _ _ = SOME values` >>
  Cases_on `encoded_runtime_values env st (MAP external_abi_type (MAP SND p.return_bindings)) values` >>
  rename1 `encoded_runtime_values _ _ _ _ = (payload,st1)` >>
  Cases_on `payload`
  >- (rename1 `encoded_runtime_values _ _ _ _ = (INL encoding,_)` >>
      PairCases_on `encoding` >>
      simp[pairTheory.UNCURRY, pairTheory.PAIR_MAP, LET_THM,
           memory_state_transport, memory_base_transport]) >>
  rename1 `encoded_runtime_values _ _ _ _ = (INR failure,_)` >>
  PairCases_on `failure` >>
  simp[pairTheory.UNCURRY, pairTheory.PAIR_MAP, LET_THM, completion_memory_transport,
       memory_state_transport, apply_writes_transport]
QED

Triviality memory_immutables_call_transport:
  ∀bindings env a st.
    memory_immutables env a bindings (entry_erase_calls st) = memory_immutables env a bindings st
Proof
  Induct >> simp[memory_immutables_def] >> rpt gen_tac >>
  rename1 `memory_immutables _ _ (binding::_) _` >> PairCases_on `binding` >>
  simp[memory_immutables_def, LET_THM, memory_state_transport]
QED

Overload entry_invoke[local] =
  Term `λenv tys args f gas st.
    case entry_memory NONE st of
      INR c => abrupt_result c st gas
    | INL st0 =>
      case materialize_arguments env tys args st0 of
        INL (values,st1) => f values st1
      | INR c => abrupt_result c st0 gas`

Triviality entry_invoke_call_replay:
  (∀vs st tape. st.call_outcomes = SOME tape ∧ st.frame.call_value < 2 ** 256 ∧
      entry_call_history_ok (f vs st).state.call_trace ∧
      (∀why. (f vs st).completion ≠ InvalidCompletion why) ⇒
      f vs (entry_erase_calls st) = entry_erase_result_calls (f vs st)) ∧
  st.call_outcomes = SOME tape ∧ st.frame.call_value < 2 ** 256 ∧
  entry_invoke env tys args f gas st = r ∧ entry_call_history_ok r.state.call_trace ∧
  (∀why. r.completion ≠ InvalidCompletion why) ⇒
  entry_invoke env tys args f gas (entry_erase_calls st) = entry_erase_result_calls r
Proof
  rpt (disch_then (CONJUNCTS_THEN2 assume_tac mp_tac)) >> disch_tac >>
  Cases_on `2 ** 256 ≤ st.band.base + st.band.reserve`
  >- gvs[entry_memory_def, abrupt_result_def] >>
  gvs[entry_memory_def, LET_THM, memory_state_transport] >>
  qmatch_asmsub_abbrev_tac `materialize_arguments env tys args st0` >>
  `st0.call_outcomes = SOME tape ∧ st0.frame = st.frame` by
    simp[Abbr `st0`, SIMP_RULE bool_ss [combinTheory.I_THM] memory_state_transport] >>
  Cases_on `materialize_arguments env tys args st0`
  >- (rename1 `materialize_arguments _ _ _ _ = INL materialized` >>
      PairCases_on `materialized` >>
      rename1 `materialize_arguments _ _ _ _ = INL (vs,st1)` >>
      `st1.frame = st0.frame ∧ st1.call_outcomes = st0.call_outcomes` by
        (qspec_then `env` (qspecl_then [`tys`,`args`,`st0`,`NONE`,`[]`] mp_tac)
            materialize_arguments_transport >> simp[]) >>
      gvs[materialize_arguments_transport, pairTheory.PAIR_MAP] >> metis_tac[]) >>
  gvs[materialize_arguments_transport, abrupt_result_def, completion_memory_transport]
QED

Overload entry_invocation_replays[local] =
  Term `λ(f : source_state -> source_result). ∀st tape.
    st.call_outcomes = SOME tape ⇒
    (f st).state.frame = st.frame ∧
    (∃pre rest. (f st).state.call_trace = pre ++ st.call_trace ∧
                (f st).state.call_outcomes = SOME rest) ∧
    (entry_call_history_ok (f st).state.call_trace ∧
     (∀why. (f st).completion ≠ InvalidCompletion why) ∧
     st.frame.call_value < 2 ** 256 ⇒
     f (entry_erase_calls st) = entry_erase_result_calls (f st))`

Triviality entry_tape_filter:
  (case res of
     ContractInvalid _ => res
   | ContractOutOfFuel => res
   | _ => if unread then ContractInvalid "unconsumed call outcome" else res) =
  (if unread ∧ (∀why. res ≠ ContractInvalid why) ∧ res ≠ ContractOutOfFuel
   then ContractInvalid "unconsumed call outcome" else res)
Proof
  Cases_on `res` >> simp[]
QED

Triviality entry_list_error_none:
  (∀why. c ≠ InvalidCompletion why) ∧ c ≠ FuelExhausted ⇒
  (case c of
     FuelExhausted => SOME ContractOutOfFuel
   | InvalidCompletion why => SOME (ContractInvalid why)
   | _ => NONE) = NONE
Proof
  Cases_on `c` >> simp[]
QED

(* Supplying the adapter's observations does not change a completed frame. *)

Theorem run_entry_frame_call_replay[local]:
  (∀n env fid vs gas. entry_invocation_replays (λst. invoke_source n env fid vs st gas)) ∧
  fr.call_value < 2 ** 256 ∧
  run_entry_frame_with_calls fuel env p args fr w (SOME imm) rb NONE
    kind gas (SOME outcomes) F = ((result,image),sites) ∧
  entry_call_history_ok sites ∧
  (∃data out. result = ContractReturned data out ∨ result = ContractReverted data out ∨
              result = ContractAborted out) ⇒
  FST (run_entry_frame fuel env p args fr w (SOME imm) rb NONE kind gas) = result
Proof
  rpt (disch_then (CONJUNCTS_THEN2 assume_tac mp_tac)) >> disch_tac >>
  qpat_x_assum `run_entry_frame_with_calls _ _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  PURE_REWRITE_TAC [run_entry_frame_def, run_entry_frame_with_calls_def, LET_THM] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >> PURE_REWRITE_TAC [pairTheory.FST, pairTheory.PAIR_EQ] >>
  qmatch_goalsub_abbrev_tac `entry_memory NONE st` >>
  qmatch_goalsub_abbrev_tac `finish_source_frame w raw.state.world raw.completion` >>
  PURE_REWRITE_TAC [entry_tape_filter, optionTheory.option_CLAUSES, COND_CLAUSES,
                    AND_CLAUSES] >>
  qmatch_goalsub_abbrev_tac `(if unread ∧ (∀why. checked ≠ ContractInvalid why) ∧
      checked ≠ ContractOutOfFuel then ContractInvalid "unconsumed call outcome" else checked)` >>
  disch_then (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 assume_tac (K ALL_TAC)) mp_tac) >>
  asm_rewrite_tac [] >> disch_tac >>
  qmatch_goalsub_abbrev_tac `entry_memory NONE plain` >>
  qmatch_goalsub_abbrev_tac `finish_source_frame w concrete.state.world concrete.completion` >>
  qmatch_abbrev_tac `direct = result` >>
  `∀why. result ≠ ContractInvalid why ∧ result ≠ ContractOutOfFuel` by
    (qpat_assum `∃data out. _` mp_tac >> rpt strip_tac >> gvs[]) >>
  `checked = result` by
    (qpat_assum `(if _ then _ else _) = result` mp_tac >>
     COND_CASES_TAC >> simp[]) >>
  pop_assum (mk_asm "checked_result") >>
  `entry_call_history_ok raw.state.call_trace` by
    (qpat_x_assum `(if result = ContractOutOfFuel then [] else _) = sites`
       mp_tac >> asm_simp_tac bool_ss [] >> disch_then (SUBST_ALL_TAC o SYM) >>
     fs[EVERY_REVERSE]) >>
  `(∀why. raw.completion ≠ InvalidCompletion why) ∧ raw.completion ≠ FuelExhausted` by
    (conj_tac >> rpt strip_tac >>
     asm_x "checked_result" mp_tac >> simp[Abbr `checked`] >>
     disch_then (assume_tac o SYM) >> fs[]) >>
  `concrete = entry_erase_result_calls raw` by
    (qsuff_tac `entry_invoke env (MAP SND p.parameters) args
                 (λvalues s. invoke_source fuel env p.procedure_id values s gas)
                 gas (entry_erase_calls st) = entry_erase_result_calls raw`
      >- simp[Abbr `plain`, Abbr `st`, Abbr `concrete`] >>
     qpat_assum `fr.call_value < _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
     irule entry_invoke_call_replay >> simp[Abbr `raw`, Abbr `st`] >>
     rpt strip_tac >> first_x_assum (drule_then strip_assume_tac) >> gvs[]) >>
  asm "checked_result" (SUBST1_TAC o SYM) >>
  simp[Abbr `direct`, Abbr `checked`] >>
  qmatch_goalsub_abbrev_tac `case err of NONE => _ | SOME failure => failure` >>
  `err = NONE` by simp[Abbr `err`, entry_list_error_none] >>
  simp[] >>
  Cases_on `finish_source_frame w raw.state.world raw.completion` >>
  simp[entry_output_call_transport, memory_immutables_call_transport, memory_state_transport,
       pairTheory.PAIR_MAP]
QED

Theorem call_contract_with_outcomes_agrees:
  fr.call_value < 2 ** 256 ∧
  call_contract_with_outcomes fuel prog reserve imm fr w gas outcomes F = (result,sites) ∧
  outcomes = MAP (λsite. site.outcome) sites ∧
  EVERY (λsite. concrete_source_call site.caller site.caller_world site.request =
                SOME site.outcome) sites ∧
  (∃data out. result = ContractReturned data out ∨ result = ContractReverted data out ∨
              result = ContractAborted out) ⇒
  call_contract_with_gas fuel prog reserve imm fr w gas = result
Proof
  simp[call_contract_with_outcomes_def, call_contract_with_gas_thm] >>
  Cases_on `dispatch (core_program_environment prog) prog (runtime_band reserve) fr` >>
  simp[unconsumed_call_result_def, pairTheory.PAIR_EQ]
  >- (rpt (disch_then (CONJUNCTS_THEN2 assume_tac mp_tac)) >> disch_tac >>
      qmatch_asmsub_rename_tac `run_entry_frame_with_calls fuel env p args fr w (SOME imm) rb NONE kind gas (SOME outcomes) F` >>
      qabbrev_tac `supplied = run_entry_frame_with_calls fuel env p args fr w (SOME imm) rb NONE kind gas (SOME outcomes) F` >>
      PairCases_on `supplied` >> fs[markerTheory.Abbrev_def] >>
      gvs[run_entry_with_gas_def] >>
      irule run_entry_frame_call_replay >> simp[invoke_source_call_replay] >> metis_tac[]) >>
  strip_tac >> gvs[]
QED

Triviality runtime_entry_static_world:
  fr.static_context ∧
  run_entry_with_gas fuel env p args fr w imm rb NONE kind gas =
    ContractReturned data out ⇒
  out.accounts = vfmExecution$process_deletions w.to_delete w.accounts ∧
  out.transient = w.transient
Proof
  strip_tac >>
  qpat_x_assum `run_entry_with_gas _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  PURE_REWRITE_TAC [run_entry_with_gas_def, run_entry_frame_def,
                    run_entry_frame_with_calls_def, LET_THM] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  PURE_REWRITE_TAC [pairTheory.FST] >>
  qmatch_goalsub_abbrev_tac `finish_source_frame w result.state.world result.completion` >>
  `result.state.world.accounts = w.accounts ∧
   result.state.world.transient = w.transient ∧
   result.state.world.to_delete = w.to_delete` by
    (simp[Abbr `result`] >>
     qmatch_goalsub_abbrev_tac `entry_memory NONE st` >>
     `st.frame = fr ∧ st.world.accounts = w.accounts ∧
      st.world.transient = w.transient ∧ st.world.to_delete = w.to_delete` by
       (simp[Abbr `st`] >> IF_CASES_TAC >> simp[]) >>
     Cases_on `entry_memory NONE st` >> simp[]
     >- (rename1 `entry_memory NONE st = INL mem` >>
         `mem.frame = st.frame ∧ mem.world = st.world` by
          (fs[entry_memory_def] >> pop_assum mp_tac >>
           simp[CaseEq "bool", memory_store_frame_world] >>
           strip_tac >> gvs[]) >>
         Cases_on `materialize_arguments env (MAP SND p.parameters) args mem` >> simp[]
         >- (rename1 `INL values` >> PairCases_on `values` >>
             drule materialize_arguments_frame_world >> strip_tac >>
             gvs[invoke_source_static_preserves]) >>
         simp[abrupt_result_frame_world]) >>
     simp[abrupt_result_frame_world]) >>
  qpat_x_assum `Abbrev (result = _)` kall_tac >>
  simp_tac bool_ss [optionTheory.option_CLAUSES] >>
  qmatch_goalsub_abbrev_tac `contract_result_CASE raw _ _ _ _ _ _` >>
  Cases_on `raw` >> simp[CaseEq "bool"] >>
  strip_tac >>
  qpat_x_assum `Abbrev (ContractReturned _ _ = _)` mp_tac >>
  simp[markerTheory.Abbrev_def, CaseEq "bool", CaseEq "frame_observation",
       CaseEq "sum", CaseEq "option", CaseEq "source_completion"] >>
  Cases_on `result.completion` >>
  simp[solidityStateTheory.finish_source_frame_def, settle_source_world_def] >>
  strip_tac >> gvs[]
QED

Theorem call_contract_static_preserves:
  fr.static_context ∧ w.to_delete = [] ∧
  call_contract fuel prog reserve imm fr w = ContractReturned data out ⇒
  out.accounts = w.accounts ∧ out.transient = w.transient
Proof
  simp[call_contract_def, call_contract_with_gas_thm] >>
  Cases_on `dispatch (core_program_environment prog) prog (runtime_band reserve) fr` >>
  simp[unconsumed_gas_result_def] >>
  strip_tac >> drule_all runtime_entry_static_world >>
  simp[vfmExecutionTheory.process_deletions_def]
QED
