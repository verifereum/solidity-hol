(* Code-reading builtins observe the current stage's runtime image. *)
Theory yulDifferentialTest
Ancestors yulDifferential solidityDifferential
Libs cv_transLib wordsLib intLib solidityBytecodeLib solidityDifferentialLib

Definition boolean_literals_def:
  boolean_literals = [LitBool T; LitBool F]
End

val () = cv_trans_deep_embedding solidityDifferentialLib.yul_encoding_conv
           boolean_literals_def;

Theorem boolean_literals_encoded:
  LENGTH boolean_literals = 2
Proof
  CONV_TAC cv_eval
QED

Theorem boolean_literals_values:
  MAP yul_literal_value boolean_literals = [SOME (1w : bytes32); SOME 0w]
Proof
  EVAL_TAC
QED

(* The relocation points into the data region. The same bytes also occur
 * inside the leading PUSH, before the backend's INVALID separator.
 *)
local
  fun item name fields =
    JSON.OBJECT (("name", JSON.STRING name) :: fields)
  val assembly = JSON.OBJECT [(".code", JSON.ARRAY
    [item "PUSH" [], item "PUSH [$]" [("value", JSON.STRING "00")],
     item "tag" [], item "JUMPDEST" [], item "ASSIGNIMMUTABLE"
       [("value", JSON.STRING "9")], item "STOP" []])]
in
  val () =
    if solidityDifferentialLib.yul_relocations assembly
         (String.implode (map chr [0x61, 0x11, 0x22, 0x60, 10, 0x5b,
                                   0x50, 0x50, 0, 0xfe, 0x11, 0x22])) [] =
       [(0, 10)] then ()
    else raise ERR "yulDifferentialTest" "wrong relocated child offset"
end

local
  fun named name fields = JSON.OBJECT
    ([("nodeType", JSON.STRING "YulObject"), ("name", JSON.STRING name)] @ fields)
  val frame = named "parent" [("subObjects", JSON.ARRAY [named "c" []])]
  val relocation = JSON.OBJECT [("name", JSON.STRING "PUSH [$]"),
                                ("value", JSON.STRING "00")]
  val read_offset = “YulBuiltin YDataOffset [YulLit (LitBytes [0x63w])]”
  val read_size = “YulBuiltin YDataSize [YulLit (LitBytes [0x63w])]”
  fun layout body hex items =
    solidityDifferentialLib.yul_layout (fn "c" => SOME "1122" | _ => NONE) frame [("c", 0)]
      (fn () => JSON.OBJECT [(".code", JSON.ARRAY items)]) hex [] body []
  fun expect_failure expected action =
    ((ignore (action ()); raise ERR "yulDifferentialTest" "unexpected object span")
     handle e as solidityBytecodeLib.CorpusError message =>
       if message = expected then () else raise e)
in
  val () =
    if layout read_offset "6003fe1122" [relocation] = [("c", SOME 3, "1122")] andalso
       layout read_size "00" [] = [("c", NONE, "1122")] then ()
    else raise ERR "yulDifferentialTest" "wrong child object layout"
  val () = expect_failure "ambiguous relocated byte span for Yul object c"
    (fn () => layout read_offset "60056007fe11221122" [relocation, relocation])
  val () = expect_failure "no relocated byte span for Yul object c"
    (fn () => layout read_offset "6003feface" [relocation])
end

Definition code_reading_case_def:
  code_reading_case =
    <| case_sender := 0x2000w; case_value := 0; case_input := RawCall [];
       case_storage := []; case_peer_code := []; case_peer_storage := []; case_libraries := [];
       case_expect := ExpectReturn []; case_final := []; case_gas := []; case_logs := [];
       case_immutables := []; case_immutable_refs := []; case_memory_size := NONE;
       case_memory_image := F |>
End

Definition code_reading_program_def:
  code_reading_program =
    <| runtime_body :=
         [YulExprStmt (YulBuiltin YCodeCopy
            [YulLit (LitNumber 0w); YulLit (LitNumber 0w);
             YulBuiltin YCodeSize []]);
          YulExprStmt (YulBuiltin YReturn
            [YulLit (LitNumber 0w); YulBuiltin YCodeSize []])];
       runtime_bytes := [0x11w; 0x22w]; runtime_refs := [];
       runtime_implicit_values := []; runtime_objects := [];
       creation_program := NONE |>
End

val () = cv_auto_trans code_reading_case_def;
val () = cv_auto_trans code_reading_program_def;

Theorem runtime_reads_its_stage_code:
  FST (yul_case_execution [0xFFw] code_reading_program u
         code_reading_case 20) = Returned [0x11w; 0x22w]
Proof
  simp[yul_case_execution_def, yul_case_frame_def, code_reading_case_def,
       input_call_def, case_immutable_values_def] >>
  CONV_TAC cv_eval
QED

val child_object_program = “code_reading_program with
    <| runtime_body :=
         [YulExprStmt (YulBuiltin YDataCopy
            [YulLit (LitNumber 0w);
             YulBuiltin YDataOffset [YulLit (LitBytes [0x63w])];
             YulBuiltin YDataSize [YulLit (LitBytes [0x63w])]]);
          YulExprStmt (YulBuiltin YReturn
            [YulLit (LitNumber 0w); YulLit (LitNumber 2w)])];
       runtime_bytes := [0xFEw; 0x11w; 0x22w];
       runtime_objects := [("c", SOME 1, [0x11w; 0x22w])] |>”

Theorem runtime_copies_child_object_span:
  FST (yul_case_execution [] ^child_object_program u code_reading_case 20) =
    Returned [0x11w; 0x22w] ∧
  FST (yul_case_execution []
    (^child_object_program with runtime_objects := [("c", SOME 0, [0x11w; 0x22w])])
    u code_reading_case 20) = Diagnostic InvalidCompletion
Proof
  simp[yul_case_execution_def, yul_case_frame_def, code_reading_case_def,
       input_call_def, case_immutable_values_def, code_reading_program_def] >>
  CONV_TAC cv_eval
QED

(* Copy a runtime image, patch its immutable from appended constructor data,
 * and return it. Marker bytes around the word make a wrong copy observable. *)
Definition creation_copy_program_def:
  creation_copy_program =
    <| creation_body :=
         [YulExprStmt (YulBuiltin YCodeCopy
            [YulLit (LitNumber 64w);
             YulBuiltin YDataSize [YulLit (LitBytes [0x63w])];
             YulBuiltin YSub
               [YulBuiltin YCodeSize [];
                YulBuiltin YDataSize [YulLit (LitBytes [0x63w])]]]);
          YulExprStmt (YulBuiltin YCodeCopy
            [YulLit (LitNumber 16w);
             YulBuiltin YDataOffset [YulLit (LitBytes [0x72w])];
             YulBuiltin YDataSize [YulLit (LitBytes [0x72w])]]);
          YulExprStmt (YulBuiltin YSetImmutable
            [YulLit (LitNumber 16w); YulLit (LitBytes [0x33w]);
             YulBuiltin YMLoad [YulLit (LitNumber 64w)]]);
          YulExprStmt (YulBuiltin YReturn
            [YulLit (LitNumber 16w);
             YulBuiltin YDataSize [YulLit (LitBytes [0x72w])]])];
       creation_name := "c"; deployed_name := "r";
       creation_bytes := [0xFFw; 0x11w] ++ REPLICATE 32 0w ++ [0x22w];
       deployed_bytes := [0x11w] ++ REPLICATE 32 0w ++ [0x22w];
       deployed_offset := 1;
       creation_refs := [(3, [1])]; creation_implicit_refs := []; creation_objects := [] |>
End

Definition creation_copy_case_def:
  creation_copy_case = code_reading_case with
    case_input := Deploy [] (INR (word_to_bytes_be (42w : bytes32)))
End

val () = cv_auto_trans creation_copy_program_def;
val () = cv_auto_trans creation_copy_case_def;

Theorem creation_copies_and_patches_runtime:
  FST (yul_case_execution []
    (code_reading_program with creation_program := SOME creation_copy_program)
    u creation_copy_case 40) = Returned (word_to_bytes_be (42w : bytes32))
Proof
  simp[yul_case_execution_def, yul_case_frame_def, creation_copy_case_def, code_reading_case_def,
       input_call_def, case_immutable_values_def] >>
  CONV_TAC cv_eval
QED

Theorem creation_rejects_wrong_suffix:
  yul_creation_execution
    (creation_copy_program with creation_bytes := REPLICATE 35 0w)
    creation_copy_case (word_to_bytes_be (42w : bytes32)) 40 =
    (Diagnostic InvalidCompletion, NONE, [])
Proof
  CONV_TAC cv_eval
QED

Theorem creation_copies_runtime_before_trailing_data:
  FST (yul_case_execution []
    (code_reading_program with creation_program := SOME
      (creation_copy_program with creation_bytes :=
        creation_copy_program.creation_bytes ++ [0xAAw; 0xBBw]))
    u creation_copy_case 40) = Returned (word_to_bytes_be (42w : bytes32))
Proof
  simp[yul_case_execution_def, yul_case_frame_def, creation_copy_case_def, code_reading_case_def,
       input_call_def, case_immutable_values_def] >>
  CONV_TAC cv_eval
QED

Theorem creation_rejects_wrong_runtime_offset:
  yul_creation_execution
    (creation_copy_program with deployed_offset := 0)
    creation_copy_case (word_to_bytes_be (42w : bytes32)) 40 =
    (Diagnostic InvalidCompletion, NONE, [])
Proof
  CONV_TAC cv_eval
QED

Theorem creation_rejects_runtime_out_of_bounds:
  yul_creation_execution
    (creation_copy_program with deployed_offset := 2)
    creation_copy_case (word_to_bytes_be (42w : bytes32)) 40 =
    (Diagnostic InvalidCompletion, NONE, [])
Proof
  CONV_TAC cv_eval
QED

Theorem creation_rejects_wrong_returned_code:
  yul_creation_execution
    (creation_copy_program with creation_body :=
      [YulExprStmt (YulBuiltin YReturn
        [YulLit (LitNumber 0w); YulLit (LitNumber 0w)])])
    creation_copy_case (word_to_bytes_be (42w : bytes32)) 40 =
    (Diagnostic InvalidCompletion, NONE, [])
Proof
  CONV_TAC cv_eval
QED

fun holbuild_extra_deps (_ : string list) = ()
val () = holbuild_extra_deps [
  "../profiles/ce47f2c8e97779e7df8b844648d3c14f6e4af292/unoptimized.json",
  "../testdata/differential/shadowed_builtins.sol",
  "../testdata/differential/expected/shadowed_builtins.json",
  "../testdata/yul/expected/shadowed_builtins.json",
  "../testdata/yul/expected/shadowed_builtins-optimized.json"
]

(* This case would fail if evaluated. Gas evidence leaves it inconclusive
 * before either interpreter runs, with no agreement theorem to reuse. *)
val () = let
  val dir = "yul-gas-guard-test"
  fun read path = let val f = TextIO.openIn path
                 in TextIO.inputAll f before TextIO.closeIn f end
  fun write path text = let val f = TextIO.openOut path
                        in TextIO.output (f, text) before TextIO.closeOut f end
  val () = OS.FileSys.mkDir dir
  val () = write (dir ^ "/gas_guard.ir.json")
    (read "../testdata/yul/expected/shadowed_builtins.json")
  val () = write (dir ^ "/gas_guard.optimized.json")
    (read "../testdata/yul/expected/shadowed_builtins-optimized.json")
  val () = write (dir ^ "/suite.json")
    "{\"name\":\"gas_guard\",\"source\":\"testdata/differential/shadowed_builtins.sol\",\"contract\":\"ShadowedBuiltins\",\"artifact\":\"testdata/differential/expected/shadowed_builtins.json\",\"cases\":[{\"name\":\"probe\",\"calldata\":\"0x\",\"gas\":[1],\"expect\":{\"returned\":\"0xdead\"}}]}"
  val () = solidityDifferentialLib.with_results (dir ^ "/results.jsonl") (fn () =>
    solidityDifferentialLib.run_yul_suite_file_for_pin
      {root = "..", suite_file = "tests/" ^ dir ^ "/suite.json",
       pin = "ce47f2c8e97779e7df8b844648d3c14f6e4af292", yul_root = dir})
  val prefix = "yul-differential-result: "
  val rows = map (JSONParser.parse o JSONParser.openString o
                 (fn line => String.extract (line, size prefix, NONE)))
    (String.tokens (fn c => c = #"\n") (read (dir ^ "/results.jsonl")))
  open solidityBytecodeLib
  val cases = List.filter (fn r => string_field r "kind" = "case") rows
  val () = if length cases = 3 andalso List.all (fn r =>
      string_field r "status" = "inconclusive" andalso
      string_field r "message" = "gas observations not modelled in raw Yul" andalso
      not (Option.isSome (JSONUtil.findField r "theorem"))) cases then ()
    else raise Fail "raw Yul gas evidence was not reported as inconclusive"
  val () = List.app (fn stage =>
    if can (DB.fetch (current_theory ())) ("yul_gas_guard_probe_" ^ stage) then
      raise Fail "raw Yul gas evidence saved an agreement theorem"
    else ()) ["ir", "ir_optimized", "optimized"]
  val () = List.app (fn file => OS.FileSys.remove (dir ^ "/" ^ file))
    ["gas_guard.ir.json", "gas_guard.optimized.json", "suite.json", "results.jsonl"]
  val () = OS.FileSys.rmDir dir
in () end
