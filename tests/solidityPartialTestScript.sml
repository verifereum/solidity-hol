(* Per-function admission (testdata/frontend/partial.sol): the unsupported
 * functions of a unit, and those calling them, are marked with their reason
 * and have no procedure; the rest is checked and runs, and a call of an
 * unsupported function is refused rather than run as some other function.
 *)
Theory solidityPartialTest
Ancestors
  solidityDifferential
Libs
  solidityPrepareLib solidityImportLib cv_transLib wordsLib

fun holbuild_extra_deps (_ : string list) = ()
val () = holbuild_extra_deps [
  "../profiles/ce47f2c8e97779e7df8b844648d3c14f6e4af292/unoptimized.json",
  "../testdata/frontend/expected/partial.json",
  "../testdata/frontend/expected/propagated_refusals.json",
  "../testdata/frontend/expected/fallback_params.json",
  "../testdata/frontend/expected/creation_argument.json",
  "../testdata/frontend/expected/function_type_limits.json",
  "../testdata/frontend/expected/recursive_calldata.json",
  "../testdata/frontend/expected/binding_layout_limits.json",
  "../testdata/frontend/expected/assembly_library_reference.json",
  "../testdata/frontend/expected/fixed_point_conversions.json",
  "../testdata/frontend/expected/fixed_point_boundaries.json",
  "../testdata/frontend/expected/fixed_point_shifts.json",
  "../testdata/frontend/expected/abstract_selection.json",
  "../testdata/frontend/expected/external_function_limits.json",
  "../testdata/frontend/expected/function_value_limits.json",
  "../testdata/frontend/expected/dropped_getters.json",
  "../testdata/frontend/expected/refused_constants.json",
  "../testdata/frontend/expected/helper_contracts.json"
]

val compat_pin = "ce47f2c8e97779e7df8b844648d3c14f6e4af292";

fun read_compat {root, path} =
  solidityPrepareLib.read_artifact_for_pin {root = root, path = path, pin = compat_pin};

fun prepare_compat_contract {root, path, source, contract} =
  solidityPrepareLib.prepare_contract_artifact_for_pin
    {root = root, path = path, source = source, contract = contract, pin = compat_pin};

fun prepare_compat {root, path, source} =
  prepare_compat_contract {root = root, path = path, source = source, contract = NONE};

(* Exercise per-function admission with an unsupported expression in
 * Mid.twice, digest and the fallback. Keep using this fixture when the
 * language features in it become supported. *)
val prepared =
  let
    val path = "../testdata/frontend/expected/partial.json"
    val source = "testdata/frontend/partial.sol"
    val artifact = read_compat {root = "..", path = path}
    val unit = solidityPrepareLib.import_unit artifact source
    val abi_encode = prim_mk_const {Thy = "solidityImport", Name = "SrcAbiEncode"}
    val abi_call = prim_mk_const {Thy = "solidityImport", Name = "AbiCall"}
    val unsupported = prim_mk_const {Thy = "solidityImport", Name = "SrcUnsupportedExpr"}
    fun is_encode_call t =
      case strip_comb t of
        (ctor, [_, _, form, _, _]) =>
          aconv ctor abi_encode andalso aconv (#1 (strip_comb form)) abi_call
      | _ => false
    fun block e =
      let val [info, _, _, operands, _] = #2 (strip_comb e) in
        e |-> list_mk_comb (unsupported,
          [info, stringSyntax.fromMLstring "fixture expression is unsupported", operands])
      end
    val calls = find_terms is_encode_call unit
  in
    if length calls = 3 then
      solidityPrepareLib.prepare_unit (subst (map block calls) unit)
    else raise Fail "partial fixture: expected three encodeCall expressions"
  end;

(* add is supported. Partial.twice reaches Mid.twice by super, so
 * Partial.twice, digestTwice and callsTwice call unsupported functions,
 * whose original blockers they report. twiceValue and superTwiceValue take Mid.twice
 * as a value, through its base and through super; a value naming an
 * unsupported function reports that function's blockers too.
 * The constructor's halting assembly elaborates: it deploys the halt's bytes.
 * Once Partial.twice is unsupported its qualified calls
 * reach nothing, so neither Mid.twice nor Base.twice is among the
 * functions calls reach. The constant DIGITS and digits, which reads it,
 * elaborate through the shared fixed-byte indexed access;
 * pointer's assembly assigns a bytes local, which elaborates.
 * hookCount's local struct holds an internal function value.
 * nodeValue's local and nodeCount's new array hold a struct that recurses
 * through a dynamic array in memory, and copyTree copies one in storage;
 * all elaborate.
 * encodePair, emitPair and putPair take a memory struct across an ABI
 * boundary, which elaborates. Roles.Grant has an enum-keyed mapping, which
 * storage holds, so grantParam's storage parameter elaborates, and so does
 * grantCount's storage local, declared without a value and pointed by
 * assembly.
 * nodeModified's modifier takes such a struct in memory, which elaborates
 * too; treeTuple's tuple holds
 * a storage struct, as a reference, which elaborates. *)
val outcomes = map (fn {name, reason, ...} => (name, reason)) (#functions prepared);
fun reasons name =
  map #2 (List.filter (fn (n, _) => n = name) outcomes);
(* HOL's blocker lines are "<id>: <tag>"; the importer's name their node
 * type first ("<node type> <id>: <reason>"). *)
fun hol_blocker line =
  let
    val (id, rest) = Substring.splitl Char.isDigit (Substring.full line)
  in
    if Substring.isEmpty id orelse not (Substring.isPrefix ": " rest) then NONE
    else Option.map (fn n => (n, Substring.string (Substring.triml 2 rest)))
           (Int.fromString (Substring.string id))
  end;
fun elaboration_failure r =
  case r of
    SOME m => List.all (isSome o hol_blocker) (String.tokens (fn c => c = #"\n") m)
  | NONE => false;
fun elaboration_failure_with tag r =
  elaboration_failure r andalso String.isSubstring tag (valOf r);
val fixture_failure = elaboration_failure_with "fixture expression is unsupported";
val () =
  if reasons "add" = [NONE] andalso
     reasons "total" = [] andalso
     List.all fixture_failure (reasons "digest") andalso
     length (reasons "digest") = 1 andalso
     length (reasons "") = 2 andalso
     List.exists fixture_failure (reasons "") andalso
     List.exists (fn r => r = NONE) (reasons "") andalso
     reasons "digestTwice" = reasons "digest" andalso
     (case reasons "computedCallee" of
        [r as SOME m] =>
          elaboration_failure_with "abi decoding of these types" r andalso
          String.isSubstring "unsupported new expression" m andalso
          not (String.isSubstring "type annotation mismatch" m) andalso
          not (String.isSubstring ".length of this" m) andalso
          not (String.isSubstring "unsupported callee" m)
      | _ => false) andalso
     (case reasons "twice" of
        [r] => fixture_failure r andalso
               List.all (fn name => reasons name = [r])
                 ["callsTwice", "twiceValue", "superTwiceValue"]
      | _ => false) andalso
     reasons "digits" = [NONE] andalso
     reasons "pointer" = [NONE] andalso
     reasons "hookCount" = [NONE] andalso
     reasons "nodeValue" = [NONE] andalso
     reasons "nodeCount" = [NONE] andalso
     reasons "copyTree" = [NONE] andalso
     reasons "encodePair" = [NONE] andalso
     reasons "emitPair" = [NONE] andalso
     reasons "putPair" = [NONE] andalso
     reasons "grantCount" = [NONE] andalso
     reasons "grantParam" = [NONE] andalso
     reasons "nodeModified" = [NONE] andalso
     reasons "treeTuple" = [NONE] andalso
     length outcomes = 23
  then ()
  else raise Fail ("unexpected function outcomes: " ^
    String.concatWith "; " (map (fn (n, r) => n ^ " " ^
      (case r of SOME m => m | NONE => "supported")) outcomes));

(* Public constants whose initializers fold through fractional intermediates
 * elaborate, so no getter is dropped and the rest is admitted
 * (testdata/frontend/dropped_getters.sol). *)
val () =
  let
    val functions = #functions (#prepared (prepare_compat
      {root = "..", path = "../testdata/frontend/expected/dropped_getters.json",
       source = "testdata/frontend/dropped_getters.sol"}))
    fun reasons name =
      map #reason (List.filter (fn {name = n, ...} => n = name) functions)
  in
    if reasons "HALF" = [] andalso reasons "THIRD" = [] andalso reasons "add" = [NONE]
    then ()
    else raise Fail ("dropped getters: unexpected outcomes " ^
      String.concatWith "; " (map (fn {name, reason, ...} => name ^ " " ^
        (case reason of SOME m => m | NONE => "supported")) functions))
  end;

(* A public constant whose initializer fails to elaborate loses its getter,
 * with the blockers at nodes of its own initializer, and the rest is
 * admitted. No initializer the compiler accepts is known to fail, so HALF
 * and THIRD get distinct rejected initializers in the imported unit. *)
val () =
  let
    val path = "../testdata/frontend/expected/dropped_getters.json"
    val source = "testdata/frontend/dropped_getters.sol"
    val artifact = read_compat {root = "..", path = path}
    val unit = solidityPrepareLib.import_unit artifact source
    fun constant name t =
      pairSyntax.is_pair t andalso
      let val v = #1 (pairSyntax.dest_pair t) in
        TypeBase.is_record v andalso
        (case List.find (fn (f, _) => f = "var_name") (#2 (TypeBase.dest_record v)) of
           SOME (_, n) => stringSyntax.is_string_literal n andalso
                          stringSyntax.fromHOLstring n = name
         | NONE => false)
      end
    fun reject_initializer name =
      let
        val expr = #2 (pairSyntax.dest_pair (find_term (constant name) unit))
        val info = hd (#2 (strip_comb expr))
        val message = "rejected " ^ name ^ " initializer"
        val blocked = list_mk_comb
          (prim_mk_const {Thy = "solidityImport", Name = "SrcUnsupportedExpr"},
           [info, stringSyntax.fromMLstring message, listSyntax.mk_nil (type_of expr)])
        val node = numSyntax.int_of_term (#2 (valOf (List.find (fn (f, _) => f = "node_id")
                     (#2 (TypeBase.dest_record info)))))
      in
        (expr |-> blocked, Int.toString node ^ ": " ^ message)
      end
    val (half, half_reason) = reject_initializer "HALF"
    val (third, third_reason) = reject_initializer "THIRD"
    fun field name t = #2 (valOf (List.find (fn (f, _) => f = name)
                                   (#2 (TypeBase.dest_record t))))
    val half_id = field "node_id" (field "var_info"
      (#1 (pairSyntax.dest_pair (find_term (constant "HALF") unit))))
    val third_expr = #2 (pairSyntax.dest_pair (find_term (constant "THIRD") unit))
    val third_info = hd (#2 (strip_comb third_expr))
    val alias = third_expr |-> “SrcIdentifier ^third_info "HALF" ^half_id "t_uint256"”
    fun check replacement expected =
      let
        val functions = #functions (solidityPrepareLib.prepare_unit
          (subst [half, replacement] unit))
        fun reasons name =
          map #reason (List.filter (fn {name = n, ...} => n = name) functions)
      in
        case (reasons "HALF", reasons "THIRD", reasons "add") of
          ([SOME h], [SOME t], [NONE]) =>
            if h = half_reason andalso t = expected then ()
            else raise Fail ("dropped getters: reasons " ^ h ^ " / " ^ t)
        | _ => raise Fail "dropped getters: unexpected outcomes"
      end
  in
    check third third_reason;
    check alias half_reason
  end;

(* A unit whose helper contract a concrete contract embeds, selected without a
 * contract name, prepares with every function and its creation supported
 * (testdata/frontend/helper_*.sol). *)
val () =
  List.app (fn name =>
    let
      val {functions, creation, ...} = #prepared (prepare_compat
        {root = "..", path = "../testdata/frontend/expected/helper_contracts.json",
         source = "testdata/frontend/helper_" ^ name ^ ".sol"})
    in
      if List.all (fn {reason, ...} => reason = NONE) functions andalso null creation
      then ()
      else raise Fail ("helper_" ^ name ^ ": not admitted: " ^
             String.concatWith "; " (map (fn {name, reason, ...} => name ^ " " ^
               (case reason of SOME m => m | NONE => "supported")) functions @ creation))
    end)
    ["creation_code", "runtime_code", "free_function", "unused_abstract", "library"];

(* type(C).name embeds no code, so that unit keeps two deployable contracts
 * and is refused with that reason (testdata/frontend/helper_name.sol). *)
val () =
  (ignore (prepare_compat
     {root = "..", path = "../testdata/frontend/expected/helper_contracts.json",
      source = "testdata/frontend/helper_name.sol"});
   raise Fail "helper_name: unexpectedly prepared")
  handle solidityPrepareLib.PreparationError (_, message) =>
    if String.isSubstring "more than one contract" message then ()
    else raise Fail ("helper_name: wrong reason: " ^ message);

Definition partial_program_def:
  partial_program = ^(#program prepared)
End

val () = cv_auto_trans partial_program_def;

Definition partial_call_def:
  partial_call data =
    call_contract 1000 partial_program 0 FEMPTY
      (differential_frame (n2w 0x1212) 0 data)
      (differential_world empty_accounts)
End

val () = cv_auto_trans partial_call_def;

fun selector hex =
  map (fn i => “n2w ^(numSyntax.term_of_int
         (valOf (StringCvt.scanString (Int.scan StringCvt.HEX)
                   (String.substring (hex, 2 * i, 2))))) : word8”)
    (List.tabulate (4, I));
fun with_word hex n =
  listSyntax.mk_list (selector hex, “:word8”) |> (fn s =>
    “^s ++ word_to_bytes (n2w ^(numSyntax.term_of_int n) : bytes32) T”);

(* add runs: add(5) returns 5. *)
Theorem partial_add_runs:
  ∃w. partial_call ^(with_word "1003e2d2" 5) =
      ContractReturned (word_to_bytes (5w : bytes32) T) w
Proof
  CONV_TAC (QUANT_CONV (LAND_CONV cv_eval)) >> simp[] >> EVAL_TAC
QED

(* twice is refused, not run as Base.twice (10) or with Mid.twice skipped. *)
Theorem partial_twice_refused:
  partial_call ^(with_word "3cf3bbf4" 5) = ContractInvalid "unknown procedure"
Proof
  CONV_TAC (LAND_CONV cv_eval) >> REFL_TAC
QED

Theorem partial_digest_refused:
  partial_call (^(listSyntax.mk_list (selector "1b27a36f", “:word8”)) ++
                word_to_bytes (32w : bytes32) T ++ REPLICATE 32 0w) =
  ContractInvalid "unknown procedure"
Proof
  CONV_TAC (LAND_CONV cv_eval) >> REFL_TAC
QED

Theorem partial_calls_twice_refused:
  partial_call ^(with_word "b8afe286" 5) = ContractInvalid "unknown procedure"
Proof
  CONV_TAC (LAND_CONV cv_eval) >> REFL_TAC
QED

(* Neither value of Mid.twice runs as Base.twice or another procedure. *)
Theorem partial_twice_value_refused:
  partial_call ^(with_word "2b2ed440" 5) = ContractInvalid "unknown procedure"
Proof
  CONV_TAC (LAND_CONV cv_eval) >> REFL_TAC
QED

Theorem partial_super_twice_value_refused:
  partial_call ^(with_word "44b6cff6" 5) = ContractInvalid "unknown procedure"
Proof
  CONV_TAC (LAND_CONV cv_eval) >> REFL_TAC
QED

(* Both the constant getter and digits return bytes16(bytes1("0")). *)
Theorem partial_constant_getter_runs:
  ∃w. partial_call ^(listSyntax.mk_list (selector "d0263f8c", “:word8”)) =
      ContractReturned (48w :: REPLICATE 31 0w) w
Proof
  CONV_TAC (QUANT_CONV (LAND_CONV cv_eval)) >> simp[] >> EVAL_TAC
QED

Theorem partial_digits_runs:
  ∃w. partial_call ^(listSyntax.mk_list (selector "9e20437c", “:word8”)) =
      ContractReturned (48w :: REPLICATE 31 0w) w
Proof
  CONV_TAC (QUANT_CONV (LAND_CONV cv_eval)) >> simp[] >> EVAL_TAC
QED

(* pointer's block points b at address 0, the scratch space; memory is
 * bytes, so that is a pointer like any other, and p's 0 is returned. *)
Theorem partial_pointer_runs:
  ∃w. partial_call (^(listSyntax.mk_list (selector "8a237e56", “:word8”)) ++
                    word_to_bytes (32w : bytes32) T ++ REPLICATE 32 0w) =
      ContractReturned (REPLICATE 32 0w) w
Proof
  CONV_TAC (QUANT_CONV (LAND_CONV cv_eval)) >> simp[] >> EVAL_TAC
QED

(* Unknown calldata reaches the unsupported fallback, which refuses rather
 * than reverting as a contract without one would. *)
Theorem partial_fallback_refused:
  partial_call [1w; 2w; 3w; 4w] = ContractInvalid "unknown procedure"
Proof
  CONV_TAC (LAND_CONV cv_eval) >> REFL_TAC
QED

(* The constructor's assembly stop ends the creation with no data, so the
 * contract deploys empty code. *)
Theorem partial_creation_deploys_halt:
  ∃w. deploy_contract 1000 partial_program 0 (differential_frame (n2w 0x1212) 0 [])
        (differential_world empty_accounts) = ContractReturned [] w
Proof
  CONV_TAC (QUANT_CONV (LAND_CONV cv_eval)) >> simp[]
QED

(* A fallback taking the calldata as bytes and returning bytes
 * (testdata/frontend/fallback_params.sol) runs beside add: a call reaching
 * it returns the calldata itself as the return data, not ABI encoded. *)
val fallback_prepared = #prepared (prepare_compat
  {root = "..", path = "../testdata/frontend/expected/fallback_params.json",
   source = "testdata/frontend/fallback_params.sol"});

val fallback_outcomes =
  map (fn {name, reason, ...} => (name, reason)) (#functions fallback_prepared);
val () =
  if (case fallback_outcomes of
        [("add", NONE), ("", NONE)] => true
      | _ => false)
  then ()
  else raise Fail ("unexpected fallback_params outcomes: " ^
    String.concatWith "; " (map (fn (n, r) => n ^ " " ^
      (case r of SOME m => m | NONE => "supported")) fallback_outcomes));

Definition fallback_params_program_def:
  fallback_params_program = ^(#program fallback_prepared)
End

val () = cv_auto_trans fallback_params_program_def;

Definition fallback_params_call_def:
  fallback_params_call data =
    call_contract 1000 fallback_params_program 0 FEMPTY
      (differential_frame (n2w 0x1212) 0 data)
      (differential_world empty_accounts)
End

val () = cv_auto_trans fallback_params_call_def;

(* add(2, 3) returns 5. *)
Theorem fallback_params_add_runs:
  ∃w. fallback_params_call (^(listSyntax.mk_list (selector "771602f7", “:word8”)) ++
                            word_to_bytes (2w : bytes32) T ++
                            word_to_bytes (3w : bytes32) T) =
      ContractReturned (word_to_bytes (5w : bytes32) T) w
Proof
  CONV_TAC (QUANT_CONV (LAND_CONV cv_eval)) >> simp[] >> EVAL_TAC
QED

Theorem fallback_params_fallback_echoes:
  (∃w. fallback_params_call [1w; 2w; 3w; 4w; 5w] =
       ContractReturned [1w; 2w; 3w; 4w; 5w] w) ∧
  (∃w. fallback_params_call [] = ContractReturned [] w)
Proof
  CONV_TAC (BINOP_CONV (QUANT_CONV (LAND_CONV cv_eval))) >> simp[]
QED

(* Both constructor bodies elaborate, and so does readString, which the
 * base-constructor argument calls, with its dynamic ABI decoding. *)
val creation_prepared = #prepared (prepare_compat
  {root = "..", path = "../testdata/frontend/expected/creation_argument.json",
   source = "testdata/frontend/creation_argument.sol"});

val creation_outcomes =
  map (fn {name, reason, ...} => (name, reason)) (#functions creation_prepared);
val () =
  if List.filter (fn (n, _) => n = "") creation_outcomes =
       [("", NONE), ("", NONE)] andalso
     List.filter (fn (n, _) => n = "value") creation_outcomes = [("value", NONE)] andalso
     List.filter (fn (n, _) => n = "readString") creation_outcomes =
       [("readString", NONE)]
  then ()
  else raise Fail "unexpected creation_argument function outcomes";

Definition creation_argument_unit_def:
  creation_argument_unit = ^(#unit creation_prepared)
End

val () = cv_auto_trans creation_argument_unit_def;

Theorem creation_argument_constructor_bodies_supported:
  MAP unsupported_creation creation_argument_unit.unit_contracts = [F]
Proof
  EVAL_TAC
QED

Definition creation_argument_program_def:
  creation_argument_program = ^(#program creation_prepared)
End

val () = cv_auto_trans creation_argument_program_def;

Theorem creation_argument_value_runs:
  ∃w. call_contract 1000 creation_argument_program 0 FEMPTY
        (differential_frame (n2w 0x1212) 0
          ^(listSyntax.mk_list (selector "3fa4f245", “:word8”)))
        (differential_world empty_accounts) =
      ContractReturned (word_to_bytes (7w : bytes32) T) w
Proof
  CONV_TAC (QUANT_CONV (LAND_CONV cv_eval)) >> simp[] >> EVAL_TAC
QED

(* With every creation procedure supported, a deployment without encoded
 * constructor arguments reverts in their decoding, as solc's does. *)
Theorem creation_argument_empty_deploy_reverts:
  ∃w. deploy_contract 1000 creation_argument_program 0
        (differential_frame (n2w 0x1212) 0 [])
        (differential_world empty_accounts) = ContractReverted [] w
Proof
  CONV_TAC (QUANT_CONV (LAND_CONV cv_eval)) >> simp[]
QED

(* Internal function values support local calls, equality and inline
 * assembly references. Calldata structs still require ABI-encodable fields. *)
val limits_prepared = #prepared (prepare_compat
  {root = "..", path = "../testdata/frontend/expected/function_type_limits.json",
   source = "testdata/frontend/function_type_limits.sol"});

val limits_outcomes =
  map (fn {name, reason, ...} => (name, reason)) (#functions limits_prepared);
fun limits_reasons name =
  map #2 (List.filter (fn (n, _) => n = name) limits_outcomes);
val () =
  if limits_reasons "local" = [NONE] andalso
     limits_reasons "inc" = [NONE] andalso
     limits_reasons "compares" = [NONE] andalso
     limits_reasons "inAssembly" = [NONE] andalso
     (case limits_reasons "fromCalldata" of
        [SOME why] => String.isSubstring "unsupported declaration" why
      | _ => false) andalso
     length limits_outcomes = 5
  then ()
  else raise Fail ("unexpected function_type_limits outcomes: " ^
    String.concatWith "; " (map (fn (n, r) => n ^ " " ^
      (case r of SOME m => m | NONE => "supported")) limits_outcomes));

Definition limits_program_def:
  limits_program = ^(#program limits_prepared)
End

val () = cv_auto_trans limits_program_def;

Definition limits_call_def:
  limits_call data =
    call_contract 1000 limits_program 0 FEMPTY
      (differential_frame (n2w 0x1212) 0 data)
      (differential_world empty_accounts)
End

val () = cv_auto_trans limits_call_def;

(* local(4) calls inc through a function value and returns 5. *)
Theorem limits_local_runs:
  ∃w. limits_call ^(with_word "183d1e0c" 4) =
      ContractReturned (word_to_bytes (5w : bytes32) T) w
Proof
  CONV_TAC (QUANT_CONV (LAND_CONV cv_eval)) >> simp[] >> EVAL_TAC
QED

Theorem limits_compares_runs:
  ∃w. limits_call ^(listSyntax.mk_list (selector "df6b2ec9", “:word8”)) =
      ContractReturned (word_to_bytes (1w : bytes32) T) w
Proof
  CONV_TAC (QUANT_CONV (LAND_CONV cv_eval)) >> simp[] >> EVAL_TAC
QED

(* These declarations reach layouts that the core does not represent. *)
val binding_limits_prepared = #prepared (prepare_compat
  {root = "..", path = "../testdata/frontend/expected/binding_layout_limits.json",
   source = "testdata/frontend/binding_layout_limits.sol"});

val binding_limits_outcomes =
  map (fn {name, reason, ...} => (name, reason)) (#functions binding_limits_prepared);

fun check_fixture_outcomes fixture expected outcomes =
  if length outcomes = length expected andalso
     List.all (fn outcome => mem outcome outcomes) expected then ()
  else
    let
      val observed = map (fn (name, reason) =>
        name ^ ": " ^ Option.getOpt (reason, "supported")) outcomes
    in
      raise Fail ("unexpected " ^ fixture ^ " outcomes:\n" ^
                  String.concatWith "\n" observed)
    end;

val binding_limit_blockers =
  [("fixedArray", SOME "38: unsupported new expression"),
   ("fixedStruct", SOME "52: unsupported declaration"),
   ("fixedAbi", SOME ("64: unsupported ABI parameter or return type\n" ^
                     "64: unsupported parameter or return type")),
   ("length", SOME "76: unsupported parameter or return type"),
   ("directFixedCall", SOME ("87: unsupported parameter type\n" ^
                            "86: unsupported new expression")),
   ("indirectFixedCall", SOME ("112: unsupported call of a function value\n" ^
                              "111: unsupported new expression")),
   ("fixedResult", SOME ("128: unsupported parameter or return type\n" ^
                        "125: unsupported new expression")),
   ("directFixedReturn", SOME "134: unsupported parameter type"),
   ("indirectFixedReturn", SOME "153: unsupported call of a function value"),
   ("calldataFunctions", SOME "167: unsupported parameter or return type"),
   ("withCalldataModifier", SOME ("183: unsupported modifier parameter type\n" ^
                                  "187: unsupported parameter type")),
   ("fixedExternalCall", SOME ("204: unsupported external call\n" ^
                              "203: unsupported type conversion")),
   ("fixedExternalResult", SOME "217: unsupported external call"),
   ("fixedCaughtResult", SOME "230: unsupported external call"),
   ("fixedGetterResult", SOME ("254: unsupported external call\n" ^
                              "254: call with this argument count")),
   ("fixedCaughtGetter", SOME ("267: unsupported external call\n" ^
                              "267: call with this argument count")),
   ("fixedGetterKey", SOME ("295: unsupported external call\n" ^
                           "295: call with this argument count\n" ^
                           "294: unsupported type conversion")),
   ("fixedStructDelete", SOME ("312: unsupported declaration\n" ^
                              "314: delete of this type or location")),
   ("withFixedModifier", SOME ("345: unsupported modifier parameter type\n" ^
                              "352: unsupported new expression")),
   ("fixedFunctionValueCall", SOME "375: unsupported external function value call"),
   ("fixedAttachedReceiver", SOME "383: unsupported receiver type"),
   ("fixedStorageCopy", SOME "391: storage copy of this type"),
   ("fixedStoragePush", SOME "401: storage copy of this type"),
   ("fixedTupleCopy", SOME "413: storage copy of this type"),
   ("fixedArrayCopy", SOME "427: unsupported declaration"),
   ("observe", SOME "445: unsupported parameter or return type"),
   ("supported", NONE)];

val () =
  check_fixture_outcomes "binding_layout_limits" binding_limit_blockers binding_limits_outcomes;

(* Implicit conversions to fixed-point types, which the compiler accepts in
 * functions it leaves out of its code, reach the conversion refusal. *)
val fixed_conversions_prepared = #prepared (prepare_compat
  {root = "..", path = "../testdata/frontend/expected/fixed_point_conversions.json",
   source = "testdata/frontend/fixed_point_conversions.sol"});

val fixed_conversions_outcomes =
  map (fn {name, reason, ...} => (name, reason)) (#functions fixed_conversions_prepared);

fun fixed_conversion_refused name =
  List.exists (fn (n, reason) =>
    n = name andalso
    (case reason of
       SOME why => String.isSubstring "type conversion between these types" why
     | NONE => false))
    fixed_conversions_outcomes;

val () =
  if List.all fixed_conversion_refused
       ["intToFixedReturn", "intToFixedLocal", "fixedWiden", "fixedCompare"] andalso
     List.exists (fn item => item = ("supported", NONE)) fixed_conversions_outcomes
  then ()
  else raise Fail ("unexpected fixed_point_conversions outcomes: " ^
    String.concatWith "; " (map (fn (n, r) => n ^ " " ^
      (case r of SOME m => m | NONE => "supported")) fixed_conversions_outcomes));

val () =
  let
    val {prepared, ...} = prepare_compat
      {root = "..", path = "../testdata/frontend/expected/fixed_point_boundaries.json",
       source = "testdata/frontend/fixed_point_boundaries.sol"}
    fun diagnostic line =
      case hol_blocker line of
        SOME blocker => blocker
      | NONE => raise Fail ("expected an elaboration blocker: " ^ line)
    fun format blockers =
      String.concatWith "; " (map (fn (id, reason) => Int.toString id ^ ": " ^ reason) blockers)
    val outcomes = map (fn {name, reason, ...} =>
      (name, case reason of NONE => []
             | SOME lines => map diagnostic (String.fields (fn c => c = #"\n") lines)))
      (#functions prepared)
    fun check (name, expected) =
      case List.find (fn (n, _) => n = name) outcomes of
        SOME (_, actual) =>
          if actual = expected then ()
          else raise Fail (name ^ ": expected [" ^ format expected ^
                           "], got [" ^ format actual ^ "]")
      | NONE => raise Fail (name ^ ": no function outcome")
  in
    List.app check
      [("rational", [(27, "rational number value")]),
       ("conditional", [(46, "unsupported conditional type"), (45, "unsupported struct constructor")]),
       ("inlineArray", [(58, "unsupported inline array")]),
       ("structConstructor", [(69, "unsupported struct constructor")]),
       ("encodeCall", [(87, "abi encoding of this type")]),
       ("encodeStruct", [(97, "abi encoding of this type")]),
       ("requireError", [(112, "require does not match the error")]),
       ("revertError", [(123, "revert does not match the error")]),
       ("emitEvent", [(133, "unsupported event parameter type")]),
       ("supported", [])]
  end;

(* The fixed-point shifts solc accepts in functions it leaves out are refused,
 * leaving only those functions unsupported. *)
val fixed_shifts_outcomes =
  map (fn {name, reason, ...} => (name, reason))
    (#functions (#prepared (prepare_compat
      {root = "..", path = "../testdata/frontend/expected/fixed_point_shifts.json",
       source = "testdata/frontend/fixed_point_shifts.sol"})));

fun fixed_shift_refused (name, why) =
  List.exists (fn (n, SOME reason) => n = name andalso String.isSubstring why reason
                | _ => false)
    fixed_shifts_outcomes;

val () =
  if fixed_shift_refused ("shift", "unsupported binary operator >>>") andalso
     fixed_shift_refused ("shiftAssign", "unsupported assignment operator >>>=") andalso
     List.exists (fn item => item = ("supported", NONE)) fixed_shifts_outcomes
  then ()
  else raise Fail ("unexpected fixed_point_shifts outcomes: " ^
    String.concatWith "; " (map (fn (n, r) => n ^ " " ^
      (case r of SOME m => m | NONE => "supported")) fixed_shifts_outcomes));

val () =
  let
    val {prepared, ...} = prepare_compat
      {root = "..", path = "../testdata/frontend/expected/assembly_library_reference.json",
       source = "testdata/frontend/assembly_library_reference.sol"}
    val outcomes = map (fn {name, reason, ...} => (name, reason)) (#functions prepared)
  in
    if List.exists (fn (name, SOME reason) => name = "libraryWord" andalso
                        String.isSubstring "bare library reference in inline assembly" reason
                     | _ => false) outcomes andalso
       List.exists (fn item => item = ("supported", NONE)) outcomes
    then ()
    else raise Fail "unexpected admission of the bare assembly library reference"
  end;

(* Selecting an abstract contract is refused: it has no bytecode, a bodyless
 * modifier and a fixed-point getter, which solc compiles since it generates
 * no code for it. *)
val () =
  let
    val reasons =
      (ignore (prepare_compat_contract
         {root = "..", path = "../testdata/frontend/expected/abstract_selection.json",
          source = "testdata/frontend/abstract_selection.sol",
          contract = SOME "AbstractSelection"});
       "")
      handle solidityPrepareLib.PreparationError (_, message) => message
  in
    if List.all (fn r => String.isSubstring r reasons)
         ["abstract contract has no bytecode", "modifier without a body", "getter type",
          "duplicate node ids"]
    then () else raise Fail ("abstract selection: " ^ reasons)
  end;

(* A function value can be called normally and through try/catch. *)
val external_limits_prepared = #prepared (prepare_compat
  {root = "..", path = "../testdata/frontend/expected/external_function_limits.json",
   source = "testdata/frontend/external_function_limits.sol"});

val external_limits_outcomes =
  map (fn {name, reason, ...} => (name, reason)) (#functions external_limits_prepared);

val () =
  if List.length external_limits_outcomes = 3 andalso
     List.exists (fn item => item = ("readsStored", NONE)) external_limits_outcomes andalso
     List.exists (fn item => item = ("callsExternal", NONE)) external_limits_outcomes andalso
     List.exists (fn item => item = ("catchesExternal", NONE)) external_limits_outcomes
  then ()
  else raise Fail ("unexpected external_function_limits outcomes: " ^
    String.concatWith "; " (map (fn (n, r) => n ^ " " ^
      (case r of SOME m => m | NONE => "supported")) external_limits_outcomes));

(* check has a calldata struct parameter holding an internal function, which
 * the core does not represent, so check is unsupported with its own reason.
 * baseValue and superValue take it as a value, through its base and through
 * super, and are unsupported because the value names an unsupported
 * function. *)
val value_limits_prepared = #prepared (prepare_compat
  {root = "..", path = "../testdata/frontend/expected/function_value_limits.json",
   source = "testdata/frontend/function_value_limits.sol"});

val value_limits_outcomes =
  map (fn {name, reason, ...} => (name, reason)) (#functions value_limits_prepared);
fun value_limits_reasons name =
  map #2 (List.filter (fn (n, _) => n = name) value_limits_outcomes);
val () =
  if value_limits_reasons "supported" = [NONE] andalso
     List.all (elaboration_failure_with "unsupported parameter or return type")
       (value_limits_reasons "check") andalso
     length (value_limits_reasons "check") = 1 andalso
     value_limits_reasons "baseValue" = value_limits_reasons "check" andalso
     value_limits_reasons "superValue" = value_limits_reasons "check" andalso
     length value_limits_outcomes = 4
  then ()
  else raise Fail ("unexpected function_value_limits outcomes: " ^
    String.concatWith "; " (map (fn (n, r) => n ^ " " ^
      (case r of SOME m => m | NONE => "supported")) value_limits_outcomes));

val () =
  let
    val source = "testdata/frontend/refused_constants.sol"
    val path = "../testdata/frontend/expected/refused_constants.json"
    val {artifact, prepared = {functions, program_def, creation, ...}} =
      prepare_compat {root = "..", path = path, source = source}
    val unit = solidityPrepareLib.import_unit artifact source
    fun cv t = rhs (concl (cv_eval t))
    val scalar = [(6, "unsupported type conversion")]
    val flag = [(12, "unsupported type conversion"), (16, "unsupported type conversion")]
    val late = [(26, "unsupported type conversion"), (30, "unsupported type conversion")]
    val own = [(45, "unsupported type conversion"), (49, "unsupported type conversion")]
    fun lines bs = map (fn (id, tag) => Int.toString id ^ ": " ^ tag) bs
    fun outcome name =
      case List.filter (fn {name = n, ...} => name = n) functions of
        [{reason, ...}] => reason
      | _ => raise Fail (name ^ ": expected one function outcome")
    val () = List.app (fn (name, bs) =>
      if outcome name = SOME (String.concatWith "\n" (lines bs)) then ()
      else raise Fail (name ^ ": " ^ getOpt (outcome name, "admitted")))
      [("scalar", scalar), ("flag", flag), ("transitiveFlag", flag),
       ("mixed", flag @ late), ("both", own @ flag), ("repeated", flag)]
    val () =
      if outcome "supported" = NONE andalso null creation then ()
      else raise Fail "unrelated code refused"
    val refused = “[AstId 7; AstId 18; AstId 21; AstId 32; AstId 35; AstId 40;
                    AstId 54; AstId 59]”
    val program = rhs (concl program_def)
    val ids_ok = rhs (concl (EVAL
      “LENGTH (^program).procedures = 2 ∧
       EVERY (λid. MEM id (^program).unsupported_procedures ∧
                   ¬MEM id (MAP (λp. p.procedure_id) (^program).procedures))
             ^refused”))
    val () = if aconv ids_ok T then () else raise Fail "refused constant has a procedure"
    val raw = cv “elaborate_unit_reason ^unit”
    val raw_blockers = #1 (listSyntax.dest_list (#1 (sumSyntax.dest_inr raw)))
    fun blocker t =
      let val (id, tag) = pairSyntax.dest_pair t
      in (numSyntax.int_of_term id, stringSyntax.fromHOLstring tag) end
    val observed = map blocker raw_blockers
    val expected = scalar @ flag @ late @ own
    val () =
      if List.all (fn b => mem b observed) expected andalso
         List.all (fn b => mem b expected) observed then ()
      else raise Fail ("raw constant blockers: " ^ term_to_string raw)
    val isolated = rhs (concl (EVAL
      “^unit with unit_contracts := MAP (λc. c with contract_functions :=
        MAP (λf. if f.fn_name = "supported" ∨ f.fn_name = "transitiveFlag" then f
                 else f with fn_unsupported := SOME "excluded for raw case")
            c.contract_functions) (^unit).unit_contracts”))
    val transitive_raw = cv “elaborate_unit_reason ^isolated”
    val () =
      if aconv transitive_raw
        “INR [(12, "unsupported type conversion"); (16, "unsupported type conversion")] :
         core_program + (num # string) list” then ()
      else raise Fail ("isolated raw transitiveFlag: " ^ term_to_string transitive_raw)
    (* Solc rejects this use during codegen, so test creation on the imported unit. *)
    val initialized = rhs (concl (EVAL
      “^unit with unit_contracts := MAP (λc. c with contract_initializers :=
        [(61, SrcIdentifier
                <| node_id := 122; node_location :=
                   <| loc_start := 0; loc_length := 0; loc_source := 0 |> |>
                "C" 21 "t_bool")]) (^unit).unit_contracts”))
    val () =
      if #creation (solidityPrepareLib.prepare_unit initialized) = lines flag then ()
      else raise Fail "creation did not preserve the referenced constant's blockers"
    val untyped = rhs (concl (EVAL
      “^unit with unit_contracts := MAP (λc. c with contract_constants :=
        MAP (λ(v, e). (if v.var_info.node_id = 18 then
                        v with var_type_name := SrcUnsupportedTypeName
                          <| node_id := 8; node_location :=
                             <| loc_start := 0; loc_length := 0; loc_source := 0 |> |>
                          "fixture constant type"
                      else v, e)) c.contract_constants) (^unit).unit_contracts”))
    val untyped_raw = cv “elaborate_unit_reason ^untyped”
    val untyped_reference = cv “ALOOKUP (unit_elaboration_failures F ^untyped) 93”
  in
    if aconv untyped_raw “INR [(8, "fixture constant type")] : core_program + (num # string) list” andalso
       aconv untyped_reference “SOME [(8, "fixture constant type")]” then ()
    else raise Fail ("untyped constant: " ^ term_to_string untyped_raw ^ " / " ^
                     term_to_string untyped_reference)
  end;

val () =
  let
    val source = "testdata/frontend/propagated_refusals.sol"
    val artifact = read_compat
      {root = "..", path = "../testdata/frontend/expected/propagated_refusals.json"}
    fun prepare name = solidityPrepareLib.prepare_contract_source artifact source (SOME name)
    val {functions, unit_def, ...} = prepare "PropagatedRefusals"
    fun outcome name =
      case List.filter (fn {name = n, ...} => n = name) functions of
        [{reason, ...}] => reason
      | _ => raise Fail (name ^ ": expected one function outcome")
    val original = outcome "refused"
    val () =
      if elaboration_failure_with "unsupported new expression" original andalso
         length (String.tokens (fn c => c = #"\n") (valOf original)) = 1
      then () else raise Fail "expected one allocation blocker"
    val () = List.app (fn name =>
      if outcome name = original then ()
      else raise Fail (name ^ ": " ^ getOpt (outcome name, "admitted")))
      ["twice", "value", "attached", "storageMember", "memoryMember", "memoryDestination"]
    val () = if outcome "supported" = NONE then () else raise Fail "supported function refused"
    val strict_unit = lhs (concl unit_def)
    val named_call = rhs (concl (cv_eval
      “ALOOKUP (unit_elaboration_failures T ^strict_unit) 169”))
    val () =
      if aconv named_call “SOME [(17, "12: unsupported new expression");
                                 (163, "unsupported new expression")]”
      then () else raise Fail ("namedCall blockers: " ^ term_to_string named_call)
    val (constructor_unit, import_blockers) =
      solidityImportLib.import_contract_artifact_unit_blockers
        artifact source (SOME "RefusedConstructor")
    val () =
      if null import_blockers then ()
      else raise Fail "constructor unexpectedly refused at import"
    (* Exercise the unit-level fallback after preparation marks the constructor. *)
    val marked_constructor_reason = rhs (concl (EVAL
      “elaborate_unit_reason
         (^constructor_unit with unit_contracts :=
           MAP (λc. c with contract_functions :=
             MAP (λf. f with fn_unsupported := SOME "180: unsupported new expression")
               c.contract_functions) (^constructor_unit).unit_contracts) =
       INR [(188, "180: unsupported new expression")]”))
    val () =
      if aconv marked_constructor_reason “T” then ()
      else raise Fail "expected the marked constructor's original blocker"
  in
    (ignore (prepare "RefusedConstructor"); raise Fail "constructor unexpectedly admitted")
    handle solidityPrepareLib.PreparationError (solidityPrepareLib.UnsupportedLowering, reason) =>
      if String.isSubstring "unsupported new expression" reason andalso
         not (String.isSubstring "no supported function or creation" reason)
      then () else raise Fail ("constructor: " ^ reason)
  end;

val () =
  let
    val {functions, ...} = #prepared (prepare_compat
      {root = "..", path = "../testdata/frontend/expected/recursive_calldata.json",
       source = "testdata/frontend/recursive_calldata.sol"})
    val outcomes = map (fn {name, reason, ...} => (name, reason)) functions
    val expected =
      [("forge", SOME "47: unsupported parameter or return type"),
       ("readRoot", SOME "57: unsupported declaration"),
       ("callReader", SOME "72: unsupported parameter type\n71: unsupported parameter type"),
       ("callValue", SOME ("95: unsupported call of a function value\n" ^
                          "94: unsupported parameter type")),
       ("modified", SOME ("39: unsupported modifier parameter type\n" ^
                         "102: unsupported parameter type")),
       ("discardMember", SOME ("121: unsupported parameter or return type\n" ^
                              "118: unsupported receiver type")),
       ("conditional", SOME ("150: unsupported parameter or return type\n" ^
                            "145: unsupported conditional type")),
       ("read", SOME "20: unsupported parameter or return type"),
       ("supported", NONE)]
  in
    check_fixture_outcomes "recursive_calldata" expected outcomes
  end;
