Theory solidityElabBuiltins
Ancestors solidityImport solidityEvaluator solidityElabBase solidityElabCalls
Libs cv_transLib wordsLib solidityElabLib

val () = monadsyntax.enable_monad "elab_rule";
val () = monadsyntax.enable_monadsyntax ();

(* A failure without a message has no argument evaluation or encoding. *)
Definition builtin_failure_def:
  builtin_failure builtin =
    if builtin = AssertBuiltin then PanicStmt 1 else
    RevertStmt (ConstantAtom (BytesValue []))
End

(* A builtin's operands as conversion targets: a value operand to its type,
 * one read in place as encoded for its type. *)
Definition builtin_targets_def:
  (builtin_targets [] = []) ∧
  (builtin_targets (ValueOperand ty :: ops) = ValueOf ty :: builtin_targets ops) ∧
  (builtin_targets (InPlaceOperand ty :: ops) = EncodedAs ty :: builtin_targets ops)
End

(* Builtins the compiler folds on byte-string literals, without using memory. *)
Definition builtin_literal_value_def:
  builtin_literal_value op bs =
    case op of
      Keccak256Builtin => SOME (BytesValue (Keccak_256_w64 bs))
    | Erc7201Builtin => SOME (IntegerValue (&(erc7201_slot (erc7201_preimage bs))))
    | _ => NONE
End

Definition builtin_operation_def:
  builtin_operation id args op tid ((ss, os), n) =
    let (operands, result) = builtin_signature op in
    let literal = case os of
          [INL (ConstantAtom (BytesValue bs), ElabBytesLiteral)] =>
            builtin_literal_value op bs
        | _ => NONE in
    ensure (source_type_matches result tid) (id, "type annotation mismatch")
      (case literal of
         SOME value => INL ((ss, ConstantAtom value, ElabType result), n)
       | NONE =>
           case convert_operands n id (expr_ids args) (builtin_targets operands) os of
             INR bs => INR bs
           | INL (cs, _, atoms, next) =>
               run_rule next (do
                 rule_splice ss;
                 rule_splice cs;
                 value <- rule_fresh result (BuiltinOperation op atoms);
                 return (value, ElabType result)
               od))
End

Definition modular_operation_def:
  modular_operation id op args tid ((ss, os), n) =
    ensure (source_type_matches (UintT 256) tid) (id, "type annotation mismatch")
      (case convert_operands n id (expr_ids args)
              (values_of [UintT 256; UintT 256; UintT 256]) os of
         INR bs => INR bs
       | INL (cs, _, atoms, next) =>
           run_rule next (do
             rule_splice ss;
             rule_splice cs;
             a <- rule_fresh (UintT 256)
               (ScalarOperation (UintT 256) CheckedArithmetic op atoms);
             return (a, ElabType (UintT 256))
           od))
End

Definition builtin_failure_result_def:
  builtin_failure_result condition failure = do
    rule_splice (case condition of NONE => [failure] | SOME c => [IfStmt c [] [failure]]);
    rule_call [] (TupleOperation [])
  od
End

Definition builtin_call_def:
  builtin_call ctx id builtin condition message tid r =
    let shape =
      if builtin = SelfDestructBuiltin then
        IS_SOME condition ∧ IS_NONE message ∧ tid = "t_tuple$__$"
      else builtin_shape builtin condition message ∧ tid = "t_tuple$__$" in
    let check = require [(shape, (id, if builtin = SelfDestructBuiltin
                                      then "unsupported selfdestruct call"
                                      else "unsupported builtin call"))]
                  (INL ()) in
    with2 check r (λignored ((ss, vs), n).
      if builtin = SelfDestructBuiltin then
        (case (condition, vs) of
           (SOME e, [(a, vt)]) =>
             run_rule n (do
               rule_splice ss;
               beneficiary <- rule_at (expr_id e) (rule_coerce (AddressT PayableAddress) a vt);
               rule_call [] (SelfDestructOperation beneficiary)
             od)
         | _ => INR [(id, "unsupported selfdestruct call")])
      else
        let test =
          case (condition, vs) of
            (NONE, _) => INL (NONE, vs)
          | (SOME _, (c, ElabType BoolT) :: rest) => INL (SOME c, rest)
          | (SOME e, _) => INR [(expr_id e, "condition not a bool")] in
        case test of
          INR bs => INR bs
        | INL (c, rest) =>
            case message of
              NONE => run_rule n (do
                rule_splice ss;
                builtin_failure_result c (builtin_failure builtin)
              od)
            | SOME m =>
                case revert_arguments ctx.enums ctx.structs n id
                       [0x08w; 0xc3w; 0x79w; 0xa0w] [LocatedT MemoryLoc StringT] []
                       [expr_id m] rest of
                  INR bs => INR bs
                | INL (cs, failure, next) => run_rule next (do
                    rule_splice ss;
                    rule_splice cs;
                    builtin_failure_result c failure
                  od))
End

Definition require_error_def:
  require_error ctx id condition_id err args order tid r =
    let params =
      case error_argument_types err of
        INR bs => INR bs
      | INL ps =>
          require [(tid = "t_tuple$__$" ∧
                    revert_shape ctx.enums ctx.structs err.error_selector ps order (LENGTH args),
                    (id, "require does not match the error"))]
            (INL ps) in
    with2 params r (λps ((ss, vs), n).
      case vs of
        (v, ElabType BoolT) :: rest =>
          (case revert_arguments ctx.enums ctx.structs n id err.error_selector
                  ps order (expr_ids args) rest of
             INR bs => INR bs
           | INL (cs, failure, next) => run_rule next (do
               rule_splice ss;
               rule_splice cs;
               builtin_failure_result (SOME v) failure
             od))
      | _ => INR [(condition_id, "condition not a bool")])
End

Definition environment_expression_def:
  environment_expression n id f tid =
    typed_operation n id "type annotation mismatch" tid
      (environment_type f) (EnvironmentOperation f)
End

Definition contract_code_def:
  contract_code n id code tid =
    typed_operation n id "unsupported contract code" tid
      (LocatedT MemoryLoc BytesT) (CodeCopyOperation code)
End

val () = cv_auto_trans builtin_failure_def;
val () = cv_auto_trans builtin_targets_def;
val () = cv_rule builtin_operation_def;
val () = cv_rule modular_operation_def;
val () = cv_auto_trans environment_expression_def;
val () = cv_auto_trans contract_code_def;
val () = cv_auto_trans
  (SIMP_RULE std_ss (builtin_failure_result_def :: rule_ss ()) builtin_call_def);
val () = cv_auto_trans
  (SIMP_RULE std_ss (builtin_failure_result_def :: rule_ss ()) require_error_def);
