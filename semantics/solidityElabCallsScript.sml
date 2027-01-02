Theory solidityElabCalls
Ancestors solidityImport solidityEvaluator solidityElabBase
Libs cv_transLib wordsLib solidityElabLib

val () = monadsyntax.enable_monad "elab_rule";
val () = monadsyntax.enable_monadsyntax ();

(* The atom a call gives its option k, from the call's options in source
 * order and their atoms. *)
Definition option_atom_def:
  (option_atom (k : call_option) (k' :: ks) (a :: as) =
    if k = k' then SOME a else option_atom k ks as) ∧
  (option_atom k _ _ = NONE)
End

(* The value a call sends: its value option, or none. *)
Definition option_value_def:
  option_value opts atoms =
    case option_atom ValueOption opts atoms of
      SOME a => a
    | NONE => ConstantAtom (IntegerValue 0)
End

Definition external_call_operation_def:
  external_call_operation kind selector params rets target opts atoms =
    let options = TAKE (LENGTH opts) atoms in
    ExternalCallOperation kind selector params rets target (option_value opts options)
      (option_atom GasOption opts options) (DROP (LENGTH opts) atoms)
End

Definition low_level_external_kind_def:
  (low_level_external_kind LowLevelCall = ExternalCall) ∧
  (low_level_external_kind LowLevelStaticCall = ExternalStaticCall) ∧
  (low_level_external_kind LowLevelDelegateCall = ExternalDelegateCall)
End

(* The data of a low-level call: a memory, calldata or storage bytes or a
 * bytes literal. Memory data is sent from where it is; the evaluator packs
 * any other at the free memory pointer, as the compiled call does. *)
Definition low_level_data_def:
  low_level_data a vt =
    case (a, vt) of
      (ConstantAtom (BytesValue _), ElabBytesLiteral) => SOME a
    | (_, ElabType (LocatedT MemoryLoc BytesT)) => SOME a
    | (_, ElabType (LocatedT CalldataLoc BytesT)) => SOME a
    | (_, ElabType (LocatedT StorageLoc BytesT)) => SOME a
    | _ => NONE
End

(* The operation of abi.encode* on the values of its arguments, after any
 * statements converting the arguments: a selector given as an argument
 * converts to a bytes4 (a hex literal binds its bytes), a signature as
 * AbiSignature converts it, and the other arguments convert as abi_argument
 * does. *)
Definition selector_encoding_def:
  selector_encoding target (i : num) so r =
    let n = case r of INL (_, _, _, next) => next | INR _ => 0 in
    with2 (convert_operand_at n i target so) r (λ((ss, _, sel), next) (cs, tys, args, _).
      run_rule next (do
        rule_splice cs;
        rule_splice ss;
        return (AbiEncodeOperation (SOME sel) tys args)
      od))
End

Definition abi_encoding_def:
  abi_encoding n (id : num) ids form os =
    case (form, ids, os) of
      (AbiWithSelector, i :: rest_ids, s :: rest) =>
        selector_encoding AbiSelector i s
          (convert_operands n id rest_ids (REPLICATE (LENGTH rest) (Encoded F)) rest)
    | (AbiWithSignature, i :: rest_ids, s :: rest) =>
        selector_encoding AbiSignature i s
          (convert_operands n id rest_ids (REPLICATE (LENGTH rest) (Encoded F)) rest)
    | (AbiCall tids, i :: rest_ids, s :: rest) =>
        (case all_some (MAP abi_call_parameter tids) of
           SOME tys =>
             selector_encoding AbiSelector i s
               (convert_operands n id rest_ids (encoded_as tys) rest)
         | NONE =>
             selector_encoding AbiSelector i s
               (reject (id, "abi encoding of this type") (outcome_values rest)))
    | (AbiWithSelector, _, _) => reject (id, "missing selector") (outcome_values os)
    | (AbiCall _, _, _) => reject (id, "missing selector") (outcome_values os)
    | (AbiWithSignature, _, _) => reject (id, "missing signature") (outcome_values os)
    | (AbiPacked, _, _) =>
        (case convert_operands n id ids (REPLICATE (LENGTH os) (Encoded T)) os of
           INL (_, tys, args, _) => INL (([], AbiEncodePackedOperation tys args), n)
         | INR bs => INR bs)
    | (AbiStringConcat, _, _) =>
        (case convert_operands n id ids (REPLICATE (LENGTH os) (Encoded T)) os of
           INL (_, tys, args, _) => INL (([], AbiEncodePackedOperation tys args), n)
         | INR bs => INR bs)
    | (AbiPlain, _, _) =>
        (case convert_operands n id ids (REPLICATE (LENGTH os) (Encoded F)) os of
           INL (_, tys, args, _) => INL (([], AbiEncodeOperation NONE tys args), n)
         | INR bs => INR bs)
End

(* A decoded address keeps the compiler's annotation: plain address type
 * names yield payable addresses, but erased UDVTs can stay nonpayable. *)
Definition decoded_types_match_def:
  (decoded_types_match [] [] ⇔ T) ∧
  (decoded_types_match (ty :: tys) (out :: outs) ⇔
     (out = ty ∨ out = decoded_type ty) ∧ decoded_types_match tys outs) ∧
  (decoded_types_match _ _ ⇔ F)
End

(* A value of internal function type: the type, its parameters and returns. *)
Definition function_signature_def:
  function_signature vt =
    case vt of
      ElabType (FunctionT InternalFn m ps rs) =>
        SOME (FunctionT InternalFn m ps rs, ps, rs)
    | _ => NONE
End

(* The function a call names directly, by its declaration. *)
Definition direct_callee_def:
  direct_callee ctx callee =
    case callee of
      SrcIdentifier _ _ f _ => ALOOKUP ctx.functions f
    | _ => NONE
End

(* Match the annotated result against the callee's return types. A lone
 * storage return is matched directly against its declared storage type. *)
Definition call_type_ok_def:
  call_type_ok rets tid ⇔
    case rets of
      [LocatedT StorageLoc ty] => source_type_matches (LocatedT StorageLoc ty) tid
    | _ => decode_type_identifier tid = SOME (call_value_type rets)
End

Definition internal_call_ok_def:
  internal_call_ok (callee : src_function) rets args order tid ⇔
    LENGTH args = LENGTH callee.fn_parameters ∧
    argument_order_ok order (LENGTH args) ∧
    callee.fn_visibility ≠ ExternalVisibility ∧
    call_type_ok rets tid
End

(* AbiEncode operands can name aggregates through their source location.
 * Validate the encoded types after resolving their declarations. *)
Definition checked_abi_encoding_def:
  checked_abi_encoding enums structs n id ids form os =
    case abi_encoding n id ids form os of
      INL ((ss, AbiEncodeOperation sel tys args), n1) =>
        if EVERY (abi_binding_ok enums structs) tys then
          INL ((ss, AbiEncodeOperation sel tys args), n1)
        else INR [(id, "abi encoding of this type")]
    | result => result
End

(* A custom error's resolved signature and argument permutation. *)
Definition revert_shape_def:
  revert_shape enums structs selector params order count ⇔
    LENGTH selector = 4 ∧ count = LENGTH params ∧
    argument_order_ok order count ∧ EVERY (abi_binding_ok enums structs) params
End

(* Revert payloads keep byte references live until the failure branch
 * serializes them; evaluating the arguments does not copy their contents. *)
Definition revert_arguments_def:
  revert_arguments enums structs n (id : num) selector params order ids vs =
    if ¬revert_shape enums structs selector params order (LENGTH vs) then
      INR [(id, "revert does not match the error")]
    else
      with1 (convert_arguments id order (encoded_as params) ids (([], MAP INL vs), n))
        (λ((ss, atoms), next). INL (ss, RevertErrorStmt selector params atoms, next))
End

Definition argument_snapshot_def:
  argument_snapshot keep r =
    with1 r (λ((ss, a, vt), n).
      run_rule n (do
        rule_splice ss;
        value <- if keep then rule_keep a vt else return a;
        return (value, vt)
      od))
End

Definition transfer_def:
  transfer revert_on_failure id value_id tid target amount =
    ensure (tid = if revert_on_failure then "t_tuple$__$" else "t_bool")
      (id, "type annotation mismatch")
      (with2 target amount (λ((ts, t, tt), _) ((vs, v, vt), n).
        require [(tt = ElabType (AddressT PayableAddress), (id, "transfer operands"))]
          (run_rule n (do
            rule_splice ts;
            rule_splice vs;
            value <- rule_at value_id (rule_coerce (UintT 256) v vt);
            rule_call (if revert_on_failure then [] else [BoolT])
              (TransferOperation revert_on_failure t value)
          od))))
End

Definition selector_expression_def:
  selector_expression id bs tid r =
    let ty = FixedBytesT (LENGTH bs) in
    ensure ((LENGTH bs = 4 ∨ LENGTH bs = 32) ∧ source_type_matches ty tid)
      (id, "unsupported selector")
      (with1 r (λ((ss, ()), n).
        run_rule n (do
          rule_splice ss;
          a <- rule_fresh ty (ConvertOperation ty (ConstantAtom (BytesValue bs)));
          return (a, ElabType ty)
        od)))
End

Definition discard_value_def:
  discard_value r =
    with1 r (λ((ss, _, _), n). INL ((ss, ()), n))
End

(* A callee whose types are supported and that the call matches. *)
Definition checked_callee_def:
  checked_callee ctx (n : num) id callee args order tid =
    case function_blockers callee of
      [] =>
        (case callee_types callee of
           SOME (params, rets) =>
             if ¬EVERY (memory_binding_ok ctx.enums ctx.structs) (params ++ rets)
             then INR [(id, "unsupported parameter type")]
             else if internal_call_ok callee rets args order tid
             then INL (([] : core_stmt list, callee, params, rets), n)
             else INR [(id, "unsupported internal call signature")]
         | NONE => INR [(id, "unsupported parameter type")])
    | bs => INR bs
End

Definition call_target_def:
  call_target ctx n e =
    case e of
      SrcFunctionCall info _ (SrcIdentifier finfo _ f _) args order tid =>
        (case ALOOKUP ctx.functions f of
           SOME callee => checked_callee ctx n info.node_id callee args order tid
         | NONE => INR [(finfo.node_id, "unsupported callee")])
    | SrcBaseCall info _ r args order tid =>
        (case ALOOKUP ctx.static_functions r of
           SOME callee => checked_callee ctx n info.node_id callee args order tid
         | NONE => INR [(info.node_id, "unsupported callee")])
    | _ => INR [(expr_id e, "unsupported callee")]
End

(* Forming an attached function evaluates and converts its receiver before
 * the call's other arguments. The delimiter distinguishes solc's marker
 * from a name containing `$attached_to$`, whose dollars are escaped. *)
Definition early_call_arguments_def:
  early_call_arguments e =
    case e of
      SrcFunctionCall _ _ (SrcIdentifier _ _ _ tid) _ _ _ =>
        if IS_SUBLIST tid "_$attached_to$_" then 1n else 0
    | _ => 0
End

(* A parenthesized declaration is named as a value, so its constant
 * binding also registers it in the dispatch of the code that names it. *)
Definition internal_function_type_def:
  internal_function_type (callee : src_function) params rets =
    let m = if callee.fn_mutability = PayableMut then NonpayableMut
            else callee.fn_mutability in
    FunctionT InternalFn m params rets
End

Definition named_call_def:
  named_call through_value callee r =
    with2 callee r (λ((_, (f, params, rets)), _) ((ss, atoms), n).
      run_rule n (do
        op <- if through_value then
            (do
               ty <<- internal_function_type f params rets;
               g <- rule_fresh ty (internal_function_operation f ty);
               return (FunctionValueCallOperation g atoms)
             od)
          else return (InternalCallOperation (AstId f.fn_info.node_id) atoms);
        rule_splice ss;
        rule_call rets op
      od))
End

Definition static_function_def:
  static_function ctx n id r tid =
    case ALOOKUP ctx.static_functions r of
      SOME callee => function_value n id callee tid
    | NONE => INR [(id, "unsupported function value")]
End

Definition internal_function_callee_def:
  internal_function_callee ctx id count (order : num list) tid r =
    with1 r (λ((ss, g, vt), n).
      case function_signature vt of
        NONE => INR [(id, "unsupported callee")]
      | SOME (ty, ps, rs) =>
          require [(order = [] ∧ count = LENGTH ps ∧
                    EVERY (memory_binding_ok ctx.enums ctx.structs) (ps ++ rs) ∧
                    call_type_ok rs tid,
                    (id, "unsupported call of a function value"))]
            (run_rule n (do
              rule_splice ss;
              f <- rule_fresh ty (ConvertOperation ty g);
              return (f, ps, rs)
            od)))
End

Definition internal_function_call_def:
  internal_function_call f r =
    with2 f r (λ((fs, g, ps, rs), _) ((ss, atoms), n).
      run_rule n (do
        rule_splice fs;
        rule_splice ss;
        rule_call rs (FunctionValueCallOperation g atoms)
      od))
End

(* The compiler forms the receiver even when the member is discarded. An
 * internal member also registers its procedure for function-value dispatch. *)
Definition attached_function_target_def:
  attached_function_target ctx id target =
    case target of
      INL param =>
        (case call_variable_type param of
           SOME ty => INL (ty, NONE)
         | NONE => INR [(id, "unsupported receiver type")])
    | INR f =>
        (case ALOOKUP ctx.functions f of
           NONE => unknown_reference ctx id "unsupported identifier" f
         | SOME callee =>
             (case function_blockers callee of
                [] =>
                  (case callee_types callee of
                     SOME (ty :: ts, rs) =>
                       let fn_ty = internal_function_type callee (ty :: ts) rs in
                       if callee.fn_visibility = ExternalVisibility ∨
                          ¬memory_binding_ok ctx.enums ctx.structs fn_ty then
                         INR [(id, "unsupported function value")]
                       else INL (ty, SOME (callee, fn_ty))
                   | _ => INR [(id, "unsupported function value")])
              | bs => INR bs))
End

Definition attached_function_def:
  attached_function ctx id target receiver =
    with1 receiver (λ((ss, a, vt), n).
      case attached_function_target ctx id target of
        INR bs => INR bs
      | INL (ty, dispatch) =>
          require [(memory_binding_ok ctx.enums ctx.structs ty,
                    (id, "unsupported receiver type"))]
            (run_rule n (do
              rule_splice ss;
              rule_at id (rule_coerce ty a vt);
              (case dispatch of
                 NONE => return ()
               | SOME (callee, fn_ty) => do
                   rule_fresh fn_ty (internal_function_operation callee fn_ty);
                   return ()
                 od);
              return (ConstantAtom (BoolValue F), ElabProduct [])
            od)))
End

Definition external_operand_targets_def:
  external_operand_targets structs callee opts =
    case external_types structs callee.ext_signature of
      SOME (ps, _) => encoded_as (AddressT NonpayableAddress ::
                     REPLICATE (LENGTH opts) (UintT 256) ++ ps)
    | NONE => []
End

Definition external_operand_order_def:
  external_operand_order opts order =
    if order = [] then [] else
    let prefix = 1 + LENGTH opts in
    GENLIST I prefix ++ MAP (λi. prefix + i) order
End

(* An external call from its elaborated operands r: the target, the call
 * options in source order and the arguments. Value only for
 * a payable callee, as the compiler requires. Only a library (delegate) call
 * takes or returns storage references. *)
Definition external_call_def:
  external_call ctx (info : node_info) callee opts operands order tid r =
    let shape =
      (case external_types ctx.structs callee.ext_signature of
         SOME (params, rets) =>
           if ¬MEM SaltOption opts ∧
              (MEM ValueOption opts ⇒ callee.ext_mutability = PayableMut) ∧
              (callee.ext_kind = ExternalDelegateCall ⇒ opts = []) ∧
              (callee.ext_bound ⇒ callee.ext_kind = ExternalDelegateCall ∧ params ≠ []) ∧
              LENGTH operands = LENGTH params + 1 + LENGTH opts ∧
              argument_order_ok order (LENGTH params) ∧
              EVERY (λty. external_abi_type ty = ty ∨
                          callee.ext_kind = ExternalDelegateCall ∧
                          memory_binding_ok ctx.enums ctx.structs ty) (params ++ rets) ∧
              EVERY (abi_binding_ok ctx.enums ctx.structs)
                (MAP external_abi_type (params ++ rets))
           then
             if call_type_ok rets tid then INL (MAP external_abi_type params, rets)
             else INR (info.node_id, "unsupported call result type")
           else INR (info.node_id, "unsupported external call")
       | _ => INR (info.node_id, "unsupported external call")) in
    case (shape, r) of
      (INR b, r) => reject b r
    | (INL _, INR bs) => INR bs
    | (INL (params, rets), INL ((ss, t :: atoms), next)) =>
        run_rule next (do
          rule_splice ss;
          rule_call rets (external_call_operation callee.ext_kind
            (ConstantAtom (BytesValue callee.ext_selector)) params rets t opts atoms)
        od)
    | _ => INR [(info.node_id, "unsupported external call")]
End

(* Capture both components of the callee before evaluating the operands. *)
Definition external_function_callee_def:
  external_function_callee ctx id opts count tid r =
    with1 r (λ((ss, a, vt), n).
      case vt of
        ElabType (FunctionT ExternalFn m params rets) =>
          require [(¬MEM SaltOption opts ∧ (MEM ValueOption opts ⇒ m = PayableMut) ∧
                    count = LENGTH opts + LENGTH params ∧ call_type_ok rets tid ∧
                    EVERY (abi_binding_ok ctx.enums ctx.structs) (params ++ rets),
                    (id, "unsupported external function value call"))]
            (run_rule n (do
              rule_splice ss;
              target <- rule_fresh (function_member_type FunctionAddress)
                          (FunctionMemberOperation FunctionAddress a);
              selector <- rule_fresh (function_member_type FunctionSelector)
                            (FunctionMemberOperation FunctionSelector a);
              kind <<- if m = PureMut ∨ m = ViewMut then ExternalStaticCall
                       else ExternalCall;
              return (kind, target, selector, params, rets)
            od))
      | _ => INR [(id, "unsupported external function callee")])
End

Definition external_function_call_def:
  external_function_call opts f r =
    with2 f r (λ((fs, kind, target, selector, params, rets), _) ((ss, atoms), n).
      run_rule n (do
        rule_splice fs;
        rule_splice ss;
        rule_call rets (external_call_operation kind selector params rets target opts atoms)
      od))
End

Definition call_options_def:
  call_options id opts count f r =
    let callee = with1 f (λ((_, _, vt), _).
      case vt of
        ElabType (FunctionT ExternalFn m _ _) =>
          require [(¬MEM SaltOption opts ∧ (MEM ValueOption opts ⇒ m = PayableMut) ∧
                    LENGTH opts = count, (id, "unsupported call options"))] f
      | _ => INR [(id, "call options on a non-external function")]) in
    with2 callee r (λ((fs, a, vt), _) ((ss, _), n).
      run_rule n (do
        rule_splice fs;
        rule_splice ss;
        return (a, vt)
      od))
End

Definition creation_params_def:
  creation_params ctx id callee opts count order tid =
    case all_some (MAP call_variable_type callee.create_parameters) of
      SOME params =>
        if ¬MEM GasOption opts ∧ ALL_DISTINCT opts ∧
           (MEM ValueOption opts ⇒ callee.create_mutability = PayableMut) ∧
           count = LENGTH opts + LENGTH params ∧
           argument_order_ok order (LENGTH params) ∧
           source_type_matches (AddressT NonpayableAddress) tid ∧
           EVERY (abi_binding_ok ctx.enums ctx.structs) params
        then INL params else INR [(id, "unsupported contract creation")]
    | NONE => INR [(id, "unsupported contract creation")]
End

Definition creation_targets_def:
  creation_targets opts params =
    encoded_as (MAP (λk. if k = SaltOption then FixedBytesT 32 else UintT 256) opts ++ params)
End

Definition create_contract_def:
  create_contract callee opts params r =
    case params of
      INR bs => with2 (INR bs : unit + (num # string) list) r (λ_ _. INR bs)
    | INL ps =>
        with1 r (λ((ss, atoms), n).
          run_rule n (do
            rule_splice ss;
            options <<- TAKE (LENGTH opts) atoms;
            value <<- option_value opts options;
            salt <<- option_atom SaltOption opts options;
            args <<- DROP (LENGTH opts) atoms;
            rule_call [AddressT NonpayableAddress]
              (if callee.create_links = [] then
                 CreateContractOperation callee.create_bytecode ps value salt args
               else LinkCreateContractOperation F
                 (LinkImage callee.create_bytecode callee.create_links) ps value salt args)
          od))
End

Definition low_level_call_def:
  low_level_call id kind opts ids tid r =
    let tys = [BoolT; LocatedT MemoryLoc BytesT] in
    let shape_ok = (decode_type_identifier tid = SOME (call_value_type tys) ∧
                    LENGTH ids = LENGTH opts + 2 ∧ ¬MEM SaltOption opts ∧
                    (kind ≠ LowLevelCall ⇒ ¬MEM ValueOption opts)) in
    ensure shape_ok (id, "unsupported low-level call")
      (with1 r (λ((ss, vs), n).
        if ¬shape_ok then INR [] else
        case (REVERSE vs, REVERSE ids) of
          ((d, vt) :: rvs, did :: rids) =>
            (case (convert_operands n id (REVERSE rids)
                     (ValueOf (AddressT NonpayableAddress) ::
                      REPLICATE (LENGTH opts) (ValueOf (UintT 256)))
                     (MAP INL (REVERSE rvs)),
                   low_level_data d vt) of
               (INL (cs, _, t :: atoms, next), SOME data) =>
                 run_rule next (do
                   rule_splice ss;
                   rule_splice cs;
                   rule_call tys (LowLevelCallOperation (low_level_external_kind kind)
                     t (option_value opts atoms) (option_atom GasOption opts atoms) data)
                 od)
             | (INR bs, _) => INR bs
             | (_, NONE) => INR [(did, "low-level call data not bytes")]
             | _ => INR [(id, "unsupported low-level call")])
        | _ => INR [(id, "unsupported low-level call")]))
End

Definition external_function_def:
  external_function ctx id selector tid r =
    with1 r (λ((ss, a, vt), n).
      case function_type_identifier tid of
        SOME (FunctionT ExternalFn m ps rs) =>
          let ty = FunctionT ExternalFn m ps rs in
          require [(vt = ElabType (AddressT NonpayableAddress),
                    (id, "unsupported external function value"));
                   (LENGTH selector = 4, (id, "invalid external function selector"));
                   (memory_binding_ok ctx.enums ctx.structs ty,
                    (id, "unsupported external function signature"))]
            (run_rule n (do
              rule_splice ss;
              f <- rule_fresh ty (ExternalFunctionOperation a
                     (ConstantAtom (BytesValue selector)));
              return (f, ElabType ty)
            od))
      | _ => INR [(id, "unsupported external function value")])
End

Definition function_member_def:
  function_member id member tid r =
    with1 r (λ((ss, a, vt), n).
      case vt of
        ElabType (FunctionT ExternalFn _ _ _) =>
          let ty = function_member_type member in
          require [(source_type_matches ty tid, (id, "type annotation mismatch"))]
            (run_rule n (do
              rule_splice ss;
              value <- rule_fresh ty (FunctionMemberOperation member a);
              return (value, ElabType ty)
            od))
      | _ => INR [(id, "member of a non-external function")])
End

Definition error_argument_types_def:
  error_argument_types (err : src_error) =
    case all_some (MAP event_variable_type err.error_parameters) of
      SOME params => INL params
    | NONE => INR (variables_blockers (MAP SOME err.error_parameters))
End

Definition normalize_type_names_def:
  normalize_type_names fallback tns =
    case all_some (MAP normalize_type_name tns) of
      SOME tys => INL tys
    | NONE => INR (FLAT (MAP (type_name_blockers fallback) tns))
End

(* Remove the first argument and shift the remaining indices. *)
Definition call_argument_suffix_order_def:
  call_argument_suffix_order order =
    case order of
      [] => SOME []
    | i :: is => if i = 0 ∧ ¬MEM 0 is then SOME (MAP PRE is) else NONE
End

Definition unchecked_call_operands_def:
  unchecked_call_operands r =
    with1 (operand_values r) (λ((ss, _), n). INL ((ss, [] : core_atom list), n))
End

Definition early_argument_conversion_def:
  early_argument_conversion n ty a vt =
    case ty of
      EncodedAs expected =>
        (case coerce n expected a vt of
           INL ((cs, a'), next) =>
             (case convert_operand next ty a' (ElabType expected) of
                INL ((ds, actual, value), stop) => INL ((cs ++ ds, actual, value), stop)
              | INR why => INR why)
         | INR why => INR why)
    | _ => convert_operand n ty a vt
End

Definition early_argument_def:
  early_argument id ty keep r =
    with1 r (λ((ss, a, vt), n).
      case early_argument_conversion n ty a vt of
        INR why => INR [(id, why)]
      | INL ((cs, actual, value), next) =>
          run_rule next (do
            rule_splice ss;
            rule_splice cs;
            if keep then rule_keep value (ElabType actual) else return value
          od))
End

Definition prepend_argument_def:
  prepend_argument head tail =
    with2 head tail (λ((hs, value), _) ((ss, atoms), n).
      run_rule n (do
        rule_splice hs;
        rule_splice ss;
        return (value :: atoms)
      od))
End

Definition abi_encode_def:
  abi_encode ctx id tid form args ((ss, os), n) =
    let ty = LocatedT MemoryLoc
                 (if form = AbiStringConcat then StringT else BytesT) in
    ensure (source_type_matches ty tid) (id, "type annotation mismatch")
      (with1 (checked_abi_encoding ctx.enums ctx.structs n id
               (expr_ids args) form os) (λ((cs, op), next).
        run_rule next (do
          rule_splice ss;
          rule_splice cs;
          a <- rule_fresh ty op;
          return (a, ElabType ty)
        od)))
End

Definition abi_decode_def:
  abi_decode ctx id operand_id tns tid r =
    let out_tys =
      case decode_type_identifier tid of
        SOME (SrcType ty) => [ty]
      | SOME (SrcTupleType ts) => ts
      | _ => [] in
    let checked = with1 (normalize_type_names (id, "unsupported type name") tns)
      (λtys.
        require [(EVERY (abi_binding_ok ctx.enums ctx.structs) out_tys ∧
                  decoded_types_match tys out_tys ∧
                  decode_type_identifier tid = SOME (call_value_type out_tys),
                  (id, "abi decoding of these types"))]
          (INL out_tys)) in
    let payload = with1 r (λ((ss, a, vt), n).
      run_rule n (do
        rule_splice ss;
        rule_at operand_id
          (rule_coerce (if vt = ElabType (LocatedT CalldataLoc BytesT)
                        then LocatedT CalldataLoc BytesT
                        else LocatedT MemoryLoc BytesT) a vt)
      od)) in
    with2 payload checked (λ((ss, data), n) tys.
      run_rule n (do
        rule_splice ss;
        rule_call tys (AbiDecodeOperation tys data)
      od))
End

val () = cv_rule selector_encoding_def;
val () = cv_auto_trans abi_encoding_def;
val () = cv_auto_trans decoded_types_match_def;
val () = cv_auto_trans checked_abi_encoding_def;
val () = cv_auto_trans revert_shape_def;
val () = cv_auto_trans revert_arguments_def;
val () = cv_auto_trans checked_callee_def;
val () = cv_auto_trans call_target_def;
val () = cv_auto_trans external_operand_targets_def;
val () = cv_auto_trans external_operand_order_def;
val () = cv_auto_trans early_call_arguments_def;
val () = cv_auto_trans internal_function_type_def;
val () = cv_rule named_call_def;
val () = cv_auto_trans attached_function_target_def;
val () = cv_rule attached_function_def;
val () = cv_auto_trans creation_params_def;
val () = cv_auto_trans creation_targets_def;
val () = cv_rule create_contract_def;
val () = cv_rule argument_snapshot_def;
val () = cv_rule transfer_def;
val () = cv_rule selector_expression_def;
val () = cv_rule discard_value_def;
val () = cv_rule unchecked_call_operands_def;
val () = cv_rule early_argument_def;
val () = cv_rule prepend_argument_def;
val () = cv_rule abi_encode_def;
val () = cv_auto_trans normalize_type_names_def;
val () = cv_rule abi_decode_def;
val () = cv_auto_trans (DB.fetch "solidityImport" "recordtype_src_error_seldef_error_parameters_def");
val () = cv_auto_trans (DB.fetch "solidityImport" "recordtype_src_error_seldef_error_selector_def");
val () = cv_auto_trans error_argument_types_def;
val () = cv_auto_trans direct_callee_def;
val () = cv_auto_trans function_signature_def;
val () = cv_auto_trans static_function_def;
val () = cv_rule internal_function_callee_def;
val () = cv_rule internal_function_call_def;
val () = cv_auto_trans external_call_operation_def;
val () = cv_rule external_call_def;
val () = cv_rule external_function_callee_def;
val () = cv_rule external_function_call_def;
val () = cv_rule call_options_def;
val () = cv_auto_trans low_level_data_def;
val () = cv_auto_trans low_level_external_kind_def;
val () = cv_rule low_level_call_def;
val () = cv_rule external_function_def;
val () = cv_rule function_member_def;
val () = cv_auto_trans call_argument_suffix_order_def;
