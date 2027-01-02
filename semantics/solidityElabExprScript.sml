Theory solidityElabExpr
Ancestors solidityImport solidityEvaluator solidityElabBase solidityElabAccess solidityElabOperators solidityElabCalls solidityElabBuiltins
Libs cv_transLib wordsLib solidityElabLib

val elab_size_ss = elab_size_ss ();

Definition elab_expr_def:
  (elab_expr ctx n expression =
    case expression of
      SrcIdentifier info _ x tid =>
        read_access info.node_id (elab_access ctx n expression)
    | SrcStaticFunction info r tid =>
        static_function ctx n info.node_id r tid
    | SrcAttachedFunction info receiver target =>
        attached_function ctx info.node_id target (elab_expr ctx n receiver)
    | SrcArrayLength info root_expr tid =>
        array_length info.node_id tid (elab_expr ctx n root_expr)
    | SrcLiteral info kind value tid =>
        literal_expression n info.node_id kind value tid
    | SrcLibraryAddress info key =>
        typed_operation n info.node_id "library address" "t_address"
          (AddressT NonpayableAddress) (LinkAddressOperation key)
    | SrcMemberAccess info root_expr member_id tid =>
        read_access info.node_id (elab_access ctx n expression)
    | SrcIndexAccess info root_expr index tid =>
        read_access info.node_id (elab_access ctx n expression)
    | SrcIndexRangeAccess info base_expr start end_bound tid =>
        let base = slice_base ctx info.node_id tid (elab_expr ctx n base_expr) in
        let es = case (start, end_bound) of
                   (NONE, NONE) => []
                 | (SOME a, NONE) => [a]
                 | (NONE, SOME b) => [b]
                 | (SOME a, SOME b) => [a; b] in
        index_range_access info.node_id start end_bound es base
          (operand_values (elab_arg_values ctx (elab_after n base) es))
    | SrcUnaryOperation info op prefix e tid =>
        if op = SrcDelete then
          delete_access ctx info.node_id tid (target_access (expr_id e) (elab_base ctx n e))
        else if op = SrcIncrement ∨ op = SrcDecrement then
          update_access ctx info.node_id tid op prefix
            (target_access (expr_id e) (elab_base ctx n e))
        else unary_operation ctx info.node_id (expr_id e) op tid (elab_expr ctx n e)
    | SrcBinaryOperation info op l r common tid =>
        let left = binary_left (expr_id l) op tid (expr_assigns r)
                     (elab_expr ctx n l) in
        let right = binary_right (expr_id r) op tid
                     (elab_expr ctx (elab_after n left) r) in
        binary_operation ctx info.node_id (expr_id l) (expr_id r) op common tid
          left right
    | SrcAssignment info op lhs rhs tid =>
        if tuple_destination lhs then
          (case lhs of
             SrcTupleExpression linfo cs ltid =>
               let r = tuple_assignment_base (elab_values ctx n rhs) in
               let l = elab_destinations ctx (elab_after n r) cs in
               finish_tuple_assignment ctx info.node_id linfo.node_id op r l
           | _ => reject (info.node_id, "unsupported tuple assignment") (INL ()))
        else
          let r = assignment_snapshot lhs (elab_expr ctx n rhs) in
          let l = target_access (expr_id lhs) (elab_base ctx (elab_after n r) lhs) in
          assignment ctx info.node_id (expr_id rhs) op tid r l
    | SrcTupleExpression info [SOME e] tid =>
        read_access info.node_id (elab_access ctx n expression)
    | SrcTupleExpression info cs tid =>
        tuple_expression info.node_id cs (elab_components ctx n cs)
    | SrcArrayMember info _ receiver _ =>
        reject (info.node_id, "array member as a value") (elab_expr ctx n receiver)
    | SrcFunctionCall info through_value callee args order tid =>
        (* the other callees are not matched as patterns, which would copy
           their code into a clause per callee constructor *)
        if is_array_member callee then
          (case callee of
             SrcArrayMember _ member root_expr _ =>
               let schedule = array_call_schedule member args order in
               if schedule = ArrayPushAccess then
                 read_access info.node_id (elab_access ctx n expression)
               else
                 let base = location_access (expr_id root_expr) (elab_base ctx n root_expr) in
                 if schedule = ArrayPopCall then
                   array_pop info.node_id tid (array_call_receiver info.node_id order F base)
                 else
                   (case args of
                      [arg] =>
                        if schedule = ArrayPushCall then
                          let receiver = array_call_receiver info.node_id order T base in
                          array_push ctx info.node_id (expr_id arg) tid receiver
                            (elab_expr ctx (elab_after n receiver) arg)
                        else refused_array_call info.node_id base
                               (operand_values (elab_arg_values ctx n args))
                    | _ => refused_array_call info.node_id base
                             (operand_values (elab_arg_values ctx n args)))
           | _ => reject (info.node_id, "unsupported callee") (INL ()))
        else if IS_SOME (direct_callee ctx callee) then
          (let target = call_target ctx n expression in
           let operands =
             case target of
               INL ((_, _, params, _), _) => elab_args ctx n info.node_id
                 (early_call_arguments expression) order (values_of params) args
             | INR _ => unchecked_call_operands (elab_arg_values ctx n args) in
           named_call through_value target operands)
        else
          (let f = internal_function_callee ctx info.node_id (LENGTH args) order tid
                     (elab_expr ctx n callee) in
           let operands =
             case f of
               INL ((_, _, params, _), next) =>
                 elab_args ctx next info.node_id 0 [] (values_of params) args
             | INR _ => unchecked_call_operands (elab_arg_values ctx n args) in
           internal_function_call f operands)
    | SrcBaseCall info through_value _ args order _ =>
        let target = call_target ctx n expression in
        let operands =
          case target of
            INL ((_, _, params, _), _) =>
              elab_args ctx n info.node_id 0 order (values_of params) args
          | INR _ => unchecked_call_operands (elab_arg_values ctx n args) in
        named_call through_value target operands
    | SrcBuiltinCall info _ builtin condition message tid =>
        let operands = case (condition, message) of
                         (NONE, NONE) => []
                       | (SOME c, NONE) => [c]
                       | (NONE, SOME m) => [m]
                       | (SOME c, SOME m) => [c; m] in
        builtin_call ctx info.node_id builtin condition message tid
          (operand_values (elab_arg_values ctx n operands))
    | SrcRequireError info _ condition err args order tid =>
        require_error ctx info.node_id (expr_id condition) err args order tid
          (operand_values (elab_arg_values ctx n (condition :: args)))
    | SrcExternalCall info callee opts operands order tid =>
        external_call ctx info callee opts operands order tid
          (elab_args ctx n info.node_id (if callee.ext_bound then 2 else 0)
             (external_operand_order opts order)
             (external_operand_targets ctx.structs callee opts) operands)
    | SrcExternalFunctionCall info f opts operands tid =>
        let target = external_function_callee ctx info.node_id opts
                       (LENGTH operands) tid (elab_expr ctx n f) in
        let args =
          case target of
            INL ((_, _, _, _, params, _), next) =>
              elab_args ctx next info.node_id 0 []
                (encoded_as (REPLICATE (LENGTH opts) (UintT 256) ++ params)) operands
          | INR _ => unchecked_call_operands (elab_arg_values ctx n operands) in
        external_function_call opts target args
    | SrcCallOptions info f opts values =>
        let target = argument_snapshot (exprs_assign values) (elab_expr ctx n f) in
        call_options info.node_id opts (LENGTH values) target
          (operand_values (elab_arg_values ctx (elab_after n target) values))
    | SrcCreate info callee opts operands order tid =>
        let params = creation_params ctx info.node_id callee opts
                       (LENGTH operands) order tid in
        let args =
          case params of
            INL ps => elab_args ctx n info.node_id 0 order (creation_targets opts ps) operands
          | INR _ => unchecked_call_operands (elab_arg_values ctx n operands) in
        create_contract callee opts params args
    | SrcStructConstructor info id args order tid =>
        struct_constructor ctx info.node_id id args order tid
          (operand_values (elab_arg_values ctx n args))
    | SrcInlineArray info es tid =>
        let (shape, allocation) = inline_array_start ctx n info.node_id tid (LENGTH es) in
        let elements =
          case allocation of
            INL ((_, a, element, _), next) =>
              elab_inline_elements ctx next a element 0 es
          | INR _ => unchecked_elements (elab_arg_values ctx n es) in
        inline_array shape allocation elements
    | SrcNew info tn e tid =>
        new_array ctx info.node_id (expr_id e) tn tid (elab_expr ctx n e)
    | SrcEnvironment info f tid => environment_expression n info.node_id f tid
    | SrcEnumValue info tn index tid =>
        enum_value ctx n info.node_id tn index tid
    | SrcConditional info c t f tid =>
        let condition = conditional_condition (expr_id c) (elab_expr ctx n c) in
        let t' = elab_expr ctx (elab_after n condition) t in
        let f' = elab_expr ctx (elab_after (elab_after n condition) t') f in
        conditional_expression ctx info.node_id (expr_id t) (expr_id f) tid
          condition t' f'
    | SrcBuiltinOperation info _ op args tid =>
        builtin_operation info.node_id args op tid (elab_arg_values ctx n args)
    | SrcModular info _ op args tid =>
        modular_operation info.node_id op args tid (elab_arg_values ctx n args)
    | SrcAbiEncode info _ form args tid =>
        abi_encode ctx info.node_id tid form args (elab_arg_values ctx n args)
    | SrcLowLevelCall info _ kind opts operands tid =>
        low_level_call info.node_id kind opts (expr_ids operands) tid
          (operand_values (elab_arg_values ctx n operands))
    | SrcAbiDecode info _ e tns tid =>
        abi_decode ctx info.node_id (expr_id e) tns tid (elab_expr ctx n e)
    | SrcTransfer info _ revert_on_failure target value tid =>
        let receiver = argument_snapshot (expr_assigns value) (elab_expr ctx n target) in
        transfer revert_on_failure info.node_id (expr_id value) tid receiver
          (elab_expr ctx (elab_after n receiver) value)
    | SrcSelector info bs receiver tid =>
        let r = case receiver of
                  NONE => INL (([], ()), n)
                | SOME e => discard_value (elab_expr ctx n e) in
        selector_expression info.node_id bs tid r
    | SrcContractCode info code tid => contract_code n info.node_id code tid
    | SrcLinkedContractCode info image tid =>
        typed_operation n info.node_id "unsupported contract code" tid
          (LocatedT MemoryLoc BytesT) (LinkCodeCopyOperation image)
    | SrcExternalFunction info target selector tid =>
        external_function ctx info.node_id selector tid (elab_expr ctx n target)
    | SrcFunctionMember info member e tid =>
        function_member info.node_id member tid (elab_expr ctx n e)
    | SrcTypeMember info member tn tid =>
        type_member n info.node_id member tn tid
    | SrcTypeConversion info tn e tid =>
        type_conversion info.node_id (expr_id e) tn tid (elab_expr ctx n e)
    | SrcUnsupportedExpr info msg es =>
        reject (info.node_id, msg) (operand_values (elab_arg_values ctx n es))) ∧

  (* The early prefix is evaluated and converted one argument at a time: the
   * arguments forming the callee, or all of a base constructor's. Remaining
   * arguments are all evaluated before conversion, in source order, then
   * arranged in parameter order. Both schedules use assignment's coerce. *)
  (elab_args ctx n (id : num) early order tys es =
    if early = 0 then
      convert_arguments id order tys (expr_ids es) (elab_arg_values ctx n es)
    else
      case es of
        [] => INR [(id, "call with too few arguments")]
      | e :: rest =>
        case tys of
          [] =>
            reject (id, "call with too many arguments") (operand_values (elab_arg_values ctx n es))
        | ty :: ts =>
          case call_argument_suffix_order order of
            NONE =>
              reject (id, "argument order") (operand_values (elab_arg_values ctx n es))
          | SOME remaining =>
              let head = early_argument (expr_id e) ty (exprs_assign rest)
                           (elab_expr ctx n e) in
              prepend_argument head
                (elab_args ctx (elab_after n head) id (early - 1) remaining ts rest)) ∧
  (* A consumer takes the immediate children of a tuple, or a single value. *)
  (elab_values ctx n e = expand_values (elab_expr ctx n e)) ∧
  (elab_components ctx n [] = INL (([], []), n)) ∧
  (elab_components ctx n (SOME e :: cs) =
    let head = component_value (components_assign cs) (elab_expr ctx n e) in
    prepend_component head (elab_components ctx (elab_after n head) cs)) ∧

  (elab_components ctx n (NONE :: cs) = elab_components ctx n cs) ∧
  (elab_access ctx n e =
    case e of
      SrcIdentifier info _ x tid =>
        identifier_access ctx n info.node_id x tid
    | SrcMemberAccess info root member tid =>
        member_access ctx info.node_id (expr_id root) member tid
          (elab_base ctx n root)
    | SrcIndexAccess info root index tid =>
        let phase = index_base info.node_id (expr_id root) (elab_base ctx n root) in
        let i = elab_expr ctx (elab_after n phase) index in
        index_access info.node_id (expr_id index) tid phase i
    | SrcFunctionCall info _ (SrcArrayMember _ member root _) [] [] tid =>
        push_access info.node_id (expr_id root) member tid (elab_base ctx n root)
    | SrcTupleExpression info [SOME e'] tid =>
        group_access info.node_id tid (elab_base ctx n e')
    | _ => INR [(expr_id e, "unsupported expression as a storage location")]) ∧
  (* Each operand's outcome, in source order: its value, or the blockers of
   * its elaboration. The statements are those of the operands that
   * elaborate, for a node to use when all of them do. *)
  (elab_arg_values ctx n [] = (([], []), n)) ∧
  (elab_arg_values ctx n (e :: es) =
    let head = argument_snapshot (exprs_assign es) (elab_expr ctx n e) in
    prepend_elab_arg head (elab_arg_values ctx (elab_after n head) es)) ∧
  (elab_destinations ctx n [] = INL (([], []), n)) ∧
  (elab_destinations ctx n (NONE :: cs) =
    prepend_tuple_target (INL (([], TupleHole), n)) (elab_destinations ctx n cs)) ∧
  (elab_destinations ctx n (SOME e :: cs) =
    if tuple_destination e then
      (case e of
         SrcTupleExpression _ [SOME e'] _ => elab_destinations ctx n (SOME e' :: cs)
       | SrcTupleExpression _ ds _ =>
           let r = nested_tuple_target (elab_destinations ctx n ds) in
           prepend_tuple_target r (elab_destinations ctx (elab_after n r) cs)
       | _ => INR [(expr_id e, "unsupported tuple assignment")])
    else
      let r = capture_tuple_target (target_access (expr_id e)
                (elab_base ctx n e)) in
      prepend_tuple_target r (elab_destinations ctx (elab_after n r) cs)) ∧
  (* Each element of an inline array evaluated, converted to the element
   * type and written to element i of the memory array a before the next. *)
  (elab_inline_elements ctx n a element (i : num) [] = INL (([], ()), n)) ∧
  (elab_inline_elements ctx n a element i (e :: es) =
    let head = inline_element (expr_id e) a element i (elab_expr ctx n e) in
    prepend_effects head
      (elab_inline_elements ctx (elab_after n head) a element (i + 1) es)) ∧

  (elab_base ctx n e =
    if access_form e then elab_access ctx n e
    else value_access (elab_expr ctx n e))
Termination
  qexists_tac ‘measure (λx. case x of
     INL (ctx, n, e) => 4 * src_expr_size e + 2
   | INR (INL (ctx, n, id, early, order, tys, es)) => 4 * list_size src_expr_size es + 1
   | INR (INR (INL (ctx, n, e))) => 4 * src_expr_size e + 3
   | INR (INR (INR (INL (ctx, n, cs)))) => 4 * list_size (option_size src_expr_size) cs
   | INR (INR (INR (INR (INL (ctx, n, e))))) => 4 * src_expr_size e + 1
   | INR (INR (INR (INR (INR (INL (ctx, n, es)))))) => 4 * list_size src_expr_size es
   | INR (INR (INR (INR (INR (INR (INL (ctx, n, cs))))))) => 4 * list_size (option_size src_expr_size) cs + 3
   | INR (INR (INR (INR (INR (INR (INR (INL (ctx, n, a, element, i, es)))))))) => 4 * list_size src_expr_size es + 2
   | INR (INR (INR (INR (INR (INR (INR (INR ((ctx, n, e))))))))) => 4 * src_expr_size e + 3)’ >>
  conj_tac >- simp[prim_recTheory.WF_measure] >>
  (* FIRST keeps substitution and simplification local to each call.
   * Only the equations naming the source nodes matter for the size proof. *)
  rpt conj_tac >>
  FIRST [rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
         rpt (pop_assum kall_tac) >>
         SIMP_TAC elab_size_ss [] >>
         rpt (BasicProvers.PURE_TOP_CASE_TAC >> ASM_SIMP_TAC elab_size_ss [])]
End

(* A boolean condition. *)
Definition elab_condition_def:
  (elab_condition ctx n NONE = INL (([], ConstantAtom (BoolValue T)), n)) ∧
  (elab_condition ctx n (SOME c) = conditional_condition (expr_id c) (elab_expr ctx n c))
End

(* A remaining size comparison sums projections from disjoint fields.
 * Expose the tuple spine from the projections in the goal. *)
fun cv_projection_cases_tac (goal as (_, conclusion)) context =
  let
    val projection = find_term
      (fn tm => (cvSyntax.is_cv_fst tm orelse cvSyntax.is_cv_snd tm) andalso
                is_var (rand tm))
      conclusion
  in
    Cases_on ‘^(rand projection)’ goal context
  end;

val elab_expr_pre_def = cv_auto_trans_pre_rec
  "elab_expr_pre elab_args_pre elab_values_pre elab_components_pre elab_access_pre elab_arg_values_pre elab_destinations_pre elab_inline_elements_pre elab_base_pre"
  elab_expr_def (
  WF_REL_TAC ‘measure (λx. case x of
     INL (ctx, n, e) => 4 * cv_size e + 2
   | INR (INL (ctx, n, id, early, order, tys, es)) => 4 * cv_size es + 1
   | INR (INR (INL (ctx, n, e))) => 4 * cv_size e + 3
   | INR (INR (INR (INL (ctx, n, cs)))) => 4 * cv_size cs
   | INR (INR (INR (INR (INL (ctx, n, e))))) => 4 * cv_size e + 1
   | INR (INR (INR (INR (INR (INL (ctx, n, es)))))) => 4 * cv_size es
   | INR (INR (INR (INR (INR (INR (INL (ctx, n, cs))))))) => 4 * cv_size cs + 3
   | INR (INR (INR (INR (INR (INR (INR (INL (ctx, n, a, element, i, es)))))))) => 4 * cv_size es + 2
   | INR (INR (INR (INR (INR (INR (INR (INR ((ctx, n, e))))))))) => 4 * cv_size e + 3)’ >>
  rpt conj_tac >>
  (cv_termination_tac >>
   rpt IF_CASES_TAC >> gvs[] >>
   simp[cvTheory.cv_size_def] >>
   rpt (cv_projection_cases_tac >> cv_termination_tac))
);

val unfold_elab_expr_pre_tac = PURE_ONCE_REWRITE_TAC [elab_expr_pre_def];

Theorem elab_pre_bounded[local]:
  !b.
  (!ctx n e. 4 * src_expr_size e + 2 < b ==> elab_expr_pre ctx n e) /\
  (!ctx n id early order tys es. 4 * list_size src_expr_size es + 1 < b ==>
     elab_args_pre ctx n id early order tys es) /\
  (!ctx n e. 4 * src_expr_size e + 3 < b ==> elab_values_pre ctx n e) /\
  (!ctx n cs. 4 * list_size (option_size src_expr_size) cs < b ==>
     elab_components_pre ctx n cs) /\
  (!ctx n e. 4 * src_expr_size e + 1 < b ==> elab_access_pre ctx n e) /\
  (!ctx n es. 4 * list_size src_expr_size es < b ==> elab_arg_values_pre ctx n es) /\
  (!ctx n cs. 4 * list_size (option_size src_expr_size) cs + 3 < b ==>
     elab_destinations_pre ctx n cs) /\
  (!ctx n a element i es. 4 * list_size src_expr_size es + 2 < b ==>
     elab_inline_elements_pre ctx n a element i es) /\
  (!ctx n e. 4 * src_expr_size e + 3 < b ==> elab_base_pre ctx n e)
Proof
  completeInduct_on ‘b’ >> rpt conj_tac >> rpt gen_tac >> disch_tac >>
  qpat_x_assum ‘!m. m < b ==> _’ (drule_then strip_assume_tac) >>
  (* Unfold once per elaborator, then use the size bound per clause. *)
  FIRST [unfold_elab_expr_pre_tac >> rpt conj_tac >>
         FIRST [rpt gen_tac >> rpt (disch_then strip_assume_tac) >>
                rpt BasicProvers.VAR_EQ_TAC >>
                ASM_SIMP_TAC elab_size_ss [] >>
                rpt (BasicProvers.PURE_TOP_CASE_TAC >>
                     ASM_SIMP_TAC elab_size_ss [])]]
QED

Theorem elab_expr_pre[cv_pre]:
  (∀ctx n v. elab_expr_pre ctx n v) ∧
  (∀ctx n id early order tys es. elab_args_pre ctx n id early order tys es) ∧
  (∀ctx n e. elab_values_pre ctx n e) ∧
  (∀ctx n cs. elab_components_pre ctx n cs) ∧
  (∀ctx n e. elab_access_pre ctx n e)
Proof
  conj_tac >-
    (rpt gen_tac >> irule (cj 1 elab_pre_bounded) >>
     qexists_tac ‘4 * src_expr_size v + 3’ >> simp[]) >>
  conj_tac >-
    (rpt gen_tac >> irule (cj 2 elab_pre_bounded) >>
     qexists_tac ‘4 * list_size src_expr_size es + 2’ >> simp[]) >>
  conj_tac >-
    (rpt gen_tac >> irule (cj 3 elab_pre_bounded) >>
     qexists_tac ‘4 * src_expr_size e + 4’ >> simp[]) >>
  conj_tac >-
    (rpt gen_tac >> irule (cj 4 elab_pre_bounded) >>
     qexists_tac ‘4 * list_size (option_size src_expr_size) cs + 1’ >> simp[]) >>
  rpt gen_tac >> irule (cj 5 elab_pre_bounded) >>
  qexists_tac ‘4 * src_expr_size e + 2’ >> simp[]
QED

Theorem elab_arg_values_pre[cv_pre]:
  ∀ctx n es. elab_arg_values_pre ctx n es
Proof
  rpt gen_tac >> irule (cj 6 elab_pre_bounded) >>
  qexists_tac ‘4 * list_size src_expr_size es + 1’ >> simp[]
QED

val () = cv_auto_trans elab_condition_def;
