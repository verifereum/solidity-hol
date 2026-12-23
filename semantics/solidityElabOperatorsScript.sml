Theory solidityElabOperators
Ancestors solidityImport solidityEvaluator solidityElabBase
Libs cv_transLib wordsLib solidityElabLib

val () = monadsyntax.enable_monad "elab_rule";
val () = monadsyntax.enable_monadsyntax ();

Definition conditional_prefix_def:
  conditional_prefix st sf r =
    with1 r (λ((ds, ct, cf, payload), n).
      INL ((ds, st ++ ct, sf ++ cf, payload), n))
End

Definition prepend_conditional_def:
  prepend_conditional head tail =
    with2 head tail (λ((ds, ct, cf, v), _) ((ds', ct', cf', vs), n).
      INL ((ds ++ ds', ct ++ ct', cf ++ cf', v :: vs), n))
End

Definition rule_comparison_def:
  rule_comparison id ty op al ar =
    let equality = (op = SrcEq ∨ op = SrcNe) in
    let ordered = (op = SrcLt ∨ op = SrcGt ∨ op = SrcLe ∨ op = SrcGe) in
    let cop = if equality then EqualOp else LessThanOp in
    if ¬(equality ∨ ordered) ∨ IS_NONE (scalar_operator_signature cop ty)
    then rule_fail [(id, "unsupported binary operator")] else
    do
      v <- rule_fresh BoolT
        (ScalarOperation ty UncheckedArithmetic cop
          (if op = SrcGt ∨ op = SrcLe then [ar; al] else [al; ar]));
      if op = SrcNe ∨ op = SrcLe ∨ op = SrcGe then
        rule_fresh BoolT (ScalarOperation BoolT UncheckedArithmetic BoolNotOp [v])
      else return v
    od
End

Definition unary_operator_def:
  unary_operator op =
    if op = SrcNegate then SOME NegateOp
    else if op = SrcBitNot then SOME BitNotOp
    else if op = SrcNot then SOME BoolNotOp
    else NONE
End

(* A struct's members with their types, in declaration order. *)
Definition struct_field_types_def:
  (struct_field_types [] = SOME []) ∧
  (struct_field_types ((v : src_variable) :: vs) =
    case (field_variable_type v, struct_field_types vs) of
      (SOME ty, SOME fields) => SOME ((v.var_info.node_id, ty) :: fields)
    | _ => NONE)
End

(* The values a struct constructor's arguments are converted to: each field's
 * value in memory. *)
Definition field_write_def:
  field_write n i s f ty (a, vt) =
    write_operand i (FieldDestination s (AstId f) (element_type MemoryLoc ty))
      (INL (([], a, vt), n))
End

Definition field_writes_def:
  (field_writes n (id : num) s ((f, ty) :: fields) (i :: ids) (v :: vs) =
    let head = field_write n i s f ty v in
    prepend_effects head
      (field_writes (elab_after n head) id s fields ids vs)) ∧
  (field_writes n id s [] [] [] = INL (([], ()), n)) ∧
  (field_writes n id s _ _ _ = INR [(id, "value count mismatch")])
End

Definition inline_array_type_def:
  inline_array_type tid =
    case decode_elementary_identifier tid of
      SOME (LocatedT MemoryLoc (ArrayT element (SOME k))) => SOME (element, k)
    | _ => NONE
End

(* Keep higher-order list and option operations outside the expression mutual
 * translation. *)
(* The compiler's fold gives an integer literal or a compile-time placeholder
 * for a fraction. Discarding the result needs no runtime conversion. *)
Definition rational_constant_def:
  rational_constant tid =
    case decode_type_identifier tid of
      SOME (SrcRational i d) =>
        SOME (if d = 1 then (ConstantAtom (IntegerValue i), ElabLiteral)
              else (ConstantAtom (BoolValue F), ElabRational))
    | _ => NONE
End

(* A conditional's type: its annotation's, or, for a storage reference type
 * the annotation cannot name (one holding a mapping), the true arm's. *)
Definition conditional_value_type_def:
  conditional_value_type tid vt =
    case identifier_type tid of
      SOME ty => SOME (read_value_type ty)
    | NONE =>
        case vt of
          ElabType (LocatedT StorageLoc ty) =>
            if source_type_matches (LocatedT StorageLoc ty) tid ∨
               source_type_matches ty tid
            then SOME (LocatedT StorageLoc ty)
            else NONE
        | _ => NONE
End

Definition conditional_join_type_def:
  conditional_join_type ctx tid vt =
    case conditional_value_type tid vt of
      SOME ty =>
        if (located_value_type ty ∨ is_stored_scalar_type ty) ∧
           memory_binding_ok ctx.enums ctx.structs ty
        then OPTION_MAP (λop. (ty, op)) (join_operation ty)
        else NONE
    | NONE => NONE
End

Definition conditional_branch_def:
  conditional_branch id target ty (a, vt) n =
    run_rule n (do
      value <- rule_at id (rule_coerce ty a vt);
      rule_write (LocalDestination target ty) value
    od)
End

Definition conditional_leaf_def:
  conditional_leaf ctx n (id, ti, fi) tid tv fv =
    case conditional_join_type ctx tid (SND tv) of
      NONE => INR [(id, "unsupported conditional type")]
    | SOME (ty, op) =>
        with1 (run_rule n (do
          target <- rule_reserve;
          rule_bind_at target (SingleType ty) op;
          return target
        od)) (λ((ds, target), next).
          let t = conditional_branch ti target ty tv next in
          let f = case fv of
                    NONE => INR []
                  | SOME v => conditional_branch fi target ty v (elab_after next t) in
          with2 t f (λ((ct, ()), _) ((cf, ()), stop).
            INL ((ds, ct, cf, (BoundAtom (AstId target), ElabType ty)), stop)))
End

Definition conditional_nested_def:
  conditional_nested st sf r =
    with1 (conditional_prefix st sf r) (λ((ds, ct, cf, vs), n).
      INL ((ds, ct, cf, (ConstantAtom (BoolValue F), ElabTuple vs)), n))
End

Definition conditional_values_def:
  (conditional_values fuel ctx n (id : num) (ti : num) (fi : num) [] [] [] =
    INL (([], [], [], []), n)) ∧
  (conditional_values fuel ctx n id ti fi (tid :: tids)
                      ((at, vt) :: ts) (false_value :: fs) =
    let head =
      case tuple_type_identifiers tid of
        NONE => conditional_leaf ctx n (id, ti, fi) tid (at, vt) false_value
      | SOME ids =>
          if fuel = 0 then INR [(id, "unsupported conditional type")] else
          case tuple_values n at vt of
            NONE => INR [(id, "unsupported conditional type")]
          | SOME (st, tvs, nt) =>
              case (case false_value of
                      SOME (af, vf) =>
                        OPTION_MAP (λ(sf, fvs, next). (sf, MAP SOME fvs, next))
                          (tuple_values nt af vf)
                    | NONE => SOME ([], MAP (K NONE) tvs, nt)) of
                NONE => INR [(id, "unsupported conditional type")]
              | SOME (sf, fvs, next) =>
                  conditional_nested st sf
                    (conditional_values (fuel - 1) ctx next id ti fi ids tvs fvs) in
    prepend_conditional head
      (conditional_values fuel ctx (elab_after n head) id ti fi tids ts fs)) ∧
  (conditional_values fuel ctx n id ti fi _ _ _ = INR [(id, "value count mismatch")])
Termination
  WF_REL_TAC ‘inv_image ($< LEX $<)
    (λ(fuel,ctx,n,id,ti,fi,tids,ts,fs). (fuel,LENGTH tids))’ >>
  simp[]
End

Definition conditional_condition_def:
  conditional_condition id r =
    with1 r (λ((ss, a, vt), n).
      require [(vt = ElabType BoolT, (id, "condition not a bool"))]
        (INL ((ss, a), n)))
End

Definition conditional_expression_def:
  conditional_expression ctx id ti fi tid condition true_arm false_arm =
    case true_arm of
      INR bs =>
        let joins = with1 false_arm (λ((sf, af, vf), n).
          conditional_values (LENGTH tid) ctx n id fi ti [tid] [(af, vf)] [NONE]) in
        with3 condition true_arm joins (λ_ _ _. INR bs)
    | INL _ =>
    let joins = with1 true_arm (λ((st, at, vt), n).
      let fv = case false_arm of
                 INL ((_, af, vf), _) => SOME (af, vf)
               | INR _ => NONE in
      case conditional_values (LENGTH tid) ctx (elab_after n false_arm)
             id ti fi [tid] [(at, vt)] [fv] of
        INL x => conditional_prefix st
          (case false_arm of INL ((sf, _, _), _) => sf | INR _ => []) (INL x)
      | INR bs =>
          (* The join visits paired leaves; diagnostics follow arm order. *)
          INR (FILTER (λb. FST b ≠ fi) bs ++ FILTER (λb. FST b = fi) bs)) in
    with3 condition joins false_arm (λ((sc, cond), _) ((ds, ct, cf, vs), next) ignored.
      case vs of
        [v] => run_rule next (do
          rule_splice sc;
          rule_splice ds;
          rule_splice [IfStmt cond ct cf];
          return v
        od)
      | _ => INR [(id, "value count mismatch")])
End

Definition struct_constructor_fields_def:
  struct_constructor_fields structs id =
    OPTION_BIND (source_struct_members structs id) struct_field_types
End

Definition inline_array_start_def:
  inline_array_start ctx n id tid count =
    case inline_array_type tid of
      NONE => (INL (), INR [(id, "unsupported inline array type")])
    | SOME (element, k) =>
        let obj = ArrayT element (SOME k) in
        let ty = LocatedT MemoryLoc obj in
        (require [(k = count ∧ memory_binding_ok ctx.enums ctx.structs ty,
                   (id, "unsupported inline array"))] (INL ()),
         run_rule n (do
           a <- rule_fresh ty
             (AllocateMemoryOperation obj (ConstantAtom (IntegerValue (&k))));
           return (a, element, obj)
         od))
End

Definition inline_element_def:
  inline_element id a element i r =
    write_operand id (ElementDestination a (ConstantAtom (IntegerValue (&i)))
                        (ArrayT element NONE)) r
End

Definition inline_array_def:
  inline_array shape allocation elements =
    with3 shape allocation elements (λ_ ((ss, a, _, obj), _) ((ws, ()), n).
      run_rule n (do
        rule_splice ss;
        rule_splice ws;
        return (a, ElabType (LocatedT MemoryLoc obj))
      od))
End

Definition unchecked_elements_def:
  unchecked_elements r =
    with1 (operand_values r) (λ((ss, _), n). INL ((ss, ()), n))
End

Definition binary_left_def:
  binary_left id op tid keep r =
    with1 r (λ((ss, a, vt), n).
      if IS_SOME (rational_constant tid) then INL ((ss, a, vt, NONE), n)
      else run_rule n (do
        rule_splice ss;
        if op = SrcAnd ∨ op = SrcOr then do
          b <- rule_at id (rule_coerce BoolT a vt);
          target <- rule_reserve;
          rule_bind_at target (SingleType BoolT) (ConvertOperation BoolT b);
          return (BoundAtom (AstId target), ElabType BoolT, SOME target)
        od else do
          saved <- if keep then rule_keep a vt else return a;
          return (saved, vt, NONE)
        od
      od))
End

Definition binary_right_def:
  binary_right id op tid r =
    with1 r (λ((ss, a, vt), n).
      if IS_SOME (rational_constant tid) ∨ ¬(op = SrcAnd ∨ op = SrcOr) then r
      else run_rule n (do
        rule_splice ss;
        b <- rule_at id (rule_coerce BoolT a vt);
        return (b, ElabType BoolT)
      od))
End

Definition binary_operation_def:
  binary_operation ctx id li ri op common tid left right =
    case rational_constant tid of
      SOME v =>
        with2 left right (λ((sl, _, _, _), _) ((sr, _, _), n).
          require [(sl = [] ∧ sr = [], (id, "folded operand not a literal"))]
            (INL (([], v), n)))
    | NONE =>
        case (identifier_type common, identifier_type tid) of
          (SOME ty, SOME _) =>
            let aop = arithmetic_operator op in
            let out = if IS_SOME aop then ty else BoolT in
            let rt = case aop of
                       SOME a => right_operand_type a ty | NONE => ty in
            ensure (annotation_matches tid (ElabType out)) (id, "type annotation mismatch")
              (with2 left right (λ((sl, al, vl, target), _) ((sr, ar, vr), n).
                case target of
                  SOME result =>
                    with1 (run_rule n (do
                      rule_splice sr;
                      rule_write (LocalDestination result BoolT) ar
                    od)) (λ((rhs, ()), next).
                      run_rule next (do
                        rule_splice sl;
                        rule_splice [if op = SrcAnd then IfStmt al rhs []
                                     else IfStmt al [] rhs];
                        return (al, ElabType BoolT)
                      od))
                | NONE =>
                    case convert_operands n id [li; ri] [ValueOf ty; ValueOf rt]
                           [INL (al, vl); INL (ar, vr)] of
                      INL (cs, _, [a; b], next) =>
                        run_rule next (do
                          rule_splice sl;
                          rule_splice sr;
                          rule_splice cs;
                          value <- (case aop of
                                      SOME arithmetic => rule_operation id ty ctx.mode arithmetic [a; b]
                                    | NONE => rule_comparison id ty op a b);
                          return (value, ElabType out)
                        od)
                    | INL _ => INR [(id, "value count mismatch")]
                    | INR bs => INR bs))
        | _ => reject (id, "unsupported operator type")
                 (with2 left right (λ_ _. INL ()))
End

Definition struct_constructor_def:
  struct_constructor ctx id struct_id args order tid r =
    let obj = StructT (AstId struct_id) in
    let ty = LocatedT MemoryLoc obj in
    let invalid = (id, "unsupported struct constructor") in
    case struct_constructor_fields ctx.structs struct_id of
      NONE => reject invalid r
    | SOME fields =>
        ensure (source_type_matches ty tid ∧ LENGTH args = LENGTH fields ∧
                argument_order_ok order (LENGTH args) ∧
                memory_binding_ok ctx.enums ctx.structs ty) invalid
          (with1 r (λ((ss, vs), n).
            case (arrange order vs, arrange order (expr_ids args)) of
              (SOME vs', SOME ids) =>
                with1 (run_rule n (rule_fresh ty
                  (AllocateMemoryOperation obj (ConstantAtom (IntegerValue (&LENGTH fields))))))
                  (λ((ds, a), next).
                    let writes = field_writes next id a fields ids vs' in
                    let result =
                      if ISL writes ∨ order = [] then writes else
                      case OPTION_BIND (source_argument_order order) (λord. arrange ord fields) of
                        SOME source_fields =>
                          with1 (field_writes next id a source_fields (expr_ids args) vs)
                            (λ_. writes)
                      | NONE => writes in
                    with1 result (λ((ws, ()), finish).
                      run_rule finish (do
                        rule_splice ss;
                        rule_splice ds;
                        rule_splice ws;
                        return (a, ElabType ty)
                      od)))
            | _ => INR [(id, "argument order")]))
End

Definition new_array_def:
  new_array ctx id size_id tn tid r =
    with_type_name id tn r (λobj.
      let ty = LocatedT MemoryLoc obj in
      require [((byte_sequence_type obj ∨
                 (located_object_shape MemoryLoc obj ∧ case obj of ArrayT _ NONE => T | _ => F)) ∧
                memory_binding_ok ctx.enums ctx.structs ty ∧ source_type_matches ty tid,
                (id, "unsupported new expression"))]
        (INL obj)) (λ((ss, a, vt), n) obj.
      let ty = LocatedT MemoryLoc obj in
      require [(index_value_ok a vt, (id, "unsupported new expression"))]
        (run_rule n (do
          rule_splice ss;
          len <- rule_at size_id (rule_coerce (UintT 256) a vt);
          v <- rule_fresh ty (AllocateMemoryOperation obj len);
          return (v, ElabType ty)
        od)))
End

Definition literal_expression_def:
  literal_expression n id kind value tid =
    let result =
      if kind = BoolLiteral then
        if (value = "true" ∨ value = "false") ∧ tid = "t_bool" then
          SOME (ConstantAtom (BoolValue (value = "true")), ElabType BoolT)
        else NONE
      else if kind ≠ NumberLiteral ∧ isPREFIX "t_stringliteral_" tid then
        SOME (ConstantAtom (BytesValue (MAP (n2w o ORD) value)), ElabBytesLiteral)
      else if kind ≠ NumberLiteral then NONE
      else if tid = "t_address" then
        (case fromDecString value of
           SOME i =>
             if i < 2 ** 160 then
               SOME (ConstantAtom (AddressValue (n2w i)), ElabType (AddressT NonpayableAddress))
             else NONE
         | NONE => NONE)
      else rational_constant tid in
    case result of
      SOME v => INL (([], v), n)
    | NONE => INR [(id, "unsupported literal")]
End

Definition enum_value_def:
  enum_value ctx n id tn index tid =
    case normalize_type_name tn of
      SOME (EnumT (AstId enum_id)) =>
        (case ALOOKUP ctx.enums enum_id of
           SOME members =>
             let ty = EnumT (AstId enum_id) in
             require [(index < members, (id, "unsupported enum value"))]
               (typed_operation n id "unsupported enum value" tid ty
                 (ConvertOperation ty (ConstantAtom (IntegerValue (&index)))))
         | NONE => INR [(id, "unsupported enum value")])
    | SOME _ => INR [(id, "unsupported enum value")]
    | NONE => INR (type_name_blockers (id, "unsupported enum value") tn)
End

Definition type_member_def:
  type_member n id member tn tid =
    with1 (type_name_result id tn) (λty.
      require [(source_type_matches ty tid, (id, "type annotation mismatch"))]
        (case type_bound member ty of
           SOME i => run_rule n (do
             a <- rule_fresh ty (ConvertOperation ty (ConstantAtom (IntegerValue i)));
             return (a, ElabType ty)
           od)
         | NONE => INR [(id, "unsupported type member")]))
End

Definition unary_operation_def:
  unary_operation ctx id operand_id op tid r =
    case rational_constant tid of
      SOME value =>
        with1 r (λ((ss, _, _), n).
          require [(ss = [], (id, "folded operand not a literal"))]
            (INL (([], value), n)))
    | NONE =>
        case (unary_operator op, identifier_type tid) of
          (SOME uop, SOME ty) =>
            with1 r (λ((ss, a, vt), n).
              run_rule n (do
                rule_splice ss;
                value <- rule_at operand_id (rule_coerce ty a vt);
                v <- rule_operation id ty ctx.mode uop [value];
                return (v, ElabType ty)
              od))
        | (NONE, _) => reject (id, "unsupported unary operator") r
        | _ => reject (id, "unsupported operator type") r
End

Definition conversion_value_def:
  conversion_value id operand_id ty a vt =
    case (vt, ty, a) of
      (ElabProduct _, _, _) => rule_fail [(operand_id, "tuple used as a value")]
    | (ElabTuple _, _, _) => rule_fail [(operand_id, "tuple used as a value")]
    | (ElabRational, _, _) => rule_fail [(operand_id, "rational number value")]
    | (ElabType (LocatedT _ BytesT), FixedBytesT k, _) =>
        rule_fresh ty (BytesToFixedOperation k a)
    | (ElabType (LocatedT _ _), FixedBytesT _, _) =>
        rule_fail [(id, "unsupported type conversion")]
    | (ElabBytesLiteral, _, _) => rule_at operand_id (rule_coerce ty a vt)
    | (ElabLiteral, AddressT _, ConstantAtom (IntegerValue i)) =>
        if 0 ≤ i ∧ i < 2 ** 160 then
          return (ConstantAtom (AddressValue (n2w (Num i))))
        else rule_fail [(id, "unsupported type conversion")]
    | (ElabLiteral, FixedBytesT k, ConstantAtom (IntegerValue i)) =>
        if 0 ≤ i ∧ i < 2 ** (8 * k) then
          rule_fresh ty (ConvertOperation ty
            (ConstantAtom (BytesValue (num_to_bytes k (Num i)))))
        else rule_fail [(id, "unsupported type conversion")]
    | (ElabType src, _, ConstantAtom scalar) => do
        b <- if src = ty then return a else rule_fresh src (ConvertOperation src (ConstantAtom scalar));
        rule_fresh ty (ConvertOperation ty b)
      od
    | _ => rule_fresh ty (ConvertOperation ty a)
End

Definition type_conversion_def:
  type_conversion id operand_id tn tid r =
    with_type_name id tn r (λtarget.
      case identifier_type tid of
        NONE => INR [(id, "unsupported conversion result type")]
      | SOME ty =>
          require [(ty = target ∨ (case ty of LocatedT _ element => target = element | _ => F),
                    (id, "unsupported type conversion"))]
            (INL (target, ty))) (λ((ss, a, vt), n) (target, ty).
      require [((ty = target ∨ byte_sequence_type target ∨ vt = ElabType ty) ∧
                 ¬((is_fixed_point_type ty ∨
                     (case vt of ElabType src => is_fixed_point_type src | _ => F)) ∧
                   vt ≠ ElabType ty), (id, "unsupported type conversion"))]
        (run_rule n (do
          rule_splice ss;
          value <- conversion_value id operand_id ty a vt;
          return (value, ElabType ty)
        od)))
End

Definition tuple_expression_def:
  tuple_expression id (cs : src_expr option list) r =
    ensure (¬MEM NONE cs) (id, "tuple with an empty component")
      (with1 r (λ((ss, vs), n). INL ((ss, ConstantAtom (BoolValue F), ElabTuple vs), n)))
End

Definition expand_values_def:
  expand_values r =
    with1 r (λ((ss, a, vt), n).
      case tuple_values n a vt of
        NONE => INL ((ss, [(a, vt)]), n)
      | SOME (cs, vs, next) => run_rule next (do
          rule_splice ss;
          rule_splice cs;
          return vs
        od))
End

Definition component_value_def:
  component_value keep r =
    with1 r (λ((ss, a, vt), n).
      if keep then
        let (cs, vs, next) = snapshot_values n [(a, vt)] in
        run_rule next (do
          rule_splice ss;
          rule_splice cs;
          return vs
        od)
      else INL ((ss, [(a, vt)]), n))
End

Definition prepend_component_def:
  prepend_component head tail =
    with2 head tail (λ((ss, vs), _) ((ts, rest), n).
      run_rule n (do
        rule_splice ss;
        rule_splice ts;
        return (vs ++ rest)
      od))
End

val () = cv_auto_trans unary_operator_def;
val () = cv_auto_trans struct_field_types_def;
val () = cv_auto_trans field_write_def;
val () = cv_auto_trans field_writes_def;
val () = cv_auto_trans inline_array_type_def;
val () = cv_auto_trans rational_constant_def;
val () = cv_auto_trans conditional_value_type_def;
val () = cv_auto_trans conditional_join_type_def;
val () = cv_rule conditional_prefix_def;
val () = cv_rule prepend_conditional_def;
val () = cv_rule conditional_branch_def;
val () = cv_rule conditional_leaf_def;
val () = cv_rule conditional_nested_def;

val conditional_values_pre_def = cv_auto_trans_pre_rec
  "conditional_values_pre" conditional_values_def (
  WF_REL_TAC ‘inv_image ($< LEX $<)
    (λ(fuel,ctx,n,id,ti,fi,tids,ts,fs). (cv$c2n fuel,cv_size tids))’ >>
  cv_termination_tac
);

Theorem conditional_values_pre[cv_pre,local]:
  ∀fuel ctx n id ti fi tids ts fs. conditional_values_pre fuel ctx n id ti fi tids ts fs
Proof
  ho_match_mp_tac conditional_values_ind >> rpt strip_tac >>
  simp[Once conditional_values_pre_def] >> rw[AllCaseEqs()] >> gvs[AllCaseEqs()] >>
  Cases_on ‘tuple_type_identifiers tid’ >> Cases_on ‘fuel = 0’ >> gvs[] >>
  rpt (BasicProvers.PURE_TOP_CASE_TAC >> gvs[AllCaseEqs()])
QED

val () = cv_rule conditional_condition_def;
val () = cv_rule conditional_expression_def;
val () = cv_auto_trans struct_constructor_fields_def;
val () = cv_rule inline_array_start_def;
val () = cv_auto_trans inline_element_def;
val () = cv_rule inline_array_def;
val () = cv_rule unchecked_elements_def;
val () = cv_rule binary_left_def;
val () = cv_rule binary_right_def;
val () = cv_auto_trans
  (SIMP_RULE std_ss (rule_operation_def :: rule_comparison_def :: rule_ss ())
    binary_operation_def);
val () = cv_rule literal_expression_def;
val () = cv_rule enum_value_def;
val () = cv_rule type_member_def;
val () = cv_rule new_array_def;
val () = cv_auto_trans
  (SIMP_RULE std_ss (rule_operation_def :: rule_ss ()) unary_operation_def);
val () = cv_auto_trans
  (SIMP_RULE std_ss (conversion_value_def :: rule_ss ()) type_conversion_def);
val () = cv_rule struct_constructor_def;
val () = cv_rule tuple_expression_def;
val () = cv_rule expand_values_def;
val () = cv_rule component_value_def;
val () = cv_rule prepend_component_def;
