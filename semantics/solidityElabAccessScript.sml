Theory solidityElabAccess
Ancestors solidityImport solidityEvaluator solidityElabBase
Libs cv_transLib wordsLib solidityElabLib

val () = monadsyntax.enable_monad "elab_rule";
val () = monadsyntax.enable_monadsyntax ();

(* Memory bounds checks happen at the reverse write, after all target
 * operands have run. Other scalar targets were captured left to right. *)
Definition tuple_write_def:
  tuple_write n (id : num) t target a vt =
    run_rule n
      (case t of
         NONE => do
           rule_at id (assignment_value T target a vt);
           return ()
         od
       | SOME captured =>
           let ty = destination_type target in
           if is_fixed_point_type ty ∧
              (case target of ReferenceDestination _ _ => T | _ => F)
           then rule_fail [(id, "store of a fixed-point value")]
           else do
             value <- rule_at id (rule_coerce ty a vt);
             rule_splice [store_target captured ty value]
           od)
End

Datatype:
  tuple_target = TupleHole | TupleTarget (num option) destination
               | TupleTargets (tuple_target list)
End

Definition finish_tuple_write_def:
  finish_tuple_write here rest =
    with2 here rest (λ((ss, ()), n) ((ws, ()), n1).
      run_rule n (do
        rule_splice ws;
        rule_splice ss;
        return ()
      od))
End

Definition tuple_writes_def:
  (tuple_writes n (id : num) [] [] = INL (([], ()), n)) ∧
  (tuple_writes n id (NONE :: cs) (_ :: vs) = tuple_writes n id cs vs) ∧
  (tuple_writes n id (SOME (t, target) :: cs) ((a, vt) :: vs) =
    let rest = tuple_writes n id cs vs in
    finish_tuple_write (tuple_write (elab_after n rest) id t target a vt) rest) ∧
  (tuple_writes n id _ _ = INR [(id, "unsupported tuple assignment")])
End

(* Match source and destination trees before writing. A hole consumes one
 * component regardless of its shape. *)
Definition match_tuple_targets_def:
  (match_tuple_targets n [] [] = SOME ([], [], [], n)) ∧
  (match_tuple_targets n (d :: ds) ((a, vt) :: vs) =
    case (case d of
            TupleHole => SOME ([], [NONE], [(a, vt)], n)
          | TupleTarget t target => SOME ([], [SOME (t, target)], [(a, vt)], n)
          | TupleTargets cs =>
              (case tuple_values n a vt of
                 NONE => NONE
               | SOME (ss, xs, n1) =>
                   (case match_tuple_targets n1 cs xs of
                      NONE => NONE
                    | SOME (ss', ds', vs', n2) => SOME (ss ++ ss', ds', vs', n2)))) of
      NONE => NONE
    | SOME (ss, ds', vs', n1) =>
        (case match_tuple_targets n1 ds vs of
           NONE => NONE
         | SOME (ss', ds'', vs'', n2) => SOME (ss ++ ss', ds' ++ ds'', vs' ++ vs'', n2))) ∧
  (match_tuple_targets n _ _ = NONE)
Termination
  WF_REL_TAC ‘measure (λ(n,ds,vs). list_size tuple_target_size ds)’ >>
  simp[snd (TypeBase.size_of “:tuple_target”), listTheory.list_size_def]
End

(* A tuple of destinations, possibly in parentheses, as against a
 * parenthesised destination `(e)`, which is the destination e itself. *)
Definition tuple_destination_def:
  tuple_destination e =
    case e of
      SrcTupleExpression _ [SOME e'] _ => tuple_destination e'
    | SrcTupleExpression _ _ _ => T
    | _ => F
End

Definition finish_delete_def:
  finish_delete ctx (id : num) ss target n =
    let ty = destination_type target in
    let allowed =
      case ty of
        LocatedT MemoryLoc element => memory_binding_ok ctx.enums ctx.structs ty
      | LocatedT _ _ => F
      | MappingT _ _ => F
      | _ => is_stored_scalar_type ty ∨
             (located_object_shape StorageLoc ty ∧
              memory_binding_ok ctx.enums ctx.structs (LocatedT StorageLoc ty)) in
    if ¬allowed then INR [(id, "delete of this type or location")] else
    if is_fixed_point_type ty ∧ (case target of ReferenceDestination _ _ => T | _ => F)
    then INR [(id, "store of a fixed-point value")] else
    run_rule n (do
      rule_splice ss;
      (case ty of
         LocatedT MemoryLoc element => do
           value <- rule_fresh ty (DefaultMemoryOperation element);
           rule_write target value
         od
       | _ => do
           id <- rule_capture target;
           rule_splice [ResetTargetStmt (AstId id) ty]
         od);
      return (ConstantAtom (BoolValue F), ElabProduct [])
    od)
End

Definition delete_access_def:
  delete_access ctx id tid lhs =
    with1 lhs (λ((ss, target), n).
      require [(tid = "t_tuple$__$", (id, "type annotation mismatch"))]
        (finish_delete ctx id ss target n))
End

Definition array_length_def:
  array_length id tid r =
    with1 r (λ((ss, ref, vt), n).
      case vt of
        ElabType (FixedBytesT k) =>
          require [(tid = "t_uint8", (id, "type annotation mismatch"))]
            (run_rule n (do
              rule_splice ss;
              a <- rule_fresh (UintT 8)
                (ConvertOperation (UintT 8) (ConstantAtom (IntegerValue (&k))));
              return (a, ElabType (UintT 8))
            od))
      | _ =>
          require [(tid = "t_uint256", (id, "type annotation mismatch"))]
            (run_rule n (do
              rule_splice ss;
              a <- (case vt of
                      ElabType (LocatedT _ BytesT) =>
                        rule_fresh (UintT 256) (ArrayLengthOperation ref)
                    | ElabType (LocatedT _ (ArrayT _ NONE)) =>
                        rule_fresh (UintT 256) (ArrayLengthOperation ref)
                    | ElabType (LocatedT _ (ArrayT _ (SOME k))) =>
                        return (ConstantAtom (IntegerValue (&k)))
                    | _ => rule_fail [(id, ".length of this expression")]);
              return (a, ElabType (UintT 256))
            od)))
End

Definition tuple_copy_targets_ok_def:
  tuple_copy_targets_ok enums structs targets =
    EVERY (λc. case c of
                   SOME (_, target) => copy_target_ok enums structs target
                 | NONE => T) targets
End

Definition finish_tuple_assignment_def:
  finish_tuple_assignment ctx id lhs_id (op : src_binary_operator option) rhs lhs =
    with2 lhs rhs (λ((ls, targets), n) ((sr, vs), next).
      require [(op = NONE, (id, "unsupported tuple assignment"))]
        (let ds = case targets of [TupleTargets ds] => ds | _ => targets in
         case match_tuple_targets n ds vs of
           NONE => INR [(id, "unsupported tuple assignment")]
         | SOME (cs, ds, values, n1) =>
             require [(tuple_copy_targets_ok ctx.enums ctx.structs ds,
                       (id, "storage copy of this type"))]
               (with1 (tuple_writes n1 lhs_id ds values) (λ((ws, ()), n2).
                 run_rule n2 (do
                   rule_splice sr;
                   rule_splice ls;
                   rule_splice cs;
                   rule_splice ws;
                   return (ConstantAtom (BoolValue F), ElabProduct [])
                 od)))))
End

Definition slice_bounds_ok_def:
  slice_bounds_ok vs = EVERY (λ(a, vt). index_value_ok a vt) vs
End

Definition slice_base_def:
  slice_base ctx id tid r =
    with1 r (λ((ss, ref, vt), n).
      case vt of
        ElabType (LocatedT CalldataLoc ty) =>
          require [(source_type_matches (LocatedT CalldataLoc ty) tid ∧
                    (byte_sequence_type ty ∨
                     case ty of ArrayT element NONE =>
                       static_binding_ok ctx.enums ctx.structs element | _ => F),
                    (id, "unsupported calldata slice type"))]
            (run_rule n (do
              rule_splice ss;
              saved <- rule_keep ref vt;
              return (saved, ty)
            od))
      | _ => INR [(id, "slice of a non-calldata array")])
End

Definition index_range_access_def:
  index_range_access id start last es base bounds =
    with2 base bounds (λ((ss, ref, obj), _) ((bs, vs), n).
      require [(slice_bounds_ok vs, (id, "slice bound of this type"))]
        (case convert_operands n id (expr_ids es)
                 (REPLICATE (LENGTH es) (ValueOf (UintT 256))) (MAP INL vs) of
           INR bs => INR bs
         | INL (cs, _, atoms, next) =>
             case (case (start, last, atoms) of
                     (NONE, NONE, []) => SOME (ConstantAtom (IntegerValue 0), NONE)
                   | (SOME _, NONE, [a]) => SOME (a, NONE)
                   | (NONE, SOME _, [b]) => SOME (ConstantAtom (IntegerValue 0), SOME b)
                   | (SOME _, SOME _, [a; b]) => SOME (a, SOME b)
                   | _ => NONE) of
               NONE => INR [(id, "invalid slice bounds")]
             | SOME (first, end_bound) => run_rule next (do
                 rule_splice ss;
                 rule_splice bs;
                 rule_splice cs;
                 ty <<- LocatedT CalldataLoc obj;
                 value <- rule_fresh ty (CalldataSliceOperation ref first end_bound);
                 return (value, ElabType ty)
               od)))
End

Definition reference_rule_def:
  reference_rule ty op = do
    id <- rule_reserve;
    rule_bind_at id (ReferenceType ty) op;
    return (ReferenceAccess (BoundAtom (AstId id)) ty)
  od
End

Definition identifier_value_def:
  identifier_value ctx n id x tid =
    case ALOOKUP ctx.constants x of
      SOME (RefusedConstant bs) => INR bs
    | SOME (LiveConstant ty w) =>
        if ¬source_type_matches ty tid
        then INR [(id, "type annotation mismatch")] else
        let proc = if ctx.mode = CheckedArithmetic then x else w in
        run_rule n (do
          a <- rule_fresh ty (InternalCallOperation (AstId proc) []);
          return (ValueAccess a (ElabType ty))
        od)
    | NONE =>
        case ALOOKUP ctx.functions x of
          SOME callee => value_access (function_value n id callee tid)
        | NONE => unknown_reference ctx id "unsupported identifier" x
End

Definition access_binding_def:
  access_binding ctx x =
    case ALOOKUP ctx.variables x of
      SOME ty => SOME (LocalBinding, ty)
    | NONE =>
        case ALOOKUP ctx.state x of
          SOME ty => SOME (StateBinding, ty)
        | NONE => OPTION_MAP (λty. (ImmutableBinding, ty)) (ALOOKUP ctx.immutables x)
End

Definition identifier_access_def:
  identifier_access ctx n id x tid =
    case access_binding ctx x of
      NONE => identifier_value ctx n id x tid
    | SOME (kind, ty) =>
        if ¬source_type_matches ty tid then INR [(id, "type annotation mismatch")]
        else run_rule n
          (case kind of
             LocalBinding => rule_return (BindingAccess x ty)
           | StateBinding => reference_rule ty (StateReferenceOperation (AstId x))
           | ImmutableBinding => do
               ref <- rule_reserve;
               rule_bind_at ref (ReferenceType ty) (ImmutableReferenceOperation (AstId x));
               return (ImmutableAccess (BoundAtom (AstId ref)) ty)
             od)
End

Definition member_access_def:
  member_access ctx id root_id member tid base =
    with1 base (λ((ss, access), next).
      case access_type access of
        ElabType (LocatedT loc (StructT (AstId struct_id))) =>
          (case source_struct_field ctx.structs struct_id member of
             NONE => INR [(id, "unsupported struct member")]
           | SOME fty =>
               let ty = if loc = StorageLoc then fty else element_type loc fty in
               require [(source_type_matches ty tid, (id, "type annotation mismatch"))]
                 (if loc = StorageLoc then
                    with1 (location_access root_id base) (λ((ss, ref, _), next).
                      run_rule next (do
                        rule_splice ss;
                        reference_rule ty (NavigateOperation ty ref (FieldNavigation (AstId member)))
                      od))
                  else
                    with1 (read_access root_id base) (λ((ss, ref, _), next).
                      INL ((ss, FieldAccess ref loc struct_id member ty id), next))))
      | _ => INR [(id, "member access on a non-struct")])
End

(* Storage navigation consumes a place. Value indexing copies its receiver
 * here, before the index operand can change a binding. *)
Definition index_base_def:
  index_base id root_id base =
    with1 base (λ((ss, access), next).
      case access_type access of
        ElabType (LocatedT StorageLoc _) =>
          with1 (location_access root_id base) (λ((ss, ref, ty), next).
            case ty of
              MappingT key value => INL ((ss, ref, StorageIndex value (SOME key)), next)
            | ArrayT element len => INL ((ss, ref, StorageIndex element NONE), next)
            | BytesT => INL ((ss, ref, StorageIndex (FixedBytesT 1) NONE), next)
            | _ => INR [(id, "index access on this type")])
      | ElabType ty =>
          (case indexed_element_type ty of
             NONE => INR [(id, "index access on this type")]
           | SOME element =>
               with1 (read_access root_id base) (λ((ss, atom, vt), next).
                 let plan = case ty of
                   LocatedT loc container => ElementIndex loc container element
                 | _ => ValueIndex element in
                 run_rule next (do
                   rule_splice ss;
                   ref <- rule_keep atom vt;
                   return (ref, plan)
                 od)))
      | _ => INR [(id, "index access on this type")])
End

Definition index_type_def:
  (index_type (ValueIndex ty) = ty) ∧
  (index_type (ElementIndex _ _ element) = element) ∧
  (index_type (StorageIndex ty _) = ty)
End

Definition index_key_def:
  (index_key (StorageIndex ty key) = key) ∧
  (index_key _ = NONE)
End

Definition emit_index_def:
  emit_index id ref plan i state =
    case plan of
      ValueIndex ty => (do
        a <- rule_fresh ty (ArrayIndexOperation ref i);
        return (ValueAccess a (ElabType ty))
      od) state
    | ElementIndex loc ty element =>
        rule_return (ElementAccess ref i loc ty element id) state
    | StorageIndex ty key =>
        reference_rule ty (NavigateOperation ty ref (IndexNavigation i)) state
End

Definition rule_index_key_def:
  rule_index_key id key a vt state =
    case key of
      NONE => rule_at id (rule_coerce (UintT 256) a vt) state
    | SOME ty =>
        let (next, ss) = state in
        case convert_operand next (EncodedAs (mapping_key_type ty)) a vt of
          INL ((cs, _, i), n) => INL (i, n, ss ++ cs)
        | INR why => INR [(id, why)]
End

Definition index_access_def:
  index_access id index_id tid phase index =
    with2 phase index (λ((ss, ref, plan), next) ((si, a, vt), n).
      let key = index_key plan in
      let valid_key = case key of SOME ty => ¬is_fixed_point_type ty | NONE => T in
      require [(source_type_matches (index_type plan) tid, (id, "type annotation mismatch"));
               (valid_key, (id, "index by a fixed-point key"));
               (key ≠ NONE ∨ index_value_ok a vt, (index_id, "index of this type"))]
        (run_rule n (do
          rule_splice ss;
          rule_splice si;
          i <- rule_index_key index_id key a vt;
          emit_index id ref plan i
        od)))
End

Definition group_access_def:
  group_access id tid base =
    with1 base (λ((ss, access), next).
      require [(annotation_matches tid (access_type access), (id, "type annotation mismatch"))]
        base)
End

Definition push_access_def:
  push_access id root_id member tid base =
    with1 (location_access root_id base) (λ((ss, ref, ty), next).
      case pushed_element ty of
        NONE => INR [(id, "unsupported array member call")]
      | SOME element =>
          require [(member = "push", (id, "unsupported array member call"));
                   (source_type_matches element tid, (id, "type annotation mismatch"))]
            (run_rule next (do
              rule_splice ss;
              reference_rule element (ArrayPushOperation T ref)
            od)))
End

Datatype:
  array_call_schedule = ArrayPushAccess | ArrayPopCall | ArrayPushCall
                      | ArrayRefusedCall
End

Definition array_call_schedule_def:
  array_call_schedule member (args : src_expr list) (order : num list) =
    if member = "push" ∧ args = [] ∧ order = [] then ArrayPushAccess
    else if member = "pop" ∧ args = [] then ArrayPopCall
    else if member = "push" ∧ LENGTH args = 1 then ArrayPushCall
    else ArrayRefusedCall
End

Definition access_form_def:
  access_form e =
    case e of
      SrcIdentifier _ _ _ _ => T
    | SrcMemberAccess _ _ _ _ => T
    | SrcIndexAccess _ _ _ _ => T
    | SrcFunctionCall _ _ (SrcArrayMember _ member _ _) args order _ =>
        array_call_schedule member args order = ArrayPushAccess
    | SrcTupleExpression _ [SOME _] _ => T
    | _ => F
End

Definition assignment_snapshot_def:
  assignment_snapshot lhs r =
    with1 r (λ((ss, a, vt), n).
      run_rule n (do
        rule_splice ss;
        value <- if (case lhs of SrcIdentifier _ _ _ _ => T | _ => F)
                 then return a else rule_keep a vt;
        return (value, vt)
      od))
End

Definition assignment_def:
  assignment ctx id rhs_id op tid rhs lhs =
    with2 lhs rhs (λ((ls, target), n) ((sr, a, vt), next).
      let ty = destination_type target in
      if op = NONE then
        require [(copy_target_ok ctx.enums ctx.structs target, (id, "storage copy of this type"));
                 (annotation_matches tid (ElabType (assignment_result_type target)),
                  (id, "type annotation mismatch"))]
          (run_rule n (do
             rule_splice sr;
             rule_splice ls;
             (value, value_ty) <- rule_at rhs_id (assignment_value T target a vt);
             (* The reference-valued result re-reads the place. Only a memory
              * element has an address checked against mutable memory again. *)
             result <- if (case target of
                            ElementDestination _ _ _ => located_value_type ty
                          | _ => F)
                       then rule_read target else return value;
             return (result, ElabType value_ty)
           od))
      else
        case compound_operator op of
          NONE => INR [(id, "unsupported compound assignment")]
        | SOME aop =>
            require [(annotation_matches tid (ElabType ty), (id, "type annotation mismatch"))]
              (run_rule n (do
                rule_splice sr;
                rule_splice ls;
                value <- rule_at rhs_id (rule_coerce (right_operand_type aop ty) a vt);
                cur <- rule_read target;
                v <- rule_operation id ty ctx.mode aop [cur; value];
                rule_write target v;
                return (v, ElabType ty)
              od)))
End

Definition update_access_def:
  update_access ctx id tid op prefix lhs =
    with1 lhs (λ((ss, target), n).
      let ty = destination_type target in
      require [(annotation_matches tid (ElabType ty), (id, "type annotation mismatch"))]
        (run_rule n (do
          rule_splice ss;
          cur <- rule_read target;
          old <- if prefix then return cur else rule_keep cur (ElabType ty);
          v <- rule_operation id ty ctx.mode
                 (if op = SrcIncrement then AddOp else SubtractOp)
                 [cur; ConstantAtom (IntegerValue 1)];
          rule_write target v;
          return (if prefix then v else old, ElabType ty)
        od)))
End

Definition tuple_assignment_base_def:
  tuple_assignment_base r =
    with1 r (λ((ss, vs), n).
      let (saved, vs', next) = snapshot_values n vs in
      run_rule next (do
        rule_splice ss;
        rule_splice saved;
        return vs'
      od))
End

Definition capture_tuple_target_def:
  capture_tuple_target r =
    with1 r (λ((ss, target), n).
      run_rule n (do
        rule_splice ss;
        case target of
          ElementDestination ref index ty => do
            i <- rule_keep index (ElabType (UintT 256));
            return (TupleTarget NONE (ElementDestination ref i ty))
          od
        | _ =>
            if storage_copy_destination target then return (TupleTarget NONE target)
            else do
              id <- rule_capture target;
              return (TupleTarget (SOME id) target)
            od
      od))
End

Definition prepend_tuple_target_def:
  prepend_tuple_target target rest =
    with2 target rest (λ((ss, x), n1) ((rs, xs), n).
      run_rule n (do
        rule_splice ss;
        rule_splice rs;
        return (x :: xs)
      od))
End

Definition array_call_receiver_def:
  array_call_receiver id (order : num list) push r =
    with1 r (λ((ss, ref, ty), n).
      case pushed_element ty of
        NONE => INR [(id, "unsupported array member call")]
      | SOME element =>
          require [(order = [], (id, "unsupported array member call"))]
            (run_rule n (do
              rule_splice ss;
              array <- if push then rule_fresh (LocatedT StorageLoc ty) (ReadOperation ty ref)
                       else return ref;
              return (array, element)
            od)))
End

Definition array_pop_def:
  array_pop id tid r =
    with1 r (λ((ss, array, element), n).
      require [(tid = "t_tuple$__$", (id, "unsupported array member call"));
               (¬is_fixed_point_type element, (id, "store of a fixed-point value"))]
        (run_rule n (do
          rule_splice ss;
          id <- rule_reserve;
          rule_bind_at id (ProductType []) (ArrayPopOperation array);
          return (ConstantAtom (BoolValue F), ElabProduct [])
        od)))
End

Definition array_push_def:
  array_push ctx id arg_id tid r arg =
    case r of
      INR bs => INR (bs ++ blockers arg)
    | INL ((ss, array, element), _) =>
        ensure (tid = "t_tuple$__$") (id, "type annotation mismatch")
          (with1 arg (λ((sa, a, vt), n).
            let target = ReferenceDestination (BoundAtom (AstId n)) element in
            require [(copy_target_ok ctx.enums ctx.structs target,
                      (id, "storage copy of this type"))]
              (run_rule n (do
                rule_splice ss;
                rule_splice sa;
                x <- rule_reserve;
                rule_bind_at x (ReferenceType element) (ArrayPushOperation F array);
                rule_at arg_id (assignment_value F target a vt);
                return (ConstantAtom (BoolValue F), ElabProduct [])
              od))))
End

Definition refused_array_call_def:
  refused_array_call id receiver args =
    let refusal = with1 receiver
          (λ_. INR [(id, "unsupported array member call")] : unit elab_result) in
    with2 refusal args (λ_ _. INR [(id, "unsupported array member call")])
End

Definition nested_tuple_target_def:
  nested_tuple_target r =
    with1 r (λ((ss, xs), n). INL ((ss, TupleTargets xs), n))
End

val () = cv_rule tuple_write_def;
val () = cv_rule finish_tuple_write_def;
val () = cv_auto_trans tuple_writes_def;
val () = cv_auto_trans_rec tuple_destination_def (
  WF_REL_TAC ‘measure cv_size’ >> cv_termination_tac
);

val match_tuple_targets_pre_def = cv_auto_trans_pre_rec
  "match_tuple_targets_pre" match_tuple_targets_def (
  WF_REL_TAC ‘measure (λ(n,ds,vs). cv_size ds)’ >> cv_termination_tac
);

Theorem match_tuple_targets_pre[cv_pre,local]:
  ∀n ds vs. match_tuple_targets_pre n ds vs
Proof
  ho_match_mp_tac match_tuple_targets_ind >> rpt strip_tac >>
  simp[Once match_tuple_targets_pre_def] >> rw[AllCaseEqs()] >> gvs[AllCaseEqs()]
QED

val () = cv_rule finish_delete_def;
val () = cv_rule delete_access_def;
val () = cv_rule array_length_def;
val () = cv_auto_trans tuple_copy_targets_ok_def;
val () = cv_rule finish_tuple_assignment_def;
val () = cv_auto_trans slice_bounds_ok_def;
val () = cv_rule slice_base_def;
val () = cv_rule index_range_access_def;
val () = cv_rule identifier_value_def;
val () = cv_auto_trans access_binding_def;
val access_rule_ss = reference_rule_def :: rule_index_key_def ::
  rule_operation_def :: rule_ss ();
fun cv_access_rule th = cv_auto_trans (SIMP_RULE std_ss access_rule_ss th);
val () = cv_access_rule identifier_access_def;
val () = cv_access_rule member_access_def;
val () = cv_rule index_base_def;
val () = cv_auto_trans index_type_def;
val () = cv_auto_trans index_key_def;
val () = cv_access_rule emit_index_def;
val () = cv_access_rule index_access_def;
val () = cv_rule group_access_def;
val () = cv_access_rule push_access_def;
val () = cv_auto_trans array_call_schedule_def;
val () = cv_auto_trans access_form_def;
val () = cv_rule assignment_snapshot_def;
val () = cv_access_rule assignment_def;
val () = cv_access_rule update_access_def;
val () = cv_rule tuple_assignment_base_def;
val () = cv_rule capture_tuple_target_def;
val () = cv_rule prepend_tuple_target_def;
val () = cv_rule nested_tuple_target_def;
val () = cv_rule array_call_receiver_def;
val () = cv_rule array_pop_def;
val () = cv_rule array_push_def;
val () = cv_rule refused_array_call_def;
