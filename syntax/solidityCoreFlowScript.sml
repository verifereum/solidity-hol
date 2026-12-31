Theory solidityCoreFlow
Ancestors
  solidityCoreSafety
Libs
  cv_transLib

Definition option_atoms_def:
  (option_atoms NONE = []) ∧
  (option_atoms (SOME (a : core_atom)) = [a])
End

Definition navigation_atoms_def:
  (navigation_atoms (FieldNavigation _) = []) ∧
  (navigation_atoms (IndexNavigation i) = [i])
End

Definition core_operation_atoms_def:
  (core_operation_atoms (ScalarOperation _ _ _ args) = args) ∧
  (core_operation_atoms (ConvertOperation _ a) = [a]) ∧
  (core_operation_atoms (TupleOperation args) = args) ∧
  (core_operation_atoms (TupleComponentOperation _ a) = [a]) ∧
  (core_operation_atoms (ReadOperation _ a) = [a]) ∧
  (core_operation_atoms (StorageSlotOperation _ a) = [a]) ∧
  (core_operation_atoms (NavigateOperation _ a nav) = a :: navigation_atoms nav) ∧
  (core_operation_atoms (AllocateMemoryOperation _ len) = [len]) ∧
  (core_operation_atoms (BytesToFixedOperation _ a) = [a]) ∧
  (core_operation_atoms (ArrayIndexOperation a i) = [a; i]) ∧
  (core_operation_atoms (CalldataSliceOperation a lo hi) = a :: lo :: option_atoms hi) ∧
  (core_operation_atoms (CopyToMemoryOperation a) = [a]) ∧
  (core_operation_atoms (ArrayLengthOperation a) = [a]) ∧
  (core_operation_atoms (BuiltinOperation _ args) = args) ∧
  (core_operation_atoms (AbiEncodeOperation sel _ args) = option_atoms sel ++ args) ∧
  (core_operation_atoms (AbiEncodePackedOperation _ args) = args) ∧
  (core_operation_atoms (AbiDecodeOperation _ a) = [a]) ∧
  (core_operation_atoms (TryDecodeErrorOperation _ _ a) = [a]) ∧
  (core_operation_atoms (MaterializeRevertDataOperation a) = [a]) ∧
  (core_operation_atoms (ArrayPushOperation _ a) = [a]) ∧
  (core_operation_atoms (ArrayPopOperation a) = [a]) ∧
  (core_operation_atoms (InternalCallOperation _ args) = args) ∧
  (core_operation_atoms (FunctionValueCallOperation a args) = a :: args) ∧
  (core_operation_atoms (ExternalFunctionOperation addr sel) = [addr; sel]) ∧
  (core_operation_atoms (FunctionMemberOperation _ a) = [a]) ∧
  (core_operation_atoms (ExternalCallOperation _ sel _ _ addr value gas args) =
    sel :: addr :: value :: (option_atoms gas ++ args)) ∧
  (core_operation_atoms (LowLevelCallOperation _ addr value gas data) =
    addr :: value :: data :: option_atoms gas) ∧
  (core_operation_atoms (CreateContractOperation _ _ value salt args) =
    value :: (option_atoms salt ++ args)) ∧
  (core_operation_atoms (TryCreateContractOperation _ _ value salt args) =
    value :: (option_atoms salt ++ args)) ∧
  (core_operation_atoms (TransferOperation _ addr value) = [addr; value]) ∧
  (core_operation_atoms (SelfDestructOperation a) = [a]) ∧
  (core_operation_atoms (TryExternalCallOperation _ sel _ _ addr value gas args) =
    sel :: addr :: value :: (option_atoms gas ++ args)) ∧
  (core_operation_atoms (LinkCreateContractOperation _ _ _ value salt args) =
    value :: (option_atoms salt ++ args)) ∧
  (core_operation_atoms _ = [])
End

Datatype:
  core_access = CoreWritable | CoreImmutable | CoreReadOnly
End

Datatype:
  core_slot = CoreField ast_id | CoreIndex num
End

Datatype:
  core_slots = CoreStructSlots (ast_id list) | CoreArraySlots num
End

Datatype:
  core_shell = <|
    shell_slots : core_slots;
    initialized : core_slot list
  |>
End

Datatype:
  core_flow_value
    = CoreReady
    | CoreUnassigned
    | CoreSuccessFlag ast_id
    | CoreOnSuccess ast_id
    | CoreProduct (core_flow_value list)
    | CoreShell ast_id
    | CoreShellSlot ast_id (core_slot option)
    | CoreReference core_access
End

Datatype:
  core_flow_target = CoreBindingTarget ast_id | CoreValueTarget core_flow_value
End

Datatype:
  core_flow = <|
    values : (ast_id # core_flow_value) list;
    captured : (ast_id # core_flow_target) list;
    shells : (ast_id # core_shell) list;
    succeeded : ast_id list
  |>
End

Definition core_shell_slot_def:
  (core_shell_slot (CoreStructSlots fs) (CoreField f) ⇔ MEM f fs) ∧
  (core_shell_slot (CoreArraySlots len) (CoreIndex i) ⇔ i < len) ∧
  (core_shell_slot _ _ ⇔ F)
End

Definition core_shell_ready_def:
  (core_shell_ready (shell : core_shell) ⇔
    case shell.shell_slots of
      CoreStructSlots fs => EVERY (λf. MEM (CoreField f) shell.initialized) fs
    | CoreArraySlots len =>
        LENGTH (nub (FILTER (core_shell_slot shell.shell_slots) shell.initialized)) = len)
End

Definition core_flow_ready_def:
  (core_flow_ready flow CoreUnassigned ⇔ F) ∧
  (core_flow_ready flow (CoreOnSuccess x) ⇔ MEM x flow.succeeded) ∧
  (core_flow_ready flow (CoreProduct values) ⇔ core_flow_values_ready flow values) ∧
  (core_flow_ready flow (CoreShell x) ⇔
    case ALOOKUP flow.shells x of
      SOME shell => core_shell_ready shell
    | NONE => F) ∧
  (core_flow_ready flow (CoreShellSlot x slot) ⇔
    case ALOOKUP flow.shells x of
      SOME shell =>
        core_shell_ready shell ∨
        (case slot of SOME s => MEM s shell.initialized | NONE => F)
    | NONE => F) ∧
  (core_flow_ready flow _ ⇔ T) ∧
  (core_flow_values_ready flow [] ⇔ T) ∧
  (core_flow_values_ready flow (value :: vs) ⇔
    core_flow_ready flow value ∧ core_flow_values_ready flow vs)
End

Definition core_flow_atom_def:
  (core_flow_atom flow (ConstantAtom _) = CoreReady) ∧
  (core_flow_atom flow (BoundAtom x) =
    case ALOOKUP flow.values x of SOME value => value | NONE => CoreUnassigned)
End

Definition core_default_flow_def:
  core_default_flow ty =
    case ty of
      LocatedT MemoryLoc element =>
        if byte_sequence_type element ∨ (case element of ArrayT _ NONE => T | _ => F)
        then CoreReady
        else CoreUnassigned
    | LocatedT _ _ => CoreUnassigned
    | _ => CoreReady
End

Definition core_try_flow_def:
  core_try_flow x tys =
    CoreProduct (CoreSuccessFlag x :: MAP
      (λty. if core_default_flow ty = CoreReady then CoreReady else CoreOnSuccess x) tys ++
      [CoreReady])
End

Definition core_atom_literal_ok_def:
  (core_atom_literal_ok env (ConstantAtom (InternalFunctionValue (INL f))) ⇔
    IS_SOME (ALOOKUP env.function_ids f)) ∧
  (core_atom_literal_ok env (ConstantAtom (InternalFunctionValue (INR w))) ⇔
    w < 2 ** 64) ∧
  (core_atom_literal_ok env (ConstantAtom (BytesValue bs)) ⇔ LENGTH bs < 2 ** 64) ∧
  (core_atom_literal_ok env _ ⇔ T)
End

Definition core_flow_operands_ready_def:
  core_flow_operands_ready flow atoms ⇔
    EVERY (λa. core_flow_ready flow (core_flow_atom flow a)) atoms
End

Definition core_flow_binding_type_def:
  (core_flow_binding_type ctx (ConstantAtom _) = NONE) ∧
  (core_flow_binding_type ctx (BoundAtom x) = ALOOKUP ctx.bindings x)
End

Definition core_navigation_slot_def:
  (core_navigation_slot (FieldNavigation f) = SOME (CoreField f)) ∧
  (core_navigation_slot (IndexNavigation (ConstantAtom (IntegerValue i))) =
     if i < 0 then NONE else SOME (CoreIndex (Num i))) ∧
  (core_navigation_slot _ = NONE)
End

Definition core_flow_navigate_def:
  core_flow_navigate ctx flow a nav =
    if ¬core_flow_operands_ready flow (navigation_atoms nav) then NONE
    else
      case core_flow_atom flow a of
        CoreShell x => SOME (CoreShellSlot x (core_navigation_slot nav))
      | value =>
          if core_flow_ready flow value then
            SOME (CoreReference
              (case core_flow_binding_type ctx a of
                 SOME (SingleType (LocatedT CalldataLoc _)) => CoreReadOnly
               | _ => CoreWritable))
          else NONE
End

Definition core_flow_forget_def:
  core_flow_forget (x : ast_id) entries = FILTER (λentry. FST entry ≠ x) entries
End

(* Defaults allocate fixed objects recursively. Dynamic objects use the zero
 * slot, so a dynamic edge ends this allocation check. *)
Definition core_memory_default_ok_def:
  (core_memory_default_ok env (fuel : num) (ArrayT ty (SOME n)) ⇔
    32 * n + 31 + 2 ** 64 ≤ 2 ** 256 ∧ core_memory_default_ok env fuel ty) ∧
  (core_memory_default_ok env fuel (StructT id) ⇔
    if fuel = 0 then F else
    case lookup_struct env id of
      SOME fields =>
        32 * LENGTH fields + 31 + 2 ** 64 ≤ 2 ** 256 ∧
        core_memory_default_fields_ok env (fuel - 1) (MAP SND fields)
    | NONE => F) ∧
  (core_memory_default_ok env fuel (ArrayT _ NONE) ⇔ T) ∧
  (core_memory_default_ok env fuel ty ⇔ byte_sequence_type ty ∨ core_scalar_type env ty) ∧
  (core_memory_default_fields_ok env fuel [] ⇔ T) ∧
  (core_memory_default_fields_ok env fuel (ty :: tys) ⇔
    core_memory_default_ok env fuel ty ∧ core_memory_default_fields_ok env fuel tys)
Termination
  WF_REL_TAC `inv_image ($< LEX $<) (λx. case x of
    INL (_, fuel, ty) => (fuel, sol_type_size ty)
  | INR (_, fuel, tys) => (fuel, list_size sol_type_size tys))` >>
  rw[solidityASTTheory.sol_type_size_def, listTheory.list_size_def]
End

(* A bound on a successful ABI body's size. Include a word per component
 * for the tuple offsets, and bound every dynamic length by the codec limit. *)
Definition abi_encoded_size_bound_def:
  (abi_encoded_size_bound env (fuel : num) ty =
    case ty of
      BytesT => 2 ** 64 + 64
    | StringT => 2 ** 64 + 64
    | LocatedT _ item => abi_encoded_size_bound env fuel item
    | ArrayT item (SOME n) => n * (32 + abi_encoded_size_bound env fuel item)
    | ArrayT item NONE => 32 + 2 ** 64 * (32 + abi_encoded_size_bound env fuel item)
    | StructT id =>
        if fuel = 0 then 2 ** 256 else
          (case lookup_struct env id of
             NONE => 2 ** 256
           | SOME fields => abi_encoded_tuple_bound env (fuel - 1) (MAP SND fields))
    | _ => 32) ∧
  (abi_encoded_tuple_bound env fuel [] = 0) ∧
  (abi_encoded_tuple_bound env fuel (ty :: tys) =
    32 + abi_encoded_size_bound env fuel ty + abi_encoded_tuple_bound env fuel tys)
Termination
  WF_REL_TAC ‘inv_image ($< LEX $<) (λx. case x of
    INL (env, fuel, ty) => (fuel, sol_type_size ty)
  | INR (env, fuel, tys) => (fuel, list_size sol_type_size tys))’ >>
  rw[solidityASTTheory.sol_type_size_def, listTheory.list_size_def]
End

Definition abi_arguments_fit_def:
  abi_arguments_fit env prefix params ⇔
    2 ** 64 + prefix + abi_encoded_tuple_bound env (LENGTH env.type_declarations) params + 32 <
      2 ** 256
End

Definition core_call_arguments_fit_def[simp]:
  (core_call_arguments_fit env (ExternalCallOperation _ _ params _ _ _ _ _) ⇔
     abi_arguments_fit env 32 params) ∧
  (core_call_arguments_fit env (TryExternalCallOperation _ _ params _ _ _ _ _) ⇔
     abi_arguments_fit env 32 params) ∧
  (core_call_arguments_fit env (CreateContractOperation _ params _ _ _) ⇔
     abi_arguments_fit env 0 params) ∧
  (core_call_arguments_fit env (TryCreateContractOperation _ params _ _ _) ⇔
     abi_arguments_fit env 0 params) ∧
  (core_call_arguments_fit env _ ⇔ T)
End

Definition core_event_arguments_fit_def:
  core_event_arguments_fit env args ⇔
    abi_arguments_fit env 0 (MAP FST (FILTER (λ(_, indexed, _). ¬indexed) args))
End

Definition core_array_length_operand_ok_def:
  core_array_length_operand_ok ctx a ⇔
    case core_flow_binding_type ctx a of
      SOME (SingleType (LocatedT StorageLoc (ArrayT _ (SOME _)))) => F
    | _ => T
End

Definition core_flow_define_def:
  core_flow_define env ctx x annotation op flow =
    if ¬core_call_arguments_fit env op ∨
       ¬EVERY (core_atom_literal_ok env) (core_operation_atoms op) then NONE
    else
      case op of
        DefaultReferenceOperation loc ty =>
          SOME (core_default_flow (LocatedT loc ty), flow)
      | DefaultMemoryOperation ty =>
          if core_memory_default_ok env (LENGTH env.type_declarations) ty
          then SOME (CoreReady, flow) else NONE
      | TupleOperation atoms => SOME (CoreProduct (MAP (core_flow_atom flow) atoms), flow)
      | TupleComponentOperation i a =>
          (case core_flow_atom flow a of
             CoreProduct values => OPTION_MAP (λvalue. (value, flow)) (oEL i values)
           | value => if core_flow_ready flow value then SOME (CoreReady, flow) else NONE)
      | ConvertOperation ty a =>
          if core_flow_binding_type ctx a = SOME (SingleType ty) then
            SOME (core_flow_atom flow a, flow)
          else if core_flow_operands_ready flow [a] then SOME (CoreReady, flow) else NONE
      | NavigateOperation _ a nav =>
          OPTION_MAP (λvalue. (value, flow)) (core_flow_navigate ctx flow a nav)
      | ImmutableReferenceOperation _ => SOME (CoreReference CoreImmutable, flow)
      | StateReferenceOperation _ => SOME (CoreReference CoreWritable, flow)
      | ArrayLengthOperation a =>
          if core_array_length_operand_ok ctx a ∧ core_flow_operands_ready flow [a]
          then SOME (CoreReady, flow) else NONE
      | ArrayPushOperation _ a =>
          if ¬core_flow_operands_ready flow [a] then NONE
          else
            (case annotation of
               ReferenceType _ => SOME (CoreReference CoreWritable, flow)
             | _ => SOME (CoreReady, flow))
      | AllocateMemoryOperation ty len =>
          if ¬core_flow_operands_ready flow [len] ∨
            (case ty of
               ArrayT element NONE =>
                 ¬core_memory_default_ok env (LENGTH env.type_declarations) element
             | _ => F)
          then NONE else
            (case (case ty of
                     ArrayT _ (SOME k) => SOME (CoreArraySlots k)
                   | StructT s =>
                       OPTION_MAP (λfields. CoreStructSlots (MAP FST fields))
                         (lookup_struct env s)
                   | _ => NONE) of
               NONE => SOME (CoreReady, flow)
             | SOME slots =>
                 let count = case slots of CoreStructSlots fs => LENGTH fs
                                         | CoreArraySlots k => k in
                 if 32 * count + 31 + 2 ** 64 > 2 ** 256 then NONE
                 else SOME (CoreShell x, flow with shells :=
                   (x, <| shell_slots := slots; initialized := [] |>) ::
                   core_flow_forget x flow.shells))
      | TryExternalCallOperation _ _ _ rets _ _ _ _ =>
          if core_flow_operands_ready flow (core_operation_atoms op)
          then SOME (core_try_flow x rets, flow)
          else NONE
      | _ =>
          if core_flow_operands_ready flow (core_operation_atoms op)
          then SOME (CoreReady, flow)
          else NONE
End

Definition core_flow_set_value_def:
  core_flow_set_value x value (flow : core_flow) =
    flow with values := (x, value) :: core_flow_forget x flow.values
End

Definition core_flow_capture_def:
  core_flow_capture t target (flow : core_flow) =
    flow with captured := (t, target) :: core_flow_forget t flow.captured
End

Definition core_flow_write_def:
  core_flow_write creation t value flow =
    case ALOOKUP flow.captured t of
      SOME (CoreBindingTarget x) =>
        (case value of
           CoreShell _ => SOME (core_flow_set_value x value flow)
         | _ =>
             if core_flow_ready flow value
             then SOME (core_flow_set_value x value flow) else NONE)
    | SOME (CoreValueTarget dest) =>
        if ¬core_flow_ready flow value then NONE else
          (case dest of
             CoreReference CoreWritable => SOME flow
           | CoreReference CoreImmutable => if creation then SOME flow else NONE
           | CoreShellSlot x slot =>
               (case (ALOOKUP flow.shells x, slot) of
                  (SOME shell, SOME s) =>
                    if core_shell_slot shell.shell_slots s then
                      SOME (flow with shells :=
                        (x, shell with initialized := s :: shell.initialized) ::
                        core_flow_forget x flow.shells)
                    else SOME flow
                | (SOME _, NONE) => SOME flow
                | _ => NONE)
           | _ => NONE)
    | NONE => NONE
End

Definition core_flow_live_def:
  core_flow_live ctx x ⇔ IS_SOME (ALOOKUP ctx.bindings x)
End

Definition core_flow_leave_value_def:
  (core_flow_leave_value ctx flow (CoreProduct values) =
    (case core_flow_leave_values ctx flow values of
       SOME vs => SOME (CoreProduct vs)
     | NONE => NONE)) ∧
  (core_flow_leave_value ctx flow (CoreShell x) =
    if core_flow_live ctx x then SOME (CoreShell x)
    else if core_flow_ready flow (CoreShell x) then SOME CoreReady else NONE) ∧
  (core_flow_leave_value ctx flow (CoreShellSlot x slot) =
    if core_flow_live ctx x then SOME (CoreShellSlot x slot)
    else if core_flow_ready flow (CoreShellSlot x slot)
    then SOME (CoreReference CoreWritable) else NONE) ∧
  (core_flow_leave_value ctx flow (CoreSuccessFlag x) =
    SOME (if core_flow_live ctx x then CoreSuccessFlag x else CoreReady)) ∧
  (core_flow_leave_value ctx flow (CoreOnSuccess x) =
    SOME (if core_flow_live ctx x then CoreOnSuccess x
          else if MEM x flow.succeeded then CoreReady else CoreUnassigned)) ∧
  (core_flow_leave_value ctx flow value = SOME value) ∧
  (core_flow_leave_values ctx flow [] = SOME []) ∧
  (core_flow_leave_values ctx flow (v :: vs) =
    case (core_flow_leave_value ctx flow v, core_flow_leave_values ctx flow vs) of
      (SOME v', SOME vs') => SOME (v' :: vs')
    | _ => NONE)
End

Definition core_flow_leave_target_def:
  (core_flow_leave_target ctx flow (CoreValueTarget value) =
    OPTION_MAP CoreValueTarget (core_flow_leave_value ctx flow value)) ∧
  (core_flow_leave_target ctx flow (CoreBindingTarget x) =
    if core_flow_live ctx x then SOME (CoreBindingTarget x) else NONE)
End

Definition core_flow_leave_bindings_def:
  (core_flow_leave_bindings ctx flow [] = SOME []) ∧
  (core_flow_leave_bindings ctx flow ((x,v) :: bindings) =
    if ¬core_flow_live ctx x then core_flow_leave_bindings ctx flow bindings
    else
      case (core_flow_leave_value ctx flow v, core_flow_leave_bindings ctx flow bindings) of
        (SOME v', SOME bs) => SOME ((x,v') :: bs)
      | _ => NONE)
End

Definition core_flow_leave_captures_def:
  (core_flow_leave_captures ctx flow [] = SOME []) ∧
  (core_flow_leave_captures ctx flow ((x,t) :: captured) =
    if IS_NONE (ALOOKUP ctx.targets x) then core_flow_leave_captures ctx flow captured
    else
      case (core_flow_leave_target ctx flow t, core_flow_leave_captures ctx flow captured) of
        (SOME t', SOME ts) => SOME ((x,t') :: ts)
      | _ => NONE)
End

Definition core_flow_leave_scope_def:
  core_flow_leave_scope ctx flow =
    case (core_flow_leave_bindings ctx flow flow.values,
          core_flow_leave_captures ctx flow flow.captured) of
      (SOME values, SOME captured) =>
        SOME (flow with <| values := values; captured := captured;
          shells := FILTER (core_flow_live ctx o FST) flow.shells;
          succeeded := FILTER (core_flow_live ctx) flow.succeeded |>)
    | _ => NONE
End

Definition core_flow_join_value_def:
  core_flow_join_value left right v w =
    if v = w then v
    else if core_flow_ready left v ∧ core_flow_ready right w then
      (case (v, w) of
         (CoreReference _, CoreReference _) => CoreReference CoreReadOnly
       | _ => CoreReady)
    else CoreUnassigned
End

Definition core_flow_join_def:
  core_flow_join left right = left with <|
    values := MAP (λ(x,v). (x, core_flow_join_value left right v
                                (core_flow_atom right (BoundAtom x)))) left.values;
    shells := MAP (λ(x, shell). (x, shell with initialized :=
      case ALOOKUP right.shells x of
        SOME other => FILTER (λs. MEM s other.initialized) shell.initialized
      | NONE => [])) left.shells;
    succeeded := FILTER (λx. MEM x right.succeeded) left.succeeded
  |>
End

Definition core_flow_merge_def:
  (core_flow_merge NONE r = r) ∧
  (core_flow_merge (SOME l) NONE = SOME l) ∧
  (core_flow_merge (SOME l) (SOME r) = SOME (core_flow_join l r))
End

(* A subsequent iteration must meet the facts used to check the first one. *)
Definition core_flow_covers_def:
  core_flow_covers expected actual ⇔
    EVERY (λ(x, v).
      case v of
        CoreUnassigned => T
      | CoreReady => core_flow_ready actual (core_flow_atom actual (BoundAtom x))
      | _ => v = core_flow_atom actual (BoundAtom x)) expected.values ∧
    EVERY (λ(x, shell).
      case ALOOKUP actual.shells x of
        SOME s => s.shell_slots = shell.shell_slots ∧
                  EVERY (λslot. MEM slot s.initialized) shell.initialized
      | NONE => F) expected.shells ∧
    EVERY (λentry. MEM entry actual.captured) expected.captured ∧
    EVERY (λx. MEM x actual.succeeded) expected.succeeded
End

Datatype:
  core_flow_exits = <|
    flow_normal : core_flow option;
    flow_break : core_flow option;
    flow_continue : core_flow option
  |>
End

Definition core_flow_normal_def:
  core_flow_normal result =
    <| flow_normal := result; flow_break := NONE; flow_continue := NONE |>
End

Definition core_flow_merge_exits_def:
  core_flow_merge_exits left right =
    <| flow_normal := core_flow_merge left.flow_normal right.flow_normal;
       flow_break := core_flow_merge left.flow_break right.flow_break;
       flow_continue := core_flow_merge left.flow_continue right.flow_continue |>
End

Definition core_flow_project_def:
  (core_flow_project ctx NONE = SOME NONE) ∧
  (core_flow_project ctx (SOME flow) = OPTION_MAP SOME (core_flow_leave_scope ctx flow))
End

Definition core_flow_project_exits_def:
  core_flow_project_exits ctx exits =
    case (core_flow_project ctx exits.flow_normal, core_flow_project ctx exits.flow_break,
          core_flow_project ctx exits.flow_continue) of
      (SOME n, SOME b, SOME c) =>
        SOME <| flow_normal := n; flow_break := b; flow_continue := c |>
    | _ => NONE
End

Definition core_flow_true_def:
  core_flow_true flow a =
    case core_flow_atom flow a of
      CoreSuccessFlag x => flow with succeeded := x :: flow.succeeded
    | _ => flow
End

Definition core_flow_check_atoms_def:
  core_flow_check_atoms env flow atoms ⇔
    core_flow_operands_ready flow atoms ∧ EVERY (core_atom_literal_ok env) atoms
End

Definition core_flow_check_leaf_def:
  core_flow_check_leaf env creation ctx flow stmt =
    case stmt of
      DefineStmt x ty op =>
        (case core_flow_define env ctx x ty op flow of
           SOME (v, next) =>
             SOME (core_flow_normal
               (case op of SelfDestructOperation _ => NONE
                | _ => SOME (core_flow_set_value x v next)))
         | NONE => NONE)
    | CaptureBindingStmt t x =>
        SOME (core_flow_normal (SOME (core_flow_capture t (CoreBindingTarget x) flow)))
    | CaptureValueStmt t a =>
        (case core_flow_atom flow a of
           CoreReference access =>
             SOME (core_flow_normal
               (SOME (core_flow_capture t (CoreValueTarget (CoreReference access)) flow)))
         | CoreShellSlot x s =>
             SOME (core_flow_normal
               (SOME (core_flow_capture t (CoreValueTarget (CoreShellSlot x s)) flow)))
         | _ => NONE)
    | CaptureReferenceFieldStmt t a nav =>
        OPTION_MAP (λv. core_flow_normal
          (SOME (core_flow_capture t (CoreValueTarget v) flow)))
          (core_flow_navigate ctx flow a nav)
    | BindReferenceStmt t _ a =>
        if core_atom_literal_ok env a
        then OPTION_MAP (λnext. core_flow_normal (SOME next))
               (core_flow_write creation t (core_flow_atom flow a) flow)
        else NONE
    | WriteScalarStmt t _ a =>
        if core_atom_literal_ok env a
        then OPTION_MAP (λnext. core_flow_normal (SOME next))
               (core_flow_write creation t (core_flow_atom flow a) flow)
        else NONE
    | ResetTargetStmt t _ =>
        OPTION_MAP (λnext. core_flow_normal (SOME next))
          (core_flow_write creation t CoreReady flow)
    | CopyContentsStmt _ _ _ a b =>
        if core_flow_check_atoms env flow [a; b] then SOME (core_flow_normal (SOME flow))
        else NONE
    | BreakStmt => SOME ((core_flow_normal NONE) with flow_break := SOME flow)
    | ContinueStmt => SOME ((core_flow_normal NONE) with flow_continue := SOME flow)
    | PanicStmt _ => SOME (core_flow_normal NONE)
    | ReturnStmt atoms =>
        if core_flow_check_atoms env flow atoms then SOME (core_flow_normal NONE) else NONE
    | RevertStmt a =>
        if core_flow_check_atoms env flow [a] then SOME (core_flow_normal NONE) else NONE
    | RevertErrorStmt _ _ atoms =>
        if core_flow_check_atoms env flow atoms then SOME (core_flow_normal NONE) else NONE
    | EmitStmt _ values =>
        if core_event_arguments_fit env values ∧
           core_flow_check_atoms env flow (MAP (λ(_,_,a). a) values)
        then SOME (core_flow_normal (SOME flow)) else NONE
    | _ => NONE
End

(* Fully initialized values need no shell or success-flag identity across
 * iterations. Captured targets and partially initialized values still do. *)
Definition core_flow_loop_value_def:
  (core_flow_loop_value flow (CoreShell x) =
    if core_flow_ready flow (CoreShell x) then CoreReady else CoreShell x) ∧
  (core_flow_loop_value flow (CoreOnSuccess x) =
    if core_flow_ready flow (CoreOnSuccess x) then CoreReady else CoreOnSuccess x) ∧
  (core_flow_loop_value _ value = value)
End

Definition core_flow_loop_head_def:
  core_flow_loop_head flow =
    flow with values := MAP (λ(x,v). (x, core_flow_loop_value flow v)) flow.values
End

Theorem core_flow_loop_head_idem[simp]:
  core_flow_loop_head (core_flow_loop_head flow) = core_flow_loop_head flow
Proof
  ‘∀v. core_flow_loop_value (core_flow_loop_head flow) (core_flow_loop_value flow v) =
       core_flow_loop_value flow v’ by
    (Cases >> simp[core_flow_loop_head_def, core_flow_loop_value_def, core_flow_ready_def] >>
     rpt (BasicProvers.TOP_CASE_TAC >> gvs[core_flow_loop_value_def, core_flow_ready_def])) >>
  ‘MAP (λ(x,v). (x, core_flow_loop_value (core_flow_loop_head flow) v))
       (MAP (λ(x,v). (x, core_flow_loop_value flow v)) flow.values) =
   MAP (λ(x,v). (x, core_flow_loop_value flow v)) flow.values’ by
    (simp[listTheory.MAP_MAP_o, listTheory.MAP_EQ_f, combinTheory.o_DEF] >> Cases >> simp[]) >>
  fs[core_flow_loop_head_def]
QED

Definition core_flow_close_loop_def:
  core_flow_close_loop ctx before pre body =
    case (core_flow_leave_scope ctx pre, core_flow_project_exits ctx body) of
      (SOME condition_exit, SOME body_exit) =>
        if (case core_flow_merge body_exit.flow_normal body_exit.flow_continue of
              NONE => T
            | SOME next => core_flow_covers before next) then
          SOME (core_flow_normal
            (core_flow_merge (SOME condition_exit) body_exit.flow_break))
        else NONE
    | _ => NONE
End

Definition check_core_flow_def:
  (check_core_flow env creation ctx flow [] = SOME (core_flow_normal (SOME flow))) ∧
  (check_core_flow env creation ctx flow (stmt :: rest) =
    case (check_core_flow_stmt env creation ctx flow stmt, check_core_stmts env ctx [stmt]) of
      (SOME step, SOME next) =>
        (case step.flow_normal of
           NONE => SOME step
         | SOME out =>
             (case check_core_flow env creation next out rest of
                SOME later =>
                  (case (core_flow_project ctx later.flow_break,
                         core_flow_project ctx later.flow_continue) of
                     (SOME breaks, SOME continues) =>
                       SOME (core_flow_merge_exits
                         (step with flow_normal := NONE)
                         (later with <| flow_break := breaks; flow_continue := continues |>))
                   | _ => NONE)
              | NONE => NONE))
    | _ => NONE) ∧
  (check_core_flow_stmt env creation ctx flow (IfStmt c yes no) =
    if ¬core_flow_check_atoms env flow [c] then NONE else
    case (check_core_flow env creation ctx (core_flow_true flow c) yes,
          check_core_flow env creation ctx flow no) of
      (SOME yes_exit, SOME no_exit) =>
        (case (core_flow_project_exits ctx yes_exit, core_flow_project_exits ctx no_exit) of
           (SOME y, SOME n) => SOME (core_flow_merge_exits y n)
         | _ => NONE)
    | _ => NONE) ∧
  (check_core_flow_stmt env creation ctx flow (WhileStmt prelude c body) =
    let pre_ctx = ctx with in_loop := F; head = core_flow_loop_head flow in
    case (check_core_flow env creation pre_ctx head prelude,
          check_core_stmts env pre_ctx prelude) of
      (SOME pre_exit, SOME body_ctx) =>
        (case pre_exit.flow_normal of
           NONE => core_flow_project_exits ctx pre_exit
         | SOME pre =>
             if ¬core_flow_check_atoms env pre [c] then NONE else
             (case check_core_flow env creation (body_ctx with in_loop := T)
                     (core_flow_true pre c) body of
                SOME body_exit => core_flow_close_loop ctx head pre body_exit
              | NONE => NONE))
    | _ => NONE) ∧
  (check_core_flow_stmt env creation ctx flow stmt =
    core_flow_check_leaf env creation ctx flow stmt)
Termination
  WF_REL_TAC ‘measure (λx. case x of
    INL (env, creation, ctx, flow, stmts) => list_size core_stmt_size stmts
  | INR (env, creation, ctx, flow, stmt) => core_stmt_size stmt)’ >>
  rw[solidityCoreTheory.core_stmt_size_def, listTheory.list_size_def]
End

Theorem check_core_flow_loop_head[simp]:
  check_core_flow_stmt env creation ctx (core_flow_loop_head flow) (WhileStmt prelude c body) =
    check_core_flow_stmt env creation ctx flow (WhileStmt prelude c body)
Proof
  simp[Once check_core_flow_def, SimpLHS] >>
  simp[Once check_core_flow_def, SimpRHS]
QED

Definition core_procedure_initial_flow_def:
  core_procedure_initial_flow (p : core_procedure) =
    <|
      values := MAP (λ(x,_). (x, CoreReady)) p.parameters ++
                MAP (λ(x,ty). (x, core_default_flow ty)) p.return_bindings;
      captured := []; shells := []; succeeded := [] |>
End

Definition core_procedure_flow_def:
  core_procedure_flow env creation (p : core_procedure) ⇔
    case check_core_flow env creation (procedure_check_context p)
           (core_procedure_initial_flow p) p.body of
      NONE => F
    | SOME exits =>
        IS_NONE exits.flow_break ∧ IS_NONE exits.flow_continue ∧
        (case exits.flow_normal of
           NONE => T
         | SOME out =>
             core_flow_operands_ready out (MAP (λ(x,_). BoundAtom x) p.return_bindings))
End

Definition core_safety_environment_def:
  core_safety_environment env ⇔
    wf_core_function_ids env ∧
    EVERY (λf. IS_SOME (ALOOKUP env.function_ids f)) env.creation_function_ids ∧
    EVERY (λ(_, decl). case decl of
             StructDeclaration fields => 32 * LENGTH fields + 31 + 2 ** 64 ≤ 2 ** 256
           | _ => T) env.type_declarations
End

Definition safe_core_entry_def:
  safe_core_entry env prog creation root ⇔
    case root of
      NONE => T
    | SOME f =>
        if MEM f prog.unsupported_procedures then T else
          core_safety_environment env ∧
          core_entry_assembly_free env prog creation (SOME f) ∧
          EVERY (λg. case lookup_procedure env g of
                       SOME p => core_procedure_flow env creation p
                     | NONE => F)
            (core_reachable_ids (LENGTH env.procedures) env creation [f])
End

Theorem core_safety_environment_struct_bound:
  core_safety_environment env ∧ lookup_struct env id = SOME fields ⇒
  32 * LENGTH fields + 31 + 2 ** 64 ≤ 2 ** 256
Proof
  strip_tac >> fs[solidityCoreWfTheory.lookup_struct_def, AllCaseEqs()] >>
  drule alistTheory.ALOOKUP_MEM >>
  fs[core_safety_environment_def, listTheory.EVERY_MEM, pairTheory.FORALL_PROD] >>
  disch_then (fn th => first_x_assum (fn all => mp_tac (MATCH_MP all th))) >> simp[]
QED

Theorem safe_core_entry_lookup:
  wf_core_program env prog ∧ safe_core_entry env prog creation (SOME f) ∧
  ¬MEM f prog.unsupported_procedures ∧
  MEM g (core_reachable_ids (LENGTH env.procedures) env creation [f]) ⇒
  ∃p. lookup_procedure env g = SOME p ∧ wf_core_procedure env p ∧
      core_procedure_flow env creation p ∧ core_stmts_assembly_free p.body ∧
      EVERY (λcallee. MEM callee (core_reachable_ids (LENGTH env.procedures)
                                   env creation [f]))
        (core_procedure_callees env creation g)
Proof
  rw[safe_core_entry_def] >>
  drule_all core_entry_assembly_free_lookup >> strip_tac >>
  drule_all solidityCoreWfTheory.wf_core_program_lookup >> strip_tac >>
  gvs[listTheory.EVERY_MEM] >>
  qpat_x_assum `∀id. MEM id _ ⇒ (case lookup_procedure env id of SOME p => _ | NONE => F)`
    (qspec_then `p.procedure_id` mp_tac) >> simp[]
QED

val () = cv_auto_trans option_atoms_def;
val () = cv_auto_trans navigation_atoms_def;
val () = cv_auto_trans core_operation_atoms_def;
val () = cv_auto_trans core_shell_slot_def;
val () = cv_auto_trans core_shell_ready_def;
val () = cv_auto_trans core_flow_ready_def;
val () = cv_auto_trans core_flow_atom_def;
val () = cv_auto_trans core_default_flow_def;
val () = cv_auto_trans core_try_flow_def;
val () = cv_auto_trans core_atom_literal_ok_def;
val () = cv_auto_trans core_flow_operands_ready_def;
val () = cv_auto_trans core_flow_binding_type_def;
val () = cv_auto_trans core_navigation_slot_def;
val () = cv_auto_trans core_flow_navigate_def;
val () = cv_auto_trans core_flow_forget_def;
val () = cv_auto_trans_rec core_memory_default_ok_def (
  WF_REL_TAC `inv_image ($< LEX $<) (λx. case x of
    INL (_, fuel, ty) => (cv$c2n fuel, cv_size ty)
  | INR (_, fuel, tys) => (cv$c2n fuel, cv_size tys))` >>
  cv_termination_tac);
val () = cv_auto_trans_rec abi_encoded_size_bound_def (
  WF_REL_TAC ‘inv_image ($< LEX $<) (λx. case x of
    INL (env, fuel, ty) => (cv$c2n fuel, cv_size ty)
  | INR (env, fuel, tys) => (cv$c2n fuel, cv_size tys))’ >>
  cv_termination_tac
);
val () = cv_auto_trans abi_arguments_fit_def;
val () = cv_auto_trans core_call_arguments_fit_def;
val () = cv_auto_trans core_event_arguments_fit_def;
val () = cv_auto_trans core_array_length_operand_ok_def;
val () = cv_auto_trans core_flow_define_def;
val () = cv_auto_trans core_flow_set_value_def;
val () = cv_auto_trans core_flow_capture_def;
val () = cv_auto_trans core_flow_write_def;
val () = cv_auto_trans core_flow_live_def;
val () = cv_auto_trans core_flow_leave_value_def;
val () = cv_auto_trans core_flow_leave_target_def;
val () = cv_auto_trans core_flow_leave_bindings_def;
val () = cv_auto_trans core_flow_leave_captures_def;
val () = cv_auto_trans core_flow_leave_scope_def;
val () = cv_auto_trans core_flow_join_value_def;
val () = cv_auto_trans core_flow_join_def;
val () = cv_auto_trans core_flow_merge_def;
val () = cv_auto_trans core_flow_covers_def;
val () = cv_auto_trans core_flow_normal_def;
val () = cv_auto_trans core_flow_merge_exits_def;
val () = cv_auto_trans core_flow_project_def;
val () = cv_auto_trans core_flow_project_exits_def;
val () = cv_auto_trans core_flow_true_def;
val () = cv_auto_trans core_flow_check_atoms_def;
val () = cv_auto_trans core_flow_check_leaf_def;
val () = cv_auto_trans core_flow_loop_value_def;
val () = cv_auto_trans core_flow_loop_head_def;
val () = cv_auto_trans core_flow_close_loop_def;

val check_core_flow_pre_def = cv_auto_trans_pre_rec
  "check_core_flow_pre check_core_flow_stmt_pre" (SPEC_ALL check_core_flow_def) (
    WF_REL_TAC ‘measure (λx. case x of
      INL (env, creation, ctx, flow, stmts) => cv_size stmts
    | INR (env, creation, ctx, flow, stmt) => cv_size stmt)’ >>
    cv_termination_tac
  );

Theorem check_core_flow_pre[cv_pre,local]:
  (∀env creation ctx flow stmts. check_core_flow_pre env creation ctx flow stmts) ∧
  (∀env creation ctx flow stmt. check_core_flow_stmt_pre env creation ctx flow stmt)
Proof
  ho_match_mp_tac check_core_flow_ind >> rpt strip_tac >>
  simp[Once check_core_flow_pre_def, solidityCoreWfTheory.check_core_stmts_pre,
       solidityCoreWfTheory.core_check_context_in_loop_update] >>
  rw[] >> fs[]
QED

val () = cv_auto_trans core_procedure_initial_flow_def;
val () = cv_auto_trans core_procedure_flow_def;
val () = cv_auto_trans core_safety_environment_def;
val () = cv_auto_trans safe_core_entry_def;
