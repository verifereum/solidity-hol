Theory solidityElaborate
Ancestors solidityImport solidityEvaluator solidityElabBase solidityElabCalls solidityElabExpr solidityElabStmtRules solidityElabStmt
Libs cv_transLib wordsLib solidityElabLib

val () = monadsyntax.enable_monad "elab_rule";
val () = monadsyntax.enable_monadsyntax ();

(* Functions and units *)
Definition variable_binding_def:
  variable_binding (v : src_variable) =
    case variable_type v of
      SOME ty => SOME (v.var_info.node_id, ty)
    | NONE => NONE
End

Definition core_bindings_def:
  (core_bindings [] = []) ∧
  (core_bindings ((x, ty) :: bs) = (AstId x, ty) :: core_bindings bs)
End

Definition define_parameters_def:
  (define_parameters ((x, ty) :: ps) (a :: as) =
    DefineStmt (AstId x) (SingleType ty) (ConvertOperation ty a) ::
    define_parameters ps as) ∧
  (define_parameters _ _ = [])
End

Definition bind_parameters_def:
  bind_parameters ps args =
    with1 args (λ((ss, atoms), n). run_rule n (do
      rule_splice ss;
      rule_splice (define_parameters ps atoms)
    od))
End

(* Each modifier argument is converted and bound before the next runs. *)
Definition elab_modifier_args_def:
  (elab_modifier_args ctx n (id : num) [] [] = INL (([], ()), n)) ∧
  (elab_modifier_args ctx n id ((x, ty) :: ps) (e :: es) =
    let head = bind_parameters [(x, ty)]
                 (elab_args ctx n (expr_id e) 0 [] (values_of [ty]) [e]) in
    let tail = elab_modifier_args ctx (elab_after n head) id ps es in
    prepend_effects head tail) ∧
  (elab_modifier_args ctx n id _ _ = INR [(id, "modifier argument count")])
End

Definition modifier_args_def:
  modifier_args ctx n m mps ps rs rps args =
    with1 (elab_modifier_args (ctx with variables := ps ++ rs) n m mps args)
      (λ((ss, ()), next).
        if exprs_assign args then
          with1 (run_rule next (do
            ts <- rule_parameters (MAP SND rs);
            rule_splice ss;
            rule_splice (define_parameters ts (return_atoms rps));
            return ts
          od)) (λ((prefix, ts), stop).
            let a = return_writes stop rps (return_atoms rs) in
            let b = return_writes (elab_after stop a) rs (return_atoms ts) in
            prepend_effects (INL ((prefix, ()), stop)) (prepend_effects a b))
        else INL ((ss, ()), next))
End

(* A static memory array or memory struct return variable starts as a zeroed
 * one, allocated on entry. *)
Definition allocated_return_def:
  (allocated_return (LocatedT MemoryLoc (ArrayT element (SOME k))) =
    SOME (ArrayT element (SOME k))) ∧
  (allocated_return (LocatedT MemoryLoc (StructT s)) = SOME (StructT s)) ∧
  (allocated_return _ = NONE)
End

Definition return_default_def:
  return_default n x ty =
    run_rule n (case allocated_return ty of
      NONE => return ()
    | SOME element => do
        a <- rule_fresh ty (DefaultMemoryOperation element);
        rule_write (LocalDestination x ty) a
      od)
End

Definition return_defaults_def:
  (return_defaults n [] = INL (([], ()), n)) ∧
  (return_defaults n ((x, ty) :: rs) =
    let head = return_default n x ty in
    prepend_effects head (return_defaults (elab_after n head) rs))
End

(* The procedures of a function with modifiers: one per modifier invocation,
 * the first with the function's id, then one for the body. The first takes
 * the function's parameters ps, the others also the incoming return values
 * rps, which they assign to their return variables rs on entry; the first
 * runs entry instead. The invocation's arguments define the modifier's
 * parameters, and the modifier's placeholder calls the next procedure with
 * ps and rps (the compiler's IR does the same, so a static memory return
 * array or memory return struct, allocated once, is shared by every run of
 * the body, and a scalar return starts from its incoming value on each run).
 * Fresh ids name the procedures after the first.
 *
 * Modifier arguments see the parameters and the return variables (their
 * current values, which entry has assigned), as modifier_args says. A
 * modifier body has no return values (return list id 0).
 *)
Definition level_procedure_def:
  level_procedure ps qs rs x entry code =
    with1 code (λ((ss, _), n).
      with1 (run_rule n (do rule_splice entry; rule_splice ss od)) (λ((body, ()), stop).
        INL (<| procedure_id := AstId x; parameters := core_bindings (ps ++ qs);
                 return_bindings := core_bindings rs; body := body |>, stop)))
End

Definition modifier_body_def:
  modifier_body ctx modifiers ps rs rps m args next n =
    case ALOOKUP modifiers m of
      NONE => INR [(m, "unknown modifier")]
    | SOME (md : src_modifier) =>
        case (all_some (MAP variable_binding md.modifier_parameters), md.modifier_body) of
          (SOME mps, SrcBlock minfo mss) =>
            let mctx = ctx with <| variables := mps;
                                   placeholder := SOME (next, ps ++ rps);
                                   scope := minfo.node_id; returns_id := 0 |> in
            let head = modifier_args ctx n m mps ps rs rps args in
            let body = elab_stmts mctx (elab_after n head) mss in
            let types = require [(EVERY (λ(_, ty). memory_binding_ok ctx.enums ctx.structs ty) mps,
                                  (m, "unsupported modifier parameter type"))] (INL ()) in
            with2 types (prepend_statement head body) (λ_ r. INL r)
        | (NONE, _) => INR (variables_blockers (MAP SOME md.modifier_parameters))
        | _ => INR [(m, "unsupported modifier")]
End

Definition level_entry_def:
  level_entry n rs rps =
    with1 (run_rule n rule_reserve) (λ((_, next), stop).
      with1 (return_writes stop rs (return_atoms rps)) (λ((ss, ()), n').
        INL ((ss, next), n')))
End

Definition prepend_level_def:
  prepend_level head tail =
    with2 head tail (λ(p, _) (ps, n). INL (p :: ps, n))
End

Definition elab_levels_def:
  (elab_levels ctx modifiers ps rps qs entry rs x n [] ss =
    case level_procedure ps qs rs x entry (elab_stmts ctx n ss) of
      INL (p, next) => INL ([p], next)
    | INR bs => INR bs) ∧
  (elab_levels ctx modifiers ps rps qs entry rs x n ((m, args) :: ms) ss =
    case level_entry n rs rps of
      INR bs => INR bs
    | INL ((inner, next), start) =>
        let body = modifier_body ctx modifiers ps rs rps m args next start in
        let head = level_procedure ps qs rs x entry body in
        let tail = elab_levels ctx modifiers ps rps rps inner rs next
                     (elab_after start head) ms ss in
        prepend_level head tail)
End

(* Entry defaults and incoming return copies for the first level. *)
Definition function_entry_def:
  function_entry n rs modified =
    with1 (return_defaults n rs) (λ((ds, ()), next).
      run_rule next (do
        rule_splice ds;
        if modified then do
          rps <- rule_parameters (MAP SND rs);
          rule_splice (define_parameters rps (return_atoms rs));
          return rps
        od else return []
      od))
End

Definition function_levels_def:
  function_levels ctx modifiers ps rs x n ms ss =
    with1 (function_entry n rs (¬NULL ms)) (λ((entry, rps), next).
      elab_levels ctx modifiers ps rps [] entry rs x next ms ss)
End

(* A function's context, with the parameters and return variables vs. *)
Definition function_ctx_def:
  function_ctx ctx library (f : src_function) vs rs scope =
    ctx with <| variables := vs;
                state := if library ∨ f.fn_mutability = PureMut then []
                         else ctx.state;
                locations := if library then [] else ctx.locations;
                immutables := if library then [] else ctx.immutables;
                returns := rs;
                scope := scope; returns_id := f.fn_returns_id |>
End

Definition bound_variables_def:
  (bound_variables [] = []) ∧
  (bound_variables (v :: vs) =
    case variable_binding v of
      SOME b => b :: bound_variables vs
    | NONE => bound_variables vs)
End

(* The context of a contract's code: the callable functions calls, its
 * structs, enums and events, and its state variables, immutables and
 * constants. Inline assembly may name any state variable's slot. *)
Definition contract_ctx_def:
  contract_ctx (c : src_contract) calls state immutables constants =
    <| functions := calls;
       static_functions := MAP (λf. (f.fn_info.node_id, f)) c.contract_functions;
       structs := c.contract_structs;
       enums := c.contract_enums;
       events := MAP (λe. (e.event_info.node_id, e)) c.contract_events;
       variables := []; state := state; locations := state;
       immutables := immutables; constants := constants; returns := [];
       placeholder := NONE; mode := CheckedArithmetic;
       scope := 0; returns_id := 0; in_loop := F; bad_ids := [] |>
End

(* A function's procedures, checked arithmetic by default; parameters and
 * returns keep their declaration ids. A pure function reads no state
 * variable, and a library function has no state variables or immutables.
 * A fallback takes no parameters and returns nothing, or takes the calldata
 * as bytes and returns bytes (fallback_signature_ok).
 * A function with a selector or the selected contract's constructor
 * crosses the ABI. Base constructors use internal calling conventions.
 * If some variables fail to bind, elaborate the modifiers and body with the
 * remaining bindings to collect their blockers. A failed return variable
 * marks the return list failed so its return statements add no blocker.
 *)
Definition elab_function_def:
  elab_function ctx (c : src_contract) library n (f : src_function) =
    let modifiers = MAP (λm. (m.modifier_info.node_id, m)) c.contract_modifiers in
    case (all_some (MAP variable_binding f.fn_parameters),
          all_some (MAP variable_binding f.fn_returns), f.fn_body) of
      (SOME ps, SOME rs, SrcBlock info ss) =>
        let checks = require
          [(f.fn_kind ≠ FallbackKind ∨ fallback_signature_ok (MAP SND ps) (MAP SND rs),
            (f.fn_info.node_id, "fallback with parameters or returns"));
           ((f.fn_selector = NONE ∧
             (f.fn_kind ≠ ConstructorKind ∨ f.fn_scope ≠ c.contract_info.node_id)) ∨
            EVERY (λ(_, ty). case ty of
                              LocatedT StorageLoc _ => library ∨ c.contract_is_library
                            | _ => abi_binding_ok c.contract_enums c.contract_structs ty) (ps ++ rs),
            (f.fn_info.node_id, "unsupported ABI parameter or return type"));
           (EVERY (λ(_, ty). memory_binding_ok c.contract_enums c.contract_structs ty) (ps ++ rs),
            (f.fn_info.node_id, "unsupported parameter or return type"))] (INL ()) in
        let body = function_levels (function_ctx ctx library f (ps ++ rs) rs info.node_id)
                     modifiers ps rs f.fn_info.node_id n f.fn_modifiers ss in
        with2 checks body (λ_ r. INL r)
    | (SOME _, SOME _, _) => INR [(f.fn_info.node_id, "function body not a block")]
    | (_, _, SrcBlock info ss) =>
        let vs = MAP SOME (f.fn_parameters ++ f.fn_returns) in
        let ps = bound_variables f.fn_parameters in
        let rs = bound_variables f.fn_returns in
        let fctx = function_ctx ctx library f [] rs info.node_id in
        let fctx = if LENGTH rs = LENGTH f.fn_returns then fctx
                   else fctx with bad_ids := f.fn_returns_id :: fctx.bad_ids in
        with2 (INR (variables_blockers vs) : unit + (num # string) list)
          (function_levels (bind_failed fctx vs) modifiers ps rs f.fn_info.node_id n f.fn_modifiers ss)
          (λ_ r. INL r)
    | _ => INR (variables_blockers (MAP SOME (f.fn_parameters ++ f.fn_returns)))
End

Definition prepend_procedures_def:
  prepend_procedures head tail =
    with2 head tail (λ(ps, _) (qs, n). INL (ps ++ qs, n))
End

Definition elab_functions_def:
  (elab_functions ctx c library n [] = INL ([], n)) ∧
  (elab_functions ctx c library n (f :: fs) =
    let head = elab_function ctx c library n f in
    let tail = elab_functions ctx c library (elab_after n head) fs in
    prepend_procedures head tail)
End

(* Getters. The location a getter reads, from the state variable's
 * reference ref of type ty, one parameter per mapping key or array index:
 * an index past an array's length reverts with no data, as the compiler's
 * getters do.
 *)
Definition getter_step_def:
  getter_step n ref ty p =
    run_rule n (case ty of
      MappingT key value => do
        r <- rule_fresh_binding (ReferenceType value)
               (NavigateOperation value ref (IndexNavigation (BoundAtom (AstId p))));
        return (r, value)
      od
    | ArrayT element len => do
        length <- (case len of SOME k => return (ConstantAtom (IntegerValue (&k)))
                            | NONE => rule_fresh (UintT 256) (ArrayLengthOperation ref));
        ok <- rule_fresh BoolT (ScalarOperation (UintT 256) UncheckedArithmetic LessThanOp
                               [BoundAtom (AstId p); length]);
        rule_splice [IfStmt ok [] [RevertStmt (ConstantAtom (BytesValue []))]];
        r <- rule_fresh_binding (ReferenceType element)
               (NavigateOperation element ref (IndexNavigation (BoundAtom (AstId p))));
        return (r, element)
      od
    | _ => rule_fail [(p, "invalid getter index")])
End

Definition getter_location_def:
  (getter_location n ref ty [] = INL (([], ref, ty), n)) ∧
  (getter_location n ref ty (p :: ps) =
    case getter_step n ref ty p of
      INR bs => INR bs
    | INL ((ss, r, t), next) =>
        prepend_statement (INL ((ss, ()), next)) (getter_location next r t ps))
End

Definition getter_read_def:
  getter_read n ref (field, ty) =
    run_rule n (do
      r <- (case field of NONE => return ref
                        | SOME f => rule_fresh_binding (ReferenceType ty)
                                      (NavigateOperation ty ref (FieldNavigation (AstId f))));
      a <- rule_fresh (read_value_type ty) (ReadOperation ty r);
      rule_at 0 (rule_coerce (getter_result ty) a (ElabType (read_value_type ty)))
    od)
End

Definition getter_reads_def:
  (getter_reads n ref [] = INL (([], []), n)) ∧
  (getter_reads n ref (r :: rs) =
    let head = getter_read n ref r in
    prepend_argument head (getter_reads (elab_after n head) ref rs))
End

Definition getter_body_def:
  getter_body state n x ty keys results =
    with1 (run_rule n (do
      params <- rule_parameters keys;
      ref <- rule_fresh_binding (ReferenceType ty)
               (if IS_SOME (ALOOKUP state x) then StateReferenceOperation (AstId x)
                                            else ImmutableReferenceOperation (AstId x));
      return (params, ref)
    od)) (λ((root, params, ref), start).
      with1 (getter_location start ref ty (MAP FST params)) (λ((nav, r, _), next).
        with1 (getter_reads next r results) (λ((rs, atoms), stop).
          with1 (run_rule stop (do
            rule_splice root;
            rule_splice nav;
            rule_splice rs;
            rule_splice [ReturnStmt atoms];
            rule_parameters (MAP (getter_result o SND) results)
          od)) (λ((body, returns), last).
            INL (<| procedure_id := AstId x; parameters := core_bindings params;
                     return_bindings := core_bindings returns; body := body |>, last)))))
End

Definition elab_getter_def:
  elab_getter enums structs state immutables n (x : num) =
    case ALOOKUP (state ++ immutables) x of
      NONE => INR [(x, "unsupported getter")]
    | SOME ty =>
        case getter_shape structs ty of
          NONE => INR [(x, "unsupported getter")]
        | SOME (keys, results) =>
            require [(EVERY (abi_binding_ok enums structs o getter_result o SND) results,
                      (x, "unsupported getter"))]
              (case getter_body state n x ty keys results of
                 INL (p, next) => INL ([p], next)
               | INR bs => INR (MAP (λ(_, why). (x, why)) bs))
End

Definition elab_getters_def:
  (elab_getters enums structs state immutables n [] = INL ([], n)) ∧
  (elab_getters enums structs state immutables n (x :: gs) =
    let head = elab_getter enums structs state immutables n x in
    let tail = elab_getters enums structs state immutables (elab_after n head) gs in
    prepend_procedures head tail)
End

Definition contract_getter_ids_def:
  contract_getter_ids (c : src_contract) state immutables =
    FILTER (λx. IS_SOME (ALOOKUP (state ++ immutables) x)) (MAP FST c.contract_getters)
End

(* The procedures of a constant, as the compiler's IR has them: one
 * evaluates its value with checked arithmetic, and is its getter if it is
 * public; the other, which references in unchecked code call, wraps. Each
 * returns the value converted to the constant's type. *)
Definition constant_procedure_def:
  constant_procedure ctx n p ty e =
    with1 (elab_expr ctx n e) (λ((ss, a, vt), next).
      with1 (run_rule next (do
        rule_splice ss;
        value <- rule_at (expr_id e) (rule_coerce ty a vt);
        rule_splice [ReturnStmt [value]];
        rule_reserve
      od)) (λ((body, result), stop).
        INL (<| procedure_id := AstId p; parameters := [];
                 return_bindings := [(AstId result, ty)]; body := body |>, stop)))
End

Definition elab_constant_procedures_def:
  elab_constant_procedures ctx n x ty w e =
    let checked = constant_procedure (ctx with mode := CheckedArithmetic) n x ty e in
    (* Both arithmetic interpretations share the same conversion refusals.
       Preserve one copy of the original diagnostic per declaration. *)
    with1 checked (λ(p, next).
      with1 (constant_procedure (ctx with mode := UncheckedArithmetic) next w ty e)
        (λ(q, stop). INL ([p; q], stop)))
End

Definition elab_constant_def:
  elab_constant ctx n ((v : src_variable), e) =
    let x = v.var_info.node_id in
    case ALOOKUP ctx.constants x of
      SOME (LiveConstant ty w) => elab_constant_procedures ctx n x ty w e
    | SOME (RefusedConstant bs) => INR bs
    | NONE => INR [(x, "unsupported constant")]
End

Definition elab_constants_def:
  (elab_constants ctx n [] = INL ([], n)) ∧
  (elab_constants ctx n (c :: cs) =
    let head = elab_constant ctx n c in
    prepend_procedures head (elab_constants ctx (elab_after n head) cs))
End

(* The constants with fresh ids from n for their wrapping procedures. *)
Definition number_constants_def:
  (number_constants n [] = []) ∧
  (number_constants n ((x, ty) :: cs) =
    (x, LiveConstant ty n) :: number_constants (n + 1) cs)
End

Definition constant_bindings_def:
  constant_bindings live refused =
    live ++ MAP (λ(x, bs). (x, RefusedConstant bs)) refused
End

(* The dispatch table: the functions with a selector, which the compiler
 * gives exactly the external and public ones. *)
Definition external_functions_def:
  (external_functions library [] = []) ∧
  (external_functions library ((f : src_function) :: fs) =
    case f.fn_selector of
      SOME selector =>
        <| selector := selector; external_procedure := AstId f.fn_info.node_id;
           payable := (library ∨ f.fn_mutability = PayableMut);
           delegate_only := (library ∧ f.fn_mutability ≠ PureMut ∧
                             f.fn_mutability ≠ ViewMut) |> :: external_functions library fs
    | NONE => external_functions library fs)
End

(* The receive or fallback function, and whether it is payable. *)
Definition special_function_def:
  (special_function kind [] = NONE) ∧
  (special_function kind ((f : src_function) :: fs) =
    if f.fn_kind = kind then
      SOME (AstId f.fn_info.node_id, f.fn_mutability = PayableMut)
    else special_function kind fs)
End

(* Creation: the order of the compiler's IR for this profile (its constructor
 * functions in testdata/differential/expected/constructors.json). First the
 * base constructor arguments, in evaluation order, each list with the
 * parameters of the giving base's constructor in scope, define the
 * parameters of the constructor they are given to. Each argument is
 * converted to its parameter's type before the next is evaluated, as the
 * compiler does; the parameters are defined after the whole list. Then,
 * base first, each
 * base's state variable initializers in declaration order, then its
 * constructor.
 *)
Definition base_arguments_def:
  base_arguments ctx fs n x b args =
    case (constructor_parameters x fs, constructor_parameters b fs) of
      (SOME xps, SOME bps) =>
        bind_parameters bps (elab_args (ctx with variables := xps) n b (LENGTH args) []
                               (values_of (MAP SND bps)) args)
    | _ => INR [(b, "unsupported constructor parameters")]
End

Definition elab_base_arguments_def:
  (elab_base_arguments ctx fs n [] = INL (([], ()), n)) ∧
  (elab_base_arguments ctx fs n ((x, b, args) :: rest) =
    let head = base_arguments ctx fs n x b args in
    prepend_effects head (elab_base_arguments ctx fs (elab_after n head) rest))
End

Definition variable_with_id_def:
  (variable_with_id y [] = NONE) ∧
  (variable_with_id y ((v : src_variable) :: vs) =
    if v.var_info.node_id = y then SOME v else variable_with_id y vs)
End

(* The initializers of the state variables and immutables vs that base x
 * declares, in declaration order. *)
Definition initializer_statement_def:
  initializer_statement ctx n x vs y e =
    case variable_with_id y vs of
      NONE => INR [(y, "initializer of an unknown variable")]
    | SOME v =>
        if v.var_scope ≠ x then INL (([], ()), n) else
        with1 (elab_expr ctx n
               (SrcAssignment v.var_info NONE
                  (SrcIdentifier v.var_info v.var_name v.var_info.node_id v.var_type_id)
                  e v.var_type_id)) (λ((ss, _, _), next). INL ((ss, ()), next))
End

Definition elab_initializers_def:
  (elab_initializers ctx n x vs [] = INL (([], ()), n)) ∧
  (elab_initializers ctx n x vs ((y, e) :: inits) =
    let head = initializer_statement ctx n x vs y e in
    prepend_effects head (elab_initializers ctx (elab_after n head) x vs inits))
End

Definition constructor_body_def:
  constructor_body ctx (c : src_contract) n x =
    with1 (elab_initializers ctx n x (c.contract_state_variables ++ c.contract_immutables)
             c.contract_initializers) (λ((ss, ()), next).
      run_rule next (do
        rule_splice ss;
        case contract_constructor x c.contract_functions of
          NONE => return ()
        | SOME f => do
            rule_fresh_binding (call_result_type []) (InternalCallOperation (AstId f.fn_info.node_id)
                 (MAP (λv. BoundAtom (AstId v.var_info.node_id)) f.fn_parameters));
            return ()
          od
      od))
End

Definition elab_constructors_def:
  (elab_constructors ctx (c : src_contract) n [] = INL (([], ()), n)) ∧
  (elab_constructors ctx c n (x :: xs) =
    let head = constructor_body ctx c n x in
    prepend_effects head (elab_constructors ctx c (elab_after n head) xs))
End

Definition elab_creation_def:
  elab_creation ctx (c : src_contract) n =
    let params = case constructor_parameters c.contract_info.node_id c.contract_functions of
      NONE => INR [(c.contract_info.node_id, "unsupported constructor parameters")]
    | SOME ps => INL ps in
    let args = elab_base_arguments ctx c.contract_functions n c.contract_base_arguments in
    let constructors = elab_constructors ctx c (elab_after n args) (REVERSE c.contract_bases) in
    with3 params args constructors (λps ((sa, ()), _) ((sc, ()), next).
      with1 (run_rule next (do rule_splice sa; rule_splice sc; rule_reserve od))
        (λ((body, id), stop).
          INL (<| procedure_id := AstId id; parameters := core_bindings ps;
                   return_bindings := []; body := body |>, stop)))
End

(* Whether the creation transaction may carry value. *)
Definition creation_payable_def:
  creation_payable (c : src_contract) ⇔
    case contract_constructor c.contract_info.node_id c.contract_functions of
      SOME f => f.fn_mutability = PayableMut
    | NONE => F
End

(* The functions elaborated: the supported functions calls reach, and the
 * supported library functions. The unsupported ones get no procedure. *)
Definition elaborated_functions_def:
  elaborated_functions (c : src_contract) =
    FILTER (λf. f.fn_unsupported = NONE)
      (checked_contract_functions c)
End

Definition elaborated_library_functions_def:
  elaborated_library_functions (c : src_contract) =
    FILTER (λf. f.fn_unsupported = NONE) c.contract_library_functions
End

Definition unsupported_functions_def:
  unsupported_functions (c : src_contract) =
    MAP (λf. AstId f.fn_info.node_id)
      (FILTER (λf. f.fn_unsupported ≠ NONE)
         (checked_contract_functions c ++
          c.contract_library_functions))
End

(* Creation runs every constructor of the bases, so it is unsupported when
 * one of them is. *)
Definition unsupported_creation_def:
  unsupported_creation (c : src_contract) ⇔
    EXISTS (λf. f.fn_kind = ConstructorKind ∧ f.fn_unsupported ≠ NONE)
      c.contract_functions
End

Definition constant_entries_def:
  (constant_entries ((v, e) :: cs) ((x, LiveConstant ty w) :: bindings) =
    (x, ty, w, e) :: constant_entries cs bindings) ∧
  (constant_entries _ _ = [])
End

(* A refused constant can still learn blockers from dependencies that fail
 * in later rounds. Solc forbids cycles, so the number of constants bounds
 * the number of rounds required. *)
Definition resolve_constant_bindings_def:
  (resolve_constant_bindings 0 c entries seeded bindings = bindings) ∧
  (resolve_constant_bindings (SUC k) c entries seeded bindings =
    let ctx = contract_ctx c [] [] [] (bindings ++ seeded) in
    let next = MAP (λ(x, ty, w, e).
      (x, case elab_constant_procedures ctx 0 x ty w e of
            INL _ => LiveConstant ty w
          | INR bs => RefusedConstant (REVERSE (nub (REVERSE bs))))) entries in
    if next = bindings then bindings
    else resolve_constant_bindings k c entries seeded next)
End

Definition live_constants_def:
  live_constants (c : src_contract) table seeded =
    let bindings = number_constants 0 table in
    let entries = constant_entries c.contract_constants bindings in
    let resolved = resolve_constant_bindings (LENGTH entries) c entries
                     (constant_bindings [] seeded) bindings in
    let refused = seeded ++ FLAT (MAP (λ(x, binding).
      case binding of LiveConstant _ _ => [] | RefusedConstant bs => [(x, bs)])
      resolved) in
    let cs = FILTER (λ(v, _). IS_NONE (ALOOKUP refused v.var_info.node_id))
               c.contract_constants in
    let live = FILTER (λ(x, _). IS_NONE (ALOOKUP refused x)) table in
    (c with contract_constants := cs, live, refused)
End

(* The checked procedures of the constants live_constants dropped, which a
 * getter may still name. *)
Definition dropped_constants_def:
  dropped_constants (c0 : src_contract) (c : src_contract) =
    MAP (λx. AstId (FST x).var_info.node_id)
      (FILTER (λx. ¬MEM (FST x).var_info.node_id
                       (MAP (λy. (FST y).var_info.node_id) c.contract_constants))
         c0.contract_constants)
End

(* The procedures a statement list calls (INL) and the functions it names as
 * internal function values (INR). A function value is only ever written as
 * the conversion elab_expr binds it with. *)
Definition operation_references_def:
  operation_references op =
    case op of
      InternalCallOperation f _ => [INL f]
    | ConvertOperation _ (ConstantAtom (InternalFunctionValue (INL f))) =>
        [INR f]
    | _ => []
End

Definition stmt_references_def:
  (stmt_references (DefineStmt _ _ op) = operation_references op) ∧
  (stmt_references (IfStmt _ ts es) =
     stmts_references ts ++ stmts_references es) ∧
  (stmt_references (WhileStmt pre _ body) =
     stmts_references pre ++ stmts_references body) ∧
  (stmt_references _ = []) ∧
  (stmts_references [] = []) ∧
  (stmts_references (s :: ss) = stmt_references s ++ stmts_references ss)
End

Definition reference_name_def:
  (reference_name (INL (f : ast_id)) = f) ∧
  (reference_name (INR f) = f)
End

Definition reference_values_def:
  (reference_values [] = []) ∧
  (reference_values (INL _ :: rs) = reference_values rs) ∧
  (reference_values (INR (f : ast_id) :: rs) = f :: reference_values rs)
End

Definition procedure_references_def:
  (procedure_references [] x = []) ∧
  (procedure_references ((p : core_procedure) :: ps) x =
    if p.procedure_id = x then stmts_references p.body
    else procedure_references ps x)
End

(* The procedures xs reach by calls and function values, as the compiler
 * queues a function for code generation when code it generates calls it or
 * names it as a value. Each round adds a procedure or ends, so
 * LENGTH ps + 2 rounds are enough. *)
Definition reached_procedures_def:
  (reached_procedures 0 ps xs = xs) ∧
  (reached_procedures (SUC k) ps xs =
    let ys = nub (xs ++ MAP reference_name
                          (FLAT (MAP (procedure_references ps) xs))) in
    if LENGTH ys = LENGTH xs then xs else reached_procedures k ps ys)
End

(* The creation code's internal dispatch: the functions named as values by
 * the creation procedure x and the procedures it reaches, as the compiler's
 * addToInternalDispatch collects them while generating the creation code. *)
Definition creation_dispatch_def:
  creation_dispatch ps x =
    nub (FLAT (MAP (λy. reference_values (procedure_references ps y))
                 (reached_procedures (LENGTH ps + 2) ps [x])))
End

(* Check declarations together in their nominal environment. A function
 * signature may refer to its enclosing struct through a located parameter,
 * so each declaration is checked once, with other declarations in scope. *)
Definition contract_type_blockers_def:
  contract_type_blockers decls layouts cvs immutables =
    let env = <| procedures := []; state_variables := []; immutables := [];
                 struct_layouts := MAP (λs. (s.struct_id, s)) layouts;
                 function_ids := []; creation_function_ids := [];
                 type_declarations := decls |> in
    MAP (λ(x, _). case x of AstId id => (id, "unsupported type declaration"))
      (FILTER (λ(_, decl). ¬wf_type_declaration env decl) decls) ++
    MAP (λv. case v.state_id of AstId id => (id, "unsupported state variable type"))
      (FILTER (λv. ¬wf_core_state_variable env v) cvs) ++
    MAP (λ(x, _). (x, "unsupported immutable type"))
      (FILTER (λ(_, ty). ¬reference_scalar_type env ty) immutables)
End

Definition elaborate_contract_def:
  elaborate_contract ctx (c0 : src_contract) (c : src_contract) state immutables n =
    let fs = live_functions c.contract_functions in
    case (elab_type_declarations c.contract_enums c.contract_structs,
          elab_struct_layouts c.contract_structs,
          core_state_variables state c.contract_storage,
          elab_functions ctx c F n (elaborated_functions c)) of
      (SOME decls, SOME layouts, SOME cvs, INL (cfps, n00)) =>
        if ¬NULL (contract_type_blockers decls layouts cvs immutables) then NONE else
        (case elab_functions ctx c T n00 (elaborated_library_functions c) of
          INR _ => NONE
        | INL (lfps, n0) =>
        let fps = cfps ++ lfps in
        (case elab_getters c.contract_enums c.contract_structs state immutables n0
                (contract_getter_ids c state immutables) of
           INR _ => NONE
         | INL (gps, n1) =>
        case elab_constants (contract_ctx c [] [] [] ctx.constants)
               n1 c.contract_constants of
          INR _ => NONE
        | INL (cps, n) =>
        let ps = fps ++ gps ++ cps in
        let creation =
          if unsupported_creation c then INR (AstId n)
          else case elab_creation ctx c n of
                 INL (p, _) => INL p
               | INR _ => INR (AstId n) in
        let creation_id = (case creation of
                             INL p => p.procedure_id
                           | INR x => x) in
        case (ps, creation) of
          ([], INR _) => NONE
        | _ =>
        let procs = ps ++ (case creation of INL p => [p] | INR _ => []) in
        SOME <| procedures := procs;
                unsupported_procedures :=
                  unsupported_functions c ++ dropped_constants c0 c ++
                  (case creation of INL _ => [] | INR x => [x]);
                state_variables := cvs;
                immutables := MAP (λ(x, ty). (AstId x, ty)) immutables;
                struct_layouts := layouts; type_declarations := decls;
                function_ids :=
                  MAP (λ(x, n). (AstId x, n)) c.contract_function_ids;
                creation_function_ids := creation_dispatch procs creation_id;
                entry_procedure :=
                  (case ps of
                     p :: _ => p.procedure_id
                   | [] => creation_id);
                external_functions :=
                  external_functions c.contract_is_library fs ++
                  MAP (λ(x, selector).
                         <| selector := selector;
                            external_procedure := AstId x;
                            payable := c.contract_is_library;
                            delegate_only := F |>) c.contract_getters;
                receive_procedure := OPTION_MAP FST
                  (special_function ReceiveKind fs);
                fallback_procedure :=
                  special_function FallbackKind fs;
                creation_procedure :=
                  SOME (creation_id, creation_payable c) |>))
    | _ => NONE
End

(* The blockers of the state variables, constants and immutables without a
 * table entry. *)
Definition table_blockers_def:
  table_blockers (c : src_contract) =
    FLAT (MAP (λv. if IS_SOME (state_variable c.contract_bases v) then []
                   else variable_blockers "unsupported state variable" v)
           c.contract_state_variables) ++
    FLAT (MAP (λx. if IS_SOME (constant_variable
                                 (c.contract_bases ++ c.contract_libraries) (FST x))
                   then [] else variable_blockers "unsupported constant" (FST x))
           c.contract_constants) ++
    FLAT (MAP (λv. if IS_SOME (immutable_variable c.contract_bases v) then []
                   else variable_blockers "unsupported immutable" v)
           c.contract_immutables)
End

(* The blockers of a contract whose tables elaborate, from the parts that
 * elaborate_contract elaborates, each from fresh id n. *)
Definition contract_blockers_def:
  contract_blockers ctx (c : src_contract) state immutables n =
    let members =
      FLAT (MAP (λs. FLAT (MAP (λv. if IS_SOME (field_variable_type v) then []
                                    else variable_blockers "unsupported member type" v)
                             s.struct_members)) c.contract_structs) in
    members ++
    (if members = [] ∧ IS_NONE (elab_struct_layouts c.contract_structs)
     then [(c.contract_info.node_id, "struct layout mismatch")] else []) ++
    (if IS_SOME (core_state_variables state c.contract_storage) then []
     else [(c.contract_info.node_id, "storage layout mismatch")]) ++
    (case (elab_type_declarations c.contract_enums c.contract_structs,
           elab_struct_layouts c.contract_structs,
           core_state_variables state c.contract_storage) of
       (SOME decls, SOME layouts, SOME cvs) =>
         contract_type_blockers decls layouts cvs immutables
     | _ => []) ++
    blockers (elab_functions ctx c F n (elaborated_functions c)) ++
    blockers (elab_functions ctx c T n (elaborated_library_functions c)) ++
    blockers (elab_getters c.contract_enums c.contract_structs state immutables n
                (contract_getter_ids c state immutables)) ++
    blockers (elab_constants (contract_ctx c [] [] [] ctx.constants) n
                c.contract_constants) ++
    (if unsupported_creation c then []
     else blockers (elab_creation ctx c n))
End

(* Raw lowering of a unit of one contract, with fresh ids above its node ids;
 * the first live function or getter is the entry procedure, or the creation
 * procedure when there is none, and a unit with neither has no lowering. The
 * procedures of unsupported functions, of constants that do not elaborate,
 * and of an unsupported creation are left out and listed as unsupported,
 * with their dispatch entries kept. It fails with its blockers.
 *)
Definition elaborate_unit_reason_def:
  elaborate_unit_reason (u : src_unit) =
    case u.unit_contracts of
      [c0] =>
        (case (all_some (MAP (state_variable c0.contract_bases) c0.contract_state_variables),
               constant_table c0, immutable_table c0) of
           (SOME state, SOME table, SOME immutables) =>
             let (c, live, refused) = live_constants c0 table [] in
             let calls = call_table (c.contract_functions ++ c.contract_library_functions) in
             let n0 = MAX_LIST (unit_ids u) + 1 in
             let constants = constant_bindings (number_constants n0 live) refused in
             let ctx = contract_ctx c calls state immutables constants in
             let n = n0 + LENGTH live in
             (case elaborate_contract ctx c0 c state immutables n of
                SOME p => INL p
              | NONE =>
                  INR (case contract_blockers ctx c state immutables n of
                         [] =>
                           (case FLAT (MAP function_blockers
                             (checked_contract_functions c ++ c.contract_library_functions)) of
                              [] => [(c0.contract_info.node_id, "no supported function or creation")]
                            | bs => bs)
                       | bs => bs))
         | _ => INR (table_blockers c0))
    | [] => INR [(u.unit_info.node_id, "no contract")]
    | cs => INR (MAP (λc. (c.contract_info.node_id, "more than one contract")) cs)
End

(* The lowering of a valid unit. A SOME result is not yet a checked program:
 * consumers must establish wf_core_program through solidityPrepareLib before
 * execution. *)
Definition elaborate_unit_def:
  elaborate_unit (u : src_unit) =
    if ¬valid_src_unit u then NONE else
    case elaborate_unit_reason u of
      INL p => SOME p
    | INR _ => NONE
End

Definition diagnostic_function_def:
  diagnostic_function strict (f : src_function) =
    if strict then f else f with fn_unsupported := NONE
End

(* Refusals are keyed by declaration, with creation and the remaining
 * contract-level checks under the contract id. *)
Definition contract_elaboration_failures_def:
  contract_elaboration_failures strict n0 several (c0 : src_contract) =
    let typed = FILTER (λx. IS_SOME (constant_variable
                                       (c0.contract_bases ++ c0.contract_libraries) (FST x)))
                  c0.contract_constants in
    let seeded = MAP (λ(v, _). (v.var_info.node_id, variable_blockers "unsupported constant" v))
                   (FILTER (λx. IS_NONE (constant_variable
                                           (c0.contract_bases ++ c0.contract_libraries) (FST x)))
                      c0.contract_constants) in
    let typed_contract = c0 with contract_constants := typed in
    let table = (case constant_table typed_contract of SOME t => t | NONE => []) in
    let (c, live, refused) = live_constants typed_contract table seeded in
    let state = FLAT (MAP (λv. case state_variable c.contract_bases v of
                                 SOME b => [b] | NONE => [])
                        c.contract_state_variables) in
    let immutables = FLAT (MAP (λv. case immutable_variable c.contract_bases v of
                                      SOME b => [b] | NONE => [])
                             c.contract_immutables) in
    let bad = MAP (λv. v.var_info.node_id)
                (FILTER (λv. IS_NONE (state_variable c.contract_bases v))
                   c.contract_state_variables ++
                 FILTER (λv. IS_NONE (immutable_variable c.contract_bases v))
                   c.contract_immutables) in
    let fs = MAP (diagnostic_function strict)
                 (c.contract_functions ++ c.contract_library_functions) in
    let constants = constant_bindings (number_constants n0 live) refused in
    let ctx = (contract_ctx c (call_table fs) state immutables constants) with
      <| bad_ids := bad;
         static_functions := MAP (λf. (f.fn_info.node_id, diagnostic_function strict f))
                                 c.contract_functions |> in
    let n = n0 + LENGTH live in
    let own = (if several then [(c0.contract_info.node_id, "more than one contract")]
               else []) ++
              table_blockers c ++ blockers (elab_creation ctx c n) in
    (if own = [] then [] else [(c0.contract_info.node_id, own)]) ++ refused ++
    FLAT (MAP (λf. case elab_function ctx c F n f of
                     INL _ => []
                   | INR bs => [(f.fn_info.node_id, bs)])
            (checked_contract_functions c)) ++
    FLAT (MAP (λf. case elab_function ctx c T n f of
                     INL _ => []
                   | INR bs => [(f.fn_info.node_id, bs)])
            c.contract_library_functions)
End

(* Every part of a unit that fails to elaborate, with its blockers: each
 * contract, constant and function, keyed by id. Functions are elaborated
 * as elaborate_unit elaborates
 * it when strict. When not strict, calls may reach unsupported
 * functions: a function failing only strictly fails because it calls one.
 * Preparation marks the supported functions listed unsupported. *)
Definition unit_elaboration_failures_def:
  unit_elaboration_failures strict (u : src_unit) =
    FLAT (MAP (λc. contract_elaboration_failures strict (MAX_LIST (unit_ids u) + 1)
                     (LENGTH u.unit_contracts > 1) c) u.unit_contracts)
End

val () = cv_rule return_default_def;

val return_defaults_pre_def =
  cv_auto_trans_pre "return_defaults_pre" return_defaults_def;

Theorem return_defaults_pre[cv_pre,local]:
  ∀rs n. return_defaults_pre n rs
Proof
  Induct >> simp[Once return_defaults_pre_def]
QED

val () = cv_auto_trans variable_binding_def;
val () = cv_auto_trans core_bindings_def;
val () = cv_auto_trans define_parameters_def;
val () = cv_rule bind_parameters_def;

val elab_modifier_args_pre_def =
  cv_auto_trans_pre "elab_modifier_args_pre" elab_modifier_args_def;

Theorem elab_modifier_args_pre[cv_pre,local]:
  ∀ctx n id tys es. elab_modifier_args_pre ctx n id tys es
Proof
  ho_match_mp_tac elab_modifier_args_ind >> rpt strip_tac >>
  simp[Once elab_modifier_args_pre_def, elab_expr_pre]
QED

val () = cv_rule modifier_args_def;
val () = cv_rule level_procedure_def;
val () = cv_rule modifier_body_def;
val () = cv_rule level_entry_def;
val () = cv_rule prepend_level_def;

val elab_levels_pre_def = cv_auto_trans_pre "elab_levels_pre" elab_levels_def;

Theorem elab_levels_pre[cv_pre,local]:
  ∀ms ctx modifiers ps rps qs entry rs x n ss.
    elab_levels_pre ctx modifiers ps rps qs entry rs x n ms ss
Proof
  Induct >- simp[Once elab_levels_pre_def, elab_stmts_pre] >>
  Cases >>
  simp[Once elab_levels_pre_def, elab_stmts_pre, elab_modifier_args_pre]
QED

val () = cv_rule function_entry_def;
val () = cv_rule function_levels_def;
val () = cv_auto_trans function_ctx_def;
val () = cv_auto_trans bound_variables_def;
val () = cv_rule elab_function_def;
val () = cv_rule prepend_procedures_def;
val () = cv_auto_trans contract_ctx_def;
val () = cv_auto_trans elab_functions_def;
val () = cv_rule getter_step_def;
val () = cv_auto_trans getter_location_def;
val () = cv_rule getter_read_def;
val () = cv_auto_trans getter_reads_def;
val () = cv_rule getter_body_def;
val () = cv_rule elab_getter_def;
val () = cv_auto_trans elab_getters_def;
val () = cv_auto_trans contract_getter_ids_def;
val () = cv_rule constant_procedure_def;
val () = cv_rule elab_constant_procedures_def;
val () = cv_auto_trans elab_constant_def;
val () = cv_auto_trans elab_constants_def;
val () = cv_auto_trans number_constants_def;
val () = cv_auto_trans constant_bindings_def;
val () = cv_auto_trans external_functions_def;
val () = cv_auto_trans special_function_def;
val () = cv_auto_trans base_arguments_def;

val elab_base_arguments_pre_def =
  cv_auto_trans_pre "elab_base_arguments_pre" elab_base_arguments_def;

Theorem elab_base_arguments_pre[cv_pre,local]:
  ∀ctx fs n v. elab_base_arguments_pre ctx fs n v
Proof
  ho_match_mp_tac elab_base_arguments_ind >> rw[] >>
  simp[Once elab_base_arguments_pre_def] >> rw[] >>
  Cases_on ‘ctx’ >> gvs[fetch "solidityElabBase" "elab_ctx_fn_updates"]
QED

val () = cv_auto_trans variable_with_id_def;
val () = cv_rule initializer_statement_def;

val elab_initializers_pre_def =
  cv_auto_trans_pre "elab_initializers_pre" elab_initializers_def;

Theorem elab_initializers_pre[cv_pre,local]:
  ∀ctx n x vs inits. elab_initializers_pre ctx n x vs inits
Proof
  ho_match_mp_tac elab_initializers_ind >> rw[] >>
  simp[Once elab_initializers_pre_def] >> rw[] >> gvs[]
QED

val () = cv_rule constructor_body_def;
val () = cv_auto_trans elab_constructors_def;
val () = cv_rule elab_creation_def;
val () = cv_auto_trans creation_payable_def;
val () = cv_auto_trans elaborated_functions_def;
val () = cv_auto_trans elaborated_library_functions_def;
val () = cv_auto_trans unsupported_functions_def;
val () = cv_auto_trans unsupported_creation_def;
val () = cv_auto_trans constant_entries_def;
val () = cv_auto_trans resolve_constant_bindings_def;
val () = cv_auto_trans live_constants_def;
val () = cv_auto_trans dropped_constants_def;
val () = cv_auto_trans operation_references_def;
val () = cv_auto_trans stmt_references_def;
val () = cv_auto_trans reference_name_def;
val () = cv_auto_trans reference_values_def;
val () = cv_auto_trans procedure_references_def;
val () = cv_auto_trans reached_procedures_def;
val () = cv_auto_trans creation_dispatch_def;
val () = cv_auto_trans contract_type_blockers_def;
val () = cv_auto_trans elaborate_contract_def;
val () = cv_auto_trans table_blockers_def;
val () = cv_auto_trans contract_blockers_def;
val () = cv_auto_trans elaborate_unit_reason_def;
val () = cv_auto_trans elaborate_unit_def;
val () = cv_auto_trans diagnostic_function_def;
val () = cv_auto_trans contract_elaboration_failures_def;
val () = cv_auto_trans unit_elaboration_failures_def;
