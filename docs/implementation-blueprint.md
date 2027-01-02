# Semantics architecture

The executable semantics has one definition: import an analyzed compiler source
unit, elaborate it into an ordered core, then evaluate that core. Keeping one
checked preparation boundary and one storage path makes additions use the same
validation and execution rules as existing consumers.

## Preparation and declarations

`solidityPrepareLib.prepare_artifact` checks the pinned compiler, artifact format,
profile and Standard JSON settings (including the restricted
[stack-depth fallback](profiles.md#stack-depth-fallback)), imports and validates the normalized source,
elaborates it, and cv-evaluates the full `wf_core_program`. Differential tests
and the semanticTests acceptance scanner share this API. Metadata validation is
an SML check; source validation, elaboration and core checking return HOL
certificates. Metadata is not proof that the recorded compiler output is genuine.

When creation cannot be lowered, preparation retains the checked runtime
procedures and marks creation unsupported. Deployment then fails closed with
`ContractInvalid "unknown procedure"`; unsupported helpers remain excluded.

Malformed artifacts, unsupported import/lowering, source rejection and invalid
generated core are separate failures. Invalid generated core is an implementation
error. Lower-level importer/elaborator functions remain available; their callers
must establish provenance, source validity and full core well-formedness.

A `core_program` owns procedures, state variables, semantic declarations and keyed
storage layouts. `core_program_environment` derives both checker and runtime
environments from it. `StructDeclaration` records field identities and types even
without storage metadata. Layouts give relative slots, offsets and extents and
must agree with those declarations. Enums retain their semantic declarations. User-defined value types are
erased to their underlying elementary types by the importer; `wrap` and
`unwrap` use scalar conversions, and overloaded operators use internal calls.

Public state variables, constants and immutables may override external
functions. The importer removes the replaced function implementations along
`baseFunctions`, including transitive overrides, so the existing getter is the
only dispatch entry for that selector. Replaced implementations do not pull in
unused library dependencies. Custom error arguments go through the shared ABI
encoder; enums keep their declaration identity and encode as `uint8`.

## Elaborator theories

Elaboration is split into nine theories under `semantics/`. Two small
recursive walks visit the expressions and the statements. At each node they
call a non-recursive rule that receives the elaborated children and fixes the
order of their effects.
The rules for unrelated forms sit in separate theories, so a change to one
family leaves the others' builds in place.

| Theory | Owns |
| --- | --- |
| `solidityElabBase` | the context `elab_ctx`; results and blockers (`with1`, `with2`, `with3`, `require`); the emission layer (`run_rule` and the `rule_*` operations); type conversion, value snapshots, assignment destinations, the `access` type and its three uses, and operand conversion |
| `solidityElabAccess` | identifier, member, index, slice and push access; assignment, compound assignment, increment and decrement, `delete`, tuple targets and writes, array push and pop |
| `solidityElabOperators` | unary, binary, comparison and short-circuit operators, conditionals, tuples, literals, type conversions, struct constructors, inline arrays and `new` arrays |
| `solidityElabCalls` | internal, base, attached and function-value calls; external calls and their options, creation, low-level calls, `transfer` and `send`; selectors, function members, ABI encoding and decoding |
| `solidityElabBuiltins` | builtin operations, modular arithmetic, `require`, `assert`, `revert` and `selfdestruct`, environment reads and contract code |
| `solidityElabExpr` | the recursive expression walk `elab_expr`, with its walks over operands, components and destinations |
| `solidityElabStmtRules` | declarations, returns, events and errors, conditionals, loops and loop control, `try` handlers, the modifier placeholder and inline assembly |
| `solidityElabStmt` | the recursive statement walk `elab_stmt` and `elab_stmts`, and the caught operation of a `try` |
| `solidityElaborate` | modifiers, functions, getters, constants, creation and contracts; the entry point `elaborate_unit` and its failure reports |

`solidityElabBase` comes first. The expression walk uses the access,
operator, call and builtin rules. The statement walk uses the expression walk
and the statement rules, and `solidityElaborate` uses both walks.
`solidityElabLib.sml` holds the proof support the theories share.

## Destinations and storage

`elab_base` dispatches access forms to `elab_access` and wraps other elaborated
expressions as values. Access paths describe local bindings, storage and
immutable references, memory or calldata elements and fields, or values.
`read_access`, `location_access` and `target_access` turn the same access into
a value, a storage location or an assignment destination. A plain value or
calldata element or field cannot become an assignment destination.

Assignment, compound assignment, increment and deletion share target capture.
Deleting a memory aggregate evaluates the target's path, binds the default with
`DefaultMemoryOperation`, then writes the reference to the target. The default
allocates for structs and fixed-size arrays. Dynamic arrays, bytes and strings
use the shared zero slot. `ResetTargetStmt` handles the other deletions, those
of scalars and of storage objects named by their unlocated type. The core
checker rejects it at every located type and at mappings, so a reference is
never reset in place. Scalar reset writes the default without reading the old
value and preserves neighboring packed storage.

The pinned profile evaluates the assignment RHS before capturing a computed
LHS. Plain assignment to a reference-valued memory element reads that element
after the write to produce the expression result. Tuple assignments evaluate
RHS components and capture targets in order, then write right to left. A memory
element target keeps its index, and its bounds are checked at its write. Snapshots
keep earlier values stable while later operands run. Postfix increment
preserves its old value; compound assignment reads and writes the captured
location once.

Scalar state variables use `StateReferenceOperation`, `ReadOperation` and
`CaptureValueStmt`, like navigated storage. There is no second scalar-state
read/capture operation. `WriteScalarStmt`, `BindReferenceStmt` and
`CopyContentsStmt` remain distinct: changing an alias is not copying an aggregate.

`solidityStorage` owns concrete storage encoding, packed scalar access, mapping
hashing, array navigation, state references and struct-field navigation. Scalar
word extraction and replacement are shared by persistent and transient state;
state descriptors select the backend. Byte-sequence mapping keys use their
unpadded contents, read through the existing memory/calldata/storage byte path.
These
helpers take evaluated values/references and accounts; they do not evaluate core
atoms or change scopes. `solidityEvaluator` owns atom evaluation, bindings,
captured targets, frame checks and control flow. A write reached in a static
frame ends in `AbortCompletion`. An operand or model-boundary failure before the
write keeps its own outcome.

Storage array, byte and mapping indices and storage struct fields use
`NavigateOperation` for both reading and writing. Fixed bytes and memory or
calldata byte sequences and arrays use `ArrayIndexOperation` for value reads.
The index phase evaluates and retains the base before the index: fixed bytes
are captured scalars, while byte sequences and arrays keep their reference
identity. Storage uses its packed layout; memory and calldata use their
existing element readers. Bounds failures report panic `0x32`.

## Expressions

The expression walk supplies children to phase and final rules. Rules combine
independent results through `with1`, `with2` and `with3`. The emission layer
allocates identifiers and builds statement sequences. [Evaluation
order](frontend-boundary.md#evaluation-order) lists the resulting schedules.

A conditional evaluates its condition and only the selected value branch.
Tuple joins reserve their result bindings before branching and put the
conversions and writes inside the respective branches. Short-circuit operators
reserve the boolean result in the left phase and place the right effects in
the selected branch. Other binary operations retain an earlier scalar value
when a later operand can assign to it, then convert and apply the operation.

Struct constructors evaluate arguments in source order before allocation,
then convert and write fields in declaration order. Inline arrays allocate
before evaluating elements and convert and write each element before the
next. Both use target conversion and write rules. `abi.encodeCall` evaluates
its receiver before the remaining arguments. Builtin failure calls evaluate
their operands before selecting a failure branch.

## Calls and handlers

The expression walk schedules each call's children. A receiver phase retains
the internal function value or projects the external address and selector
before the arguments can rebind it. The operand walk evaluates positional and
named arguments in source order. The conversion rule arranges named argument
values in parameter order. Attached receivers and base constructor arguments
use the early conversion phase between operand evaluations. An attached call
into a linked library converts the library's address there too, before the
receiver. For ordinary arguments the conversion rule runs after the whole list
has been evaluated.

High-level calls evaluate the target and options before arguments. Ordinary
and caught calls use the same operand rules. The catch phase replaces the
final call or creation operation with its catching form, preserving those
operands. The handler rules bind the success results or decode failure data
and place the elaborated bodies in their branches.

## Evaluator interfaces and validation

The evaluator exposes unconditional block, loop and call equations in
`solidityEvaluatorProps`: `eval_block_cons`, `eval_block_append`,
`eval_loop_unfold` and `invoke_source_unfold`. Intermediate-result wrappers
prevent rewriting from duplicating unevaluated operations. Existing fuel
stability results keep their statements. Fuel bounds recursive depth, not EVM
gas; sibling statements reuse a bound.

These equations hold for arbitrary environments and runtime frames. They do not
claim type safety or progress. `wf_core_program` and typed arguments alone do
not imply execution avoids `InvalidCompletion`; runtime bindings, concrete
references and accounts matter. Preservation results
must state the exact premises of the operation they justify. No stronger
execution restriction is hidden in preparation to make a theorem hold.

Differential verdicts compare the complete committed contract storage, using
Verifereum's canonical zero-omitting cv encoding of its total storage map.
Explicit slot lists remain diagnostics. Revert/panic observations use the rolled
back world. A checked mutant that writes an otherwise unlisted mapping slot
proves that comparing only the listed slots would miss such a write. See
[differential-testing.md](differential-testing.md) for execution checks and
[semantic-tests-coverage.md](semantic-tests-coverage.md) for the separate
acceptance census.

## Extension points

Add a source form through normalized import/validation, ordered elaboration,
core checking and execution, then test it against the pinned compiler. Extend
the existing access, destination and storage interfaces when needed. Keep unsupported
source and invalid generated core distinguishable. The acceptance census tracks
which upstream tests prepare; executing upstream semanticTests expectations is
separate work.

Memory executes on one byte-addressed memory per frame, shared with inline
assembly; calldata is read from the frame's call data. Reference rebinding and aggregate copies execute
(`BindReferenceStmt`, `CopyContentsStmt`). Deployment runs through
`deploy_contract`. By default, creation and external calls run on Verifereum
through the provisional adapter (`run_create_call`, `run_external_call`). The concrete
CALL/CREATE experiments below do not settle that adapter's obligations for the
source external-call context, transaction bookkeeping or gas
([source-evm-adapter-contract.md](source-evm-adapter-contract.md)); exact
gas/refund correspondence remains open. Full type safety and whole-language
coverage are later obligations.

`call_contract_with_outcomes` runs a deployed contract with outcomes supplied
by the caller. Solidity and inline assembly consume the same list in execution
order. The result includes the request, caller frame, input world and outcome
for every consumed call. Missing or unused outcomes invalidate the run. A
failed call leaves the caller's world as it was and provides its status and
return data. A successful static call must preserve the world. Precompile
builtins still execute concretely. A reached creation or assembly `CALLCODE`
invalidates a run with supplied outcomes.

## Concrete EVM boundary experiment

`execute_boundary` takes an **existing concrete EVM execution state** positioned
at a CALL-family or CREATE-family opcode. Concrete operand stack, input/output
memory, caller gas and caller checkpoints are supplied by the fixture/context.
It never rebuilds transaction state from the observable source projection.

1. Check the parsed opcode position.
2. Execute Verifereum's handled `step` (including precompile completion).
3. If a child remains on the stack, execute `run_call` for that entered frame.
4. Otherwise return the entry result immediately; do not run the caller suffix.

`observe_boundary` retains the entire returned concrete state. A normal result
reports the caller's stack word and returndata: CALL success flag, or CREATE
address/zero. Nested revert/exception is ordinarily a normal return with word
zero; the precise nested halt reason is not recoverable from this low-level
result. A singleton caller-entry failure or domain/semantic abort retains the raw result.
A nested caller-entry exception can pop the caller itself and return normally to
its parent; `BoundaryCallerExited` retains that concrete state. The source driver
must not resume the exited source frame. The handled result does not reveal its
precise halt reason. Malformed results also retain their concrete state. Wrong
opcode position and no-result outcomes remain distinct checks at the experiment
boundary, not Solidity reverts.

The pinned dependency's `vfmDecreasesGasTheory.run_call_eq_tr` unconditionally
shows `run_call` returns `SOME`. `boundary_execution_has_result` reuses it; no
source fuel is added. Well-formedness is still required for upstream preservation
laws. The generic CALL fixture has a proved `wf_state` condition on code and
stack sizes; the nested outer-rollback fixture is separately proved well formed.
Do not infer preservation hypotheses for arbitrary caller checkpoints from
termination alone. `solidityEVMBoundaryPropsTheory` now derives boundary
well-formedness preservation and unconditional transaction-parameter preservation.
For entered subtrees, an unaccessed slot keeps its value or becomes zero in an
account with nonce zero and empty code at subtree entry, with the exact upstream
checkpoint/access premises. CREATE can clear pre-existing storage there. See
[source-evm-adapter-contract.md](source-evm-adapter-contract.md) for the source
adapter's required inputs and entry/exit correspondence obligations.

### Executed proof witnesses

- Returned byte 0x2a reaches caller memory and returndata; invalid caller suffix
  is not executed.
- Successful SSTORE persists; SSTORE followed by REVERT restores storage while
  retaining revert bytes.
- INVALID is a low-level failed call, not an adapter semantic abort.
- A static frame rejects SSTORE even through DELEGATECALL. A writable frame can update the caller's storage.
- Empty-code calls succeed; identity precompile completion during entry does
  not accidentally execute the caller suffix. Insufficient balance returns a
  failed call; successful value transfer occurs once; domain errors remain
  semantic aborts rather than ordinary low-level failure.
- Nested caller-entry out-of-gas exits to its parent, retains the concrete state,
  restores storage and stops before the parent suffix.
- CREATE installs initcode-returned runtime bytecode; reverted initcode and
  address collision retain the creator's incremented nonce. CREATE2 uses the
  salt/initcode-derived address.
- An outer frame reverting after an inner successful call undoes inner storage
  changes through genuine nested EVM checkpoints.
- Two calls with the same transaction state preserve transient storage. The
  harness supplies the second operand stack, but resets no transaction fields.
- Nonempty seeded accesses, domain data, transient storage and pending deletions
  survive success/revert. Saved current storage and transaction-original storage
  remain distinct; caller-tail metadata and an untouched slot are retained.
- Deployed A/B bytecode performs A -> B -> A reentry, then resumed outer A reads
  the callback's storage change and returns it. Both the initial invocation and
  the boundary state reached by its actual prefix are proved well formed.

Fixtures use bounded gas to test EVM mechanics. They make no compiler-equivalent
source gas claims. Exact gas/refunds/access-state laws, further domain and
value-transfer edge cases and full source correspondence need additional
witnesses/proofs. The reentry and bookkeeping witnesses are concrete finite
checks, not universal checkpoint/tail preservation or source simulation theorems. Creation fixtures execute real initcode but do not
constitute Solidity constructor/deployment semantics.
