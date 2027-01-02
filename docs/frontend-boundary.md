# Initial compiler frontend boundary

This document records observations from the initial Solidity 0.8.37 via-IR
reconnaissance corpus. It is evidence for the imported and elaborated HOL
representations, not a claim of complete AST coverage.

The reproducible artifact is
[`testdata/frontend/expected/reconnaissance.json`](../testdata/frontend/expected/reconnaissance.json).
It is generated with:

```sh
tools/export_solc_artifacts.py \
  --solc /path/to/solc-0.8.39 \
  --profile profiles/ce47f2c8e97779e7df8b844648d3c14f6e4af292/unoptimized.json \
  --output testdata/frontend/expected/reconnaissance.json \
  testdata/frontend/types.sol \
  testdata/frontend/evaluation_order.sol \
  testdata/frontend/storage_references.sol
```

The pure-subset importer fixture
[`testdata/frontend/expected/pure_core.json`](../testdata/frontend/expected/pure_core.json)
is generated the same way from `testdata/frontend/pure_core.sol`.

Core artifacts retain the analyzed AST, ABI, storage layouts, initcode, deployed
bytecode, immutable references and method identifiers. They omit textual `ir`
and `irOptimized`, which the core importer does not read. Checked preparation
requires this output selection; regenerate older artifacts with the exporter.
For the compiler's Yul, use `tools/export_solc_yul.py` (ASTs) or
`tools/yul_reconnaissance.py` (textual IR analysis); those tools request their
own outputs.

## Boundary layers

The implementation should distinguish three representations:

1. raw Standard JSON and the compiler-produced analyzed AST;
2. a validated, normalized AST retaining source and declaration identity; and
3. a smaller executable core with explicit effect schedules and operations.

Artifact consumers enter through `solidityPrepareLib`: check the pinned
compiler/profile/settings contract, import, validate the source, elaborate,
and check the full core with cv evaluation. Raw import and elaboration remain
available with these checks as caller preconditions. Unknown forms and missing
required annotations have distinct unsupported and malformed diagnostics.

The general `wf_core_program env prog` predicate retains its environment-relative
contract: it checks the declarations supplied by `env`. Checked preparation and
execution instantiate it with `core_program_environment prog`, whose declarations
come directly from the program. This keeps existing lookup/entry consequences
available without strengthening their premises.

## Identity and source positions

Every observed AST node has a numeric `id`, a `nodeType`, and a compact `src`
range. Declarations are referenced through numeric `referencedDeclaration`
fields. Source-unit `exportedSymbols`, variable `scope`, function `scope`, and
`linearizedBaseContracts` also contain declaration IDs. Names are therefore
diagnostic data, not semantic identity.

A normalized program will need distinct HOL wrappers or disciplined uses for at
least source IDs, node IDs, declaration IDs, and contract IDs. Import must check
that referenced IDs exist and have the expected declaration kind.

## Types and locations

Expressions and declarations carry `typeDescriptions` with both a display
`typeString` and an encoded `typeIdentifier`. Type-name subtrees provide
structural information through nodes such as `ElementaryTypeName`,
`ArrayTypeName`, `Mapping`, and `UserDefinedTypeName`.

The corpus confirms that semantic distinctions occur across several fields:

- declarations have `storageLocation`;
- type identifiers distinguish storage references, storage pointers, memory
  pointers, and calldata pointers;
- the display string is context-dependent and sometimes omits a location that
  appears in the identifier;
- user-defined types refer to their declarations by ID; and
- literal types include rational compile-time constants rather than only runtime
  integer types.

The importer must not treat `typeString` as a canonical type grammar. It should
construct normalized types from structural nodes, declaration links, location
annotations, and validated type identifiers. Encoded identifiers remain useful
for consistency checks and for distinctions not represented structurally at a
particular node.

The initial corpus includes integers, addresses, fixed bytes, dynamic arrays,
mappings, structs, enums, a user-defined value type, tuples, and internal and
event function types. It does not establish complete coverage of function
pointer types, fixed arrays, strings, dynamic bytes, payable addresses, contract
types, or every literal category.

### Calldata object types

The calldata model requires an ABI layout for each object, including objects
whose references are set in inline assembly. It refuses recursive structs and
objects with leaves such as internal function values that have no ABI
representation. Solc's [`StructType::interfaceType`][recursive-struct-abi]
also excludes recursive structs from external contract ABI signatures. A
library can take a recursive struct as a storage pointer. Solc can compile
internal code that navigates a recursive calldata struct through an
assembly-set reference. The frontend refuses that object at the same layout
check as other non-ABI calldata objects
(`testdata/frontend/recursive_calldata.sol`).

[recursive-struct-abi]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/Types.cpp#L2384-L2427

## Expressions and calls

Numeric literals retain solc's exact rational type annotation, including the
scale of `wei`, `gwei`, `ether`, `seconds`, `minutes`, `hours`, `days` and
`weeks`. Elaboration uses that annotation for decimal, hexadecimal and
scientific notation and folded integer expressions; it does not round through
floating point or multiply a unit literal a second time. A fractional
rational can be an intermediate of an integral fold or can be discarded in
an expression statement or tuple hole. A runtime value requires a
conversion, which still rejects fractions.
Address literals have the distinct `t_address` annotation. The importer
validates their 40 hexadecimal digits and normalizes their value to decimal;
elaboration checks the 160-bit bound and produces an address value.

Observed expression nodes include identifiers, literals, member and index
access, tuple expressions, assignments, binary operations, and function calls.
The AST already supplies useful analyzed annotations:

- identifiers and most member accesses have `referencedDeclaration`;
- calls distinguish `functionCall`, `structConstructorCall`, and
  `typeConversion` through `kind`;
- binary operations provide `commonType`;
- expression nodes record `isConstant`, `isLValue`, `isPure`, and
  `lValueRequested`; and
- calls record positional arguments, optional argument names, and `tryCall`.

Elaboration checks a node's type annotation in one of two ways.

- Most checks compare the annotation with a type (`source_type_matches`, or
  `annotation_matches` on a stored scalar or storage reference):
  - a stored scalar, function values included, with its own type, so a
    `t_function_internal...` or `t_function_external...` annotation must
    decode to the value's function type;
  - a storage reference other than `bytes` or `string` with either the
    storage pointer (`..._storage_ptr`) or the storage it refers to
    (`..._storage`), since the compiler annotates storage expressions both
    ways;
  - otherwise the result type the compiler fixes for the node (`delete`,
    `push(x)`, `transfer` and `send`, the built-in functions, `abi.encode*`,
    environment members and `type(T)` members), or the one the compiler's
    rule gives from the operands that elaborated.

  The type never comes from an operand that failed. `ensure` can run the
  check beside a failed operand and keep both reasons. An index access does
  this: it compares its annotation with its base's element type, whatever
  happens to the index.
- On memory and calldata references, storage `bytes` and `string`, tuples and
  literals, `annotation_matches` only checks that the identifier decodes. The
  compiler annotates these as `t_bytes_memory_ptr`, `t_string_calldata_ptr`,
  `t_bytes_storage` and the like, `t_array$..._memory_ptr` or
  `..._calldata_ptr`, `t_struct$_..._memory_ptr` or `..._calldata_ptr`,
  `t_tuple$...$`, `t_stringliteral_<hex>` and `t_rational_<n>_by_<d>`.
  `decode_type_identifier` accepts each: byte sequences and structs by name
  and location suffix, arrays by their location suffix and decoded base type,
  and the two literal forms as literal types. A parenthesized tuple
  checks the `t_tuple$` prefix. Its constituent expressions check their
  own annotations, including expressions whose values are discarded.
  A conditional reads its common type recursively, including the type
  identifier of each located or scalar leaf. Other decode-only checks
  report `type annotation mismatch` when the importer has no source
  type for the compiler's identifier.

The coverage census of the compiler's semantic, syntax and SMT-checker tests
reports no `type annotation mismatch`.

The compiler gives `.length` only to arrays and `bytes` in any location (not
`string`) and to fixed-size byte arrays. A receiver of such a type either
elaborates to a value of that type, which `.length` reads (storage arrays as
located references), or fails and reports its own reasons.

Not every builtin member operation has a declaration ID. In the corpus,
array `push` and `pop` are member accesses with no `referencedDeclaration` and
must be recognized from the receiver type and member name. Type conversions use
an `ElementaryTypeNameExpression` rather than a declaration reference.

The AST does not contain a general, normative evaluation-order annotation.
Argument arrays preserve source positions, but that alone is not a compiler
schedule. Profile elaboration must assign construct-specific schedules. The
emitted IR is useful evidence for Solidity 0.8.37 via IR, but compiler-generated
IR is not initially a stable frontend interface.

### Conditional function values and call options

A creation takes a single options block, including when its result is
discarded. The pinned compiler rejects both `new C{value: v}{salt: s}` and
`(new C{value: v}){salt: s}` with error 1645. A single block can set both
options. The [discarded tuple suite][discarded-tuple-options] checks their
effects in source order without deploying the contract.

A conditional arm must have a mobile type. Functions with call options
already applied and functions with a bound `using for` receiver have none,
including as tuple components. The compiler rejects such arms with error
9717 for the true arm or 3703 for the false arm. It accepts selecting between
ordinary external function values and applying options to the result.
The [call options suite][conditional-options] checks both branches, their
receiver effects and the value passed to the selected function.

[Compiler witnesses][nonmobile-witnesses] run both pinned via-IR profiles.
Set `SOLC` to the pinned compiler when running the Python suite.

[discarded-tuple-options]: ../testdata/differential/discarded_tuple_components.sol
[conditional-options]: ../testdata/differential/call_options_values.sol
[nonmobile-witnesses]: ../tests/test_solc_frontend_guards.py

## Statements and declarations

The corpus currently observes blocks, expression statements, variable
declaration statements, returns, and event emission. A variable declaration
statement separately records declaration nodes and an `assignments` list of IDs;
this is important for tuple declarations and holes even though the current
corpus contains only single declarations.

Function definitions already record visibility, mutability, kind, virtuality,
parameters, return parameters, modifiers, implementation status, and optional
selectors. Contract definitions record inheritance-related and used-event/error
metadata. Inheritance needs two of these annotations (the differential fixture
`inheritance.sol`): the importer flattens a contract along its
`linearizedBaseContracts`, and `call_table` resolves overrides through each
function's `baseFunctions`. A public state variable, constant or immutable may
override an external function. The importer removes the transitively replaced
functions using the variable's `baseFunctions`, leaving its getter as the sole
dispatch entry for that selector. Base-constructor specifiers on constructors
(`constructors.sol`) use their `referencedDeclaration`. Unqualified modifier
invocations resolve through the transitive `baseModifiers` relation in the
contract's linearization; explicitly qualified `Base.modifier` invocations
keep their declared target (`virtual_modifiers.sol`). Only invoked modifier
implementations are imported, so overridden bodyless declarations do not
reject a concrete contract. A bodyless modifier still reached by an invocation
makes that function unsupported. The importer resolves `super.f` to the first
implemented function in the deployed contract's linearization after the
contract that contains the expression, matching the analysed declaration's
name and parameter types. Named arguments use the analysed declaration's
parameter names. This lookup also applies in modifier bodies, initializers and
base-constructor arguments (`super_contexts.sol`, `super_dispatch.sol`).
The importer writes the selected declaration into `SrcBaseCall` for a call
and `SrcStaticFunction` for a function value. Overridden implementations reached
this way are checked and elaborated without entering virtual dispatch. `super.g.selector` uses the
named declaration's selector without evaluating the receiver or reaching
`g`'s implementation.

An explicit `Base.f(...)` call (`qualified_base_calls.sol`) runs the named
declaration's implementation, including its modifiers, even when a derived
function overrides it. Its arguments keep their written evaluation order and
are reordered to the declaration's parameters only afterward. Ordinary calls
inside that implementation still resolve virtually. Static calls in modifier
bodies and initialization expressions also retain the base procedures they
reach. Calls through bodyless declarations use the same transitive
`baseFunctions` table as other virtual calls; an unsupported most-derived
override remains unsupported rather than falling back to a base body.

The elaborator still rejects an invocation whose modifier was not imported
with `unknown modifier`, but no source the pinned compiler accepts reaches
that rejection:

- A contract's function may invoke only a modifier of its own contract or a
  base (solc: "Can only use modifiers defined in the current contract or in
  base contracts"), and the importer resolves every invocation to one of
  those: a qualified name to its own declaration, an unqualified one to the
  most derived override along `baseModifiers`. A library function invokes its
  library's modifiers, which it references, so they come with it as library
  members.
- The importer imports the modifier every invocation of a reachable function
  resolves to. Reachable functions are the ones no function overrides and,
  transitively, the implementations that `Base.f` and `super.f` name (the
  importer resolves a super member to the implementation it runs) in
  initializers, base-constructor arguments, functions and the modifiers they
  invoke. The elaborator checks the functions `checked_contract_functions`
  gives, from the same roots by the same steps, but it stops at unsupported
  functions, so it reaches no more. Both agree on what is overridden: solc
  rejects an unimplemented function that overrides an implemented one, and a
  function without a body takes no modifiers.
- Every reached modifier is imported, also on the compiler's partially
  supported input. Unsupported parameter types and statements become
  placeholders with their reasons, so a modifier whose body has blockers is
  imported and makes the functions invoking it unsupported. What can still
  stop a modifier's or a function's import, dropping it with a blocker that
  rejects the unit, are checks on the shape of the AST (node kinds, type
  identifiers, storage locations), which the compiler's output meets.
  Input of another shape would be rejected with the importer's reason; the
  diagnostic elaboration of that partial unit could then add `unknown
  modifier` beside it.

The `modifier_reach` differential suite covers modifiers reached through a
super call, a static call in a modifier body and one in a state variable
initializer, a library modifier named by its qualified name, and a modifier
whose only invoker is overridden, which the importer test checks is not
imported. The preparation test of `failed_modifier_invoker.sol` checks that
unsupported functions invoking modifiers, one whose body fails to elaborate
among them, report their own reasons and no `unknown modifier`; for a
modifier body with an importer blocker, the preparation test edits the AST
and checks the same of its invoker.

Event emission resolves a declaration ID for unqualified names, library and
interface names, and names qualified through an imported module
(`qualified_events.sol`). Referenced events from outside the contract's bases,
including file-level declarations, accompany the imported contract. Qualifiers
are declaration names with no runtime evaluation; event arguments retain their
written order, including named arguments. Log encoding and transaction rollback
use the ordinary event semantics.

The elaborator still rejects an emit whose event is not in the contract's
event table with `unknown event`, but no source the pinned compiler accepts
reaches that rejection:

- solc declares events only at file level or in a contract, interface or
  library body, and the emit's event name carries the declaration's
  `referencedDeclaration`, which the importer keeps as the emitted event.
- The importer's event table holds every event of the contract's bases and
  every event of the compilation that the reachable base members (functions
  no other overrides, closed under super and static calls; the modifiers they
  invoke; initializers and base arguments) or the reached library and free
  members refer to. One context carries that table into runtime functions,
  library functions and creation.
- Elaboration reaches only those bodies: it elaborates the functions no
  other overrides, closed under the same static calls. solc rejects overriding
  an implemented function with an unimplemented one
  (`OverrideChecker::checkOverride`), so the importer, which also sees
  bodyless declarations, counts no live implementation as overridden.
- An event the importer cannot represent rejects the unit at import.

The `qualified_events` and `event_scopes` differential suites cover these
paths: creation through base constructor modifiers, base arguments in the
constructor and in the inheritance list, and initializers, super chains across a diamond, static calls in modifiers and as
function values, library chains and library modifiers, free and globally
attached functions, and overloaded file-level and interface events.

Inline assembly writes a scalar local back only if decoding its word and
encoding the resulting value reproduces that exact word. Non-canonical
`uintN`, `intN`, `bool`, address and `bytesN` words fail closed with
`InvalidCompletion`; they are not silently cleaned. Canonical negative signed
words are sign-extended and fixed-byte words are left-aligned. An enum local
is its member's index, and a word past the last member fails closed where
solc would panic or keep the dirty word; a user-defined value type local is
its underlying type's word (`assembly_library_forms.sol`). An internal
function local holds the full dispatch word (`function_values.sol`).
For a user-defined value type backed by fixed-point, the word holds the
underlying bits zero-extended to 256 bits, including for a signed underlying
type (`assembly_fixed_point.sol`). solc rejects a direct reference to a
local of a plain fixed-point type.

Inline assembly reads a storage pointer local's `x.slot` and `x.offset` as
its reference's slot and offset (`assembly_pointers.sol`). Assigning `x.slot`,
as OpenZeppelin's `StorageSlot` and ERC-7201 namespaced storage getters do,
points the local at that slot of the executing account, at offset 0, with its
declared type; the compiler rejects assigning `x.offset`.

Inline assembly reads a dynamic calldata array, bytes or string through
`x.offset` and `x.length` (`assembly_calldata.sol`). Assigning to those suffixes,
as OpenZeppelin's `Calldata.emptyBytes` and slicing helpers do, rebinds the
local to that offset and length. A bare calldata struct or fixed-array name
exposes its absolute calldata offset. Assigning to that name changes the
offset and preserves the reference's length. A block that leaves a reference
whose data runs past the end of the calldata ends with an
`InvalidCompletion`: the model has no bytes there to read, where the EVM
reads zeros.

The compiler's inline assembly type checker allows a bare local name only
when the variable takes one stack slot and is outside storage. A bare
constant must be a value-type constant backed by a literal or folded
number. Stored state variables (persistent or transient) and storage
pointers use `.slot` and `.offset`. Only dynamic calldata arrays, bytes and
strings use `.offset` and `.length` for their calldata reference. These rules
leave the elaborator's reference refusals as guards for ill-typed or unbound
references once their declarations have been admitted.

Inline assembly reads any memory local as its address (`assembly_memory.sol`,
`assembly_arrays.sol`, `assembly_alloc.sol`). Solidity code and assembly run on
one byte-addressed memory per frame, laid out as the pinned compiler lays it
out: the scratch space `[0x00, 0x40)`, the free memory pointer at `0x40`, the
zero slot `[0x60, 0x80)`, which empty byte sequences and arrays share, then a
creation frame's immutables, a word each, then objects allocated at the free
memory pointer. A byte sequence is its length word then its bytes, a dynamic
array its length word then a word per element, a static array or struct a
word per element or field; a reference-typed element is the address of its
object. The compiled code's own memory effects are part of the semantics:
storage navigation hashes in the scratch space, encoder temporaries and
spills at the free memory pointer, call input and output regions, and the
return data copy. A block may read and write any address, raise or lower the
free memory pointer, and leave a memory local at any address; whatever it
leaves is what the Solidity code after it reads, with the compiler's cleanup
of the words it reads (`bool` normalised, integers and addresses masked or
sign-extended, `bytesN` high-masked, an out-of-range enum Panic `0x21`).
Under the pinned profile (via-IR, optimizer off) the free memory pointer
starts at `0x80`, past a creation frame's reserved immutable words, where the
model's does; the `memory_images` suite compares it byte for byte. An internal
function pointer holds the function's number in the compiler's dispatch table,
read from `ContractDefinition.internalFunctionIDs` in the analyzed AST. The
zero value holds 0. Persistent and transient storage pack the low eight bytes.
Memory and inline assembly preserve the full word. An unassigned word is
preserved and panics with 0x51 when called. A word that names a function with
a different signature fails closed. The creation dispatch includes functions
named as values by creation code or any function it reaches, including bare
references, discarded tuple components and parenthesized declaration callees.
Calling through a word outside that dispatch during creation panics with 0x51.
A constructor keeps the immutables in their reserved words. It reads them from there with the same cleanup, and the created contract's
immutables are those words when it ends; a word its immutable's type cannot
hold (one assembly left dirty) fails closed.

Where the compiled code's memory behaviour depends on something the model
does not track, execution stops with an `unsupported:` completion naming the
case, rather than guessing. There are fourteen such cases:

- an encoder input with a byte at or above the free memory pointer, which the
  compiled encoder overwrites before it reads it; an input ending at the
  pointer is encoded, even when the pointer is not word-aligned. A stored
  input whose read hashes a slot (a dynamic array, a long byte sequence, or
  an aggregate holding one) also fails closed when the pointer is below 32:
  the compiled code hashes the slot in the scratch word at 0, which can
  overwrite output already written from the pointer, as an event's data is.
  `abi.encode` and its variants write from 32 bytes past the pointer and
  store the length word there only after encoding, so for them this
  rejection is conservative;
- an indexed event argument that is a stored array or struct whose in-place
  encoding ends in an empty byte sequence;
- an event whose indexed arguments' hash preimages move the free memory
  pointer below the end of what the event read (its memory arguments, and the
  scratch words hashed to read its stored ones): the compiled emit reads the pointer
  anew for each preimage and for the log's data, so a later preimage can land
  on an argument before it is read, or a scratch hash on the log's data;
- an `abi.decode` of memory that reads at or past the free memory pointer,
  where the compiled decoder allocates while it reads;
- an `abi.decode` with results whose memory input covers the free memory
  pointer's word `[0x40, 0x60)`, which the compiled decoder can rewrite while
  it reads;
- a decoding into memory (from calldata, an `abi.decode` or a call's
  results) that allocates with the free memory pointer below 96, where an
  allocated object can cover the pointer's word, which the compiled decoder
  reads again for each object it allocates;
- an `abi.decode` that fails on a memory input reaching past the memory size
  or the free memory pointer, since its failure does not say how far it read;
- an immutable's reserved word that its type cannot hold, when a constructor
  ends;
- an internal function word, read from memory, of a function of another type:
  the compiled code calls it when the number of stack slots its parameters
  and returns take matches, and panics otherwise.
- a stored byte sequence or array of 2^64 or more elements that is encoded,
  packed or copied to memory by encoding: the compiled encoder has no length
  check, so it does not panic with 0x41. (A stored array of references copied
  to memory allocates first, and panics with 0x41);
- an `abi.encode` variant, `bytes.concat` or `string.concat` producing a
  payload of 2^64 bytes or more, including any selector. The compiled encoder
  writes the payload before checking the free memory pointer, so it can run
  out of gas during encoding;
- a nonempty Core memory access whose offset plus size is at least 2^64.
  The access marks the frame unsupported even when its reserved size is
  zero. A frame that runs out of fuel still reports fuel exhaustion.
  For the implicit copy of deployed code at the end of creation, Core checks
  the maximum deployable code size. It can reject a shorter copy that fits;
- a nonempty assembly memory access whose offset plus size is at least 2^64.
  The evaluator checks the sum before reading or writing memory or running a
  subcall. Empty regions are allowed at any offset;
- a frame that reads or writes the reserved band `[base, base + r)` below the
  heap, where a build's compiled code keeps values of its own: the heap
  starts at `base + r`, with `base` 0x80 at runtime and past the immutables'
  words during creation, and `r` the build's reserved size (0 for the
  pinned profile). Solidity code, inline assembly, a decoder allocating
  there and an `abi.decode` failing on input there all count; a frame that
  runs out of fuel stays out of fuel.

Inline assembly's `call`, `staticcall`, `delegatecall` and `callcode` run the
callee on Verifereum through `externalCall` as high-level and low-level calls
do (`assembly_calls.sol`, `assembly_delegate.sol`, `assembly_callcode.sol`).
`delegatecall` runs the callee's code in this contract's account, with its
caller and value. `callcode` also runs
in this account, sets the callee's caller to this account and supplies the
explicit value. It checks this account's balance and adds the stipend for a
positive value without transferring funds. The source tracks no gas charges. Bare `gas()` as a call's first argument means the
fixed budget every call from the source gets and consumes no observation;
a literal gas argument is capped at that budget. Value-position `gas()`
and source `gasleft()` each consume one tagged gas observation, with missing
or out-of-range evidence rejected. Differential cases check those values
against the concrete top-frame EVM `GAS` readings. The source state keeps the frame's return
data buffer: every high-level, try and low-level call sets it to the callee's
return or revert bytes, and a block starts with it and leaves its own final
buffer behind. `ecrecover`, `sha256` and `ripemd160` set the buffer to the
precompile's exact return bytes. An invalid signature leaves an empty
buffer, and each hash leaves a 32-byte word.

If the buffer is unknown on entry, an assembly block reading it before a
call of its own (`returndatasize` or `returndatacopy` not after a
statement of the block that calls, earlier in the same or an enclosing
statement list, or in an argument left of a call, since arguments run right
to left) fails with an `InvalidCompletion`, and a block that leaves an
empty buffer keeps it unknown. A Yul function's body may read return data
where the block may at its start (`assembly_library_forms.sol`): anywhere
while the source knows the buffer, and otherwise only after a call of its
own, since the function may be called before any of the block's calls. In a static frame, `delegatecall`, `callcode` and
zero-value `call` run their callees statically. A nonzero-value `call` aborts
the caller. The same halt occurs when execution reaches `sstore`, `tstore`,
a log, contract creation or `selfdestruct`. A skipped branch has no effect.
A block may assign a memory
reference (`b := ...`): the reference then holds the address the block left
in it.

In the unoptimized profile, `msize()` observes the active size of the shared
Solidity and Yul frame memory. Accesses grow it to the end of the highest
word touched. A zero-length access leaves it unchanged. Solc rejects `msize`
when the Yul optimizer is enabled (see `profile-specific/assembly_msize.sol`).

## Storage layout

`storageLayout` and `transientStorageLayout` are separate from the AST. They contain state-variable entries
with declaration IDs, slots, byte offsets, contract names, and references into a
layout type table. Type-table entries describe encodings such as `inplace`,
`mapping`, and `dynamic_array`, byte widths, member offsets, keys, values, and
base element types.

Source types and layout descriptors must remain separate formal structures. The
compiler initially supplies layout calculation; Solidity-HOL interprets the
layout when reading, writing, and capturing references. The declaration IDs in
layout entries must resolve to compatible state-variable declarations. The importer
interleaves the two tables in declaration order and checks each entry's backend
against its declaration. Transient variables support value types, as solc 0.8.37
does; transient mappings and other reference types are rejected.

Persistent and transient slots have independent numbering. `layout at <expr>`
needs no source expression evaluator here: the compiler resolves the expression
and records absolute persistent slots, including inherited variables and mapping
roots. It leaves transient slots unchanged. These layout calculations are part
of the existing compiler metadata boundary.

Transient scalar reads and writes use `source_world.transient`, retaining the
same packing and cleanup as persistent scalars. A static frame cannot write
either backend. `call_contract` executes a frame, so it retains transient state
across calls and restores it on revert. The transaction driver starts each
transaction with empty transient storage and discards it afterward; it must not
clear it between calls in the same transaction.

Storage declarations now include elementary scalars, structs, scalar-key and byte-sequence-key
mappings, and fixed/dynamic arrays, including their storage combinations.
Scalar leaves can be read and updated through member/index paths.
The importer takes each
contract's `storageLayout.storage` entries in declaration order, with their
slot, byte offset and type identifier; `valid_src_unit` requires one entry per
state variable, naming its declaration and type, and leaves the layout
calculation itself, including that packed variables don't overlap, to the
compiler. Elaboration copies slot and offset into the core program's
`state_variables`. Initialisers are imported and run by the creation
procedure, and so are immutables' (below). Mapping key/value types come from recursive type-name
normalization. AST and layout type identifiers use different encodings; both
are checked against the normalized type. Bytes/string mapping keys retain their
memory, calldata or storage reference, or their literal bytes. Hashing reads
them in place without allocating a memory object or advancing the free-memory
pointer, as the compiler uses scratch memory. Their unpadded contents followed by the root slot's
32-byte big-endian encoding determine the Keccak-256 slot; no length word or
ABI padding is included. Public getters accept the same keys. The scalar leaf width determines
its storage read/write, and aggregate root slots come from the layout. Fixed
array dimensions come from the compiler's resolved integer type of the length
expression. Scalar elements pack without straddling slots; each nested row
starts on a fresh slot. Array indexing checks bounds with panic `0x32`, and
`.length` still evaluates its indexed prefix. Dynamic-array length is read from
its root slot and packed elements start at Keccak-256 of that slot. `push(value)`,
`push()` (also as an element lvalue), and `pop()` use the captured location.
`push(value)` appends a location, then uses the shared scalar or aggregate
assignment rule, including structs, nested arrays and byte sequences. Empty
pop panics with `0x31`; both push forms follow the pinned compiler's resource
panic `0x41` at length >= `2^64`. Length reads and indexing retain the full
256-bit range. For scalar elements, `pop()` clears only the removed bytes,
preserving packed neighbors. Aggregate elements are cleared recursively;
struct scalar fields clear their whole slots, including padding, while mapping
entries survive. `push()` preserves existing bytes at the appended position,
as the pinned compiler does. Local storage reference bindings and aggregate
copies use the same location and assignment rules.

A public state variable's getter takes one key per mapping and one index per
array along its type, an index past an array's length reverting with no data.
It returns the value it reaches, a byte sequence copied to memory; for a
struct, its members in declaration order, skipping mappings and arrays other
than `bytes` and `string`, as the compiler's getter does; a struct-typed
member is returned whole as a copy in memory. Every result must be a type the
ABI encodes, so a getter whose struct member holds a mapping fails closed. A
struct with no member to return has no getter here, and neither has a mapping
whose key is neither an elementary value type, an enum nor bytes/string.

The elaborator still rejects a getter it cannot lower with `unsupported
getter`, but no contract that has bytecode and passes the source check is
rejected that way:

- The source check requires a getter shape for every state-variable and
  immutable getter (a constant's getter returns the constant and has no
  shape) and a lowered type for every struct member, so the shape exists
  and the type declarations lower. A shape needs every mapping key to be an
  ABI scalar or a byte sequence: solc's keys are value types, contracts, enums,
  user-defined value types, `bytes` and `string`, which lower to those, and
  code generation stops on a fixed-point key.
- solc builds a getter's type (`FunctionType(VariableDeclaration)`) as the
  getter shape does, and its type checker requires every result to have an
  interface type. That rejects member structs that are recursive or hold
  mappings or internal functions, and internal function results; code
  generation stops on fixed-point results. What is left is ABI scalars, byte
  sequences and non-recursive member structs of ABI leaves, which the ABI
  check admits.
- Reading a result converts a scalar to itself, and copies a byte sequence or
  member struct from storage to memory at the same type, which is always an
  admitted copy.

The rejection diagnostics of a unit the importer or the source check already
rejected can still list `unsupported getter`, since they elaborate it anyway.
The compiler-accepted cases are abstract contracts with a fixed-point type in
a getter, which solc generates no code for and the importer rejects for having
no bytecode. A fixed-point getter result or key has no getter shape, so the
source check's `getter type` stands beside the reason. A fixed-point leaf in a
member struct (`struct I { ufixed128x18 a; } struct S { I i; } S public s;`)
has one, since the shape takes a member struct whole, so only the ABI check
rejects it. Suite `getter_shapes` pins getters over user-defined value types,
contract types, external function types and nested structs declared in
libraries, interfaces and at file level.

Constants of elementary value types, enums, `string` and `bytes`, declared in the
contract, a base, a reached library or at file level are imported with their
values when reachable. Each elaborates to two
procedures without parameters that evaluate the value and convert it to the
declared type, one with checked and one with wrapping arithmetic; byte
sequences are copied to fresh memory. Every reference to the constant calls
the procedure of the arithmetic it is in, as the compiler's IR calls one of
two functions per constant, and a public constant's getter is the checked
one. So a value that overflows its type panics with `0x11` when it is
referenced in checked code, and wraps inside `unchecked`. References through
a contract name other than a library (`C.X`) are rejected. An operation over literals that the compiler types
as a rational constant (`10 ** 27`, `-1`, `(1 / 3) * 3`) elaborates to that
constant, as the compiler folds it, fractional intermediates included; a
fractional result is admitted only as an operand of such a fold. A number
literal the compiler takes as a fixed-size bytes (zero, or hex digits that
fill it, as in `bytes32 constant ROLE = 0x00`) stands for its big-endian
bytes, here and wherever a value is converted. String, hex and Unicode
literals also convert to `bytesN` when their byte length is at most N,
right-padded with zeros; longer literals are rejected.

Immutables of elementary value, enum and internal function types, declared
in the contract or a base, are implemented, with getters for public ones. The source state holds a table of
their values, which a missing entry reads as zero. During creation an
immutable behaves like a zero-initialized variable: its inline initializer
runs in declaration order with the state variables' initializers, and the
constructor may read it and assign it, as the compiler allows. Creation
reserves 32 bytes of memory per immutable above the free-memory pointer, as
the compiler's creation code does, and `deploy_contract` returns the final
table; `call_contract` takes the table, which with the program stands for the
deployed code. A constructor whose inline assembly halts (`return`, `stop`)
instead returns the halt's bytes, which are the deployed code, as the EVM
installs a creation's output; bytes the EVM refuses (a first byte `0xEF`, or
more than its code size limit) abort the creation. The differential harness compares a creation's table with the
words the compiler's created code holds at its `immutableReferences` offsets,
and patches a call case's immutables into the runtime bytecode there. The
harness encodes no internal function or fixed-point values, so a case gives
no value to such an immutable: a fixture's function immutables are used only
during creation, which leaves them out of `immutableReferences`, and a
fixed-point immutable keeps the zero word the compiled runtime code holds
there. Other immutables are rejected.

A contract or interface type is read as `address`, which is its value at
run time, stored and ABI encoded as one: in type names, in the type
identifiers of expressions and in storage layouts. `I(a)` is a conversion to
`address`, `this` is the contract's own address, and an external call
`c.f{value: v, gas: g}(args)` may name any contract-typed `c`; a gas option
caps the callee's gas as it does for `a.call`, below. `type(C).name` is a
memory literal of the contract's name. `type(C).creationCode` and
`type(C).runtimeCode` are new memory `bytes` holding C's creation and runtime
bytecode from the compiler's output, copied as solc's `datacopy` does: the
code's bytes only, the rest of the last word left as memory held it.
`type(I).interfaceId` is below. External calls admit public getters and
function values with the same argument and return codec.
The importer compares nominal parameter type identifiers during `super` lookup
to distinguish overloads whose runtime representations agree.

Enums, declared at file level, in a contract or in a library, are read by
their declaration id: type identifiers `t_enum$_E_$n` and storage-layout
types `t_enum(E)n` become `t_enum_n`. `E.A` is the constant of `A`'s index,
and `E(x)` and `uint8(e)` are conversions; converting an out-of-range value
panics with 0x21. An enum occupies one byte of storage; reading a stored
byte outside its member range fails closed with `InvalidCompletion`, even if
the value is never used. A `bool` storage byte other than 0 or 1 also fails
closed. The compiler can retain these non-canonical bytes on its stack, which
the core's source values cannot represent.

Whole fixed-size and dynamic storage arrays of enums can be read as storage
values and copied to other storage arrays (`storage_enum_arrays.sol`). Copies
clear old destination contents and pack enum elements one byte each. A copy that reads an out-of-range source byte
fails closed with `InvalidCompletion`; copying an array onto itself is a
no-op and reads no elements. Clearing old destination contents does not
validate the bytes being discarded. Memory arrays of declared enums support
allocation, access, copies and ABI encoding and decoding, each element checked
where it is decoded. Calldata arrays of declared enums use the same element
validation, including when nested inside structs.

An enum is ABI encoded as `uint8`, as a parameter, a return, an event
argument or an external call's argument. A call or creation whose enum
argument is out of range reverts when the decoder reaches it, before later arguments are read.
`type(E).min` and `type(E).max` are the first and last enum values.
An enum may be a mapping key, hashed as one 32-byte word like other value
types, a constant or an immutable.

`keccak256(b)` hashes the contents of a `bytes` value with Keccak-256, giving
a `bytes32`. A string or hex literal is hashed directly without allocating
memory. A `bytes` value in storage or calldata is copied to memory, as for
an internal call's argument.
`ecrecover(h, v, r, s)` is the address that the signature `(v, r, s)` of the
hash `h` recovers, or `address(0)` for an invalid signature, as the compiler's
call to the precompile at address 1 gives. Its arguments are converted to
`bytes32`, `uint8`, `bytes32` and `bytes32` as an internal call's are.
`f.selector`, `I.f.selector` and `E.selector` are constants: the selector the
compiler records on the function, error or event they name (four bytes, or 32
for an event), also of a library's public function or event, and
`this.x.selector` is that of a public state variable's getter. A contract
value in `x.f.selector` or `x.getter.selector` is evaluated first, including
its effects and failures. A receiver attached to a public library function
by `using` is evaluated and converted to the function's first parameter
type. Both forms take the selector from the declared function or getter.
`this`, contract, interface, library and module names need no evaluation.
Parentheses around the operand, as in `(f).selector` or `(x.f).selector`,
change none of this.
`type(I).interfaceId` is the constant XOR of the selectors of the functions
the interface `I` declares itself, not those it inherits, nor its `fallback`
or `receive`; `I` must name an interface directly, not through a module, and
an abstract contract's `interfaceId` is rejected. `sha256(b)` and `ripemd160(b)` hash bytes
as the precompiles at addresses 2 and 3 do. The RIPEMD-160 call returns a
`bytes20` digest and leaves the padded return word in scratch memory and in
returndata. `blockhash(n)` is the hash of one of the 256 blocks before the
current one, or 0. `blobhash(i)` reads the transaction's versioned blob hash
at index `i`, or 0 if the index is out of range. `block.blobbasefee` reads
the blob base fee. `erc7201(s)` computes the ERC-7201 namespace slot as a
`uint256`. The compiler folds a literal argument without touching memory.

`c ? a : b` evaluates `c`, then only the operand it chooses, converted to the
type the compiler gives the whole expression, which must be a value type,
a memory, storage or calldata reference or a tuple of supported component
types. An operand in the result's own data location is the same reference,
not a copy; a storage operand of a memory result is copied to memory.

An internal function value names a function by its declaration: a private,
internal or public function, a library's internal function (`L.f`) or a
free function, resolved as a call of it would be, so a virtual function is
its most derived override. Its type keeps the declared mutability, and a
pure function converts implicitly to view and nonpayable function types, a
view one to nonpayable. A call through a value evaluates the callee
expression first and copies its value, then the arguments in order; the zero
value and any other unassigned word panic with 0x51 after the arguments.
Internal function values can be parameters, returns, state variables, struct
fields, array elements and mapping values. They support `delete`, `==` and
`!=`. Calling through the value checks the argument and result layouts.
Mapping keys exclude function types. ABI encodings exclude internal function
types.

External function values store an address followed by a four-byte selector.
`c.f` and `this.f` construct values. The `.address` and `.selector` members
read their components, and inline assembly can also assign either component
on a local function value. Non-canonical assembly writes fail closed.
Indirect calls capture both components before evaluating the options and
arguments, using the same external call as a direct member call. The
function type controls payability and whether the call is static. The ABI
encodes the value as `bytes24`, including when a getter returns it or an
event indexes it. Encoding a function value can use a signature with
fixed-point arrays because only the address and selector enter the payload.
Calling through the value checks the argument and result layouts.
`try` takes an external call, through a member or a function value, or a
creation.

`abi.encode`, `abi.encodePacked`, `abi.encodeWithSelector` and
`abi.encodeWithSignature` give a new memory `bytes`, allocated as the
compiler allocates it. Their arguments are evaluated in order and may be
scalars, byte sequences in any location, which are encoded where they are,
and string and hex literals; `abi.encode` also takes integer literals, encoded as
their smallest type, which has the encoding of `int256` or `uint256`.
`abi.encode` gives the standard ABI encoding of the arguments, after the four
bytes of a `bytes4` selector for `encodeWithSelector`, or of the Keccak-256
hash of the signature for `encodeWithSignature`; `abi.encodePacked`
gives each scalar in its own width, a `bytesN` as its N bytes, a byte
sequence as its contents, and an array of scalars, or of fixed-length arrays
of them, as each scalar in a full word, with no length. Unpacked encoding
also accepts arrays and structs of any nesting in memory, calldata or storage,
retaining the reference until all arguments have been evaluated.
A selector converts implicitly to `bytes4`, as a hex literal such as
`0xa9059cbb` does. A literal signature's hash is a constant. Any other
signature string is hashed after the arguments are evaluated, as the compiler
does: a calldata or storage one is first copied to memory at the free memory
pointer, and the pointer is set back afterwards, so the encoding is allocated
where the copy was. A selector that does not convert, a signature that is not
a string, and packed structs and arrays of structs or of dynamic arrays (which
the compiler rejects too) are rejected.

`abi.encodeCall(f, (a, b))` gives `f`'s selector followed by the standard ABI
encoding of the arguments, each converted to its parameter's type as an
internal call's argument is; a single argument may stand without parentheses.
A declared function or public getter supplies the selector from its
declaration. Its receiver is evaluated as for `x.f.selector`, so a computed
receiver can have effects and a constant's checked initializer can panic.
For a getter, the compiler's member type supplies the parameter types,
including mapping keys and array indices. An external function value is
evaluated to read its selector and supplies the parameter types from its
function type. In each case the receiver or function value is evaluated before
the encoding arguments. Parameters use the same ABI types as unpacked
encoding, including nested arrays and structs.

`abi.decode(data, (T1, ..., Tk))` decodes memory and calldata `bytes`,
including slices, in place. It copies storage bytes to memory and materializes
byte literals in memory before decoding. It handles ABI scalars, enums, byte
sequences, arrays and structs, including nested types. Decoded arrays, structs
and byte sequences are allocated in the compiler's order. Running out of
memory panics with 0x41. The result keeps the compiler's annotated types.
A plain `address` target decodes as `address payable`, while a user-defined
value type backed by nonpayable `address` keeps that underlying type.
Data shorter than the encoding, or a word outside its type, reverts with no
data. Trailing data is ignored. The empty result list `()` still evaluates and
converts the input and checks its length. It reads no payload and allocates no
result values.

A type in parentheses, `(T)` or `((T))`, is the type it encloses, here and
wherever a type is written as an expression: `type((T))`, conversions
`(T)(x)`, struct constructors `(S)(a, b)` and `(U).wrap(x)`.

`a.call(data)`, `a.staticcall(data)` and `a.delegatecall(data)`, with `a`
an address and `data` a memory or calldata `bytes` or a bytes literal,
evaluate `a`, then their call options `{value: v, gas: g}` in the order
written, then `data`, and call `a` with the bytes of `data` as its input,
giving the success flag and the return data. The data is passed where it is: a
literal or calldata is not copied into allocated memory. `call` sends `v` (0
without the option): a caller that cannot pay it fails the call without
running it. Sending value from a static frame aborts the caller's frame
with `AbortCompletion`.
`staticcall` makes a static call. `delegatecall` runs
`a`'s code as this contract, on its own storage and balance, with this call's
`msg.sender` and `msg.value`, and moves no value. The source does not track
gas: without a gas option the callee gets the same fixed budget a high-level
call gives it (`external_call_gas`), where the compiled code forwards all but
a 64th of what is left; with one, it gets `g` capped at that budget. A failed
call, the callee's revert included, gives `false` and leaves the caller's
state as it was; a call to an address without code succeeds with no data.
Return data is copied into a new memory `bytes`, allocated as the compiler
allocates it, and no return data gives the shared empty `bytes`, allocating
nothing. Data in storage is rejected.

`bytes.concat(...)` uses packed encoding of its byte sequences, fixed-size bytes
and literals. `string.concat(...)` concatenates strings and string literals.
Both allocate a fresh memory object, with the corresponding `bytes` or `string`
type, including the zero-argument and single-argument forms.

`address.code.length` reads the account's code size directly, including zero for
an account without code. The receiver is evaluated once and no memory bytes
object is allocated. Standalone `address.code` remains unsupported.
`address.balance` reads the account's current balance from the source world,
after evaluating its receiver once. Payable and nonpayable addresses use the
same lookup. `bytesN.length` evaluates its receiver and gives N as a `uint8`.
`address payable.transfer(value)` and `address payable.send(value)` evaluate
the receiver before the amount and run an empty-data value call with exactly
the 2300 gas stipend. Either records the callee's return bytes in the frame's
return-data buffer without allocating memory; subsequent assembly can read
that buffer. A failed transfer forwards the callee's revert bytes. A failed
send gives `false` and execution goes on; success gives `true`. A failed call
or enclosing revert rolls back the value moved.

External calls admit `try ... returns (...) { ... }`
with `catch Error(string memory reason)`, `catch Panic(uint256 code)`, and a
generic `catch (bytes memory data)` or parameterless `catch`. Typed handlers run
before the generic handler regardless of their source order. A matching selector
with short or malformed data falls through to the generic handler, or bubbles
the original revert data when there is none. The pinned decoder accepts
noncanonical offsets, missing string padding and trailing data. Panic decoding
allocates no memory; Error decoding materializes its string at the encoded
offset, and generic bytes are copied only when that handler is selected. Empty
generic bytes use the default empty reference, and a parameterless catch does
not allocate. Raw failure data has the internal core type `RevertDataType` and
cannot be used as a source value without materialization.

Only failure of the external call selects a catch body; argument evaluation,
missing-code checks, return decoding and the success/catch bodies keep their
ordinary failure behavior. Returns are decoded as a high-level call's are,
arrays and structs included. `try new C(...)` catches only a failed
creation, which yields no address: the success clause binds the new contract,
and the catch clauses read the creation's return data as a call's.

The elaborator still rejects a call, creation or `try` outside the shapes
above with `unsupported external call`, `unsupported contract creation` or
`unsupported try statement`. Of what the pinned compiler accepts, only
fixed-point parameters and results reach these rejections: those of an
external function, and a getter's fixed-point result or key (a getter's
parameters are its mapping keys and array indices). The compiler analyzes
such a call in a function its code generator omits, but cannot encode
fixed-point values in code it emits, so the call stays rejected.
A getter with a fixed-point result or key has no operand signature. Its call
reports `call with this argument count` alongside `unsupported external call`.
Every other check follows from the compiler's own:

- Call options. The importer reads `salt` only on `new`, and passes no
  options to a library call; solc rejects `gas` on `new`, `value` on a
  callee or constructor that is not payable, and options on internal and
  library calls. The importer takes a creation's mutability from the
  contract's own constructor, nonpayable without one, as solc's
  `FunctionType::newExpressionType` does.
- Parameter and result types. Only a public or external library function
  may take or return a storage reference, so only a library call carries
  one, as a slot word. solc gives every other parameter and result of an
  external function or getter an ABI type (`interfaceType`): no internal
  function types, mappings or recursive memory structs. A contract `new`
  can create has a constructor without calldata, storage or internal
  function parameters. A getter returns the
  members solc's getter returns, and solc rejects one with none left.
- Creation type. solc types `new C` as contract `C`, which normalizes to a
  nonpayable address, the type `create_contract` requires.
- Arity and argument order come from solc's checked call, with the bound
  receiver as the first argument of an attached library function.
- `try`. The importer builds a `try` only on an external call, a library
  call, a call through an external function value, or a creation, as solc
  requires. Each of these elaborates only through the shared external call
  or `create_contract`, whose last statement defines the atom the call
  returns with an external call or creation operation, the form `try`
  catches; and the call's value has a type or tuple of types, so its
  result types are defined. solc requires the success clause's types to
  equal the callee's results, with calldata results turned into memory,
  as the importer's call types and a getter's memory results are. solc
  scopes the clause's parameters to the success clause and requires them
  in memory or as value types, which have a declared type; and the
  clause's body is a block, never a declaration.

The `caught_call_shapes` differential suite covers these forms: library
calls with storage parameters and results, direct, attached and named,
inside and outside `try`; getters of nested mappings and struct arrays
under `try`; `try new` with value and named arguments of user-defined value
type, enum, address, external function, struct and array types; call
options with named arguments; and success clauses binding contract, enum,
user-defined value type, external function and calldata results.

Internal and private library functions, their modifiers, and library
constants come with the contracts that use them, also through each other,
from the functions calls can reach (an overridden function counts only when
a `super` or explicit base call may run it): `L.f(args)` is an internal call of `f`,
`x.f(args)`, with `f` attached to the type of `x` by `using L for T`, is one
with `x` as the first argument, evaluated before the others, and `L.c` names
the constant `c`. Library functions see no state variables. `using`
directives naming a library are accepted, in a contract or at file level,
since the compiler resolves which function a call names. Every internal or
library argument uses assignment's type and location conversion: memory
references alias, storage parameters retain storage pointers, and storage or
calldata objects passed to memory parameters copy through `CopyToMemoryOperation`
and `materialize_value`, including byte sequences. Variable initialization,
assignment and returns use the same conversion; `CopyContentsStmt` writes
storage contents. A bound receiver is argument 0, evaluated and converted before
the other arguments; ordinary calls evaluate all arguments before converting
them. This matters when later arguments mutate the copied object or rebind the
receiver variable. A calldata struct's fields are read in place, each
scalar validated as it is read and a dynamic field reached through its
offset, and copying it to memory decodes it as an ABI argument. Public and
external library functions use `DELEGATECALL` to the supplied library address,
also used by `address(L)` and fixture deployment. Storage reference arguments
are encoded as offset-zero slot words; other arguments and results use the
shared ABI codec. Bound calls convert their receiver before evaluating the
remaining arguments. A storage-reference return also crosses as its slot word:
the caller reads it as the reference at that slot, offset zero, in its own
storage, where the library ran. A library call may be caught by `try`, as an
external call is; the success clause can't bind a storage return, which the
compiler requires to be in memory there. Referenced library events
are imported with the contracts that emit them. Function-list
`using` directives are accepted: attached free and library functions use the
same internal-call path. The default Yul importer rejects calls to `linkersymbol`
without a library address.

A named target may be a library. Creation rejects value, but its runtime
entry wrappers do not check call value. Pure and view entries, including
constant getters, can run at the library's own address. The other entries
revert there and run only when the executing account differs from the code
account. For library entry, the code account is the address recorded by that
library's creation, not an account holding a copy of the deployed bytes.
Library entry decodes storage reference parameters as slot words in the
executing account's storage and encodes storage reference results as slot
words.

User-defined value types declared at file, contract or library scope are
imported as their elementary underlying types, including nested mapping,
array and struct-field types and storage-layout annotations. `T.wrap` and
`T.unwrap` are scalar conversions, checked against the referenced declaration.
ABI signatures, event topics and error selectors use the compiler's underlying
types. Constants and reachable free functions accompany their callers; a
resolved user-defined operator is an internal call of its pure free function,
with operands evaluated left to right. Its checked arithmetic context belongs
to the callee.

Named arguments, `f({b: y, a: x})`, are implemented for internal, bound
library, `super` and external calls, `emit` and `revert` with a custom error.
As the compiler does, the arguments are evaluated in the call's order, then
passed in the parameters' order, each converted to its parameter's type; a
bound call's receiver comes first, as without names. The importer records,
for each parameter of the declaration the compiler resolved, the position of
its argument, and the checker requires a permutation of the argument
positions. Names on type conversions, `new`, `keccak256`, other builtins and
struct constructors are rejected.

Memory arrays of elementary leaves or byte sequences, nested to any depth, are
implemented: locals, parameters and returns, `new T[](n)`, `new bytes(n)` and
`new string(n)`, indexing, `.length`, and ABI decoding and encoding, with the
pinned compiler's layout (a length word before dynamic arrays' elements, none
for static ones) and checks: panic `0x41` for a length >= `2^64` or an
allocation past the memory limit, `0x32` for an index out of range, and the
decoder's order of revert and panic checks. A dynamic memory array's default
value is the shared empty array; a static one is allocated zeroed, with its
static rows allocated eagerly. In a function with modifiers, the outermost
procedure allocates a static memory array or memory struct return once and
passes the incoming return values to each placeholder, as the compiler's IR
does: every run of the body (`_; _;`) shares that object, while a scalar
return restarts from its incoming value.

Calldata arrays of the same element types, fixed-size dimensions of dynamic
elements included (`string[2]`, `uint256[][2]`, `string[2][]`), are
implemented as references into the frame's calldata: parameters, `T[] calldata` locals, indexing, `.length`,
copies to memory and storage, and ABI encoding as return values and external call
arguments. Static arrays are read in place; dynamic elements, and fixed-size
arrays of them, which have no length word, are reached
through their offsets with the pinned compiler's checks, which revert, and an
index out of range panics with `0x32`. Elementary elements are validated when
read, so a dirty element reverts when it is indexed, copied or re-encoded.

Storage arrays of the same element types are values too: they copy to memory
(reading every element, panic `0x41` past the allocation limit), are assigned
from memory, calldata or another storage array, and are ABI-encoded in place as
return values and external call arguments. An assignment walks the source as
the compiled copy does, whether it is in memory, calldata or storage: it
resizes the destination (clearing a shrunk tail, nested data included, with
the compiler's slot-count arithmetic, which wraps for packed elements and
panics with `0x11` on overflow for multi-slot ones), then reads each element as it writes
it, against storage as the earlier writes left it. A storage source of scalar
elements is read a slot at a time, the next slot as soon as the last element
of the one before is taken, and each destination slot is built from zero and
stored whole. So a source that overlaps its destination (two arrays that
alias through a forged length) reads what the copy already wrote, the slot
hashes the copy leaves in the scratch word are what a later element at that
address reads, and a corrupt destination header panics before a later
malformed calldata element is reached. Elements are converted as the
compiler's implicit conversions allow (`uint8[]` to `uint16[]`, `bytes8` to
`bytes10`, static to dynamic, a static array into a longer static one, whose
remaining elements are cleared); a self-assignment returns at once, as the
compiler's copy does. `T storage` locals of arrays are still
rejected.

Struct declarations may be file-level or contract members. User-defined type
names and field accesses retain declaration IDs; field ownership and expression
types are checked against the declared struct. Struct fields use solc's storage
pointer identifiers where state variables use storage reference identifiers.
The importer preserves that distinction and ignores only the display name
inside a struct type identifier, retaining its declaration ID and location.
`storageLayout.types` supplies each used struct's ordered members, relative
slots/offsets and size. Member IDs/types must match the declaration. The
exported size is a byte count modulo 2^256 and may wrap to zero. Core layout
checks use a positive whole-slot stride and reject fields outside the
struct's stride, scalar fields crossing a slot boundary, unaligned aggregates,
and cyclic inline containment. When solc omits a struct layout (for example, a
type used only through a storage pointer), elaboration computes it from the declared member types using
Solidity's [storage packing rules](https://docs.soliditylang.org/en/v0.8.37/internals/layout_in_storage.html).
It packs scalar members into slots and aligns structs, arrays, mappings and
byte sequences to whole slots. Nested struct sizes are resolved in bounded
rounds over all declarations, independently of declaration order. A struct
whose members cannot be laid out is omitted. For a supplied layout, elaboration
keeps the supplied field positions. It takes the full stride from the
independently packed layout when the fields match and 32 times that stride
equals the supplied byte count modulo 2^256. Otherwise it uses the supplied
byte count divided by 32 and applies the core layout checks. The differential
corpus compares the packed and elaborated layouts. Where the stride comes from
packing, the comparison checks the compiler's size only modulo 2^256. Byte
disjointness of supplied layouts remains trusted compiler work.

The core program owns semantic struct declarations independently of keyed
storage layouts, including unused structs with no runtime layout. Its environment
is derived from both. Member navigation extends an already captured base, and
array strides use each struct's whole-slot size. Raw elaboration preserves
these declarations; the complete core checker rejects missing or inconsistent
runtime layouts as invalid generated core at the checked preparation boundary.

The importer validates `transientStorageLayout` alongside `storageLayout`,
preserving each table's order while interleaving their entries by declaration.

## Normalized AST

`syntax/solidityImportScript.sml` defines the second layer, and
`syntax/solidityImportLib.sml` imports it from an exporter artifact, failing
closed: an unknown node type, a missing required field or a construct outside
the admitted subset below is an import error (for a function body, the
function is kept unsupported; see Partial admission). The importer decodes
the compiler's string-valued kinds once, into datatypes: function kinds
(`function` and reachable `freeFunction` both become `FunctionKind`, plus
`receive`, `fallback` and `constructor`), visibilities, state mutabilities, address payability,
data locations, literal kinds and the
unary, binary and assignment operators. It also holds the one table of the
compiler's built-in declaration ids (`abi`, `msg`, `block`, `tx`, `this`,
`keccak256`, `ecrecover`, `addmod`, `mulmod`, `require`, `assert`, `revert`).
Transient state declarations carry a separate flag; `transient` on a local,
parameter or return declaration is rejected.
`tests/solidityImportTestScript.sml` holds the positive fixtures and negative
fixtures derived from them.

`valid_src_unit` checks what holds for the unit as a whole:

- each contract's node ids, with the unit's, are distinct, and the unit is
  among its compilation's source units;
- the contract's bases are distinct and start with the contract itself;
  contracts are scoped by the unit, functions by a base of their contract,
  structs by a base or a source unit of the compilation;
- function headers: parameters and returns of normalized types scoped by the
  function; library functions are
  internal or private `function`s scoped by a library distinct from the
  bases; modifier parameters likewise;
- every state variable has a normalized type and a type identifier agreeing
  with it; the storage layout lists the state variables in linearization
  order, bases first, each with its own type identifier;
- constants are of elementary value types or byte sequences, declared by a
  base or a library; event parameters are scoped by their event;
- initializers name state variables or immutables, base-constructor
  arguments name a constructor, and getters name a state variable, an
  immutable or a constant.

## Elaboration

`elaborate_unit` in `semantics/solidityElaborateScript.sml` elaborates a valid
unit to `core_program`. The [architecture
notes](implementation-blueprint.md#elaborator-theories) say which theory holds
which rules, and [Evaluation order](#evaluation-order) states the schedules
they emit.
`tests/solidityElaborateTestScript.sml` checks the elaborated fixture with
`wf_core_program` and runs it in the evaluator. The differential corpus runs
the same inputs, and a wider corpus of sources, through the deployed bytecode
in Verifereum and requires equal ABI-encoded outcomes; see
[differential-testing.md](differential-testing.md).

Admitted: one contract, flattened along its bases, with

- functions over elementary value types, persistent/transient value-type state
  variables and immutables, storage structs, value-type or bytes/string-key mappings and fixed or dynamic
  storage arrays; member and indexed scalar reads and updates, array lengths,
  push and pop through the element's storage layout and assignment rules;
  bytes and string literals and memory, calldata or storage
  values, which keep their locations (memory assignments alias,
  calldata-to-memory assignments copy);
- locals, including tuple declarations with holes; simple and compound
  assignment to locals and state variables, tuple assignment, `++` and `--`;
- literals, explicit elementary conversions and
  `bytesN(b)` of dynamic bytes in memory, calldata or storage,
  `type(T).max` and `.min` of integer and enum types, unary, binary, comparison and
  short-circuit operators, conditional expressions over value types,
  references and tuples; an operation over rational constants that the
  compiler types as an integer is that integer, as the compiler folds it,
  fractional intermediates included;
- `if`, `while`, `do`-`while`, `for`, `break`, `continue`, `return`,
  unchecked blocks, inline assembly over value-type locals, state-variable
  slots, storage pointer slots and offsets, calldata offsets and lengths,
  value-type constants and memory `bytes`, `string` and value-type array
  locals, with
  `call`, `staticcall` and their return data;
- internal calls with single or multiple returns, library calls (`L.f(args)`
  and `x.f(args)` through a using directive) and library constants (`L.c`),
  `super` and explicit base calls, external calls of contract types with
  `value` and `gas` options; low-level `call`, `staticcall` and `delegatecall`
  of addresses. Raw HOL inputs use `SrcBaseCall` and `SrcStaticFunction` directly
  with the resolved declaration id for a static call or function value;
- `require`, `assert` and `revert` with boolean conditions and computed string
  messages; reads of `msg`, `tx` and `block` members and `address(this)`;
  emits of events with scalar, byte-sequence and array parameters (including
  indexed arrays), and reverts with custom errors with elementary, enum, string or bytes
  parameters; unsupported event parameter types reject the emitting function,
  leaving unrelated functions available; `keccak256`, `abi.encode*`, selectors;
- constants, state-variable initializers, constructors and base-constructor
  arguments (inheritance specifiers or constructor modifiers), which form one
  creation procedure.

The selected contract's constructor decodes its parameters from the creation
input using the ABI. Base constructors take internal bindings. The pinned
compiler's via-IR creation decoder copies constructor arguments into memory
and cannot decode fixed-point leaves. A base constructor can still take a
fixed-point scalar from an internal binding.

Event arrays use their existing memory, calldata or storage references until
serialization, so later argument side effects are visible in the log. Data
uses standard ABI encoding. Indexed arrays hash concatenated element encodings
without array lengths or offsets; byte and string elements occupy padded words.
Storage byte/string padding is preserved as the pinned compiler copies it.

A contract or interface type is read as address, its value at run time,
stored and ABI encoded as one: in type names, type identifiers and storage
layouts, and as the target of a conversion `I(a)`. `this` is the contract's
own address.

Elaboration also checks each function body against the compiler's
annotations, at the node whose type it computes:

- every identifier resolves, within its lexical scope, to a variable whose
  type agrees with its annotation, or, as the callee of a call, to the most
  derived override of the function it names (`call_table`) or an internal
  library function; a pure function reads no state variable;
- calls have matching arity, ordered arguments and are annotated with the
  callee's return types; conversions are annotated with their target type,
  environment reads with their member's type; emits and reverts with an
  error carry as many arguments as the event or error has parameters;
- declaration statements are statements of a block or a `for` initializer,
  list exactly their declarations' ids, and are scoped by that block or
  `for`; returns name the enclosing function's return
  list; `break` and `continue` occur in loop bodies; conditions are boolean.
  Modifier arguments see the function's parameters and return
  variables; an argument may write either,
  and as in the compiler's modifier frame the placeholder passes on what it
  wrote, while the modifier returns the values from before its arguments if
  the placeholder never runs;
- a fallback takes no parameters and returns nothing, or takes `bytes calldata`
  and returns `bytes memory`, as the core's does;
- `delete` captures its destination once. Scalars and storage objects use
  `ResetTargetStmt`. Scalar resets preserve neighboring packed storage, and
  storage objects clear their contents while preserving mapping members. A
  memory aggregate is not reset: `delete` evaluates the destination's path,
  creates the default value with `DefaultMemoryOperation`, then captures the
  destination and writes the new reference to it. The capture checks the bounds
  of the final element only. `delete a[i][j]` therefore checks the bounds of
  `a[i]` before it creates the default, and those of the element at `j` after.
  Aliases to the previous object stay intact. The core checker rejects
  `ResetTargetStmt` at every located type. Deletion of calldata, of a local
  storage pointer or of a mapping itself is rejected;
- plain assignment to a reference-valued memory element re-reads the element
  after the write to produce the assignment expression's result;
- scalar results match their type annotations. Tuple expressions check
  their constituent expressions, and parentheses around a tuple check
  the `t_tuple$` prefix. A conditional reads the common tuple type
  recursively and checks each leaf, including its type and location for
  storage references such as mappings;
- for a parenthesized expression returning a storage pointer other than a
  byte sequence, the annotation can name either the pointer type or the
  type it points to. For other non-scalar, non-tuple results, including
  memory references and rational literals, the annotation must decode.

Left to the compiler: supplied storage layout calculation, that view functions
write no state variable, and the override metadata (which declarations each
function overrides, and that functions come most derived first).

### Evaluation order

Solidity leaves the order of many evaluations open. Elaboration fixes the
order the pinned compiler's via-IR code generator uses, so the order is
explicit in the core's statement lists. The [order
witnesses](differential-testing.md#order-witnesses) compare it with compiled
bytecode.

Evaluating an operand and converting it to the type its consumer needs are
separate steps. A conversion can copy an object into memory, so its position
is observable. An operand that is only a local variable is copied when a later
operand contains an assignment, `++`, `--` or `delete`, so changing the
variable does not change the operand. Copying a reference keeps the object it
names, so later writes to that object stay visible.

Operators:

- A binary operator evaluates its left operand, then its right, converts both
  and applies the operation.
- `&&` and `||` evaluate the left operand, and the right one only inside the
  branch that needs it.
- A conditional evaluates its condition, then only the selected arm. That
  arm's conversions and writes stay inside its branch.
- An index evaluates its base, then the index, converts the index and accesses
  the element. A slice evaluates its base, then its bounds in source order.

Assignments:

- A plain assignment evaluates the right-hand side, then the operands of the
  left-hand side, converts the value and writes it.
- A compound assignment evaluates the right-hand side and then the left-hand
  side's operands. It converts the right-hand value before it reads the
  target, then applies the operation and writes.
- `++` and `--` evaluate the target's operands, read it once and write the new
  value. The postfix forms return the value read.
- A tuple assignment evaluates the right-hand side and copies its values,
  then captures the targets left to right. It converts and writes the
  components right to left. A memory element target is captured as its array
  and index, so its bounds check happens at its write, after all targets are
  captured. A hole discards its value.
- `a.push(x)` evaluates the array, then `x`, grows the array, then converts
  `x` and writes the new element.

Calls and other operand lists:

- Arguments are evaluated in source order, named arguments included. After the
  last one they are converted in parameter order. Events, custom errors and
  ordinary calls share this rule.
- The receiver of a function attached with `using` is converted before the
  arguments are evaluated. When the attached function is called in a linked
  library, the library's address is converted first, then the receiver.
- An external call evaluates its target, its options in source order, then its
  arguments. Calling a function value captures the value first: the dispatch
  id of an internal function, or the address and selector of an external one.
- `new C` evaluates its options, then its arguments. `transfer` and `send`
  evaluate the recipient, then the amount.
- `require` evaluates its condition and then its message or error arguments,
  even when the condition holds.

Allocation:

- A struct constructor evaluates all arguments in source order, allocates the
  struct, then converts and writes the fields in declaration order.
- An inline array is allocated first. Each element is evaluated, converted and
  written before the next is evaluated.
- `new T[](n)` evaluates `n` before allocating.

Declarations, returns and modifiers:

- A declaration evaluates its initializer, then converts and defines its
  variables left to right. A `return` evaluates all its values before it
  converts them.
- Modifier arguments are converted and bound one at a time, each before the
  next is evaluated.

Creation evaluates every base constructor's arguments before any initializer
runs. Contracts supply those arguments in linearization order, most derived
first. Each argument is converted before the next is evaluated, and the
constructor's parameters are defined after its whole list. Then each contract,
from the most base to the most derived, runs its state variable initializers
in declaration order and its constructor body.

### Loops

The core has one loop statement, `WhileStmt prelude condition body`. Every
iteration runs the prelude, tests the condition and runs the body. Both the
end of the body and `continue` start the next iteration at the prelude, and
`break` leaves the loop. Code that must run between iterations therefore goes
in the prelude:

- `while`: the prelude evaluates the condition.
- `for`: the initializer runs once before the loop and a fresh flag marks the
  first iteration. The prelude runs the update expression unless the flag is
  set, clears the flag, then evaluates the condition. An omitted condition is
  true.
- `do`-`while`: a flag marks the first iteration and a second variable, first
  true, holds the condition's value. Unless the flag is set, the prelude
  evaluates the condition into that variable. It then clears the flag, and the
  loop tests the variable. The first iteration therefore enters the body
  without evaluating the condition.

`continue` thus reaches the update of a `for` loop and the condition of all
three loops.

## Import boundaries

The importer refuses these forms on purpose; [import coverage](import-coverage.md)
classifies their refusals as boundaries.

### Fixed-point values

solc type-checks fixed-point values but generates little code for them. The
importer reads fixed-point types and refuses two forms, which solc compiles
only in functions it leaves out of its code (elsewhere its code generation
fails), leaving the function unsupported:

- `wrap` and `unwrap` of a user-defined value type whose underlying type is
  fixed-point, which the source AST would show as an identity conversion;
- the shifts `>>>` and `>>>=`, which solc admits only on fixed-point operands
  (`testdata/frontend/fixed_point_shifts.sol`).

The elaborator refuses conversions, arithmetic and stores of fixed-point
values. Memory and calldata bindings cannot contain a fixed-point leaf.
This rejects local declarations, parameters and results, modifier parameters,
new arrays and attached receivers at their layout checks. Calls through an
external function value require ABI-representable parameters and results, so
a fixed-point leaf there gives `unsupported external function value call`.
Storage copies through assignment, tuple assignment or `push(value)` require
a memory representation of the destination's object type. A fixed-point leaf
gives `storage copy of this type`. Checked preparation exercises these
refusals in `testdata/frontend/binding_layout_limits.sol`.

### Unlinked libraries

Checked artifacts retain the compiler's unlinked images and their named
20-byte relocation sites. The importer uses the exact source-unit name and
library name as the identity. Preparation uses the supplied address for source
references, library call targets and the image bytes observed by
`type(C).creationCode`, `type(C).runtimeCode` and `new C`.

Call `solidityPrepareLib.prepare_contract_template` with a checked artifact
and a selected source and contract. `link_keys` lists the keys used by that
template. `specialize` accepts typed 160-bit words and returns the program,
the specialization equation and its well-formedness theorem. For concrete
assignments, `prepare_bound` also provides the computation-ready definitions
used by the replay harness. The old preparation entry points still apply to
programs with no link keys.

Legacy images must consist of hexadecimal bytes, and the analyzed declaration
closure of the requested image must rule out a link. The old request can
record library assignments for unrelated contracts in the same compilation.
Preparation does not use those numbers as bindings.
A legacy image whose closure may contain links requires regeneration through
the unlinked exporter. This includes closures where `msize()` can preserve
otherwise unused library references in the compiler output. The ordinary Yul
entry points reject `linkersymbol`
without a resolver.

For linked Yul, `yulImportLib.import_runtime_with`, `import_creation_with`
and `import_code_with` take a resolver. It receives the exact bytes of the
string argument, usually a fully qualified `file:library` name. Return
`SOME` of a HOL 160-bit word to import a zero-extended numeric literal.
`NONE` rejects the call. The caller must establish the address against
the linked code. Lexically bound functions still resolve first.

A bare library name in inline assembly passes Solidity's type checker.
The pinned via-IR generator rejects it in code it tries to emit (error
1834). The importer rejects the bare name in the AST of an omitted
function (`testdata/frontend/assembly_library_reference.sol`).

### Contract selection

A unit is imported for a contract with bytecode: selecting an abstract
contract, or a name the source does not define, is refused. Unselected
preparation excludes interfaces and libraries. It refuses a unit with no
eligible target with `no contract` (`testdata/frontend/interface_only.sol`).
A selected abstract contract can also hold what solc compiles only because it
generates no code for it, a bodyless modifier (`modifier without a body`) or
a fixed-point getter (`getter type`), which are refused with it
(`testdata/frontend/abstract_selection.sol`); the bodyless modifier's
placeholder body takes the modifier's id (`duplicate node ids`). Reading a
contract's deployed bytecode or its Yul likewise refuses a contract the
artifact has no output for, or an artifact without the IR the Yul reader
takes (`tools/export_solc_yul.py` asks for it, `tools/export_solc_artifacts.py`
does not).

### Single-unit import

`import_source_unit` takes one source unit's compiler outputs, so it has
the code of that unit's contracts only: `new C` or `type(C).creationCode`
for a contract another unit defines is refused (`no creation bytecode`).
An artifact import (`import_contract_artifact_unit_blockers`), which
preparation uses, takes every unit's outputs.

## Partial admission

A contract is admitted per function. When a function's body or the body of
one of its modifiers falls outside the subset, import keeps the function with
its header and the reason (`fn_unsupported`) rather than rejecting the unit;
elaboration rejects a fallback of any other signature (not none, and not
`bytes calldata` returning `bytes memory`) the same way, with the reason
`fallback with parameters or returns`. Import goes on past what it cannot represent,
leaving a placeholder (`SrcUnsupportedTypeName`, `SrcUnsupportedExpr`,
`SrcUnsupportedStmt`) with the children it could import, so the reason has a
line for every unsupported node, each naming it. `solidityPrepareLib` then marks, until nothing changes,
every function that fails to elaborate, also by calling an unsupported one (by
an ordinary, `super` or explicit base call). Calls and function values of
a refused declaration report that declaration's blockers. The elaborator builds no
procedure for them and lists their ids in `core_program.unsupported_procedures`,
so their selectors, and receive, fallback or the constructor when unsupported,
still dispatch to them and an external call of one is invalid
(`call_contract_unsupported`), never a return or the fallback; it still
reverts first, as a supported one would, when it is sent value it does not
accept. An unsupported function never runs, so its `super` and base calls reach nothing:
a base function only they reach is neither checked nor elaborated. A constant
whose value does not elaborate, also by reading such a constant, has no
procedure either. Its getter and references to it report the original blockers,
including through dependent constant initializers. A modifier
whose body fails import keeps its header and its body with placeholders. The prepared unit
lists each function calls can reach, with its reason if unsupported.

What storage layout or dispatch depends on still rejects the whole unit
(`import_source_unit_blockers` gives the unit's blockers alongside the unit,
and `unit_rejections` lists the source checks it fails):
function headers (declaring base, kind, mutability, parameter and result
types, including the requirement that functions imported from a non-target
library are not `external`),
modifier parameters and `virtual` modifiers, state variables, constant
declarations, bases
and their linearization, using directives, and a core program that fails
`wf_core_program`. A core program needs an entry procedure, so a unit whose
lowering has no procedure at all (no supported function, getter, library
function or constant procedure, and an unsupported constructor) is rejected
whole too and reports the constructor's blockers.

## Built-in failures

The pinned compiler represents `require`, `assert` and built-in `revert` as
ordinary calls with declaration references `-18`, `-3` and `-19`. Import maps
those references to `SrcBuiltinCall`; identifier spelling does not select a
built-in, so user declarations with those names remain internal calls.
Normalized checking admits `require(bool)`, `require(bool, string)`,
`require(bool, CustomError(...))`, `assert(bool)`, `revert()` and
`revert(string)`. String messages may be computed, or memory, calldata or
storage references. Literals are read from `hexValue` to preserve exact bytes,
including UTF-8 and NULs.

Elaboration evaluates the condition first, then every message or custom-error
argument in source order, including when `require` succeeds. Named custom-error
arguments are reordered to parameter order after evaluation. A successful
condition can therefore still propagate a panic or revert from an argument.
Only payload serialization and the built-in failure are conditional. This is
the pinned compiler's via-IR evaluation schedule.

A failed assertion emits `PanicCompletion 1`; bare require/revert emit empty
revert bytes. String messages use ABI `Error(string)` with selector `08c379a0`.
Custom errors use their four-byte selector followed by the ABI encoding of
their elementary, enum, `string` or `bytes` arguments. Both use runtime ABI
serialization, reading byte references directly from memory, calldata or
storage without allocating a copy. Later arguments can mutate those contents
before serialization. Storage header validation occurs only when serialized,
so a successful require does not inspect a corrupt storage message's header.
Existing internal-call propagation preserves the failure, and the source-frame
boundary rolls back earlier writes.

## Required validation

Before elaboration, a well-formed imported program should at least establish:

- uniqueness and kind-correct resolution of declaration IDs;
- valid source-unit and scope references;
- structurally normalized types and explicit data locations where required;
- consistency between type nodes, type descriptions, and referenced
  declarations;
- resolved ordinary calls and explicitly classified builtin operations;
- arity and argument-name consistency;
- valid assignment targets and declaration-assignment links;
- complete contract linearization and dispatch metadata when those features are
  admitted; and
- complete, declaration-consistent storage layout metadata for storage-using
  contracts.

Anything outside the admitted node and annotation vocabulary must produce an
import error, which rejects the unit or, inside a function's body or a
modifier, marks the function unsupported (see Partial admission), never a
partial semantic result.

## Open reconnaissance work

Before fixing a complete core AST, extend the corpus to cover control flow,
tuple holes, modifiers, external calls, creation,
try/catch, errors, fallback/receive, dynamic and memory/calldata arrays, bytes/string, and function
pointers. Transient value types and custom storage bases have differential fixtures.
The first HOL type
theory can begin from the normalized types already observed, provided unsupported
forms continue to fail closed.

## Calldata slices

`data[start:end]` produces a view into calldata, keeping its offset and length.
Bounds may be omitted; the defaults are zero and the input view's length.
Bounds outside the input view or in reverse order revert with empty data,
whereas indexing an empty view still produces the ordinary index panic.
Slices support `bytes`, `string` and dynamic calldata arrays with statically
encoded elements, including fixed-size arrays and structs. Slicing again adds
to the existing offset, using each element's ABI stride. The importer
normalizes solc's slice identifier suffix to the existing calldata-reference
type.

The elaborator still rejects any other slice with `unsupported calldata slice
type`, but no source the pinned compiler accepts reaches that rejection:

- solc's `TypeChecker::visit(IndexRangeAccess)` accepts only a dynamically
  sized calldata array or a slice of one, whose base type is not dynamically
  encoded, and annotates the result as a slice of that array type. The
  sliced expression's own elaboration checks its annotation, so it arrives as
  a calldata `bytes`, `string` or `T[]` reference, with `T` statically
  encoded.
- The slice's annotation is the base's array type with the
  `_calldata_ptr_slice` suffix, which the importer's type normalization maps
  to `_calldata_ptr`. A slice of a slice and a slice of a `bytes(s)`
  conversion have such annotations too, so the annotation check holds.
- `static_object_type` agrees with solc's `isDynamicallyEncoded` on calldata
  types: fixed-size arrays and structs are static when their components are,
  dynamic arrays, `bytes` and `string` are dynamic, and every other leaf is
  static. Its fuel, the number of declarations, bounds the nesting of static
  structs, because solc rejects a struct cycle that does not pass through a
  dynamic array (`DeclarationTypeChecker::visit(StructDefinition)`), and a
  path through one is dynamic anyway.
- The declarations `static_binding_ok` checks against hold every struct the
  slice can name. The importer keeps exactly the structs whose members all
  have a core type (`importable_structs`, using the same
  `field_variable_type` as `elab_type_declarations`), so an imported unit's
  declarations always elaborate. If a member fails to import or has no
  core type, the importer drops the struct and any structs that name it.
  Bindings of those types carry the original member blocker. A local binding
  invalidates its function, while a function or modifier header, a state
  variable or an immutable invalidates the unit. Calldata references also
  pass `memory_binding_ok` for their location, including references returned
  by calls.

The `calldata_slices` and `calldata_slice_elements` differential suites cover
these forms.

`bytesN(data)` reads the first N bytes of a dynamic `bytes` reference in
memory, calldata or storage, right-padding shorter inputs with zeros. It
returns a scalar and does not allocate memory. Slice length controls the
conversion, so bytes beyond the selected view never contribute to its value.
Storage conversions validate the length header and read at most N bytes;
they do not copy the complete array or impose a memory-allocation length cap.

## Tuple expressions and assignments

Tuple expressions retain their component tree during elaboration. A call
supplies the components of its core product whenever a consumer needs
them. The compiler omits the location from mapping identifiers, so a
mapping component of a call result or a function signature denotes a
storage reference. A conditional converts the selected arm's leaves to the
annotated common type after evaluating the arm. It uses the scalar join for
each leaf, including storage, memory and calldata references. Temporary
join references start as placeholders and are assigned before their first read.

Destructuring matches destinations and values level by level. A nested
destination tuple takes the components of its corresponding value. A
hole consumes the whole corresponding subtree, including any effects of
evaluating it. This lets a hole discard a fractional constant without
converting it. Declaration slots take the top-level components and
convert them left to right. A tuple assignment evaluates and snapshots
the entire right-hand side, captures destinations left to right, then
writes the leaves right to left, so repeated destinations keep the
leftmost value. Storage bounds checks happen while capturing targets.
Saved memory indices are checked at the write.

On the pinned compiler path, `TupleType::isImplicitlyConvertibleTo`
requires equal arity at each level with destinations, and skips the
type check at holes. `TypeChecker` rejects compound tuple assignment,
tuples as scalar operands, empty RHS components, declarations and
returns with the wrong component count, and miscounted call arguments.
Malformed inputs still fail at these guards. Binary operators supply two
targets and two operands, and a successful conversion produces exactly
two atoms.

## Implicit conversions and copies

Three functions decide implicit conversions, each for its own targets:
`assignment_value` for assignments into a storage reference, `convert_operand`
for ABI operands read in place, and `coerce` for every other conversion.
`copy_convertible` decides which objects copy between locations and
`implicitly_convertible` which scalars convert. Their rejections
(`type conversion between these types`, `string literal conversion`,
`storage copy between these types`) stay as fail-closed guards. On input from
the pinned compiler, only one family reaches them: fixed-point conversions.

- Each conversion's operand has already matched its own type annotation. Its
  target is the type the compiler converts it to at that node: a declared
  variable, parameter or return type, the destination's type, an operation's
  annotated common type, a conditional's annotated type, `uint256` for an
  index, a `new` length, a shift or exponent amount and a transfer value,
  `bool` for `&&`, `||` and `require`, `address payable` for `selfdestruct`,
  the attached function's first parameter, a getter's result type, or, for
  `abi.decode`, `bytes calldata` when the data already is and `bytes memory`
  otherwise. In each case the compiler requires the operand to be implicitly
  convertible to that target. The importer keeps
  locations only at the top of a type, lowers contract types to addresses,
  and maps a calldata slice's type to its array type.
- Into memory, a storage pointer or calldata, the compiler's
  `ArrayType::isImplicitlyConvertibleTo` requires the same base type, length
  and dynamic size, `StructType::isImplicitlyConvertibleTo` the same
  declaration, and both refuse memory or calldata into a storage pointer and
  anything into calldata from another location. Slices convert as their array
  type. So the operand's element type equals the target's, and a conversion
  that changes the location is a copy into memory from storage or calldata,
  which `copy_convertible` admits. Fixed point has no memory type, so a
  fixed-point memory target is rejected earlier, by the check on the
  declaration, parameter or operand that has it.
- Into a storage reference, the compiler converts arrays element by element
  (base types implicitly convertible, recursively; a dynamic target, or a fixed
  target at least as long), structs of the same declaration, and `bytes` or
  `string` into the same kind. That is `copy_convertible`'s rule. A storage
  reference is reached only through assignment, `push` and tuple assignment,
  which first check `copy_target_ok`, so its element types have a memory
  shape and are not fixed point.
- Between non-located types the compiler converts integers of the same sign
  to wider ones, `address payable` to `address`, `bytesN` to wider fixed
  bytes, contracts to their bases (lowered to the same or a less payable
  address), function types of the same kind and parameters to a weaker or
  equal mutability (payable to non-payable), and integers or fixed-point
  values to fixed-point types. `implicitly_convertible` has every one of
  these except the fixed-point targets.
- A string literal converts to `bytesN` with N at least its length, the same
  rule for explicit conversions, or to `bytes` or `string` outside calldata
  and storage pointers. The remaining byte-sequence target is a storage
  reference, which `assignment_value` and tuple assignment take before
  `coerce`.
- `convert_operand` reads ABI operands in place: arguments of external calls
  and contract creation, event and error arguments, `abi.encodeCall`, `sha256`
  and `ripemd160` operands, and byte-sequence mapping keys. Their located
  targets are memory types: the compiler calls an external function with its
  calldata parameters as memory (`FunctionType::asExternallyCallableFunction`)
  and gives mapping keys a memory location (`DeclarationTypeChecker`). As
  above, a memory target needs the same element type. The exception is a
  library function's storage parameter, a storage pointer, which needs the
  same type; `abi.encodeCall` refuses library functions. A call through an
  external function value keeps the value's parameter types, so a `calldata`
  parameter stays a calldata target, which accepts only a calldata operand of
  the same type (as above, nothing converts into calldata from another
  location). A literal operand follows the string literal rule above.

So the guards can be reached only by a conversion of a value to a fixed-point
type, such as `ufixed128x18 x = a` with `a` a `uint8`, or a comparison whose
common type is fixed point. The compiler accepts these only in functions its
code generation leaves out, since it does not generate code for fixed-point
values. `testdata/frontend/fixed_point_conversions.sol` has four such
functions (returns and locals converted from integers, a widening between
fixed-point types, a comparison with an integer), and the partial admission
test checks that each is refused with `type conversion between these types`. They stay rejected along with fixed-point arithmetic and stores.

The `copy_conversions` differential suite checks the nearest accepted
forms against the compiler. These include string literals in nested tuples,
pushes, elements, mapping keys and conditionals. They also include copies into
storage that widen elements, lengthen a fixed array, drop address payability
and upcast contracts, calldata slices copied into memory and storage, and
storage, calldata and literal operands of external calls, events and errors.
