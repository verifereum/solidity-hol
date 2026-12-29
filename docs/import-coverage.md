# Import coverage by solc AST node kind

This table says, for every node kind the pinned solc can put in its JSON AST
and every value of the kind-valued attributes the importer branches on,
whether the importer can still refuse a form of it that solc compiles. The
importer includes the Solidity and Yul readers and the `valid_src_unit` source
check.

Every place in those sources that builds a refusal, a site, is
[classified](#refusal-sites) by the top-level declaration holding it (its
owner) and its message:

- a **gap** is a form solc compiles that the importer still refuses, named in
  its basis;
- a **boundary** is a refusal the importer makes on purpose, for a form
  outside the semantics' scope or an artifact it does not take; it cites its
  [frontend boundary](frontend-boundary.md) section and a test that checks it;
- a **guard** checks something solc's output always satisfies; it cites a
  [producer invariant](#producer-invariants), and the check fails if it fires
  on the compiled semanticTests, a line counting against the messages
  [Shared reasons](#shared-reasons) says built it.

A site whose branches are a boundary and guards is `boundary+guard` and counts
as a boundary. A row's status follows from the sites of the reasons it quotes:

- **imported**: none of its reasons has a gap site. *Guards* counts the guard
  sites of its reasons. Notes identify nodes skipped during import.
- **partial**: a reason it quotes has a gap site.
- **out-of-scope**: no gap, and a boundary refuses the form.
- **rejected**: a gap refuses every form of it.

Reasons are quoted as the importer raises them, `…` standing for a part it
computes (a node kind, a name, a value). A reason may be quoted on more than
one row. This association is chosen by hand from the sites that raise it, and
a reason counts with all its sites in the row's language (the Yul reader's
for Yul node kinds and `YulLiteral.kind`, the others' for the rest), whatever
their owner. An attribute
value's row says whether the importer admits the value itself; the node
carrying it can still be rejected for another reason, listed on the node
kind's row. Reasons the elaborator and the core raise later
(`elaborate_unit`, the evaluator) are out of scope, as are the names of
built-in members (`msg.sender`, `abi.encode`) and of Yul builtins.

Yul node kinds are those of the Yul inside `InlineAssembly` and those of the
compiler's own IR objects (`irAst`, `irOptimizedAst`), which the Yul importer
reads; `YulObject`, `YulCode` and `YulData` occur only in the latter.

The node kinds and attribute values come from the solc sources at
`SOLIDITY_PIN` (the AST JSON exporter, the Yul JSON converter, `Token.h`,
`AST.h`, `ASTEnums.h` and, for the names the AST leaves as free strings,
the type checker), extracted into
[`testdata/solc-ast-kinds.json`](../testdata/solc-ast-kinds.json) by
`tools/solc_ast_kinds.py`. `tests/test_import_coverage.py` fails when a node
kind or value has no row, a row names none, a row's status or guard count
disagrees with its sites, a message the importer sources build is quoted
nowhere, a quote is not one of those messages, a site is unclassified or its
count is off, a gap names no form, a reason with a gap site is quoted on no row of its language,
a classification lacks its citation or witness, a guard fires on a line of
`docs/semantic-tests-coverage.json` (attributed as
[Shared reasons](#shared-reasons) says), that report is not a semanticTests census
of a checked profile, or the summary is stale.
After a repin, recheck the invariants and regenerate the list with

```sh
tools/solc_ast_kinds.py --solc /path/to/solidity
```

(a checkout of the solidity repository holding the `SOLIDITY_PIN` commit)
and update the rows the test reports.

## Summary

- Solidity node kinds: 58 imported, 0 partial, 0 out-of-scope, 0 rejected
- Yul node kinds: 19 imported, 0 partial, 0 out-of-scope, 0 rejected
- attribute values: 105 imported, 0 partial, 2 out-of-scope, 0 rejected
- importer reasons: 193
- refusal sites: 218
- gap sites: 0
- gap sites with reachability not shown: 0
- boundary sites: 16
- guard sites: 202

## Solidity node kinds

| Kind | Status | Importer reasons | Guards | Notes |
|---|---|---|---:|---|
| `ArrayTypeName` | imported | `array length is not a positive integer constant`, `nonpositive array length` | 2 | The [declaration checker][array-length] rejects zero and negative lengths. |
| `Assignment` | imported | `unsupported assignment operator …` | 0 | reclassified: its refusals are guards and boundaries |
| `BinaryOperation` | imported | `calls only functions declared in the compilation`, `unsupported binary operator …`, `an overloaded operator must name a pure free function` | 2 | reclassified: its refusals are guards and boundaries |
| `Block` | imported | | 0 | |
| `Break` | imported | | 0 | |
| `Conditional` | imported | | 0 | |
| `Continue` | imported | | 0 | |
| `ContractDefinition` | imported | `duplicate node ids`, `unsupported contract kind …`, `unsupported contract member`, `abstract contract has no bytecode`, `the linearization does not start with the contract itself`, `base contract … is not in the compilation`, `external library functions are called only through delegate calls`, `library variables are not supported`, `unsupported library member …`, `a getter can only override external functions`, `contract scope`, `linearization`, `duplicate bases`, `storage layout`, `immutable`, `initializer`, `duplicate getters`, `getter selector`, `getter type`, `base constructor parameters`, `library function kind`, `library function visibility`, `expected …`, `no deployed bytecode for …: …` | 21 | |
| `DoWhileStatement` | imported | | 0 | |
| `ElementaryTypeName` | imported | `unsupported address mutability …` | 2 | |
| `ElementaryTypeNameExpression` | imported | `unsupported expression …`, `expected …` | 2 | read as the callee of a conversion, the argument of `type(…)`, a type in `abi.decode`'s type list or a discarded expression |
| `EmitStatement` | imported | `unsupported event name` | 1 | reclassified: its refusals are guards and boundaries |
| `EnumDefinition` | imported | `enum size` | 1 | |
| `EnumValue` | imported | | 0 | |
| `ErrorDefinition` | imported | `unsupported external declaration` | 1 | reclassified: its refusals are guards and boundaries |
| `EventDefinition` | imported | `unsupported external declaration`, `event parameter`, `expected …` | 3 | reclassified: its refusals are guards and boundaries |
| `ExpressionStatement` | imported | | 0 | |
| `ForStatement` | imported | | 0 | |
| `FunctionCall` | imported | `try supports only external function calls`, `calls only functions declared in the compilation`, `reverts only with errors declared in the compilation`, `named arguments of a declaration outside the compilation`, `no argument named …`, `named arguments must name every parameter`, `named arguments are not supported here`, `try calls are not supported`, `blockhash takes one argument`, `blobhash takes one argument`, `ecrecover takes four arguments`, `keccak256 takes one argument`, `ripemd160 takes one argument`, `sha256 takes one argument`, `erc7201 takes one argument`, `transfer and send take one argument`, `addmod and mulmod take three arguments`, `selfdestruct takes one argument`, `gasleft takes no arguments`, `built-in … is not supported`, `unsupported built-in arguments`, `a conversion takes one argument`, `expected a type expression`, `unsupported call kind …`, `wrap/unwrap requires a user-defined value type`, `unsupported user-defined value type member`, `wrap/unwrap takes one argument`, `wrap/unwrap type annotation mismatch`, `wrap/unwrap of a fixed-point type`, `unsupported abi.…`, `abi.decode takes data and a list of types`, `abi.decode of this type is not supported`, `encodeCall takes a function and its arguments`, `abi.encodeCall of a function of this type`, `abi.encodeCall takes one argument per parameter`, `abi.encodeCall of an unnamed function`, `encodeCall of a function outside the compilation`, `unsupported encodeCall function`, `unsupported call options`, `… takes one argument`, `calls only declarations in the compilation`, `delegate call must name a public or external library function`, `external getter must name a public state variable`, `unsupported external declaration`, `unsupported state mutability …`, `unresolved super call`, `new takes one argument`, `implicit constructor arguments`, `unsupported constructor mutability …` | 56 | reclassified |
| `FunctionCallOptions` | imported | `unsupported call options`, `duplicate call options` | 4 | read as a callee, a configured function value or an expression whose result is discarded |
| `FunctionDefinition` | imported | `calls only functions declared in the compilation`, `unsupported constructor mutability …`, `function scope`, `library function kind`, `library function visibility`, `unsupported function kind …`, `unsupported visibility …`, `unsupported state mutability …`, `expected …`, `parameter type`, `return type` | 13 | reclassified: its refusals are guards and boundaries |
| `FunctionTypeName` | imported | `unsupported function type visibility` | 1 | |
| `Identifier` | imported | `unknown enum declaration`, `built-in … is not supported`, `unsupported user-defined value type name`, `user-defined value type annotation mismatch`, `malformed type identifier …` | 9 | reclassified |
| `IdentifierPath` | imported | | 0 | |
| `IfStatement` | imported | | 0 | |
| `ImportDirective` | imported | | 0 | skipped: the compilation's other sources are read directly |
| `IndexAccess` | imported | `array type expressions are not supported` | 1 | An array type expression is read as a conversion target, in `abi.decode`'s type list or as a discarded expression, including `uint[0]`. |
| `IndexRangeAccess` | imported | | 0 | |
| `InheritanceSpecifier` | imported | `base constructor parameters` | 1 | reclassified: its refusals are guards and boundaries |
| `InlineAssembly` | imported | `no identifier at …`, `unsupported reference …`, `… names two declarations`, `bare library reference in inline assembly` | 3 | reclassified. Its Yul has its own rows. |
| `Literal` | imported | `unsupported literal subdenomination`, `invalid address literal`, `invalid hex string …`, `odd hex string length …`, `unsupported literal kind …` | 5 | Address literals admit single underscores between hex digits.; reclassified: its refusals are guards and boundaries |
| `Mapping` | imported | | 0 | |
| `MemberAccess` | imported | `calls only functions declared in the compilation`, `delegate call must name a public or external library function`, `unsupported event name`, `unsupported built-in member …`, `selectors of function values are not supported`, `unsupported selector`, `selectors of computed values are not supported`, `unsupported user-defined value type name`, `user-defined value type annotation mismatch`, `unsupported contract type member …`, `unknown contract …`, `no …`, `legacy bytecode may contain library links; regenerate the unlinked compiler artifact`, `empty …`, `contract variable function type annotation mismatch`, `unresolved super call`, `unsupported enum type member`, `unknown enum declaration`, `empty enum declaration`, `type takes one argument`, `… of a non-address`, `unsupported built-in member code`, `calls only declarations in the compilation`, `unsupported call options`, `missing struct field declaration` | 30 | `… of a non-address` is `balance` or `codehash`; `calls only declarations in the compilation` and `unsupported call options` fire on the callee of an external call |
| `ModifierDefinition` | imported | `modifier without a body`, `modifier has no declaring contract`, `modifier scope`, `expected …`, `modifier parameter type` | 4 | reclassified: its refusals are guards and boundaries |
| `ModifierInvocation` | imported | `unsupported modifier invocation kind …`, `base constructor parameters` | 2 | reclassified: its refusals are guards and boundaries |
| `NewExpression` | imported | `contract creation (new C) is not supported`, `new takes one argument`, `implicit constructor arguments`, `unknown contract …`, `no …`, `legacy bytecode may contain library links; regenerate the unlinked compiler artifact`, `empty …`, `unsupported constructor mutability …`, `unsupported expression …` | 8 | read as a callee or discarded without a call |
| `OverrideSpecifier` | imported | `only public state variables can override functions` | 2 | |
| `ParameterList` | imported | `expected …` | 1 | reclassified: its refusals are guards and boundaries |
| `PlaceholderStatement` | imported | | 0 | |
| `PragmaDirective` | imported | | 0 | skipped |
| `Return` | imported | `return without return parameters outside a modifier` | 1 | |
| `RevertStatement` | imported | `unsupported error name`, `reverts only with errors declared in the compilation` | 2 | reclassified: its refusals are guards and boundaries |
| `SourceUnit` | imported | `unsupported source unit member …`, `duplicate node ids`, `unit not among its sources`, `no contract … in the source`, `expected …`, `negative number …` | 4 | reclassified: its refusals are guards and boundaries |
| `StorageLayoutSpecifier` | imported | | 0 | not read: the slots come from solc's storage layout output, which follows it |
| `StructDefinition` | imported | `unsupported external declaration`, `struct layout encoding must be inplace`, `struct scope`, `empty struct`, `struct layout size`, `struct layout`, `expected …`, `struct member`, `unsupported struct field type` | 9 | |
| `StructuredDocumentation` | imported | | 0 | ignored |
| `Throw` | imported | `unsupported statement …` | 1 | not emitted by solc 0.8 |
| `TryCatchClause` | imported | `unknown catch name …`, `Error catch requires one string memory parameter`, `Panic catch requires one uint256 parameter`, `generic catch requires zero parameters or one bytes memory parameter`, `success clause has an error name` | 5 | |
| `TryStatement` | imported | `success clause has an error name`, `try supports only external function calls`, `try requires one to three catch clauses`, `duplicate catch clauses` | 4 | |
| `TupleExpression` | imported | | 0 | |
| `UnaryOperation` | imported | `calls only functions declared in the compilation`, `unsupported unary operator …`, `an overloaded operator must name a pure free function` | 3 | reclassified: its refusals are guards and boundaries |
| `UncheckedBlock` | imported | | 0 | |
| `UserDefinedTypeName` | imported | `only struct user-defined types are supported`, `user-defined value type annotation mismatch`, `unsupported type name …` | 4 | reclassified: its refusals are guards and boundaries |
| `UserDefinedValueTypeDefinition` | imported | | 0 | |
| `UsingForDirective` | imported | `using directive has no library or nonempty function list` | 1 | |
| `VariableDeclaration` | imported | `calls only functions declared in the compilation`, `library variables are not supported`, `constants are not supported`, `expected a state variable`, `expected a local variable`, `transient location on a non-state variable`, `immutable variables are not supported`, `declaration values are not supported`, `only public state variables can override functions`, `expected a constant`, `unsupported storage location …`, `a getter can only override external functions`, `external getter must name a public state variable`, `immutable`, `initializer`, `getter selector`, `getter type`, `duplicate getters`, `expected …`, `state variable type`, `constant`, `state variable of a struct the core cannot hold` | 22 | |
| `VariableDeclarationStatement` | imported | | 0 | |
| `WhileStatement` | imported | | 0 | |

## Yul node kinds

| Kind | Status | Importer reasons | Guards | Notes |
|---|---|---|---:|---|
| `YulAssignment` | imported | | 0 | |
| `YulBlock` | imported | `the runtime object's code block is empty`, `expected …` | 2 | as an IR object's runtime code; reclassified: its refusals are guards and boundaries |
| `YulBreak` | imported | | 0 | |
| `YulCase` | imported | `expected …` | 1 | reclassified: its refusals are guards and boundaries |
| `YulCode` | imported | `expected …` | 1 | IR objects only; reclassified: its refusals are guards and boundaries |
| `YulContinue` | imported | | 0 | |
| `YulData` | imported | | 0 | IR objects only; its payload is not read, so code that refers to a data section fails as an unknown object |
| `YulExpressionStatement` | imported | | 0 | |
| `YulForLoop` | imported | | 0 | |
| `YulFunctionCall` | imported | `linkersymbol, the address of a linked library`, `call to …, which is neither a builtin nor a function in scope`, `the dialect does not know the builtin …` | 2 | |
| `YulFunctionDefinition` | imported | `unsupported statement …`, `duplicate function name …` | 2 | Nested definitions are hoisted after resolving lexical calls |
| `YulIdentifier` | imported | `expected …` | 1 | reclassified: its refusals are guards and boundaries |
| `YulIf` | imported | | 0 | |
| `YulLeave` | imported | | 0 | |
| `YulLiteral` | imported | `invalid boolean literal …`, `unsupported literal kind …`, `not a hex digit: …`, `empty hex literal …`, `not an integer: …`, `literal does not fit 256 bits: …`, `odd number of hex digits: …` | 7 | |
| `YulObject` | imported | `expected …`, `duplicate object name …`, `missing runtime object …`, `no … for …: …` | 3 | The runtime is selected by name. Child code references use the compiled object extents in each frame; reclassified: its refusals are guards and boundaries |
| `YulSwitch` | imported | `more than one default case` | 1 | |
| `YulTypedName` | imported | `expected …` | 1 | reclassified: its refusals are guards and boundaries |
| `YulVariableDeclaration` | imported | | 0 | |

## Attribute values

| Attribute | Status | Importer reasons | Guards | Notes |
|---|---|---|---:|---|
| `Assignment.operator` `=` | imported | | 0 | |
| `Assignment.operator` `+=` | imported | | 0 | |
| `Assignment.operator` `-=` | imported | | 0 | |
| `Assignment.operator` `*=` | imported | | 0 | |
| `Assignment.operator` `/=` | imported | | 0 | |
| `Assignment.operator` `%=` | imported | | 0 | |
| `Assignment.operator` `&=` | imported | | 0 | |
| `Assignment.operator` `\|=` | imported | | 0 | |
| `Assignment.operator` `^=` | imported | | 0 | |
| `Assignment.operator` `<<=` | imported | | 0 | |
| `Assignment.operator` `>>=` | imported | | 0 | |
| `Assignment.operator` `>>>=` | out-of-scope | `unsupported assignment operator …` | 0 | solc emits it for fixed-point assignments in uncalled functions |
| `BinaryOperation.operator` `+` | imported | | 0 | |
| `BinaryOperation.operator` `-` | imported | | 0 | |
| `BinaryOperation.operator` `*` | imported | | 0 | |
| `BinaryOperation.operator` `/` | imported | | 0 | |
| `BinaryOperation.operator` `%` | imported | | 0 | |
| `BinaryOperation.operator` `**` | imported | | 0 | |
| `BinaryOperation.operator` `&` | imported | | 0 | |
| `BinaryOperation.operator` `\|` | imported | | 0 | |
| `BinaryOperation.operator` `^` | imported | | 0 | |
| `BinaryOperation.operator` `<<` | imported | | 0 | |
| `BinaryOperation.operator` `>>` | imported | | 0 | |
| `BinaryOperation.operator` `>>>` | out-of-scope | `unsupported binary operator …` | 0 | solc emits it for fixed-point operations in uncalled functions |
| `BinaryOperation.operator` `&&` | imported | | 0 | |
| `BinaryOperation.operator` `\|\|` | imported | | 0 | |
| `BinaryOperation.operator` `==` | imported | | 0 | |
| `BinaryOperation.operator` `!=` | imported | | 0 | |
| `BinaryOperation.operator` `<` | imported | | 0 | |
| `BinaryOperation.operator` `<=` | imported | | 0 | |
| `BinaryOperation.operator` `>` | imported | | 0 | |
| `BinaryOperation.operator` `>=` | imported | | 0 | |
| `ContractDefinition.contractKind` `contract` | imported | | 0 | |
| `ContractDefinition.contractKind` `interface` | imported | | 0 | |
| `ContractDefinition.contractKind` `library` | imported | `external library functions are called only through delegate calls`, `library variables are not supported`, `unsupported library member …`, `library function kind`, `library function visibility` | 5 | read for the functions the compilation uses; reclassified: its refusals are guards and boundaries |
| `ElementaryTypeName.stateMutability` `nonpayable` | imported | | 0 | |
| `ElementaryTypeName.stateMutability` `payable` | imported | | 0 | |
| `ElementaryTypeName.stateMutability` `pure` | imported | `unsupported address mutability …` | 2 | not in the language: only `address` and `address payable` |
| `ElementaryTypeName.stateMutability` `view` | imported | `unsupported address mutability …` | 2 | not in the language: only `address` and `address payable` |
| `FunctionCall.kind` `functionCall` | imported | | 0 | |
| `FunctionCall.kind` `structConstructorCall` | imported | | 0 | |
| `FunctionCall.kind` `typeConversion` | imported | | 0 | |
| `FunctionCallOptions.names` `gas` | imported | | 0 | |
| `FunctionCallOptions.names` `salt` | imported | `unsupported call options` | 3 | the compiler only accepts salt on a creation expression |
| `FunctionCallOptions.names` `value` | imported | | 0 | |
| `FunctionDefinition.kind` `constructor` | imported | `library function kind` | 1 | in a library |
| `FunctionDefinition.kind` `fallback` | imported | `library function kind` | 1 | in a library |
| `FunctionDefinition.kind` `freeFunction` | imported | | 0 | |
| `FunctionDefinition.kind` `function` | imported | | 0 | |
| `FunctionDefinition.kind` `receive` | imported | `library function kind` | 1 | in a library |
| `FunctionDefinition.stateMutability` `nonpayable` | imported | | 0 | |
| `FunctionDefinition.stateMutability` `payable` | imported | | 0 | |
| `FunctionDefinition.stateMutability` `pure` | imported | | 0 | |
| `FunctionDefinition.stateMutability` `view` | imported | | 0 | |
| `FunctionDefinition.visibility` `external` | imported | `library function visibility` | 1 | in a library; reclassified: its refusals are guards and boundaries |
| `FunctionDefinition.visibility` `internal` | imported | | 0 | |
| `FunctionDefinition.visibility` `private` | imported | | 0 | |
| `FunctionDefinition.visibility` `public` | imported | | 0 | |
| `FunctionTypeName.visibility` `external` | imported | | 0 | |
| `FunctionTypeName.visibility` `internal` | imported | | 0 | |
| `FunctionTypeName.visibility` `private` | imported | `unsupported function type visibility` | 1 | not in the language |
| `FunctionTypeName.visibility` `public` | imported | `unsupported function type visibility` | 1 | not in the language |
| `InlineAssembly.externalReferences.suffix` `address` | imported | | 0 | |
| `InlineAssembly.externalReferences.suffix` `length` | imported | | 0 | |
| `InlineAssembly.externalReferences.suffix` `offset` | imported | | 0 | |
| `InlineAssembly.externalReferences.suffix` `selector` | imported | | 0 | |
| `InlineAssembly.externalReferences.suffix` `slot` | imported | | 0 | |
| `Literal.kind` `bool` | imported | | 0 | |
| `Literal.kind` `hexString` | imported | | 0 | |
| `Literal.kind` `number` | imported | | 0 | |
| `Literal.kind` `string` | imported | | 0 | |
| `Literal.kind` `unicodeString` | imported | | 0 | |
| `Literal.subdenomination` `wei` | imported | | 0 | |
| `Literal.subdenomination` `gwei` | imported | | 0 | |
| `Literal.subdenomination` `ether` | imported | | 0 | |
| `Literal.subdenomination` `seconds` | imported | | 0 | |
| `Literal.subdenomination` `minutes` | imported | | 0 | |
| `Literal.subdenomination` `hours` | imported | | 0 | |
| `Literal.subdenomination` `days` | imported | | 0 | |
| `Literal.subdenomination` `weeks` | imported | | 0 | |
| `Literal.subdenomination` `years` | imported | `unsupported literal subdenomination` | 1 | not in the language |
| `ModifierInvocation.kind` `baseConstructorSpecifier` | imported | | 0 | read with the contract |
| `ModifierInvocation.kind` `modifierInvocation` | imported | | 0 | |
| `TryCatchClause.errorName` `""` | imported | `generic catch requires zero parameters or one bytes memory parameter` | 1 | `catch { … }` and `catch (bytes memory …)` |
| `TryCatchClause.errorName` `Error` | imported | `Error catch requires one string memory parameter` | 1 | |
| `TryCatchClause.errorName` `Panic` | imported | `Panic catch requires one uint256 parameter` | 1 | |
| `UnaryOperation.operator` `!` | imported | | 0 | |
| `UnaryOperation.operator` `++` | imported | | 0 | |
| `UnaryOperation.operator` `-` | imported | | 0 | |
| `UnaryOperation.operator` `--` | imported | | 0 | |
| `UnaryOperation.operator` `delete` | imported | | 0 | |
| `UnaryOperation.operator` `~` | imported | | 0 | |
| `VariableDeclaration.mutability` `constant` | imported | `constants are not supported` | 1 | |
| `VariableDeclaration.mutability` `immutable` | imported | `immutable variables are not supported`, `immutable` | 2 | reclassified: its refusals are guards and boundaries |
| `VariableDeclaration.mutability` `mutable` | imported | | 0 | |
| `VariableDeclaration.storageLocation` `calldata` | imported | | 0 | |
| `VariableDeclaration.storageLocation` `default` | imported | | 0 | |
| `VariableDeclaration.storageLocation` `memory` | imported | | 0 | |
| `VariableDeclaration.storageLocation` `storage` | imported | | 0 | |
| `VariableDeclaration.storageLocation` `transient` | imported | `transient location on a non-state variable` | 1 | |
| `VariableDeclaration.visibility` `external` | imported | `only public state variables can override functions` | 2 | |
| `VariableDeclaration.visibility` `internal` | imported | `only public state variables can override functions` | 2 | |
| `VariableDeclaration.visibility` `private` | imported | `only public state variables can override functions` | 2 | |
| `VariableDeclaration.visibility` `public` | imported | | 0 | |
| `YulLiteral.kind` `bool` | imported | | 0 | |
| `YulLiteral.kind` `number` | imported | | 0 | |
| `YulLiteral.kind` `string` | imported | | 0 | |

## Reasons tied to no node kind

Artifact readers, checks spanning several kinds, and details of the
reasons above that the rows leave general:

- `unsupported subobject …`
- `malformed src`
- `unknown user-defined value type …`
- `malformed storage slot`
- `malformed struct layout size`
- `internalFunctionIDs key …`
- `a struct record without members`
- `unsupported artifact format …`
- `unsupported Solidity artifact format`
- `unsupported Solidity artifact format …`
- `missing qualified library declaration`
- `no analyzed declaration of …:…`
- `unsupported … …`, the general form of the decode reasons on the rows above
- `creation bytecode`, `runtime bytecode`: what the elided part of the bytecode reasons on the MemberAccess and NewExpression rows names

## Refusal sites

Each row covers the sites of one message in one owner, with their number;
sites of one message in one owner that differ in class take a row per class.

### `syntax/solidityImportLib.sml`

| Owner | Reason | Sites | Class | Basis |
|---|---|---:|---|---|
| `abi_decode_call` | `abi.decode of this type is not supported` | 1 | guard | `type expressions` |
| `abi_decode_call` | `abi.decode takes data and a list of types` | 1 | guard | `abi.decode takes data and a list of types` |
| `abi_encode` | `unsupported abi.…` | 1 | guard | `unsupported abi.…` |
| `abi_encode_call` | `abi.encodeCall of a function of this type` | 1 | guard | `external function type identifiers` |
| `abi_encode_call` | `abi.encodeCall takes one argument per parameter` | 1 | guard | `encodeCall argument count` |
| `abi_encode_call` | `encodeCall takes a function and its arguments` | 1 | guard | `encodeCall takes a function and its arguments` |
| `address_type_name` | `unsupported address mutability …` | 1 | guard | `unsupported address mutability …` |
| `argument_order` | `named arguments must name every parameter` | 1 | guard | `named arguments` |
| `argument_order` | `named arguments of a declaration outside the compilation` | 1 | guard | `named arguments` |
| `argument_order` | `no argument named …` | 1 | guard | `named arguments` |
| `array_dimension` | `array length is not a positive integer constant` | 1 | guard | `array length is not a positive integer constant` |
| `artifact_deployed_bytecode` | `no deployed bytecode for …: …` | 1 | boundary | [contract selection](frontend-boundary.md#contract-selection): a contract the artifact has no output for; `tests/solidityImportTestScript.sml` |
| `builtin_functions` | `blobhash takes one argument` | 1 | guard | `blobhash takes one argument` |
| `builtin_functions` | `blockhash takes one argument` | 1 | guard | `blockhash takes one argument` |
| `builtin_functions` | `ecrecover takes four arguments` | 1 | guard | `ecrecover takes four arguments` |
| `builtin_functions` | `erc7201 takes one argument` | 1 | guard | `erc7201 takes one argument` |
| `builtin_functions` | `keccak256 takes one argument` | 1 | guard | `keccak256 takes one argument` |
| `builtin_functions` | `ripemd160 takes one argument` | 1 | guard | `ripemd160 takes one argument` |
| `builtin_functions` | `sha256 takes one argument` | 1 | guard | `sha256 takes one argument` |
| `call_options` | `duplicate call options` | 1 | guard | `duplicate call options` |
| `call_options` | `unsupported call options` | 2 | guard | `call option names`, `salt on creation` |
| `check_using` | `using directive has no library or nonempty function list` | 1 | guard | `using directive has no library or nonempty function list` |
| `constant_declaration` | `expected a constant` | 1 | guard | `expected a constant` |
| `constant_declaration` | `only public state variables can override functions` | 1 | guard | `only public state variables can override functions` |
| `contract` | `a getter can only override external functions` | 1 | guard | `a getter can only override external functions` |
| `contract` | `base contract … is not in the compilation` | 1 | guard | `declarations in the compilation` |
| `contract` | `external library functions are called only through delegate calls` | 1 | guard | `used library members` |
| `contract` | `internalFunctionIDs key …` | 1 | guard | `internalFunctionIDs key …` |
| `contract` | `library variables are not supported` | 1 | guard | `library variables are not supported` |
| `contract` | `modifier has no declaring contract` | 1 | guard | `modifier has no declaring contract` |
| `contract` | `state variable of a struct the core cannot hold` | 1 | guard | `state struct references`; `tests/solidityPrepareTestScript.sml` |
| `contract` | `the linearization does not start with the contract itself` | 1 | guard | `the linearization does not start with the contract itself` |
| `contract` | `unsupported contract kind …` | 1 | guard | `unsupported contract kind …` |
| `contract` | `unsupported contract member` | 1 | guard | `unsupported contract member` |
| `contract` | `unsupported library member …` | 1 | guard | `library member kinds` |
| `contract_code` | `creation bytecode` | 1 | guard | `message parts` |
| `contract_code` | `empty …` | 1 | guard | `embedded code is nonempty` |
| `contract_code` | `no …` | 1 | boundary | [single-unit import](frontend-boundary.md#single-unit-import); `tests/solidityImportTestScript.sml` |
| `contract_code` | `runtime bytecode` | 1 | guard | `message parts` |
| `library_address` | `missing qualified library declaration` | 1 | guard | `qualified library keys` |
| `import_contract_artifact_unit_blockers` | `unsupported Solidity artifact format` | 1 | guard | `artifact format` |
| `read_code_image` | `unsupported Solidity artifact format …` | 1 | guard | `artifact format` |
| `read_code_image` | `no analyzed declaration of …:…` | 1 | boundary | [Unlinked libraries](frontend-boundary.md#unlinked-libraries), `tests/solidityPrepareTestScript.sml` |
| `legacy_image_reader` | `legacy bytecode may contain library links; regenerate the unlinked compiler artifact` | 1 | boundary | [Unlinked libraries](frontend-boundary.md#unlinked-libraries), `tests/solidityPrepareTestScript.sml` |
| `contract_declaration` | `unknown contract …` | 1 | guard | `declarations in the compilation` |
| `contract_type_member` | `unsupported contract type member …` | 1 | guard | `unsupported contract type member …` |
| `contract_type_member` | `unsupported literal kind …` | 1 | guard | `unsupported literal kind …` |
| `creation_call` | `implicit constructor arguments` | 1 | guard | `implicit constructor arguments` |
| `creation_call` | `unsupported constructor mutability …` | 2 | guard | `unsupported constructor mutability …` |
| `declaration` | `constants are not supported` | 1 | guard | `constants are not supported` |
| `declaration` | `declaration values are not supported` | 1 | guard | `initial values only on state and file-level variables` |
| `declaration` | `expected a local variable` | 1 | guard | `expected a local variable` |
| `declaration` | `expected a state variable` | 1 | guard | `expected a state variable` |
| `declaration` | `immutable variables are not supported` | 1 | guard | `immutable variables are not supported` |
| `declaration` | `only public state variables can override functions` | 1 | guard | `only public state variables can override functions` |
| `declaration` | `transient location on a non-state variable` | 1 | guard | `transient location on a non-state variable` |
| `declared_encode_call` | `abi.encodeCall of an unnamed function` | 1 | guard | `encodeCall function declarations` |
| `declared_encode_call` | `encodeCall of a function outside the compilation` | 1 | guard | `declarations in the compilation` |
| `declared_encode_call` | `unsupported encodeCall function` | 3 | guard | `encodeCall function declarations` |
| `decode` | `unsupported … …` | 1 | guard | `decode call sites` |
| `environment_field` | `unsupported built-in member …` | 1 | guard | `discarded type and built-in expressions` |
| `error_declaration` | `reverts only with errors declared in the compilation` | 1 | guard | `declarations in the compilation` |
| `expect` | `expected …` | 1 | guard | `importer inputs have the expected node kind` |
| `expr` | `a conversion takes one argument` | 1 | guard | `a conversion takes one argument` |
| `expr` | `addmod and mulmod take three arguments` | 1 | guard | `addmod and mulmod take three arguments` |
| `expr` | `array type expressions are not supported` | 1 | guard | `array type expressions` |
| `expr` | `built-in … is not supported` | 2 | guard | `global built-in identifiers and calls` |
| `expr` | `contract creation (new C) is not supported` | 1 | guard | `contract creation (new C) is not supported` |
| `expr` | `contract variable function type annotation mismatch` | 1 | guard | `contract-name members keep the variable's type` |
| `expr` | `empty enum declaration` | 1 | guard | `empty enum declaration` |
| `expr` | `expected a type expression` | 1 | guard | `type expressions` |
| `expr` | `gasleft takes no arguments` | 1 | guard | `gasleft takes no arguments` |
| `expr` | `invalid address literal` | 1 | guard | `invalid address literal` |
| `expr` | `missing struct field declaration` | 1 | guard | `struct members carry their declaration` |
| `expr` | `named arguments are not supported here` | 1 | guard | `positional-only callees` |
| `expr` | `new takes one argument` | 1 | guard | `new takes one argument` |
| `expr` | `selfdestruct takes one argument` | 1 | guard | `selfdestruct takes one argument` |
| `expr` | `transfer and send take one argument` | 1 | guard | `transfer and send take one argument` |
| `expr` | `try calls are not supported` | 1 | guard | `try calls are not supported` |
| `expr` | `type takes one argument` | 1 | guard | `type takes one argument` |
| `expr` | `unknown enum declaration` | 1 | guard | `declarations in the compilation` |
| `expr` | `unsupported assignment operator …` | 1 | boundary+guard | [Fixed-point values](frontend-boundary.md#fixed-point-values), `tests/solidityPartialTestScript.sml`; other operators: `operator tokens` |
| `expr` | `unsupported binary operator …` | 1 | boundary+guard | [Fixed-point values](frontend-boundary.md#fixed-point-values), `tests/solidityPartialTestScript.sml`; other operators: `operator tokens` |
| `expr` | `unsupported built-in arguments` | 1 | guard | `built-in failure overloads` |
| `expr` | `unsupported built-in member code` | 1 | guard | `address members` |
| `expr` | `unsupported built-in member …` | 1 | guard | `discarded type and built-in expressions` |
| `expr` | `unsupported call kind …` | 1 | guard | `unsupported call kind …` |
| `expr` | `unsupported enum type member` | 1 | guard | `unsupported enum type member` |
| `expr` | `unsupported expression …` | 1 | guard | `discarded type and built-in expressions` |
| `expr` | `unsupported literal kind …` | 1 | guard | `unsupported literal kind …` |
| `expr` | `unsupported literal subdenomination` | 1 | guard | `unsupported literal subdenomination` |
| `expr` | `unsupported unary operator …` | 1 | guard | `unsupported unary operator …` |
| `expr` | `… of a non-address` | 1 | guard | `address members` |
| `external_call` | `calls only declarations in the compilation` | 1 | guard | `declarations in the compilation` |
| `external_call` | `unsupported call options` | 1 | guard | `call option targets` |
| `external_function` | `external getter must name a public state variable` | 1 | guard | `contract members` |
| `external_function` | `unsupported external declaration` | 1 | guard | `contract members` |
| `external_function` | `unsupported state mutability …` | 1 | guard | `unsupported state mutability …` |
| `function` | `unsupported function kind …` | 1 | guard | `unsupported function kind …` |
| `function` | `unsupported modifier invocation kind …` | 1 | guard | `unsupported modifier invocation kind …` |
| `function` | `unsupported state mutability …` | 1 | guard | `unsupported state mutability …` |
| `function` | `unsupported visibility …` | 1 | guard | `unsupported visibility …` |
| `function_declaration` | `calls only functions declared in the compilation` | 1 | guard | `declarations in the compilation` |
| `function_value_call` | `named arguments are not supported here` | 1 | guard | `named arguments need a declaration's own function type` |
| `hex_bytes` | `invalid hex string …` | 1 | boundary+guard | [Unlinked libraries](frontend-boundary.md#unlinked-libraries), `tests/solidityImportTestScript.sml`; other strings: `hex fields` |
| `hex_bytes` | `odd hex string length …` | 1 | guard | `odd hex string length …` |
| `import_unit` | `abstract contract has no bytecode` | 1 | boundary | [Contract selection](frontend-boundary.md#contract-selection), `tests/solidityImportTestScript.sml` |
| `import_unit` | `no contract … in the source` | 1 | boundary | [Contract selection](frontend-boundary.md#contract-selection), `tests/solidityImportTestScript.sml` |
| `import_unit` | `unsupported contract kind …` | 1 | guard | `unsupported contract kind …` |
| `import_unit` | `unsupported source unit member …` | 1 | guard | `unsupported source unit member …` |
| `inline_assembly` | `bare library reference in inline assembly` | 1 | boundary | [Unlinked libraries](frontend-boundary.md#unlinked-libraries), `tests/solidityPartialTestScript.sml` |
| `inline_assembly` | `no identifier at …` | 1 | guard | `inline assembly identifier source ranges` |
| `inline_assembly` | `unsupported reference …` | 1 | guard | `inline assembly reference suffixes` |
| `inline_assembly` | `… names two declarations` | 1 | guard | `inline assembly names resolve once per block` |
| `library_function_declaration` | `delegate call must name a public or external library function` | 1 | guard | `delegate calls name public library functions` |
| `location` | `malformed src` | 2 | guard | `malformed src` |
| `low_level_call` | `… takes one argument` | 1 | guard | `… takes one argument` |
| `mk_num` | `negative number …` | 1 | guard | `nonnegative AST numbers` |
| `modifier` | `modifier without a body` | 1 | boundary | [contract selection](frontend-boundary.md#contract-selection): a selected abstract contract; `tests/solidityPartialTestScript.sml` |
| `normalize_type_id` | `malformed type identifier …` | 3 | guard | `type identifier parentheses` |
| `operator_call` | `an overloaded operator must name a pure free function` | 1 | guard | `an overloaded operator must name a pure free function` |
| `read_artifact` | `unsupported artifact format …` | 1 | guard | `artifact format` |
| `selector_bytes` | `selectors of computed values are not supported` | 1 | guard | `selectors of computed values are not supported` |
| `selector_bytes` | `selectors of function values are not supported` | 2 | guard | `selector members` |
| `selector_bytes` | `unsupported selector` | 3 | guard | `selector members`, `declarations in the compilation` |
| `static_function_id` | `unresolved super call` | 1 | guard | `super targets` |
| `stmt` | `Error catch requires one string memory parameter` | 1 | guard | `Error catch requires one string memory parameter` |
| `stmt` | `Panic catch requires one uint256 parameter` | 1 | guard | `Panic catch requires one uint256 parameter` |
| `stmt` | `duplicate catch clauses` | 1 | guard | `duplicate catch clauses` |
| `stmt` | `generic catch requires zero parameters or one bytes memory parameter` | 1 | guard | `generic catch requires zero parameters or one bytes memory parameter` |
| `stmt` | `return without return parameters outside a modifier` | 1 | guard | `return without return parameters outside a modifier` |
| `stmt` | `success clause has an error name` | 1 | guard | `success clause has an error name` |
| `stmt` | `try requires one to three catch clauses` | 1 | guard | `try requires one to three catch clauses` |
| `stmt` | `try supports only external function calls` | 1 | guard | `try supports only external function calls` |
| `stmt` | `unknown catch name …` | 1 | guard | `unknown catch name …` |
| `stmt` | `unsupported error name` | 1 | guard | `event and error paths` |
| `stmt` | `unsupported event name` | 1 | guard | `event and error paths` |
| `stmt` | `unsupported statement …` | 1 | guard | `unsupported statement …` |
| `storage_entry` | `malformed storage slot` | 1 | guard | `malformed storage slot` |
| `struct_declaration` | `malformed struct layout size` | 1 | guard | `malformed struct layout size` |
| `struct_declaration` | `struct layout encoding must be inplace` | 1 | guard | `struct layout encoding must be inplace` |
| `struct_member_blockers` | `a struct record without members` | 1 | guard | `a struct record without members` |
| `struct_member_blockers` | `unsupported struct field type` | 1 | guard | `struct field annotations` |
| `type_name` | `nonpositive array length` | 1 | guard | `nonpositive array length` |
| `type_name` | `only struct user-defined types are supported` | 1 | guard | `only struct user-defined types are supported` |
| `type_name` | `unsupported address mutability …` | 1 | guard | `unsupported address mutability …` |
| `type_name` | `unsupported function type visibility` | 1 | guard | `unsupported function type visibility` |
| `type_name` | `unsupported type name …` | 1 | guard | `type name kinds` |
| `type_name` | `user-defined value type annotation mismatch` | 1 | guard | `user-defined value type identifiers` |
| `value_type_expression` | `unsupported user-defined value type name` | 1 | guard | `user-defined value type names` |
| `value_type_expression` | `user-defined value type annotation mismatch` | 1 | guard | `user-defined value type identifiers` |
| `value_type_underlying` | `unknown user-defined value type …` | 1 | guard | `declarations in the compilation` |
| `variable_record` | `unsupported storage location …` | 1 | guard | `unsupported storage location …` |
| `wrap_call` | `unsupported user-defined value type member` | 1 | guard | `unsupported user-defined value type member` |
| `wrap_call` | `wrap/unwrap of a fixed-point type` | 1 | boundary | [Fixed-point values](frontend-boundary.md#fixed-point-values), `tests/solidityImportTestScript.sml` |
| `wrap_call` | `wrap/unwrap requires a user-defined value type` | 1 | guard | `wrap and unwrap receivers` |
| `wrap_call` | `wrap/unwrap takes one argument` | 1 | guard | `wrap/unwrap takes one argument` |
| `wrap_call` | `wrap/unwrap type annotation mismatch` | 1 | guard | `wrap and unwrap types` |

### `syntax/yulImportLib.sml`

| Owner | Reason | Sites | Class | Basis |
|---|---|---:|---|---|
| `builtin_table` | `the dialect does not know the builtin …` | 1 | guard | `builtin table round trip` |
| `child_objects` | `duplicate object name …` | 1 | guard | `Yul object names` |
| `child_objects` | `unsupported subobject …` | 1 | guard | `unsupported subobject …` |
| `contract_objects` | `missing runtime object …` | 1 | guard | `IR object layout` |
| `decimal_number` | `not an integer: …` | 1 | guard | `not an integer: …` |
| `expect` | `expected …` | 1 | guard | `Yul JSON node kinds` |
| `hex_bytes` | `odd number of hex digits: …` | 1 | guard | `odd number of hex digits: …` |
| `hex_digit` | `not a hex digit: …` | 1 | guard | `not a hex digit: …` |
| `hex_number` | `empty hex literal …` | 1 | guard | `empty hex literal …` |
| `import_block` | `duplicate function name …` | 1 | guard | `Yul scopes` |
| `import_call` | `call to …, which is neither a builtin nor a function in scope` | 1 | guard | `Yul call resolution` |
| `import_symbol` | `linkersymbol, the address of a linked library` | 1 | boundary | [Unlinked libraries](frontend-boundary.md#unlinked-libraries), `tests/yulImportTestScript.sml` |
| `import_expr` | `unsupported expression …` | 1 | guard | `Yul expressions` |
| `import_literal` | `invalid boolean literal …` | 1 | guard | `invalid boolean literal …` |
| `import_literal` | `unsupported literal kind …` | 1 | guard | `unsupported literal kind …` |
| `import_runtime_with` | `the runtime object's code block is empty` | 1 | guard | `runtime code is never empty` |
| `import_runtime_artifact` | `unsupported artifact format …` | 1 | guard | `artifact format` |
| `import_statement` | `unsupported statement …` | 1 | guard | `unsupported statement …` |
| `import_switch` | `more than one default case` | 1 | guard | `more than one default case` |
| `runtime_ast` | `no … for …: …` | 1 | boundary | [contract selection](frontend-boundary.md#contract-selection): a contract or IR output the artifact lacks; `tests/yulImportTestScript.sml` |
| `word_term` | `literal does not fit 256 bits: …` | 1 | guard | `literal does not fit 256 bits: …` |

### `syntax/solidityImportScript.sml`

| Owner | Reason | Sites | Class | Basis |
|---|---|---:|---|---|
| `contract_rejections` | `base constructor parameters` | 1 | guard | `declared variable types` |
| `contract_rejections` | `constant` | 1 | guard | `constant types` |
| `contract_rejections` | `contract scope` | 1 | guard | `contract scope` |
| `contract_rejections` | `duplicate bases` | 1 | guard | `duplicate bases` |
| `contract_rejections` | `duplicate getters` | 1 | guard | `duplicate getters` |
| `contract_rejections` | `enum size` | 1 | guard | `enum size` |
| `contract_rejections` | `event parameter` | 1 | guard | `parameter scopes` |
| `contract_rejections` | `getter selector` | 1 | guard | `getter selector` |
| `contract_rejections` | `getter type` | 1 | boundary | [contract selection](frontend-boundary.md#contract-selection): a fixed-point getter of a selected abstract contract; `tests/solidityPartialTestScript.sml` |
| `contract_rejections` | `immutable` | 1 | guard | `immutable types` |
| `contract_rejections` | `initializer` | 1 | guard | `initializers are imported variables` |
| `contract_rejections` | `library function kind` | 1 | guard | `library function kind` |
| `contract_rejections` | `library function visibility` | 1 | guard | `used library members` |
| `contract_rejections` | `linearization` | 1 | guard | `linearization` |
| `contract_rejections` | `modifier parameter type` | 1 | guard | `declared variable types`, `parameter scopes` |
| `contract_rejections` | `modifier scope` | 1 | guard | `modifier scope` |
| `contract_rejections` | `state variable type` | 1 | guard | `declared variable types` |
| `contract_rejections` | `storage layout` | 1 | guard | `storage layout entries`, `type identifier parentheses` |
| `function_header_rejections` | `function scope` | 1 | guard | `function scopes` |
| `function_header_rejections` | `parameter type` | 1 | guard | `declared variable types`, `parameter scopes` |
| `function_header_rejections` | `return type` | 1 | guard | `declared variable types`, `parameter scopes` |
| `struct_rejections` | `empty struct` | 1 | guard | `empty struct` |
| `struct_rejections` | `struct layout` | 1 | guard | `struct layout members` |
| `struct_rejections` | `struct layout size` | 1 | guard | `struct byte counts` |
| `struct_rejections` | `struct member` | 1 | guard | `struct members kept`, `parameter scopes` |
| `struct_rejections` | `struct scope` | 1 | guard | `struct scopes` |
| `unit_rejections` | `duplicate node ids` | 1 | boundary+guard | [contract selection](frontend-boundary.md#contract-selection): a bodyless modifier of a selected abstract contract shares its id with its placeholder body; `tests/solidityPartialTestScript.sml`; otherwise `nodes imported once` |
| `unit_rejections` | `unit not among its sources` | 1 | guard | `unit not among its sources` |

## Shared reasons

These messages have guard sites and sites of another class, so a message
alone does not tell which fired. A semanticTests line is built by the
messages that match it with the most fixed text; it counts against the guards
when all their sites are guards or boundary+guard, so a boundary+guard
message firing on compiled tests is a gap.

- `duplicate node ids`
- `invalid hex string …`
- `unsupported assignment operator …`
- `unsupported binary operator …`

## Producer invariants

Checked scope: `e1c1dafd1e6d72a1381810a75912492fea602ea1`, `e1c1dafd1e6d72a1381810a75912492fea602ea1/optimized.json@dec5469003e971459aa330720fe15a81c536e0bfaaf26b515aba524aaf02f3c3`, `e1c1dafd1e6d72a1381810a75912492fea602ea1/unoptimized.json@7ff48160e6c0d6730c297551997d6fe0a60135cf06d4a6da196396832222ccc7`.

Each invariant holds for successful compiler output under those profiles.
Older entries are named by the reason they cover.

| Invariant | Statement |
|---|---|
| `qualified library keys` | Each library declaration in the source-unit ASTs supplies a key indexed by its compiler AST ID ([contract kinds][contract-kinds], [AST declarations][ast-322]). |
| `a conversion takes one argument` | Explicit conversions require exactly one argument ([conversion][conversion]). |
| `a getter can only override external functions` | A public variable may override only an external function. Error 5225 covers the visibility check ([getter override][getter-override]). |
| `a struct record without members` | The [struct AST exporter][struct-export] supplies the declaration to `struct_declaration`, which always sets the HOL record's `struct_members` field. `struct_member_blockers` looks up that field. |
| `abi.decode takes data and a list of types` | The ABI decode checker enforces the two-argument shape before the importer reads the type expression ([decode][abi-decode]). |
| `addmod and mulmod take three arguments` | Both builtins have exactly three parameters in [the global declaration table][global]. The [call checker][call-arity] requires the declared arity. |
| `address members` | `balance`, `code` and `codehash` are members only of the address type ([address members][types-551]). |
| `an overloaded operator must name a pure free function` | User-defined operator resolution rejects anything other than a pure free function ([operator definitions][operators]). |
| `array length is not a positive integer constant` | The [declaration checker][array-length] and [array type expression checker][index-type] require integer constants. The [array identifier][array-id] supplies the evaluated dimension for a non-rational length on a declaration. |
| `array type expressions` | An index on a type produces another type ([index access on a type][index-type]). Calls that take a type use the type reader, and discarded tuple components use the same reader as discarded statements. |
| `artifact format` | The [Solidity exporter](../tools/export_solc_artifacts.py#L312) writes `solidity-hol-solc-artifact-v2`. The [Yul exporter](../tools/export_solc_yul.py#L61) writes `solidity-hol-solc-yul-artifact-v2`. The readers also accept compatible v1 artifacts ([profiles](profiles.md)). |
| `blobhash takes one argument` | The global declaration for `blobhash` takes one argument ([Osaka globals][global-extra]). The [call checker][call-arity] requires the declared arity. |
| `blockhash takes one argument` | The global declaration for `blockhash` takes one argument ([global declarations][global]). The [call checker][call-arity] requires the declared arity. |
| `built-in failure overloads` | `require` takes a condition and an optional string or error, `assert` a condition, and `revert` nothing or a string ([global declarations][global]); the [call checker][call-arity] requires a declared overload. `require` with an error is read before this check. |
| `builtin table round trip` | [`builtin_table`](../syntax/yulImportLib.sml#L134-L159) is computed from the dialect's own constructors, so each name maps back to its builtin. |
| `call option names` | The only call options are `salt`, `value` and `gas` ([names][typechecker-2960]). |
| `call option targets` | Call options are set only on external calls and contract creations ([options][typechecker-2915]), which [`expr`](../syntax/solidityImportLib.sml#L1408-L1424) sends to the call readers. |
| `constant types` | Constants are of value type, `bytes` or `string` with an initializer the checker marks runtime-constant ([value types][declarationtypechecker-528], [initializer][typechecker-496]), which [`constant_variable`](../syntax/solidityImportScript.sml#L1496-L1506) admits. |
| `constants are not supported` | The [declaration checker][var-mutability] permits constants only at source-unit or state scope. The [Solidity reader](../syntax/solidityImportLib.sml) handles those in the constant table before calling `declaration` for mutable state and local declarations. |
| `contract creation (new C) is not supported` | The [type checker][array-new] requires a user-defined new type to name a contract. In the [Solidity reader](../syntax/solidityImportLib.sml), `expr` routes every such new callee to `creation_call` before the array allocation branch can see it. |
| `contract members` | External members of a contract are its external and public functions and public state variables ([interface functions][types-2129], [declarations][ast-286]). |
| `contract scope` | The [exporter][contract-export] writes the declaration's source unit scope. In the [Solidity reader](../syntax/solidityImportLib.sml), `import_unit` imports the contract only from that source unit's own nodes. |
| `contract-name members keep the variable's type` | Through a contract or library name, a variable member has its declared type ([member access][typechecker-3310], [via contract name][types-3986]). |
| `declarations in the compilation` | The output carries the AST of every source ([sources][sources]), and solc declares functions, errors, events, structs, enums, user-defined value types and contracts only at file or contract level ([unit-parser][unit-parser], [contract-parser][contract-parser]), the levels the [Solidity reader](../syntax/solidityImportLib.sml)'s declaration tables hold. Each lookup takes an id that solc resolved to a declaration of the kind it looks up. |
| `declared variable types` | Every type name solc accepts is elementary, a struct, enum, contract or value type, a function type, a mapping or an array ([type names][declarationtypechecker-166]), with a location and an escaped identifier ([locations][declarationtypechecker-375]), which [`normalize_type_name`](../syntax/solidityImportScript.sml#L864-L892) reads. |
| `decode call sites` | `decode` raises only for its callers, each counted as its own `unsupported <what> …` site ([Solidity reader](../syntax/solidityImportLib.sml)). |
| `delegate calls name public library functions` | A library function is called by delegate call only when it is public or external ([function kind][ast-522], [library members][types-3788]). |
| `discarded type and built-in expressions` | Type names, built-in function members and uncalled creations have no assignable value ([function mobile types][function-mobile], [creation type][create-type]). They can be used as callees or type syntax, or discarded directly or in a tuple. The importer dispatches those contexts before reading them as values, including a parenthesized `type` callee. |
| `duplicate bases` | The [C3 merge][c3-merge] removes each selected base from all lists before the next selection. `contract` in the [Solidity reader](../syntax/solidityImportLib.sml) deduplicates extra scopes and filters inherited declarations out of them. |
| `duplicate call options` | The [call-option checker][call-option] rejects unknown options and uses a separate duplicate check for each of gas, value and salt. |
| `duplicate catch clauses` | The [try checker][catch] rejects a second catch of any of the three allowed kinds. |
| `duplicate getters` | `contract` in the [Solidity reader](../syntax/solidityImportLib.sml) collects one getter per declared variable in the unique [C3 base list][c3-merge]. |
| `ecrecover takes four arguments` | The global declaration for `ecrecover` takes four arguments ([global declarations][global]). The [call checker][call-arity] requires the declared arity. |
| `embedded code is nonempty` | `type(C).creationCode`, `runtimeCode` and `new C` need C's bytecode, which solc compiles for every contract it creates or names that way ([code members][contract-metatype], [creation][typechecker-3047], [compilation][compilerstack-1572]). |
| `empty enum declaration` | The [parser][nonempty-enum] rejects an enum with no members. |
| `empty hex literal …` | The [scanner][hex-scanner] requires a digit after `0x` and the [Yul parser][yul-literal-parser] rejects incomplete number tokens. The [Yul converter][yul-literal] exports numeric hints as parsed or formats an unhinted u256 in decimal. |
| `empty struct` | The [syntax checker][nonempty-struct] rejects all empty structs. |
| `encodeCall argument count` | `abi.encodeCall` takes one argument per parameter, an inline tuple's components or else a single argument ([check][typechecker-2280]). |
| `encodeCall function declarations` | `abi.encodeCall` takes an external function or a declaration through its contract's name ([check][typechecker-2194], [declaration][ast-494]), a member access to a function or public state variable ([export][astjsonexporter-958]). |
| `encodeCall takes a function and its arguments` | The [encodeCall checker][abi-encodecall] requires exactly two arguments. |
| `enum size` | The [parser][nonempty-enum] rejects an empty enum. The [declaration checker][enum-size] rejects more than 256 members. |
| `erc7201 takes one argument` | The [global declaration][global] takes one argument, and the [call checker][call-arity] requires the declared arity. |
| `Error catch requires one string memory parameter` | The [try checker][catch] requires exactly one `string memory` parameter for an Error catch. |
| `event and error paths` | `emit` and `revert` take an event or error name or a path to one ([emit][parser-1616], [revert][parser-2447], [check][typechecker-1196]). |
| `expected a constant` | The inputs to `constant_declaration` are base declarations filtered by their [constant flag][variable-export] and reached declarations from a library or file scope. Solc requires constants in [libraries][library-state] and at [file scope][var-mutability]. |
| `expected a local variable` | The [AST exporter][variable-export] uses the state flag of each declaration. The [Solidity reader](../syntax/solidityImportLib.sml) sends parameters, members of structs and block-local declarations to `declaration false`, and direct state declarations to `declaration true`. |
| `expected a state variable` | The [contract parser][contract-parser] creates state variables for all direct variable declarations. The [Solidity reader](../syntax/solidityImportLib.sml) sends only those to `declaration true`. |
| `external function type identifiers` | An external function type's identifier lists its parameter and return identifiers ([identifier][types-3078], [lists][types-228]), all escaped ([escape][types-264]), which [`normalize_type_id`](../syntax/solidityImportLib.sml#L338-L384) reads. |
| `function scopes` | A function's scope is its contract or source unit ([Scoper][scoper-46]), and the reader imports functions only from the bases and the libraries it lists ([functions](../syntax/solidityImportLib.sml#L2913-L2920)). |
| `gasleft takes no arguments` | The global declaration for `gasleft` takes no arguments ([global declarations][global]). The [call checker][call-arity] requires the declared arity. |
| `generic catch requires zero parameters or one bytes memory parameter` | The [try checker][catch] enforces exactly this signature for a generic catch. |
| `getter selector` | The [declaration exporter][variable-export] writes a selector for each public state variable. [Selector generation][selector] emits a four-byte identifier. |
| `global built-in identifiers and calls` | The [global context][this-global] gives `this` an ordinary value, handled by the reader. Magic names and `super` have [no mobile type][magic-type], as do [special functions][function-mobile]. Discarded names and member receivers use their own reader paths. The [source-unit reader](../syntax/solidityImportLib.sml#L3118-L3123) [strips grouping from magic receivers](../syntax/solidityImportLib.sml#L883-L915) before member dispatch. Every accepted global callee reaches one of the [reader's builtin branches](../syntax/solidityImportLib.sml#L1353-L1502) after unwrapping parentheses. solc [rejects the deprecated names][deprecated-globals] `now`, `sha3` and `suicide`, including in discarded expressions. See [compiler witnesses](../tests/test_solc_frontend_guards.py) and [discarded global names](../testdata/differential/no_value_statements.sol). |
| `hex fields` | The exporter writes selectors and hex literal values with `toHex` ([selector-export][selector-export], [solidity-literal][solidity-literal]); an address literal passed the [scanner][hex-scanner] and [type checker][address-literal-type]. A code object is hex but for [link placeholders][export-bytecode], a boundary. |
| `immutable types` | Immutables are of value type other than external functions ([immutables][typechecker-507]), which [`immutable_variable`](../syntax/solidityImportScript.sml#L1516-L1526) admits. |
| `immutable variables are not supported` | The [declaration checker][var-mutability] limits immutables to state variables. The [Solidity reader](../syntax/solidityImportLib.sml) permits immutables on its state path. Constants are handled by `constant_declaration`. |
| `implicit constructor arguments` | The [constructor function type][create-type] has zero parameters when no constructor is declared, and the [call checker][call-arity] requires that arity. |
| `importer inputs have the expected node kind` | solc's AST classes give each child field one node class ([structs][ast-781], [parameter lists][ast-907]), which the reader expects there. |
| `initial values only on state and file-level variables` | Only state, constant and file-level variable declarations take an initial value in the AST ([state variables][parser-462], [locals][parser-918]); a local's value is the statement's ([declaration](../syntax/solidityImportLib.sml#L525-L543)). |
| `initializers are imported variables` | Initializers come from the bases' non-constant variable declarations ([initializers](../syntax/solidityImportLib.sml#L2562-L2566)), which are the state variables and immutables the reader imports. |
| `internalFunctionIDs key …` | The [AST exporter][internal-ids] always uses the decimal ID of the function definition as the object key. |
| `inline assembly identifier source ranges` | [External references][asm-external-range] and [Yul identifiers][asm-identifier-json] describe the same identifier. The reference uses the native location and the Yul node's [`src` uses the origin][asm-json-src]. The [inline resolver][asm-resolver] asserts their equality. See [compiler witnesses](../tests/test_solc_frontend_guards.py). |
| `inline assembly names resolve once per block` | The [resolver][asm-resolver] performs lookup in one Solidity scope for the block and rejects multiple matches (4718). It computes the suffix from the spelling, so every retained occurrence of a spelling has the same declaration and suffix. The [type checker][asm-typechecker] drops Yul-local references from the external table. See [compiler witnesses](../tests/test_solc_frontend_guards.py). |
| `inline assembly reference suffixes` | The [resolver][asm-resolver] recognizes only `.slot`, `.offset`, `.length`, `.address` and `.selector`. The [exporter][asm-external-range] omits an empty suffix. See [compiler witnesses](../tests/test_solc_frontend_guards.py). |
| `invalid address literal` | The [scanner][hex-scanner] requires a hex digit immediately after `0x`, and the [syntax checker][number-separators] rejects trailing or doubled underscores. The [literal classifier][address-literal] identifies hex address candidates. The [type checker][address-literal-type] requires exactly 40 digits after removing separators for a successful address literal. Other numeric literals get a [rational type][literal-type]. The [AST exporter][solidity-literal] preserves the spelling, and the importer removes the separators before checking the length. |
| `invalid boolean literal …` | The [Yul converter][yul-literal] validates the literal before exporting. A boolean's hint must match `true` or `false`, the only values also emitted by [the formatter][yul-format] without a hint ([Yul validation][yul-bool]). |
| `IR object layout` | The IR of a contract is its creation object holding its runtime object `<name>_deployed` ([IR generator][irgenerator-125], [names][common-82]). |
| `keccak256 takes one argument` | The global declaration for `keccak256` takes one argument ([global declarations][global]). The [call checker][call-arity] requires the declared arity. |
| `library function kind` | Solc rejects [constructors][library-ctor], [fallback][library-fallback] and [receive][library-receive] in libraries. The [function-kind exporter][function-export] marks ordinary functions as `function` and reached file-level functions as `freeFunction`. The [reader](../syntax/solidityImportLib.sml#L132-L135) maps both to `FunctionKind`. |
| `library member kinds` | A library holds functions, events, errors, structs, enums, constants and `using` directives ([members][contract-parser]), which [`contract`](../syntax/solidityImportLib.sml#L2710-L2726) reads. |
| `library variables are not supported` | The [reader's declaration table](../syntax/solidityImportLib.sml#L3011-L3021) includes both library and file-level variables. Solc requires constants in [libraries][library-state] and at [file scope][var-mutability]. |
| `linearization` | The [resolver][c3] puts the contract itself at the head of the inheritance merge input. It reports an error if the merge yields no result. The importer keeps that order. |
| `literal does not fit 256 bits: …` | [Yul validation][yul-number] rejects hints larger than 256 bits and no-hint numbers already have u256 values. The [converter][yul-literal] validates them before emission. |
| `malformed src` | Both the [Solidity exporter][src] and [Yul converter][yul-src] format this field as three colon-separated decimal integers, including `-1` for unavailable fields. This reason is for a malformed field, while negative integers are checked separately. |
| `malformed storage slot` | The [storage layout exporter][layout-slot] serializes the u256 slot with `.str()`, which `storage_entry` in the [Solidity reader](../syntax/solidityImportLib.sml) reads as a decimal integer. |
| `malformed struct layout size` | The [storage layout exporter][layout] serializes the byte count as a decimal u256 string. |
| `message parts` | `creation bytecode` and `runtime bytecode` name the code in `contract_code`'s messages and are no message of their own ([Solidity reader](../syntax/solidityImportLib.sml)). |
| `modifier has no declaring contract` | `contract` in the [Solidity reader](../syntax/solidityImportLib.sml) gets its modifier definitions from bases or reached library members, both taken from the same declared contracts the scope lookup searches. The [exporter][contract-export] includes each contract's direct nodes. |
| `modifier scope` | A contract invokes only modifiers of its linearization ([modifiers][typechecker-619]), and the reader scopes each modifier by its declaring contract ([modifiers](../syntax/solidityImportLib.sml#L2615-L2619)). |
| `more than one default case` | The [Yul parser][yul-default] rejects a second default. The [converter][yul-switch] copies existing cases and their empty values. [Switch simplification][yul-switch-optim] removes cases and checks for an existing default before it transforms the case list. |
| `named arguments` | The checker admits named arguments only when they name every parameter of the callee once, and the callee is a declaration with parameter names ([named arguments][typechecker-2455], [declaration types][types-2865]). |
| `named arguments need a declaration's own function type` | Named arguments need parameter names, which only a declaration's own function type keeps ([named arguments][typechecker-2546], [mobile types][types-3514]). |
| `new takes one argument` | The `expr` branch follows the earlier handling of contract creation and therefore sees only array allocation. The [array creation type][array-new] has one parameter and the [call checker][call-arity] checks the arity. |
| `nodes imported once` | The reader builds each contract's declarations from disjoint node sets ([declarations](../syntax/solidityImportLib.sml#L2872-L2920)) and gives synthesized nodes ids above the compilation's ([fresh ids](../syntax/solidityImportLib.sml#L250-L255)); only a bodyless modifier's placeholder body reuses its modifier's id ([`modifier`](../syntax/solidityImportLib.sml#L2264-L2274)), which the 0.9.0 [modifier parser][modifier-body] rules out by requiring an implementation. |
| `nonnegative AST numbers` | Node ids and source locations are nonnegative ([ids][parser-54], [locations][astjsonexporter-121]). Built-in declarations have negative ids ([globals][globalcontext-42]), which the reader routes away from [`mk_num`](../syntax/solidityImportLib.sml#L86-L88) ([built-ins](../syntax/solidityImportLib.sml#L229-L230)). |
| `nonpositive array length` | The [declaration checker][array-length] rejects zero and negative dimensions on `ArrayTypeName`. |
| `not a hex digit: …` | Yul string payloads are exported with `toHex` ([converter][yul-literal]). A numeric hex hint must pass [Yul literal validation][yul-number]. |
| `not an integer: …` | [Yul validation][yul-number] requires a valid decimal or hex hint. `word_term` in the [Yul reader](../syntax/yulImportLib.sml) selects the hex parser for a hex hint. [The Yul formatter][yul-format] emits a decimal u256 when there is no hint. |
| `odd hex string length …` | The [AST exporter][solidity-literal] serializes strings from bytes. The [selector exporter][selector-export] uses [four bytes][selector] for errors, as for functions and getters, and [32 bytes][uint256-hex] for events. The importer checks address length before decoding. The [bytecode exporter][export-bytecode] emits either two digits per byte or a fixed 40-character link placeholder. |
| `odd number of hex digits: …` | The [Yul converter][yul-literal] produces string payloads with `toHex`, two digits per byte. |
| `only public state variables can override functions` | The [Solidity parser][var-override] only allows an override specifier in a state variable declaration. The [override checker][public-override] rejects one on a nonpublic variable. Both declaration readers enforce the same rule. |
| `only struct user-defined types are supported` | The [declaration checker][udt] enumerates struct, enum, contract, and user-defined value types. `type_name` in the [Solidity reader](../syntax/solidityImportLib.sml) selects the last three separately before its struct fallback. |
| `operator tokens` | The parser builds a `BinaryOperation` from the [binary operator tokens][binary-tokens] and an `Assignment` from the [assignment tokens][assignment-tokens]; the attribute rows list those solc emits, all in the [Solidity reader](../syntax/solidityImportLib.sml)'s operator tables but `>>>` and `>>>=`. |
| `Panic catch requires one uint256 parameter` | The [try checker][catch] requires exactly one `uint256` parameter for a Panic catch. |
| `parameter scopes` | Each declaration's scope is its innermost enclosing scope opener ([Scoper][scoper-46]); parameter lists are not scope openers ([events][ast-1303]), so parameters are scoped by their declaration. |
| `positional-only callees` | Built-ins and type members have unnamed parameters ([globals][globalcontext-84]), so named arguments to them fail to map ([named arguments][typechecker-2572]), and conversions reject them ([conversions][typechecker-1865]). |
| `return without return parameters outside a modifier` | The [resolver][return-resolve] supplies the return parameter list of the current function even for a bare return. The [exporter][return-export] serializes its ID. The importer explicitly allows absence in modifier bodies. |
| `ripemd160 takes one argument` | The global declaration for `ripemd160` takes one argument ([global declarations][global]). The [call checker][call-arity] requires the declared arity. |
| `runtime code is never empty` | The runtime object's code always begins with its memory initialization ([runtime object][irgenerator-139], [memory init][irgenerator-1079]). |
| `salt on creation` | The [call-option checker][call-option] rejects salt on any target other than creation. A creation with options is read as a creation callee or as a discarded expression that evaluates the options. |
| `selector members` | `selector` is a member only of a declaration in the external interface (a public or external function, or a public state variable), a non-anonymous event or an error ([members][types-3399]). solc records that declaration on the member access ([member access][typechecker-3310], [export][astjsonexporter-958]) and exports its `functionSelector`, `eventSelector` or `errorSelector` ([functions][astjsonexporter-496], [variables][astjsonexporter-521], [events][astjsonexporter-578], [errors][astjsonexporter-597]). The same declaration carries the selector of a public library function attached by a `using` directive. A function-typed variable read as a value has a dynamic selector, which the reader reads before [`selector_bytes`](../syntax/solidityImportLib.sml#L821-L856) ([routing](../syntax/solidityImportLib.sml#L1208-L1222)), so a variable reaches it only through a getter receiver. |
| `selectors of computed values are not supported` | Only function types declare `selector` ([function members][function-members]). Every kind but `External` needs the named declaration, which only an `Identifier` or `MemberAccess` carries: a [mobile function type][function-mobile] drops it, so a [conditional][conditional-type] has none, and [call options][call-options-type] apply only to external, creation and bare calls. An `External` operand that is not a contract member is read as a function value. A one-component grouping [keeps its component's type][tuple-type], and [`without_receiver_parentheses`](../syntax/solidityImportLib.sml#L898-L915) drops it around a `.selector` operand. |
| `selfdestruct takes one argument` | The global declaration for `selfdestruct` takes one argument ([global declarations][global]). The [call checker][call-arity] requires the declared arity. |
| `sha256 takes one argument` | The global declaration for `sha256` takes one argument ([global declarations][global]). The [call checker][call-arity] requires the declared arity. |
| `state struct references` | The [declaration checker][declarationtypechecker-166] uses the resolved struct declaration for each type name, and the [AST exporter][user-defined-type-export] records that declaration ID. The reader follows struct references transitively and reads each layout type name as one nominal component, even when the name contains type syntax. A rejected candidate records its own blockers or inherits blockers from a pruned dependency. This check covers orphaned references with no declaration or blocker. |
| `storage layout entries` | solc lists state variables in linearization order ([order][types-2150]), each with its id, slot and type ([entries][storagelayout-38]), which [`storage_layout_ok`](../syntax/solidityImportScript.sml#L1720-L1732) checks. |
| `struct byte counts` | The [storage layout exporter][layout] multiplies the struct slot count by 32 in 256-bit arithmetic. The byte count remains a multiple of 32 after wrapping, and the slot count fits in 256 bits. |
| `struct field annotations` | The [declaration checker][declarationtypechecker-375] derives a member's type from its type name and gives reference members the storage-pointer location. The [declaration exporter][variable-export] uses that type for the identifier checked by `field_variable_type`. The `declared variable types` invariant supplies the corresponding `normalize_type_name` check. |
| `struct layout encoding must be inplace` | The [storage layout exporter][layout] always marks a struct record as `inplace`. |
| `struct layout members` | solc lays out a struct's members in declaration order, `inplace` ([struct entry][storagelayout-76]), which [`storage_layout_ok`](../syntax/solidityImportScript.sml#L1720-L1732) checks. |
| `struct members carry their declaration` | Each struct member is its field's declaration ([members][types-2368]), exported as the member access's `referencedDeclaration` ([export][astjsonexporter-958]). |
| `struct members kept` | [`importable_structs`](../syntax/solidityImportLib.sml#L2462-L2487) keeps only structs whose every member has a `field_variable_type`. |
| `struct scopes` | Structs may come from the target and its bases, source units (file-level structs), libraries, interfaces or other contracts. The reader adds the scopes of referenced structs from libraries, interfaces and non-base contracts to [the admitted scopes](../syntax/solidityImportLib.sml#L2771-L2789). |
| `success clause has an error name` | The [parser][try-parser] constructs the success clause with an empty name and the [exporter][try-export] copies it. |
| `super targets` | `super.f` resolves to a function of a base in the linearization ([super members][types-3937], [resolution][c3]), which [`super_targets`](../syntax/solidityImportLib.sml#L2593-L2614) finds. |
| `the linearization does not start with the contract itself` | The [resolver][c3] puts the derived contract first in the only input head preceding its direct bases. The [exporter][contract-export] serializes the resulting order. |
| `transfer and send take one argument` | Each [payable address member][address-members] has exactly one parameter. The [call checker][call-arity] requires the declared arity. |
| `transient location on a non-state variable` | The [parser][transient] sets transient location only on state declarations. The [exporter][variable-export] emits that location and the state flag. |
| `try calls are not supported` | The [type checker][try-call] sets the flag only on the direct argument of `TryStatement`. The [Solidity reader](../syntax/solidityImportLib.sml) sends that node to its own call handlers through `stmt` and uses `expr` on its operands only. |
| `try requires one to three catch clauses` | The [parser][try-parser] constructs at least one catch after the success clause. The [try checker][catch] permits only three catch kinds with at most one clause each. |
| `try supports only external function calls` | The [try checker][try-call] requires a FunctionCall of kind `functionCall` and sets its try flag, including in contract creation and library calls. |
| `type expressions` | Type-valued expressions are elementary type names ([elementary][typechecker-3938]), array types ([index][index-type]), declared type names ([declarations][ast-322]) and `super` ([super][globalcontext-160]), which conversions and `abi.decode` refuse ([conversion][typechecker-2762], [decode][typechecker-138]). |
| `type identifier parentheses` | The [AST exporter][types-264] escapes the identifier delimiters and the dollar signs inside a nominal type name. The [layout exporter][layout] uses the unescaped rich identifier, whose parentheses enclose the entire name. The reader skips the name in either encoding before normalizing the next type token. |
| `type name kinds` | Type names are elementary, user-defined, function type, mapping or array names ([type names][ast-1423]), which [`type_name`](../syntax/solidityImportLib.sml#L449-L500) reads. |
| `type takes one argument` | The [metatype checker][type-arity] requires exactly one argument. |
| `unit not among its sources` | The [standard JSON exporter][sources] writes each AST under `sources`. Regardless of selection, `import_unit` in the [Solidity reader](../syntax/solidityImportLib.sml) prepends the selected unit to the list before recording its IDs. |
| `unknown catch name …` | The [try checker][catch] accepts only a generic, Error, or Panic catch. |
| `unsupported abi.…` | The [ABI member table][abi-members] contains the five encode forms and decode. The latter is selected before the `abi_encode` branch in the [Solidity reader](../syntax/solidityImportLib.sml). |
| `unsupported address mutability …` | The [declaration checker][address-mut] allows only payable and nonpayable address types. The other site in `address_type_name` in the [Solidity reader](../syntax/solidityImportLib.sml) supplies a constant nonpayable tag. |
| `unsupported call kind …` | The [Solidity exporter][call-kinds] emits exactly the three tags handled by `expr` in the [Solidity reader](../syntax/solidityImportLib.sml). |
| `unsupported constructor mutability …` | The [Solidity exporter][function-export] uses the [four mutability tags][mutability] admitted by `mutabilities`. The no-constructor branch in `creation_call` supplies the constant nonpayable tag. |
| `unsupported contract kind …` | The [Solidity exporter][contract-kinds] emits only contract, interface and library. The [inheritance checker][inheritance-kind] prevents a library in a contract's base list, and `import_unit` filters interfaces and libraries before requiring a contract. |
| `unsupported contract member` | The [contract parser][contract-parser] only adds contract declarations covered by the Solidity reader. The storage layout specifier is emitted outside the nodes list in [the contract object][contract-export]. |
| `unsupported contract type member …` | The [metatype member table][contract-metatype] lists only creationCode, runtimeCode, name and interfaceId for contract arguments. |
| `unsupported enum type member` | The [metatype member table][enum-metatype] gives an enum argument only min and max. |
| `unsupported function kind …` | The [parser][fun-parser] constructs functions, constructors, fallback and receive declarations. The [exporter][function-export] uses those tags and the separate `freeFunction` tag, all in the importer dispatch. |
| `unsupported function type visibility` | The [declaration checker][function-type] admits only internal and external function types. |
| `unsupported literal kind …` | The [Solidity exporter][solidity-literal-kind] and [Yul converter][yul-literal] emit exactly the tags in their reader tables. The synthesised branch in `contract_type_member` in the [Solidity reader](../syntax/solidityImportLib.sml) supplies `string`. |
| `unsupported literal subdenomination` | The [parser][denom-parser] allows units only on numbers. [The type checker][denom-check] rejects years and hexadecimal denominations. The other [unit tokens][denom-tokens] are in the importer table. |
| `unsupported modifier invocation kind …` | The [exporter][modifier-kinds] writes only `modifierInvocation` and `baseConstructorSpecifier`. The importer checks the first only after filtering the second. |
| `unsupported source unit member …` | The [source parser][unit-parser] only attaches declarations covered by `import_unit` in the [Solidity reader](../syntax/solidityImportLib.sml). |
| `unsupported state mutability …` | Both uses decode the four [exported enum tags][mutability] admitted by `mutabilities` in the [Solidity reader](../syntax/solidityImportLib.sml). |
| `unsupported statement …` | The [Solidity statement classes][sol-statements] all have branches in `stmt` except `Throw`, which the [syntax checker][throw] rejects. `import_statement` covers the [Yul statement variant][yul-forms] after `import_block` handles functions. |
| `unsupported storage location …` | `variable_record` in the [Solidity reader](../syntax/solidityImportLib.sml) handles all five [location tags][locations], including default and transient before decoding the rest. |
| `unsupported subobject …` | The [Yul object exporter][yul-objects] serializes subobjects through the [object hierarchy][yul-object-types]. Its concrete nodes are `Object` and `Data`, serialized as YulObject and YulData. |
| `unsupported unary operator …` | The [parser][unary] accepts only [unary or count tokens][unary-traits] and rejects unary plus. The [unary token range][unary-tokens] and [minus][minus-token] are in `unary_operators` in the Solidity reader. |
| `unsupported user-defined value type member` | [Native member resolution][wrap] makes only wrap and unwrap functions with those kinds for user-defined value types. |
| `unsupported visibility …` | The [AST visibility conversion][visibility] emits the four names in `visibilities` in the [Solidity reader](../syntax/solidityImportLib.sml) for actual declarations. Default visibility is normalized before the [function exporter][function-export] writes it. |
| `used library members` | [`reached`](../syntax/solidityImportLib.sml#L2696-L2709) keeps a library member only if it is not an external function, and the contract's library functions are those members. |
| `user-defined value type identifiers` | A user-defined value type's identifier is `t_userDefinedValueType` with its escaped name and id ([identifier][types-2705], [escape][types-264]), and its type expression's identifier wraps it ([type type][types-3900]). |
| `user-defined value type names` | A user-defined value type expression is its name or a member naming it through a contract, library or module ([declarations][ast-322]), and the reader drops parentheses around it first ([parentheses](../syntax/solidityImportLib.sml#L890-L915), [`value_type_expression`](../syntax/solidityImportLib.sml#L918-L933)). |
| `using directive has no library or nonempty function list` | The [parser][using] always reads at least one path. The [exporter][using-export] writes a function list or a library name. |
| `wrap and unwrap receivers` | `wrap` and `unwrap` are members only of a user-defined value type's type ([members][wrap]). |
| `wrap and unwrap types` | [Native member resolution][wrap] types `wrap` from the underlying type to the user-defined value type and `unwrap` back, the function type the importer builds. |
| `wrap/unwrap takes one argument` | Both [native members][wrap] have one parameter. The [call checker][call-arity] enforces the declared arity. |
| `Yul expressions` | A Yul expression is a function call, an identifier or a literal ([Yul AST][yul-forms]). |
| `Yul JSON node kinds` | The Yul JSON writer emits only the node kinds the importer reads ([converter][asmjsonconverter-35], [objects][yul-objects]). |
| `Yul object names` | Yul object names are unique among an object's children ([object parser][objectparser-205]). |
| `Yul call resolution` | The [Yul analyzer][yul-call-analyzer] checks calls to dialect builtins and resolves identifier calls to functions in the lexical scope. The Osaka builtin table includes `callcode` and `msize`. |
| `Yul scopes` | The Yul analysis rejects two functions of the same name in one scope ([scope filler][scopefiller-118], [scopes][scope-38]). |
| `… takes one argument` | The guarded names in `low_level_call` are [address members][address-members] that take one bytes argument. The [call checker][call-arity] checks the arity. |

[abi-decode]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L94-L104
[abi-encodecall]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L2119-L2132
[abi-members]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L4299-L4361
[address-literal]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/AST.cpp#L1036-L1063
[address-literal-type]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L3787-L3816
[address-members]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L558-L573
[address-mut]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/DeclarationTypeChecker.cpp#L39-L61
[array-id]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L1721-L1739
[array-length]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/DeclarationTypeChecker.cpp#L311-L371
[array-new]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L2903-L2952
[asm-external-range]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/ASTJsonExporter.cpp#L185-L198
[asm-identifier-json]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libyul/AsmJsonConverter.cpp#L80-L86
[asm-json-src]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libyul/AsmJsonConverter.cpp#L196-L209
[asm-resolver]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/ReferencesResolver.cpp#L219-L314
[asm-typechecker]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L689-L708
[asmjsonconverter-35]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libyul/AsmJsonConverter.cpp#L35-L193
[assignment-tokens]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/liblangutil/Token.h#L89-L101
[ast-1303]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/AST.h#L1304
[ast-1423]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/AST.h#L1424-L1587
[ast-286]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/AST.cpp#L286-L296
[ast-322]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/AST.cpp#L322-L433
[ast-494]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/AST.cpp#L494-L521
[ast-522]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/AST.cpp#L522-L537
[ast-781]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/AST.h#L781-L800
[ast-907]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/AST.h#L907-L960
[astjsonexporter-121]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/ASTJsonExporter.cpp#L121-L128
[astjsonexporter-496]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/ASTJsonExporter.cpp#L495-L496
[astjsonexporter-521]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/ASTJsonExporter.cpp#L520-L521
[astjsonexporter-578]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/ASTJsonExporter.cpp#L574-L579
[astjsonexporter-597]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/ASTJsonExporter.cpp#L593-L594
[astjsonexporter-958]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/ASTJsonExporter.cpp#L954-L965
[binary-tokens]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/liblangutil/Token.h#L106-L130
[c3]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/NameAndTypeResolver.cpp#L419-L442
[c3-merge]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/NameAndTypeResolver.cpp#L445-L492
[call-arity]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L2380-L2408
[call-kinds]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/ASTJsonExporter.cpp#L1093-L1105
[call-option]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L2816-L2897
[call-options-type]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L2787-L2802
[catch]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L997-L1063
[common-82]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/codegen/ir/Common.cpp#L82-L90
[compilerstack-1572]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/interface/CompilerStack.cpp#L1559-L1586
[conditional-type]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L1309-L1370
[contract-export]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/ASTJsonExporter.cpp#L293-L315
[contract-kinds]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/ASTJsonExporter.cpp#L1077-L1090
[contract-metatype]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L4375-L4388
[contract-parser]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/parsing/Parser.cpp#L434-L476
[modifier-body]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/parsing/Parser.cpp#L964-L973
[conversion]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L1791-L1808
[create-type]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L3118-L3139
[declarationtypechecker-166]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/DeclarationTypeChecker.cpp#L166-L196
[declarationtypechecker-375]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/DeclarationTypeChecker.cpp#L375-L541
[declarationtypechecker-528]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/DeclarationTypeChecker.cpp#L528-L535
[denom-check]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L3789-L3837
[denom-parser]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/parsing/Parser.cpp#L2059-L2070
[denom-tokens]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/liblangutil/Token.h#L198-L207
[deprecated-globals]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L3725-L3770
[enum-metatype]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L4398-L4404
[enum-size]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/DeclarationTypeChecker.cpp#L63-L74
[export-bytecode]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libevmasm/LinkerObject.cpp#L49-L65
[fun-parser]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/parsing/Parser.cpp#L434-L446
[function-export]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/ASTJsonExporter.cpp#L465-L494
[function-members]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L3488-L3582
[function-mobile]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L3603-L3623
[function-type]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/DeclarationTypeChecker.cpp#L218-L230
[getter-override]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/OverrideChecker.cpp#L546-L557
[global]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/GlobalContext.cpp#L44-L104
[global-extra]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/GlobalContext.cpp#L112-L133
[globalcontext-160]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/GlobalContext.cpp#L160-L166
[globalcontext-42]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/GlobalContext.cpp#L42-L74
[globalcontext-84]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/GlobalContext.cpp#L84-L119
[hex-scanner]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/liblangutil/Scanner.cpp#L951-L966
[index-type]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L3485-L3511
[inheritance-kind]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/DeclarationTypeChecker.cpp#L585-L594
[internal-ids]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/ASTJsonExporter.cpp#L317-L323
[irgenerator-1079]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/codegen/ir/IRGenerator.cpp#L1067-L1083
[irgenerator-125]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/codegen/ir/IRGenerator.cpp#L125-L156
[irgenerator-139]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/codegen/ir/IRGenerator.cpp#L139-L148
[layout]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/interface/StorageLayout.cpp#L66-L87
[layout-slot]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/interface/StorageLayout.cpp#L49-L59
[library-ctor]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L414-L421
[library-fallback]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L1948-L1953
[library-receive]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/ContractLevelChecker.cpp#L195-L210
[library-state]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/ContractLevelChecker.cpp#L513-L523
[literal-type]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/TypeProvider.cpp#L342-L358
[locations]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/ASTJsonExporter.cpp#L1058-L1074
[magic-type]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.h#L1626-L1730
[minus-token]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/liblangutil/Token.h#L116
[modifier-kinds]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/ASTJsonExporter.cpp#L547-L560
[mutability]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/ASTEnums.h#L37-L59
[nonempty-enum]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/parsing/Parser.cpp#L769-L786
[nonempty-struct]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/SyntaxChecker.cpp#L491-L496
[number-separators]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/SyntaxChecker.cpp#L277-L304
[objectparser-205]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libyul/ObjectParser.cpp#L205-L215
[operators]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L3973-L3987
[parser-1616]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/parsing/Parser.cpp#L1592-L1646
[parser-2447]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/parsing/Parser.cpp#L2423-L2444
[parser-462]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/parsing/Parser.cpp#L462-L467
[parser-54]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/parsing/Parser.cpp#L54-L80
[parser-918]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/parsing/Parser.cpp#L918-L927
[public-override]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/OverrideChecker.cpp#L494-L502
[return-export]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/ASTJsonExporter.cpp#L785-L791
[return-resolve]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/ReferencesResolver.cpp#L228-L233
[scope-38]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libyul/Scope.cpp#L38-L75
[scopefiller-118]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libyul/ScopeFiller.cpp#L118-L160
[scoper-46]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/Scoper.cpp#L46-L56
[selector]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L3771-L3781
[selector-export]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/ASTJsonExporter.cpp#L564-L594
[sol-statements]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/AST.h#L1610-L2047
[solidity-literal]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/ASTJsonExporter.cpp#L1015-L1034
[solidity-literal-kind]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/ASTJsonExporter.cpp#L1108-L1124
[sources]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/interface/StandardCompiler.cpp#L1570-L1578
[src]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/ASTJsonExporter.cpp#L121-L127
[storagelayout-38]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/interface/StorageLayout.cpp#L38-L64
[storagelayout-76]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/interface/StorageLayout.cpp#L76-L87
[struct-export]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/ASTJsonExporter.cpp#L390-L401
[this-global]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/GlobalContext.cpp#L149-L165
[throw]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/SyntaxChecker.cpp#L266-L273
[transient]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/parsing/Parser.cpp#L892-L903
[try-call]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L932-L960
[try-export]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/ASTJsonExporter.cpp#L724-L739
[try-parser]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/parsing/Parser.cpp#L1473-L1504
[tuple-type]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L1540-L1545
[type-arity]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L189-L199
[typechecker-1196]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L1141-L1160
[typechecker-138]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L136-L183
[typechecker-1865]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L1803-L1808
[typechecker-2194]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L2119-L2198
[typechecker-2280]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L2205-L2253
[typechecker-2455]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L2380-L2525
[typechecker-2546]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L2471-L2522
[typechecker-2572]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L2497-L2521
[typechecker-2762]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L2639-L2665
[typechecker-2915]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L2786-L2801
[typechecker-2960]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L2831-L2896
[typechecker-3047]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L2910-L2919
[typechecker-3310]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L3171-L3174
[typechecker-3938]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L3780-L3782
[typechecker-496]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L471-L481
[typechecker-507]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L482-L490
[typechecker-619]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/TypeChecker.cpp#L593-L605
[types-2129]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L2149-L2161
[types-2150]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L2170-L2192
[types-223]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L247-L250
[types-228]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L252-L266
[types-2368]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L2388-L2402
[types-2637]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L2748-L2751
[types-264]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L288-L296
[types-2705]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L2816-L2819
[types-2865]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L2976-L3002
[types-3078]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L3167-L3224
[types-3399]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L3488-L3580
[types-3514]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L3603-L3622
[types-3788]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L3877-L3883
[types-3900]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L3989-L3992
[types-3937]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L4026-L4052
[types-3986]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L4075-L4095
[types-551]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L558-L563
[udt]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/DeclarationTypeChecker.cpp#L165-L195
[uint256-hex]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolutil/Numeric.h#L137-L141
[unary]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/parsing/Parser.cpp#L1882-L1913
[unary-tokens]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/liblangutil/Token.h#L132-L139
[unary-traits]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/liblangutil/Token.h#L304-L305
[unit-parser]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/parsing/Parser.cpp#L92-L159
[using]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/parsing/Parser.cpp#L1023-L1073
[using-export]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/ASTJsonExporter.cpp#L352-L386
[var-mutability]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/analysis/DeclarationTypeChecker.cpp#L381-L397
[var-override]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/parsing/Parser.cpp#L813-L869
[user-defined-type-export]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/ASTJsonExporter.cpp#L614-L621
[variable-export]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/ASTJsonExporter.cpp#L504-L521
[visibility]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/AST.h#L227-L249
[wrap]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libsolidity/ast/Types.cpp#L4109-L4134
[yul-bool]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libyul/Utilities.cpp#L197-L215
[yul-default]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libyul/AsmParser.cpp#L364-L384
[yul-format]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libyul/Utilities.cpp#L133-L149
[yul-forms]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libyul/ASTForward.h#L56-L63
[yul-literal]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libyul/AsmJsonConverter.cpp#L54-L77
[yul-literal-parser]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libyul/AsmParser.cpp#L576-L603
[yul-number]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libyul/Utilities.cpp#L179-L196
[yul-object-types]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libyul/Object.h#L50-L113
[yul-objects]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libyul/Object.cpp#L74-L115
[yul-src]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libyul/AsmJsonConverter.cpp#L196-L207
[yul-switch]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libyul/AsmJsonConverter.cpp#L152-L168
[yul-switch-optim]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libyul/optimiser/ControlFlowSimplifier.cpp#L48-L76

[yul-call-analyzer]: https://github.com/ethereum/solidity/blob/e1c1dafd1e6d72a1381810a75912492fea602ea1/libyul/AsmAnalysis.cpp#L340-L425
