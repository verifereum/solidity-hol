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
  its basis, or a site whose reachability on solc's output is not shown, whose basis is
  "reachability on solc output not shown";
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
count is off, a reason with a gap site is quoted on no row of its language,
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

- Solidity node kinds: 36 imported, 22 partial, 0 out-of-scope, 0 rejected
- Yul node kinds: 11 imported, 8 partial, 0 out-of-scope, 0 rejected
- attribute values: 101 imported, 4 partial, 2 out-of-scope, 0 rejected
- importer reasons: 187
- refusal sites: 212
- gap sites: 86
- gap sites with reachability not shown: 78
- boundary sites: 8
- guard sites: 118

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
| `ContractDefinition` | partial | `duplicate node ids`, `unsupported contract kind …`, `unsupported contract member`, `abstract contract has no bytecode`, `the linearization does not start with the contract itself`, `base contract … is not in the compilation`, `external library functions are called only through delegate calls`, `library variables are not supported`, `unsupported library member …`, `a getter can only override external functions`, `contract scope`, `linearization`, `duplicate bases`, `storage layout`, `immutable`, `initializer`, `duplicate getters`, `getter selector`, `getter type`, `base constructor parameters`, `library function kind`, `library function visibility`, `expected …`, `no deployed bytecode for …: …` | 13 | |
| `DoWhileStatement` | imported | | 0 | |
| `ElementaryTypeName` | imported | `unsupported address mutability …` | 2 | |
| `ElementaryTypeNameExpression` | partial | `unsupported expression …`, `expected …` | 0 | read as the callee of a conversion, the argument of `type(…)` or a type in `abi.decode`'s type list |
| `EmitStatement` | partial | `unsupported event name` | 0 | |
| `EnumDefinition` | imported | `enum size` | 1 | |
| `EnumValue` | imported | | 0 | |
| `ErrorDefinition` | partial | `unsupported external declaration` | 0 | |
| `EventDefinition` | partial | `unsupported external declaration`, `event parameter`, `expected …` | 0 | |
| `ExpressionStatement` | imported | | 0 | |
| `ForStatement` | imported | | 0 | |
| `FunctionCall` | partial | `try supports only external function calls`, `calls only functions declared in the compilation`, `reverts only with errors declared in the compilation`, `named arguments of a declaration outside the compilation`, `no argument named …`, `named arguments must name every parameter`, `named arguments are not supported here`, `try calls are not supported`, `blockhash takes one argument`, `blobhash takes one argument`, `ecrecover takes four arguments`, `keccak256 takes one argument`, `ripemd160 takes one argument`, `sha256 takes one argument`, `erc7201 takes one argument`, `transfer and send take one argument`, `addmod and mulmod take three arguments`, `selfdestruct takes one argument`, `gasleft takes no arguments`, `built-in … is not supported`, `unsupported built-in arguments`, `a conversion takes one argument`, `expected a type expression`, `unsupported call kind …`, `wrap/unwrap requires a user-defined value type`, `unsupported user-defined value type member`, `wrap/unwrap takes one argument`, `wrap/unwrap type annotation mismatch`, `wrap/unwrap of a fixed-point type`, `unsupported abi.…`, `abi.decode takes data and a list of types`, `abi.decode of this type is not supported`, `encodeCall takes a function and its arguments`, `abi.encodeCall of a function of this type`, `abi.encodeCall takes one argument per parameter`, `abi.encodeCall of an unnamed function`, `encodeCall of a function outside the compilation`, `unsupported encodeCall function`, `unsupported call options`, `… takes one argument`, `calls only declarations in the compilation`, `delegate call must name a public or external library function`, `external getter must name a public state variable`, `unsupported external declaration`, `unsupported state mutability …`, `unresolved super call`, `new takes one argument`, `implicit constructor arguments`, `unsupported constructor mutability …` | 33 | |
| `FunctionCallOptions` | partial | `unsupported call options`, `duplicate call options` | 1 | read as a callee, or as the function value whose `.address` or `.selector` is read |
| `FunctionDefinition` | partial | `calls only functions declared in the compilation`, `unsupported constructor mutability …`, `function scope`, `library function kind`, `library function visibility`, `unsupported function kind …`, `unsupported visibility …`, `unsupported state mutability …`, `expected …`, `parameter type`, `return type` | 8 | |
| `FunctionTypeName` | imported | `unsupported function type visibility` | 1 | |
| `Identifier` | partial | `unknown enum declaration`, `built-in … is not supported`, `unsupported user-defined value type name`, `user-defined value type annotation mismatch`, `malformed type identifier …` | 1 | |
| `IdentifierPath` | imported | | 0 | |
| `IfStatement` | imported | | 0 | |
| `ImportDirective` | imported | | 0 | skipped: the compilation's other sources are read directly |
| `IndexAccess` | partial | `array type expressions are not supported` | 0 | An array type expression is read as a conversion target or in `abi.decode`'s type list, including `uint[0]`. |
| `IndexRangeAccess` | imported | | 0 | |
| `InheritanceSpecifier` | partial | `base constructor parameters` | 0 | |
| `InlineAssembly` | partial | `no identifier at …`, `unsupported reference …`, `… names two declarations` | 0 | its Yul has its own rows |
| `Literal` | imported | `unsupported literal subdenomination`, `invalid address literal`, `invalid hex string …`, `odd hex string length …`, `unsupported literal kind …` | 5 | Address literals admit single underscores between hex digits.; reclassified: its refusals are guards and boundaries |
| `Mapping` | imported | | 0 | |
| `MemberAccess` | partial | `calls only functions declared in the compilation`, `delegate call must name a public or external library function`, `unsupported event name`, `unsupported built-in member …`, `selectors of function values are not supported`, `unsupported selector`, `selectors of computed values are not supported`, `unsupported user-defined value type name`, `user-defined value type annotation mismatch`, `unsupported contract type member …`, `unknown contract …`, `no …`, `… has unresolved links`, `empty …`, `contract variable function type annotation mismatch`, `unresolved super call`, `unsupported enum type member`, `unknown enum declaration`, `empty enum declaration`, `type takes one argument`, `… of a non-address`, `unsupported built-in member code`, `calls only declarations in the compilation`, `unsupported call options`, `missing struct field declaration` | 9 | `… of a non-address` is `balance` or `codehash`; `calls only declarations in the compilation` and `unsupported call options` fire on the callee of an external call |
| `ModifierDefinition` | partial | `modifier without a body`, `modifier has no declaring contract`, `modifier scope`, `expected …`, `modifier parameter type` | 1 | |
| `ModifierInvocation` | partial | `unsupported modifier invocation kind …`, `base constructor parameters` | 1 | |
| `NewExpression` | partial | `contract creation (new C) is not supported`, `new takes one argument`, `implicit constructor arguments`, `unknown contract …`, `no …`, `… has unresolved links`, `empty …`, `unsupported constructor mutability …` | 6 | read as a callee or discarded without a call |
| `OverrideSpecifier` | imported | `only public state variables can override functions` | 2 | |
| `ParameterList` | partial | `expected …` | 0 | |
| `PlaceholderStatement` | imported | | 0 | |
| `PragmaDirective` | imported | | 0 | skipped |
| `Return` | imported | `return without return parameters outside a modifier` | 1 | |
| `RevertStatement` | partial | `unsupported error name`, `reverts only with errors declared in the compilation` | 1 | |
| `SourceUnit` | partial | `unsupported source unit member …`, `duplicate node ids`, `unit not among its sources`, `no contract … in the source`, `expected …`, `negative number …` | 2 | |
| `StorageLayoutSpecifier` | imported | | 0 | not read: the slots come from solc's storage layout output, which follows it |
| `StructDefinition` | partial | `unsupported external declaration`, `struct layout encoding must be inplace`, `struct scope`, `empty struct`, `struct layout size`, `struct layout`, `expected …`, `struct member` | 2 | |
| `StructuredDocumentation` | imported | | 0 | ignored |
| `Throw` | imported | `unsupported statement …` | 1 | not emitted by solc 0.8 |
| `TryCatchClause` | imported | `unknown catch name …`, `Error catch requires one string memory parameter`, `Panic catch requires one uint256 parameter`, `generic catch requires zero parameters or one bytes memory parameter`, `success clause has an error name` | 5 | |
| `TryStatement` | imported | `success clause has an error name`, `try supports only external function calls`, `try requires one to three catch clauses`, `duplicate catch clauses` | 4 | |
| `TupleExpression` | imported | | 0 | |
| `UnaryOperation` | imported | `calls only functions declared in the compilation`, `unsupported unary operator …`, `an overloaded operator must name a pure free function` | 3 | reclassified: its refusals are guards and boundaries |
| `UncheckedBlock` | imported | | 0 | |
| `UserDefinedTypeName` | partial | `only struct user-defined types are supported`, `user-defined value type annotation mismatch`, `unsupported type name …` | 1 | |
| `UserDefinedValueTypeDefinition` | imported | | 0 | |
| `UsingForDirective` | imported | `using directive has no library or nonempty function list` | 1 | |
| `VariableDeclaration` | partial | `calls only functions declared in the compilation`, `library variables are not supported`, `constants are not supported`, `expected a state variable`, `expected a local variable`, `transient location on a non-state variable`, `immutable variables are not supported`, `declaration values are not supported`, `only public state variables can override functions`, `expected a constant`, `unsupported storage location …`, `a getter can only override external functions`, `external getter must name a public state variable`, `immutable`, `initializer`, `getter selector`, `getter type`, `duplicate getters`, `expected …`, `state variable type`, `constant`, `state variable of a struct the core cannot hold` | 14 | |
| `VariableDeclarationStatement` | imported | | 0 | |
| `WhileStatement` | imported | | 0 | |

## Yul node kinds

| Kind | Status | Importer reasons | Guards | Notes |
|---|---|---|---:|---|
| `YulAssignment` | imported | | 0 | |
| `YulBlock` | partial | `the runtime object's code block is empty`, `expected …` | 0 | as an IR object's runtime code |
| `YulBreak` | imported | | 0 | |
| `YulCase` | partial | `expected …` | 0 | |
| `YulCode` | partial | `expected …` | 0 | IR objects only |
| `YulContinue` | imported | | 0 | |
| `YulData` | imported | | 0 | IR objects only; its payload is not read, so code that refers to a data section fails as an unknown object |
| `YulExpressionStatement` | imported | | 0 | |
| `YulForLoop` | imported | | 0 | |
| `YulFunctionCall` | partial | `linkersymbol, the address of a linked library`, `call to …, which is neither a builtin nor a function in scope`, `the dialect does not know the builtin …` | 0 | |
| `YulFunctionDefinition` | partial | `unsupported statement …`, `duplicate function name …` | 0 | Nested definitions are hoisted after resolving lexical calls |
| `YulIdentifier` | partial | `expected …` | 0 | |
| `YulIf` | imported | | 0 | |
| `YulLeave` | imported | | 0 | |
| `YulLiteral` | imported | `invalid boolean literal …`, `unsupported literal kind …`, `not a hex digit: …`, `empty hex literal …`, `not an integer: …`, `literal does not fit 256 bits: …`, `odd number of hex digits: …` | 7 | |
| `YulObject` | partial | `expected …`, `duplicate object name …`, `missing runtime object …`, `no … for …: …` | 0 | The runtime is selected by name. Child code references use the compiled object extents in each frame |
| `YulSwitch` | imported | `more than one default case` | 1 | |
| `YulTypedName` | partial | `expected …` | 0 | |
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
| `ContractDefinition.contractKind` `library` | partial | `external library functions are called only through delegate calls`, `library variables are not supported`, `unsupported library member …`, `library function kind`, `library function visibility` | 2 | read for the functions the compilation uses |
| `ElementaryTypeName.stateMutability` `nonpayable` | imported | | 0 | |
| `ElementaryTypeName.stateMutability` `payable` | imported | | 0 | |
| `ElementaryTypeName.stateMutability` `pure` | imported | `unsupported address mutability …` | 2 | not in the language: only `address` and `address payable` |
| `ElementaryTypeName.stateMutability` `view` | imported | `unsupported address mutability …` | 2 | not in the language: only `address` and `address payable` |
| `FunctionCall.kind` `functionCall` | imported | | 0 | |
| `FunctionCall.kind` `structConstructorCall` | imported | | 0 | |
| `FunctionCall.kind` `typeConversion` | imported | | 0 | |
| `FunctionCallOptions.names` `gas` | imported | | 0 | |
| `FunctionCallOptions.names` `salt` | partial | `unsupported call options` | 0 | read on contract creation, the only call solc admits it on; an uncalled `new C{salt: …}` is refused |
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
| `FunctionDefinition.visibility` `external` | partial | `library function visibility` | 0 | in a library |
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
| `VariableDeclaration.mutability` `immutable` | partial | `immutable variables are not supported`, `immutable` | 1 | |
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
- `unsupported … …`, the general form of the decode reasons on the rows above
- `creation bytecode`, `runtime bytecode`: what the elided part of the bytecode reasons on the MemberAccess and NewExpression rows names

## Refusal sites

Each row covers the sites of one message in one owner, with their number.

### `syntax/solidityImportLib.sml`

| Owner | Reason | Sites | Class | Basis |
|---|---|---:|---|---|
| `abi_decode_call` | `abi.decode of this type is not supported` | 1 | gap | reachability on solc output not shown |
| `abi_decode_call` | `abi.decode takes data and a list of types` | 1 | guard | `abi.decode takes data and a list of types` |
| `abi_encode` | `unsupported abi.…` | 1 | guard | `unsupported abi.…` |
| `abi_encode_call` | `abi.encodeCall of a function of this type` | 1 | gap | reachability on solc output not shown |
| `abi_encode_call` | `abi.encodeCall takes one argument per parameter` | 1 | gap | reachability on solc output not shown |
| `abi_encode_call` | `encodeCall takes a function and its arguments` | 1 | guard | `encodeCall takes a function and its arguments` |
| `address_type_name` | `unsupported address mutability …` | 1 | guard | `unsupported address mutability …` |
| `argument_order` | `named arguments must name every parameter` | 1 | gap | reachability on solc output not shown |
| `argument_order` | `named arguments of a declaration outside the compilation` | 1 | gap | reachability on solc output not shown |
| `argument_order` | `no argument named …` | 1 | gap | reachability on solc output not shown |
| `array_dimension` | `array length is not a positive integer constant` | 1 | guard | `array length is not a positive integer constant` |
| `artifact_deployed_bytecode` | `no deployed bytecode for …: …` | 1 | gap | reachability on solc output not shown |
| `builtin_functions` | `blobhash takes one argument` | 1 | guard | `blobhash takes one argument` |
| `builtin_functions` | `blockhash takes one argument` | 1 | guard | `blockhash takes one argument` |
| `builtin_functions` | `ecrecover takes four arguments` | 1 | guard | `ecrecover takes four arguments` |
| `builtin_functions` | `erc7201 takes one argument` | 1 | guard | `erc7201 takes one argument` |
| `builtin_functions` | `keccak256 takes one argument` | 1 | guard | `keccak256 takes one argument` |
| `builtin_functions` | `ripemd160 takes one argument` | 1 | guard | `ripemd160 takes one argument` |
| `builtin_functions` | `sha256 takes one argument` | 1 | guard | `sha256 takes one argument` |
| `call_options` | `duplicate call options` | 1 | guard | `duplicate call options` |
| `call_options` | `unsupported call options` | 2 | gap | the `salt` branch: solc compiles an uncalled `new C{salt: …}` as an expression, which `expr` reads with no creation; the branch for other option names: reachability on solc output not shown |
| `check_using` | `using directive has no library or nonempty function list` | 1 | guard | `using directive has no library or nonempty function list` |
| `constant_declaration` | `expected a constant` | 1 | guard | `expected a constant` |
| `constant_declaration` | `only public state variables can override functions` | 1 | guard | `only public state variables can override functions` |
| `contract` | `a getter can only override external functions` | 1 | guard | `a getter can only override external functions` |
| `contract` | `base contract … is not in the compilation` | 1 | guard | `declarations in the compilation` |
| `contract` | `external library functions are called only through delegate calls` | 1 | gap | reachability on solc output not shown |
| `contract` | `internalFunctionIDs key …` | 1 | guard | `internalFunctionIDs key …` |
| `contract` | `library variables are not supported` | 1 | guard | `library variables are not supported` |
| `contract` | `modifier has no declaring contract` | 1 | guard | `modifier has no declaring contract` |
| `contract` | `state variable of a struct the core cannot hold` | 1 | gap | reachability on solc output not shown |
| `contract` | `the linearization does not start with the contract itself` | 1 | guard | `the linearization does not start with the contract itself` |
| `contract` | `unsupported contract kind …` | 1 | guard | `unsupported contract kind …` |
| `contract` | `unsupported contract member` | 1 | guard | `unsupported contract member` |
| `contract` | `unsupported library member …` | 1 | gap | reachability on solc output not shown |
| `contract_code` | `creation bytecode` | 1 | guard | `message parts` |
| `contract_code` | `empty …` | 1 | gap | reachability on solc output not shown |
| `contract_code` | `no …` | 1 | gap | reachability on solc output not shown |
| `contract_code` | `runtime bytecode` | 1 | guard | `message parts` |
| `contract_code` | `… has unresolved links` | 1 | boundary | [Unlinked libraries](frontend-boundary.md#unlinked-libraries), `tests/solidityImportTestScript.sml` |
| `contract_declaration` | `unknown contract …` | 1 | guard | `declarations in the compilation` |
| `contract_type_member` | `unsupported contract type member …` | 1 | guard | `unsupported contract type member …` |
| `contract_type_member` | `unsupported literal kind …` | 1 | guard | `unsupported literal kind …` |
| `creation_call` | `implicit constructor arguments` | 1 | guard | `implicit constructor arguments` |
| `creation_call` | `unsupported constructor mutability …` | 2 | guard | `unsupported constructor mutability …` |
| `declaration` | `constants are not supported` | 1 | guard | `constants are not supported` |
| `declaration` | `declaration values are not supported` | 1 | gap | reachability on solc output not shown |
| `declaration` | `expected a local variable` | 1 | guard | `expected a local variable` |
| `declaration` | `expected a state variable` | 1 | guard | `expected a state variable` |
| `declaration` | `immutable variables are not supported` | 1 | guard | `immutable variables are not supported` |
| `declaration` | `only public state variables can override functions` | 1 | guard | `only public state variables can override functions` |
| `declaration` | `transient location on a non-state variable` | 1 | guard | `transient location on a non-state variable` |
| `declared_encode_call` | `abi.encodeCall of an unnamed function` | 1 | gap | reachability on solc output not shown |
| `declared_encode_call` | `encodeCall of a function outside the compilation` | 1 | guard | `declarations in the compilation` |
| `declared_encode_call` | `unsupported encodeCall function` | 3 | gap | reachability on solc output not shown |
| `decode` | `unsupported … …` | 1 | guard | `decode call sites` |
| `environment_field` | `unsupported built-in member …` | 1 | gap | reachability on solc output not shown |
| `error_declaration` | `reverts only with errors declared in the compilation` | 1 | guard | `declarations in the compilation` |
| `expect` | `expected …` | 1 | gap | reachability on solc output not shown |
| `expr` | `a conversion takes one argument` | 1 | guard | `a conversion takes one argument` |
| `expr` | `addmod and mulmod take three arguments` | 1 | guard | `addmod and mulmod take three arguments` |
| `expr` | `array type expressions are not supported` | 1 | gap | reachability on solc output not shown |
| `expr` | `built-in … is not supported` | 2 | gap | built-ins with no reading |
| `expr` | `contract creation (new C) is not supported` | 1 | guard | `contract creation (new C) is not supported` |
| `expr` | `contract variable function type annotation mismatch` | 1 | gap | reachability on solc output not shown |
| `expr` | `empty enum declaration` | 1 | guard | `empty enum declaration` |
| `expr` | `expected a type expression` | 1 | gap | reachability on solc output not shown |
| `expr` | `gasleft takes no arguments` | 1 | guard | `gasleft takes no arguments` |
| `expr` | `invalid address literal` | 1 | guard | `invalid address literal` |
| `expr` | `missing struct field declaration` | 1 | gap | reachability on solc output not shown |
| `expr` | `named arguments are not supported here` | 1 | gap | reachability on solc output not shown |
| `expr` | `new takes one argument` | 1 | guard | `new takes one argument` |
| `expr` | `selfdestruct takes one argument` | 1 | guard | `selfdestruct takes one argument` |
| `expr` | `transfer and send take one argument` | 1 | guard | `transfer and send take one argument` |
| `expr` | `try calls are not supported` | 1 | guard | `try calls are not supported` |
| `expr` | `type takes one argument` | 1 | guard | `type takes one argument` |
| `expr` | `unknown enum declaration` | 1 | guard | `declarations in the compilation` |
| `expr` | `unsupported assignment operator …` | 1 | boundary+guard | [Fixed-point values](frontend-boundary.md#fixed-point-values), `tests/solidityPartialTestScript.sml`; other operators: `operator tokens` |
| `expr` | `unsupported binary operator …` | 1 | boundary+guard | [Fixed-point values](frontend-boundary.md#fixed-point-values), `tests/solidityPartialTestScript.sml`; other operators: `operator tokens` |
| `expr` | `unsupported built-in arguments` | 1 | guard | `built-in failure overloads` |
| `expr` | `unsupported built-in member code` | 1 | gap | reachability on solc output not shown |
| `expr` | `unsupported built-in member …` | 1 | gap | reachability on solc output not shown |
| `expr` | `unsupported call kind …` | 1 | guard | `unsupported call kind …` |
| `expr` | `unsupported enum type member` | 1 | guard | `unsupported enum type member` |
| `expr` | `unsupported expression …` | 1 | gap | reachability on solc output not shown |
| `expr` | `unsupported literal kind …` | 1 | guard | `unsupported literal kind …` |
| `expr` | `unsupported literal subdenomination` | 1 | guard | `unsupported literal subdenomination` |
| `expr` | `unsupported unary operator …` | 1 | guard | `unsupported unary operator …` |
| `expr` | `… of a non-address` | 1 | gap | reachability on solc output not shown |
| `external_call` | `calls only declarations in the compilation` | 1 | guard | `declarations in the compilation` |
| `external_call` | `unsupported call options` | 1 | gap | reachability on solc output not shown |
| `external_function` | `external getter must name a public state variable` | 1 | gap | reachability on solc output not shown |
| `external_function` | `unsupported external declaration` | 1 | gap | reachability on solc output not shown |
| `external_function` | `unsupported state mutability …` | 1 | guard | `unsupported state mutability …` |
| `function` | `unsupported function kind …` | 1 | guard | `unsupported function kind …` |
| `function` | `unsupported modifier invocation kind …` | 1 | guard | `unsupported modifier invocation kind …` |
| `function` | `unsupported state mutability …` | 1 | guard | `unsupported state mutability …` |
| `function` | `unsupported visibility …` | 1 | guard | `unsupported visibility …` |
| `function_declaration` | `calls only functions declared in the compilation` | 1 | guard | `declarations in the compilation` |
| `function_value_call` | `named arguments are not supported here` | 1 | gap | reachability on solc output not shown |
| `hex_bytes` | `invalid hex string …` | 1 | boundary+guard | [Unlinked libraries](frontend-boundary.md#unlinked-libraries), `tests/solidityImportTestScript.sml`; other strings: `hex fields` |
| `hex_bytes` | `odd hex string length …` | 1 | guard | `odd hex string length …` |
| `import_unit` | `abstract contract has no bytecode` | 1 | boundary | [Contract selection](frontend-boundary.md#contract-selection), `tests/solidityImportTestScript.sml` |
| `import_unit` | `no contract … in the source` | 1 | boundary | [Contract selection](frontend-boundary.md#contract-selection), `tests/solidityImportTestScript.sml` |
| `import_unit` | `unsupported contract kind …` | 1 | guard | `unsupported contract kind …` |
| `import_unit` | `unsupported source unit member …` | 1 | guard | `unsupported source unit member …` |
| `inline_assembly` | `no identifier at …` | 1 | gap | inline assembly reference forms |
| `inline_assembly` | `unsupported reference …` | 1 | gap | inline assembly reference forms |
| `inline_assembly` | `… names two declarations` | 1 | gap | one name for two declarations in one block |
| `library_function_declaration` | `delegate call must name a public or external library function` | 1 | gap | reachability on solc output not shown |
| `location` | `malformed src` | 2 | guard | `malformed src` |
| `low_level_call` | `… takes one argument` | 1 | guard | `… takes one argument` |
| `members_representable` | `a struct record without members` | 1 | guard | `a struct record without members` |
| `mk_num` | `negative number …` | 1 | gap | reachability on solc output not shown |
| `modifier` | `modifier without a body` | 1 | gap | reachability on solc output not shown |
| `normalize_type_id` | `malformed type identifier …` | 3 | gap | reachability on solc output not shown |
| `operator_call` | `an overloaded operator must name a pure free function` | 1 | guard | `an overloaded operator must name a pure free function` |
| `read_artifact` | `unsupported artifact format …` | 1 | guard | `artifact format` |
| `selector_bytes` | `selectors of computed values are not supported` | 1 | guard | `selectors of computed values are not supported` |
| `selector_bytes` | `selectors of function values are not supported` | 2 | gap | reachability on solc output not shown |
| `selector_bytes` | `unsupported selector` | 3 | gap | reachability on solc output not shown |
| `static_function_id` | `unresolved super call` | 1 | gap | reachability on solc output not shown |
| `stmt` | `Error catch requires one string memory parameter` | 1 | guard | `Error catch requires one string memory parameter` |
| `stmt` | `Panic catch requires one uint256 parameter` | 1 | guard | `Panic catch requires one uint256 parameter` |
| `stmt` | `duplicate catch clauses` | 1 | guard | `duplicate catch clauses` |
| `stmt` | `generic catch requires zero parameters or one bytes memory parameter` | 1 | guard | `generic catch requires zero parameters or one bytes memory parameter` |
| `stmt` | `return without return parameters outside a modifier` | 1 | guard | `return without return parameters outside a modifier` |
| `stmt` | `success clause has an error name` | 1 | guard | `success clause has an error name` |
| `stmt` | `try requires one to three catch clauses` | 1 | guard | `try requires one to three catch clauses` |
| `stmt` | `try supports only external function calls` | 1 | guard | `try supports only external function calls` |
| `stmt` | `unknown catch name …` | 1 | guard | `unknown catch name …` |
| `stmt` | `unsupported error name` | 1 | gap | reachability on solc output not shown |
| `stmt` | `unsupported event name` | 1 | gap | reachability on solc output not shown |
| `stmt` | `unsupported statement …` | 1 | guard | `unsupported statement …` |
| `storage_entry` | `malformed storage slot` | 1 | guard | `malformed storage slot` |
| `struct_declaration` | `malformed struct layout size` | 1 | guard | `malformed struct layout size` |
| `struct_declaration` | `struct layout encoding must be inplace` | 1 | guard | `struct layout encoding must be inplace` |
| `type_name` | `nonpositive array length` | 1 | guard | `nonpositive array length` |
| `type_name` | `only struct user-defined types are supported` | 1 | guard | `only struct user-defined types are supported` |
| `type_name` | `unsupported address mutability …` | 1 | guard | `unsupported address mutability …` |
| `type_name` | `unsupported function type visibility` | 1 | guard | `unsupported function type visibility` |
| `type_name` | `unsupported type name …` | 1 | gap | reachability on solc output not shown |
| `type_name` | `user-defined value type annotation mismatch` | 1 | gap | reachability on solc output not shown |
| `value_type_expression` | `unsupported user-defined value type name` | 1 | gap | reachability on solc output not shown |
| `value_type_expression` | `user-defined value type annotation mismatch` | 1 | gap | reachability on solc output not shown |
| `value_type_underlying` | `unknown user-defined value type …` | 1 | guard | `declarations in the compilation` |
| `variable_record` | `unsupported storage location …` | 1 | guard | `unsupported storage location …` |
| `wrap_call` | `unsupported user-defined value type member` | 1 | guard | `unsupported user-defined value type member` |
| `wrap_call` | `wrap/unwrap of a fixed-point type` | 1 | boundary | [Fixed-point values](frontend-boundary.md#fixed-point-values), `tests/solidityImportTestScript.sml` |
| `wrap_call` | `wrap/unwrap requires a user-defined value type` | 1 | gap | reachability on solc output not shown |
| `wrap_call` | `wrap/unwrap takes one argument` | 1 | guard | `wrap/unwrap takes one argument` |
| `wrap_call` | `wrap/unwrap type annotation mismatch` | 1 | guard | `wrap and unwrap types` |

### `syntax/yulImportLib.sml`

| Owner | Reason | Sites | Class | Basis |
|---|---|---:|---|---|
| `builtin_table` | `the dialect does not know the builtin …` | 1 | gap | reachability on solc output not shown |
| `child_objects` | `duplicate object name …` | 1 | gap | reachability on solc output not shown |
| `child_objects` | `unsupported subobject …` | 1 | guard | `unsupported subobject …` |
| `contract_objects` | `missing runtime object …` | 1 | gap | reachability on solc output not shown |
| `decimal_number` | `not an integer: …` | 1 | guard | `not an integer: …` |
| `expect` | `expected …` | 1 | gap | reachability on solc output not shown |
| `hex_bytes` | `odd number of hex digits: …` | 1 | guard | `odd number of hex digits: …` |
| `hex_digit` | `not a hex digit: …` | 1 | guard | `not a hex digit: …` |
| `hex_number` | `empty hex literal …` | 1 | guard | `empty hex literal …` |
| `import_block` | `duplicate function name …` | 1 | gap | reachability on solc output not shown |
| `import_call` | `call to …, which is neither a builtin nor a function in scope` | 1 | gap | reachability on solc output not shown |
| `import_call` | `linkersymbol, the address of a linked library` | 1 | boundary | [Unlinked libraries](frontend-boundary.md#unlinked-libraries), `tests/yulImportTestScript.sml` |
| `import_expr` | `unsupported expression …` | 1 | guard | `Yul expressions` |
| `import_literal` | `invalid boolean literal …` | 1 | guard | `invalid boolean literal …` |
| `import_literal` | `unsupported literal kind …` | 1 | guard | `unsupported literal kind …` |
| `import_runtime` | `the runtime object's code block is empty` | 1 | gap | reachability on solc output not shown |
| `import_runtime_artifact` | `unsupported artifact format …` | 1 | guard | `artifact format` |
| `import_statement` | `unsupported statement …` | 1 | gap | the checked-in semanticTests report still has it on a nested Yul function definition in inline assembly (`inline_assembly_embedded_function_call.sol`); the report predates the hoisting of nested functions, and the site becomes a guard once it is regenerated |
| `import_switch` | `more than one default case` | 1 | guard | `more than one default case` |
| `runtime_ast` | `no … for …: …` | 1 | gap | reachability on solc output not shown |
| `word_term` | `literal does not fit 256 bits: …` | 1 | guard | `literal does not fit 256 bits: …` |

### `syntax/solidityImportScript.sml`

| Owner | Reason | Sites | Class | Basis |
|---|---|---:|---|---|
| `contract_rejections` | `base constructor parameters` | 1 | gap | reachability on solc output not shown |
| `contract_rejections` | `constant` | 1 | gap | reachability on solc output not shown |
| `contract_rejections` | `contract scope` | 1 | guard | `contract scope` |
| `contract_rejections` | `duplicate bases` | 1 | guard | `duplicate bases` |
| `contract_rejections` | `duplicate getters` | 1 | guard | `duplicate getters` |
| `contract_rejections` | `enum size` | 1 | guard | `enum size` |
| `contract_rejections` | `event parameter` | 1 | gap | reachability on solc output not shown |
| `contract_rejections` | `getter selector` | 1 | guard | `getter selector` |
| `contract_rejections` | `getter type` | 1 | gap | reachability on solc output not shown |
| `contract_rejections` | `immutable` | 1 | gap | reachability on solc output not shown |
| `contract_rejections` | `initializer` | 1 | gap | reachability on solc output not shown |
| `contract_rejections` | `library function kind` | 1 | guard | `library function kind` |
| `contract_rejections` | `library function visibility` | 1 | gap | reachability on solc output not shown |
| `contract_rejections` | `linearization` | 1 | guard | `linearization` |
| `contract_rejections` | `modifier parameter type` | 1 | gap | reachability on solc output not shown |
| `contract_rejections` | `modifier scope` | 1 | gap | reachability on solc output not shown |
| `contract_rejections` | `state variable type` | 1 | gap | reachability on solc output not shown |
| `contract_rejections` | `storage layout` | 1 | gap | reachability on solc output not shown |
| `function_header_rejections` | `function scope` | 1 | gap | reachability on solc output not shown |
| `function_header_rejections` | `parameter type` | 1 | gap | reachability on solc output not shown |
| `function_header_rejections` | `return type` | 1 | gap | reachability on solc output not shown |
| `struct_rejections` | `empty struct` | 1 | guard | `empty struct` |
| `struct_rejections` | `struct layout` | 1 | gap | reachability on solc output not shown |
| `struct_rejections` | `struct layout size` | 1 | gap | reachability on solc output not shown |
| `struct_rejections` | `struct member` | 1 | gap | reachability on solc output not shown |
| `struct_rejections` | `struct scope` | 1 | gap | reachability on solc output not shown |
| `unit_rejections` | `duplicate node ids` | 1 | gap | reachability on solc output not shown |
| `unit_rejections` | `unit not among its sources` | 1 | guard | `unit not among its sources` |

## Shared reasons

These messages have guard sites and sites of another class, so a message
alone does not tell which fired. A semanticTests line is built by the
messages that match it with the most fixed text; it counts against the guards
when all their sites are guards or boundary+guard, so a boundary+guard
message firing on compiled tests is a gap.

- `invalid hex string …`
- `unsupported assignment operator …`
- `unsupported binary operator …`
- `unsupported expression …`
- `unsupported statement …`

## Producer invariants

Checked scope: `f401782df49be312ea4ef52a2d467cf5183b5906`, `solc-0.8.37-via-ir-osaka-optimized.json@41af5411c357fd4010ec0608060f5b7475c842716b4479239d85841b644795ab`, `solc-0.8.37-via-ir-osaka.json@0461373008686e5f3be86caabda2a343135b966b394809da3c2caa0e3c152dbb`.

Each invariant holds for successful compiler output under those profiles.
Older entries are named by the reason they cover.

| Invariant | Statement |
|---|---|
| `a conversion takes one argument` | Explicit conversions require exactly one argument ([conversion][conversion]). |
| `a getter can only override external functions` | A public variable may override only an external function. Error 5225 covers the visibility check ([getter override][getter-override]). |
| `a struct record without members` | The [struct AST exporter][struct-export] supplies the declaration to [`struct_declaration`](../syntax/solidityImportLib.sml#L2251-L2286), which always sets the HOL record's `struct_members` field. [`members_representable`](../syntax/solidityImportLib.sml#L2386-L2391) looks up that field. |
| `abi.decode takes data and a list of types` | The ABI decode checker enforces the two-argument shape before the importer reads the type expression ([decode][abi-decode]). |
| `addmod and mulmod take three arguments` | Both builtins have exactly three parameters in [the global declaration table][global]. The [call checker][call-arity] requires the declared arity. |
| `an overloaded operator must name a pure free function` | User-defined operator resolution rejects anything other than a pure free function ([operator definitions][operators]). |
| `array length is not a positive integer constant` | The [declaration checker][array-length] and [array type expression checker][index-type] require integer constants. The [array identifier][array-id] supplies the evaluated dimension for a non-rational length on a declaration. |
| `blobhash takes one argument` | The global declaration for `blobhash` takes one argument ([Osaka globals][global-extra]). The [call checker][call-arity] requires the declared arity. |
| `blockhash takes one argument` | The global declaration for `blockhash` takes one argument ([global declarations][global]). The [call checker][call-arity] requires the declared arity. |
| `built-in failure overloads` | `require` takes a condition and an optional string or error, `assert` a condition, and `revert` nothing or a string ([global declarations][global]); the [call checker][call-arity] requires a declared overload. `require` with an error is read before this check. |
| `constants are not supported` | The [declaration checker][var-mutability] permits constants only at source-unit or state scope. The [Solidity reader](../syntax/solidityImportLib.sml) handles those in the constant table before calling `declaration` for mutable state and local declarations. |
| `contract creation (new C) is not supported` | The [type checker][array-new] requires a user-defined new type to name a contract. In the [Solidity reader](../syntax/solidityImportLib.sml), `expr` routes every such new callee to `creation_call` before the array allocation branch can see it. |
| `contract scope` | The [exporter][contract-export] writes the declaration's source unit scope. In the [Solidity reader](../syntax/solidityImportLib.sml), `import_unit` imports the contract only from that source unit's own nodes. |
| `declarations in the compilation` | The output carries the AST of every source ([sources][sources]), and solc declares functions, errors, events, structs, enums, user-defined value types and contracts only at file or contract level ([unit-parser][unit-parser], [contract-parser][contract-parser]), the levels the [Solidity reader](../syntax/solidityImportLib.sml)'s declaration tables hold. Each lookup takes an id that solc resolved to a declaration of the kind it looks up. |
| `decode call sites` | `decode` raises only for its callers, each counted as its own `unsupported <what> …` site ([Solidity reader](../syntax/solidityImportLib.sml)). |
| `duplicate bases` | The [C3 merge][c3-merge] removes each selected base from all lists before the next selection. `contract` in the [Solidity reader](../syntax/solidityImportLib.sml) deduplicates extra scopes and filters inherited declarations out of them. |
| `duplicate call options` | The [call-option checker][call-option] rejects unknown options and uses a separate duplicate check for each of gas, value and salt. |
| `duplicate catch clauses` | The [try checker][catch] rejects a second catch of any of the three allowed kinds. |
| `duplicate getters` | `contract` in the [Solidity reader](../syntax/solidityImportLib.sml) collects one getter per declared variable in the unique [C3 base list][c3-merge]. |
| `ecrecover takes four arguments` | The global declaration for `ecrecover` takes four arguments ([global declarations][global]). The [call checker][call-arity] requires the declared arity. |
| `empty enum declaration` | The [parser][nonempty-enum] rejects an enum with no members. |
| `empty hex literal …` | The [scanner][hex-scanner] requires a digit after `0x` and the [Yul parser][yul-literal-parser] rejects incomplete number tokens. The [Yul converter][yul-literal] exports numeric hints as parsed or formats an unhinted u256 in decimal. |
| `empty struct` | The [syntax checker][nonempty-struct] rejects all empty structs. |
| `encodeCall takes a function and its arguments` | The [encodeCall checker][abi-encodecall] requires exactly two arguments. |
| `enum size` | The [parser][nonempty-enum] rejects an empty enum. The [declaration checker][enum-size] rejects more than 256 members. |
| `erc7201 takes one argument` | The [global declaration][global] takes one argument, and the [call checker][call-arity] requires the declared arity. |
| `Error catch requires one string memory parameter` | The [try checker][catch] requires exactly one `string memory` parameter for an Error catch. |
| `expected a constant` | The inputs to `constant_declaration` are base declarations filtered by their [constant flag][variable-export] and reached declarations from a library or file scope. Solc requires constants in [libraries][library-state] and at [file scope][var-mutability]. |
| `expected a local variable` | The [AST exporter][variable-export] uses the state flag of each declaration. The [Solidity reader](../syntax/solidityImportLib.sml) sends parameters, members of structs and block-local declarations to `declaration false`, and direct state declarations to `declaration true`. |
| `expected a state variable` | The [contract parser][contract-parser] creates state variables for all direct variable declarations. The [Solidity reader](../syntax/solidityImportLib.sml) sends only those to `declaration true`. |
| `gasleft takes no arguments` | The global declaration for `gasleft` takes no arguments ([global declarations][global]). The [call checker][call-arity] requires the declared arity. |
| `generic catch requires zero parameters or one bytes memory parameter` | The [try checker][catch] enforces exactly this signature for a generic catch. |
| `getter selector` | The [declaration exporter][variable-export] writes a selector for each public state variable. [Selector generation][selector] emits a four-byte identifier. |
| `hex fields` | The exporter writes selectors and hex literal values with `toHex` ([selector-export][selector-export], [solidity-literal][solidity-literal]); an address literal passed the [scanner][hex-scanner] and [type checker][address-literal-type]. A code object is hex but for [link placeholders][export-bytecode], a boundary. |
| `immutable variables are not supported` | The [declaration checker][var-mutability] limits immutables to state variables. The [Solidity reader](../syntax/solidityImportLib.sml) permits immutables on its state path. Constants are handled by `constant_declaration`. |
| `implicit constructor arguments` | The [constructor function type][create-type] has zero parameters when no constructor is declared, and the [call checker][call-arity] requires that arity. |
| `internalFunctionIDs key …` | The [AST exporter][internal-ids] always uses the decimal ID of the function definition as the object key. |
| `invalid address literal` | The [scanner][hex-scanner] requires a hex digit immediately after `0x`, and the [syntax checker][number-separators] rejects trailing or doubled underscores. The [literal classifier][address-literal] identifies hex address candidates. The [type checker][address-literal-type] requires exactly 40 digits after removing separators for a successful address literal. Other numeric literals get a [rational type][literal-type]. The [AST exporter][solidity-literal] preserves the spelling, and the importer removes the separators before checking the length. |
| `invalid boolean literal …` | The [Yul converter][yul-literal] validates the literal before exporting. A boolean's hint must match `true` or `false`, the only values also emitted by [the formatter][yul-format] without a hint ([Yul validation][yul-bool]). |
| `keccak256 takes one argument` | The global declaration for `keccak256` takes one argument ([global declarations][global]). The [call checker][call-arity] requires the declared arity. |
| `library function kind` | Solc rejects [constructors][library-ctor], [fallback][library-fallback] and [receive][library-receive] in libraries. The [function-kind exporter][function-export] marks ordinary functions as `function` and reached file-level functions as `freeFunction`. The [reader](../syntax/solidityImportLib.sml#L127-L134) maps both to `FunctionKind`. |
| `library variables are not supported` | The [reader's declaration table](../syntax/solidityImportLib.sml#L2933-L2942) includes both library and file-level variables. Solc requires constants in [libraries][library-state] and at [file scope][var-mutability]. |
| `linearization` | The [resolver][c3] puts the contract itself at the head of the inheritance merge input. It reports an error if the merge yields no result. The importer keeps that order. |
| `literal does not fit 256 bits: …` | [Yul validation][yul-number] rejects hints larger than 256 bits and no-hint numbers already have u256 values. The [converter][yul-literal] validates them before emission. |
| `malformed src` | Both the [Solidity exporter][src] and [Yul converter][yul-src] format this field as three colon-separated decimal integers, including `-1` for unavailable fields. This reason is for a malformed field, while negative integers are checked separately. |
| `malformed storage slot` | The [storage layout exporter][layout-slot] serializes the u256 slot with `.str()`, which `storage_entry` in the [Solidity reader](../syntax/solidityImportLib.sml) reads as a decimal integer. |
| `malformed struct layout size` | The [storage layout exporter][layout] serializes the byte count as a decimal u256 string. |
| `artifact format` | Both artifact exporters write `format` as `solidity-hol-solc-artifact-v1` ([artifact exporter](../tools/export_solc_artifacts.py#L227-L228), [Yul exporter](../tools/export_solc_yul.py#L62)). |
| `message parts` | `creation bytecode` and `runtime bytecode` name the code in `contract_code`'s messages and are no message of their own ([Solidity reader](../syntax/solidityImportLib.sml)). |
| `modifier has no declaring contract` | `contract` in the [Solidity reader](../syntax/solidityImportLib.sml) gets its modifier definitions from bases or reached library members, both taken from the same declared contracts the scope lookup searches. The [exporter][contract-export] includes each contract's direct nodes. |
| `more than one default case` | The [Yul parser][yul-default] rejects a second default. The [converter][yul-switch] copies existing cases and their empty values. [Switch simplification][yul-switch-optim] removes cases and checks for an existing default before it transforms the case list. |
| `new takes one argument` | The `expr` branch follows the earlier handling of contract creation and therefore sees only array allocation. The [array creation type][array-new] has one parameter and the [call checker][call-arity] checks the arity. |
| `nonpositive array length` | The [declaration checker][array-length] rejects zero and negative dimensions on `ArrayTypeName`. |
| `not a hex digit: …` | Yul string payloads are exported with `toHex` ([converter][yul-literal]). A numeric hex hint must pass [Yul literal validation][yul-number]. |
| `not an integer: …` | [Yul validation][yul-number] requires a valid decimal or hex hint. `word_term` in the [Yul reader](../syntax/yulImportLib.sml) selects the hex parser for a hex hint. [The Yul formatter][yul-format] emits a decimal u256 when there is no hint. |
| `odd hex string length …` | The [AST exporter][solidity-literal] serializes strings from bytes. The [selector exporter][selector-export] uses [four bytes][selector] for errors, as for functions and getters, and [32 bytes][uint256-hex] for events. The importer checks address length before decoding. The [bytecode exporter][export-bytecode] emits either two digits per byte or a fixed 40-character link placeholder. |
| `odd number of hex digits: …` | The [Yul converter][yul-literal] produces string payloads with `toHex`, two digits per byte. |
| `only public state variables can override functions` | The [Solidity parser][var-override] only allows an override specifier in a state variable declaration. The [override checker][public-override] rejects one on a nonpublic variable. Both declaration readers enforce the same rule. |
| `only struct user-defined types are supported` | The [declaration checker][udt] enumerates struct, enum, contract, and user-defined value types. `type_name` in the [Solidity reader](../syntax/solidityImportLib.sml) selects the last three separately before its struct fallback. |
| `operator tokens` | The parser builds a `BinaryOperation` from the [binary operator tokens][binary-tokens] and an `Assignment` from the [assignment tokens][assignment-tokens]; the attribute rows list those solc emits, all in the [Solidity reader](../syntax/solidityImportLib.sml)'s operator tables but `>>>` and `>>>=`. |
| `Panic catch requires one uint256 parameter` | The [try checker][catch] requires exactly one `uint256` parameter for a Panic catch. |
| `return without return parameters outside a modifier` | The [resolver][return-resolve] supplies the return parameter list of the current function even for a bare return. The [exporter][return-export] serializes its ID. The importer explicitly allows absence in modifier bodies. |
| `ripemd160 takes one argument` | The global declaration for `ripemd160` takes one argument ([global declarations][global]). The [call checker][call-arity] requires the declared arity. |
| `selectors of computed values are not supported` | Only function types declare `selector` ([function members][function-members]). Every kind but `External` needs the named declaration, which only an `Identifier` or `MemberAccess` carries: a [mobile function type][function-mobile] drops it, so a [conditional][conditional-type] has none, and [call options][call-options-type] apply only to external, creation and bare calls. An `External` operand that is not a contract member is read as a function value. A one-component grouping [keeps its component's type][tuple-type], and [`without_receiver_parentheses`](../syntax/solidityImportLib.sml#L863-L880) drops it around a `.selector` operand. |
| `selfdestruct takes one argument` | The global declaration for `selfdestruct` takes one argument ([global declarations][global]). The [call checker][call-arity] requires the declared arity. |
| `sha256 takes one argument` | The global declaration for `sha256` takes one argument ([global declarations][global]). The [call checker][call-arity] requires the declared arity. |
| `struct layout encoding must be inplace` | The [storage layout exporter][layout] always marks a struct record as `inplace`. |
| `success clause has an error name` | The [parser][try-parser] constructs the success clause with an empty name and the [exporter][try-export] copies it. |
| `the linearization does not start with the contract itself` | The [resolver][c3] puts the derived contract first in the only input head preceding its direct bases. The [exporter][contract-export] serializes the resulting order. |
| `transfer and send take one argument` | Each [payable address member][address-members] has exactly one parameter. The [call checker][call-arity] requires the declared arity. |
| `transient location on a non-state variable` | The [parser][transient] sets transient location only on state declarations. The [exporter][variable-export] emits that location and the state flag. |
| `try calls are not supported` | The [type checker][try-call] sets the flag only on the direct argument of `TryStatement`. The [Solidity reader](../syntax/solidityImportLib.sml) sends that node to its own call handlers through `stmt` and uses `expr` on its operands only. |
| `try requires one to three catch clauses` | The [parser][try-parser] constructs at least one catch after the success clause. The [try checker][catch] permits only three catch kinds with at most one clause each. |
| `try supports only external function calls` | The [try checker][try-call] requires a FunctionCall of kind `functionCall` and sets its try flag, including in contract creation and library calls. |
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
| `using directive has no library or nonempty function list` | The [parser][using] always reads at least one path. The [exporter][using-export] writes a function list or a library name. |
| `wrap and unwrap types` | [Native member resolution][wrap] types `wrap` from the underlying type to the user-defined value type and `unwrap` back, the function type the importer builds. |
| `wrap/unwrap takes one argument` | Both [native members][wrap] have one parameter. The [call checker][call-arity] enforces the declared arity. |
| `Yul expressions` | A Yul expression is a function call, an identifier or a literal ([Yul AST][yul-forms]). |
| `… takes one argument` | The guarded names in `low_level_call` are [address members][address-members] that take one bytes argument. The [call checker][call-arity] checks the arity. |

[abi-decode]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/TypeChecker.cpp#L96-L106
[abi-encodecall]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/TypeChecker.cpp#L2194-L2207
[abi-members]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/Types.cpp#L4210-L4272
[address-literal]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/AST.cpp#L1060-L1087
[address-literal-type]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/TypeChecker.cpp#L3946-L3975
[address-members]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/Types.cpp#L551-L566
[address-mut]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/DeclarationTypeChecker.cpp#L39-L61
[array-id]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/Types.cpp#L1680-L1698
[array-length]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/DeclarationTypeChecker.cpp#L311-L371
[array-new]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/TypeChecker.cpp#L3039-L3089
[assignment-tokens]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/liblangutil/Token.h#L89-L101
[binary-tokens]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/liblangutil/Token.h#L106-L130
[c3]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/NameAndTypeResolver.cpp#L419-L442
[c3-merge]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/NameAndTypeResolver.cpp#L445-L492
[call-arity]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/TypeChecker.cpp#L2455-L2483
[call-kinds]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/ASTJsonExporter.cpp#L1097-L1109
[call-option]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/TypeChecker.cpp#L2945-L3026
[call-options-type]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/TypeChecker.cpp#L2916-L2931
[catch]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/TypeChecker.cpp#L1035-L1118
[conditional-type]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/TypeChecker.cpp#L1364-L1426
[contract-export]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/ASTJsonExporter.cpp#L294-L316
[contract-kinds]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/ASTJsonExporter.cpp#L1081-L1094
[contract-metatype]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/Types.cpp#L4286-L4299
[contract-parser]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/parsing/Parser.cpp#L434-L476
[conversion]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/TypeChecker.cpp#L1853-L1870
[create-type]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/Types.cpp#L3007-L3028
[denom-check]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/TypeChecker.cpp#L3948-L3996
[denom-parser]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/parsing/Parser.cpp#L2083-L2094
[denom-tokens]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/liblangutil/Token.h#L198-L207
[enum-metatype]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/Types.cpp#L4309-L4315
[enum-size]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/DeclarationTypeChecker.cpp#L63-L74
[export-bytecode]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libevmasm/LinkerObject.cpp#L49-L65
[fun-parser]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/parsing/Parser.cpp#L434-L446
[function-export]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/ASTJsonExporter.cpp#L466-L495
[function-members]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/Types.cpp#L3399-L3493
[function-mobile]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/Types.cpp#L3514-L3534
[function-type]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/DeclarationTypeChecker.cpp#L218-L230
[getter-override]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/OverrideChecker.cpp#L556-L567
[global]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/GlobalContext.cpp#L44-L104
[global-extra]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/GlobalContext.cpp#L112-L133
[hex-scanner]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/liblangutil/Scanner.cpp#L951-L966
[index-type]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/TypeChecker.cpp#L3631-L3657
[inheritance-kind]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/DeclarationTypeChecker.cpp#L585-L594
[internal-ids]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/ASTJsonExporter.cpp#L318-L324
[layout]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/interface/StorageLayout.cpp#L66-L87
[layout-slot]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/interface/StorageLayout.cpp#L49-L59
[library-ctor]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/TypeChecker.cpp#L439-L446
[library-fallback]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/TypeChecker.cpp#L2021-L2026
[library-receive]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/ContractLevelChecker.cpp#L197-L212
[library-state]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/ContractLevelChecker.cpp#L519-L529
[literal-type]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/TypeProvider.cpp#L342-L358
[locations]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/ASTJsonExporter.cpp#L1062-L1078
[minus-token]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/liblangutil/Token.h#L116
[modifier-kinds]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/ASTJsonExporter.cpp#L551-L564
[mutability]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/ASTEnums.h#L37-L59
[nonempty-enum]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/parsing/Parser.cpp#L769-L786
[nonempty-struct]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/SyntaxChecker.cpp#L526-L531
[number-separators]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/SyntaxChecker.cpp#L312-L339
[operators]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/TypeChecker.cpp#L4133-L4147
[public-override]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/OverrideChecker.cpp#L498-L506
[return-export]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/ASTJsonExporter.cpp#L789-L795
[return-resolve]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/ReferencesResolver.cpp#L228-L233
[selector]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/Types.cpp#L3682-L3692
[selector-export]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/ASTJsonExporter.cpp#L568-L598
[sol-statements]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/AST.h#L1609-L2046
[solidity-literal]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/ASTJsonExporter.cpp#L1019-L1038
[solidity-literal-kind]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/ASTJsonExporter.cpp#L1112-L1128
[sources]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/interface/StandardCompiler.cpp#L1593-L1601
[src]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/ASTJsonExporter.cpp#L121-L127
[struct-export]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/ASTJsonExporter.cpp#L391-L402
[throw]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/SyntaxChecker.cpp#L301-L308
[transient]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/parsing/Parser.cpp#L892-L903
[try-call]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/TypeChecker.cpp#L967-L995
[try-export]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/ASTJsonExporter.cpp#L728-L743
[try-parser]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/parsing/Parser.cpp#L1497-L1528
[tuple-type]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/TypeChecker.cpp#L1598-L1603
[type-arity]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/TypeChecker.cpp#L187-L197
[udt]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/DeclarationTypeChecker.cpp#L165-L195
[uint256-hex]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolutil/Numeric.h#L137-L141
[unary]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/parsing/Parser.cpp#L1906-L1937
[unary-tokens]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/liblangutil/Token.h#L132-L139
[unary-traits]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/liblangutil/Token.h#L304-L305
[unit-parser]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/parsing/Parser.cpp#L92-L159
[using]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/parsing/Parser.cpp#L1047-L1097
[using-export]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/ASTJsonExporter.cpp#L353-L387
[var-mutability]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/analysis/DeclarationTypeChecker.cpp#L381-L397
[var-override]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/parsing/Parser.cpp#L813-L869
[variable-export]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/ASTJsonExporter.cpp#L505-L522
[visibility]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/AST.h#L227-L249
[wrap]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libsolidity/ast/Types.cpp#L4020-L4045
[yul-bool]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libyul/Utilities.cpp#L197-L215
[yul-default]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libyul/AsmParser.cpp#L364-L384
[yul-format]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libyul/Utilities.cpp#L133-L149
[yul-forms]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libyul/ASTForward.h#L56-L63
[yul-literal]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libyul/AsmJsonConverter.cpp#L54-L77
[yul-literal-parser]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libyul/AsmParser.cpp#L576-L603
[yul-number]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libyul/Utilities.cpp#L179-L196
[yul-object-types]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libyul/Object.h#L51-L111
[yul-objects]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libyul/Object.cpp#L72-L113
[yul-src]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libyul/AsmJsonConverter.cpp#L196-L207
[yul-switch]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libyul/AsmJsonConverter.cpp#L152-L168
[yul-switch-optim]: https://github.com/ethereum/solidity/blob/f401782df49be312ea4ef52a2d467cf5183b5906/libyul/optimiser/ControlFlowSimplifier.cpp#L48-L76
