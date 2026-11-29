# Import coverage by solc AST node kind

This table says, for every node kind the pinned solc can put in its JSON AST
and every value of the kind-valued attributes the importer branches on,
whether the importer (`syntax/solidityImportLib.sml`, `syntax/yulImportLib.sml`
and the source check `valid_src_unit` in `syntax/solidityImportScript.sml`)
reads it:

- **imported**: the importer accepts every node of this kind, or every node
  with this value, without raising a reason of its own; it reads most of
  them, and the few it skips carry nothing the semantics needs, as their
  notes say;
- **partial**: it reads some and rejects others, with the reasons quoted;
- **rejected**: it rejects every one, with the reasons quoted.

Reasons are quoted as the importer raises them, `…` standing for a part it
computes (a node kind, a name, a value). A reason may be quoted on more than
one row; the rows a reason is listed on are those where it can fire, chosen
by hand, since which node a check fails on is decided at import time. An
attribute value's row says whether the importer admits the value itself;
the node carrying it can still be rejected for another reason, listed on the
node kind's row. Reasons the elaborator and the core raise later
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
kind or value has no row, a row names none, a row's status disagrees with its
quotes, a message the importer sources build is quoted nowhere, a quote is
not one of those messages, or the summary is stale. After a repin, regenerate the
list with

```sh
tools/solc_ast_kinds.py --solc /path/to/solidity
```

(a checkout of the solidity repository holding the `SOLIDITY_PIN` commit)
and update the rows the test reports.

## Summary

- Solidity node kinds: 22 imported, 35 partial, 1 rejected
- Yul node kinds: 13 imported, 6 partial, 0 rejected
- attribute values: 85 imported, 15 partial, 7 rejected
- importer reasons: 189

## Solidity node kinds

| Kind | Status | Importer reasons | Notes |
|---|---|---|---|
| `ArrayTypeName` | partial | `array length is not a positive integer constant`, `nonpositive array length` | |
| `Assignment` | partial | `unsupported assignment operator …`, `try/catch through an external function value` | the last as the callee of a `try` |
| `BinaryOperation` | partial | `calls only functions declared in the compilation`, `unsupported binary operator …`, `an overloaded operator must name a pure free function` | |
| `Block` | imported | | |
| `Break` | imported | | |
| `Conditional` | partial | `try/catch through an external function value` | as the callee of a `try` |
| `Continue` | imported | | |
| `ContractDefinition` | partial | `duplicate node ids`, `unsupported contract kind …`, `unsupported contract member`, `abstract contract has no bytecode`, `the linearization does not start with the contract itself`, `base contract … is not in the compilation`, `external library functions are called only through delegate calls`, `library variables are not supported`, `unsupported library member …`, `a getter can only override external functions`, `state variable of a struct the core cannot hold`, `contract scope`, `linearization`, `duplicate bases`, `storage layout`, `state variable type`, `constant`, `immutable`, `initializer`, `duplicate getters`, `getter selector`, `getter type`, `base constructor parameters`, `library function kind`, `library function visibility` | |
| `DoWhileStatement` | imported | | |
| `ElementaryTypeName` | partial | `unsupported address mutability …` | |
| `ElementaryTypeNameExpression` | partial | `unsupported expression …` | read as the callee of a conversion, the argument of `type(…)` or a type in `abi.decode`'s type list |
| `EmitStatement` | partial | `unsupported event name` | |
| `EnumDefinition` | partial | `enum size` | |
| `EnumValue` | imported | | |
| `ErrorDefinition` | partial | `unsupported external declaration` | |
| `EventDefinition` | partial | `unsupported external declaration`, `event parameter` | |
| `ExpressionStatement` | imported | | |
| `ForStatement` | imported | | |
| `FunctionCall` | partial | `try supports only external function calls`, `calls only functions declared in the compilation`, `reverts only with errors declared in the compilation`, `named arguments of a declaration outside the compilation`, `no argument named …`, `named arguments must name every parameter`, `named arguments are not supported here`, `try calls are not supported`, `blockhash takes one argument`, `blobhash takes one argument`, `ecrecover takes four arguments`, `keccak256 takes one argument`, `ripemd160 takes one argument`, `sha256 takes one argument`, `erc7201 takes one argument`, `transfer takes one argument`, `addmod and mulmod take three arguments`, `selfdestruct takes one argument`, `gasleft takes no arguments`, `built-in … is not supported`, `unsupported built-in arguments`, `a conversion takes one argument`, `unsupported call kind …`, `wrap/unwrap requires a user-defined value type`, `unsupported user-defined value type member`, `wrap/unwrap takes one argument`, `wrap/unwrap type annotation mismatch`, `unsupported abi.…`, `abi.decode takes data and a list of types`, `abi.decode of this type is not supported`, `encodeCall takes a function and its arguments`, `abi.encodeCall of a function of this type`, `abi.encodeCall takes one argument per parameter`, `abi.encodeCall of an unnamed function`, `abi.encodeCall through a computed receiver is not supported`, `abi.encodeCall through a constant receiver is not supported`, `encodeCall of a function outside the compilation`, `unsupported encodeCall function`, `abi.encodeCall of a getter is not supported`, `unsupported call options`, `… takes one argument`, `try/catch through an external function value`, `try on a library call is not supported`, `calls only declarations in the compilation`, `delegate call must name a public or external library function`, `external getter must name a public state variable`, `unsupported external declaration`, `unsupported state mutability …`, `super outside a function body is not supported`, `new takes one argument`, `implicit constructor arguments`, `unsupported constructor mutability …` | |
| `FunctionCallOptions` | partial | `unsupported call options`, `duplicate call options`, `unsupported expression …` | read as a callee |
| `FunctionDefinition` | partial | `calls only functions declared in the compilation`, `unsupported constructor mutability …`, `function scope`, `parameter type`, `return type`, `library function kind`, `library function visibility`, `unsupported function kind …`, `unsupported visibility …`, `unsupported state mutability …` | |
| `FunctionTypeName` | partial | `unsupported function type visibility` | |
| `Identifier` | partial | `unknown enum declaration`, `built-in … is not supported`, `unsupported user-defined value type name`, `user-defined value type annotation mismatch`, `try/catch through an external function value` | the last as the callee of a `try` |
| `IdentifierPath` | imported | | |
| `IfStatement` | imported | | |
| `ImportDirective` | imported | | skipped: the compilation's other sources are read directly |
| `IndexAccess` | partial | `array type expressions are not supported`, `array type with a length that reads a constant variable`, `try/catch through an external function value` | the second in an expression statement, the last as the callee of a `try` |
| `IndexRangeAccess` | imported | | |
| `InheritanceSpecifier` | partial | `base constructor parameters` | |
| `InlineAssembly` | partial | `no identifier at …`, `unsupported reference …`, `… names two declarations` | its Yul has its own rows |
| `Literal` | partial | `unsupported literal subdenomination`, `invalid address literal`, `invalid hex string …`, `odd hex string length …`, `unsupported literal kind …` | |
| `Mapping` | imported | | |
| `MemberAccess` | partial | `calls only functions declared in the compilation`, `delegate call must name a public or external library function`, `unsupported event name`, `unsupported built-in member …`, `selectors of function values are not supported`, `unsupported selector`, `selectors of computed values are not supported`, `unsupported user-defined value type name`, `user-defined value type annotation mismatch`, `unsupported contract type member …`, `unknown contract …`, `no …`, `… has unresolved links`, `empty …`, `contract variable function type annotation mismatch`, `super outside a function body is not supported`, `an attached function is supported only as a callee`, `unsupported enum type member`, `unknown enum declaration`, `empty enum declaration`, `type takes one argument`, `… of a non-address`, `unsupported built-in member code`, `calls only declarations in the compilation`, `unsupported call options`, `try/catch through an external function value`, `try on a library call is not supported` | `… of a non-address` is `balance` or `codehash`; the last four fire on the callee of an external call |
| `ModifierDefinition` | partial | `modifier without a body`, `modifier parameter type` | |
| `ModifierInvocation` | partial | `unsupported modifier invocation kind …`, `base constructor parameters` | |
| `NewExpression` | partial | `contract creation (new C) is not supported`, `new takes one argument`, `implicit constructor arguments`, `unsupported expression …`, `unknown contract …`, `no …`, `… has unresolved links`, `empty …`, `unsupported constructor mutability …` | read as a callee |
| `OverrideSpecifier` | partial | `only public state variables can override functions` | |
| `ParameterList` | imported | | |
| `PlaceholderStatement` | imported | | |
| `PragmaDirective` | imported | | skipped |
| `Return` | partial | `return without return parameters outside a modifier` | |
| `RevertStatement` | partial | `unsupported error name`, `reverts only with errors declared in the compilation` | |
| `SourceUnit` | partial | `unsupported source unit member …`, `duplicate node ids`, `unit not among its sources`, `no contract … in the source` | |
| `StorageLayoutSpecifier` | imported | | not read: the slots come from solc's storage layout output, which follows it |
| `StructDefinition` | partial | `unsupported external declaration`, `struct layout encoding must be inplace`, `struct scope`, `empty struct`, `struct member`, `struct layout size`, `struct layout` | |
| `StructuredDocumentation` | imported | | ignored |
| `Throw` | rejected | `unsupported statement …` | not emitted by solc 0.8 |
| `TryCatchClause` | partial | `unknown catch name …`, `Error catch requires one string memory parameter`, `Panic catch requires one uint256 parameter`, `generic catch requires zero parameters or one bytes memory parameter`, `success clause has an error name` | |
| `TryStatement` | partial | `success clause has an error name`, `try supports only external function calls`, `try requires one to three catch clauses`, `duplicate catch clauses`, `try/catch through an external function value`, `try on a library call is not supported` | |
| `TupleExpression` | imported | | |
| `UnaryOperation` | partial | `calls only functions declared in the compilation`, `unsupported unary operator …`, `an overloaded operator must name a pure free function` | |
| `UncheckedBlock` | imported | | |
| `UserDefinedTypeName` | partial | `only struct user-defined types are supported`, `user-defined value type annotation mismatch` | |
| `UserDefinedValueTypeDefinition` | imported | | |
| `UsingForDirective` | partial | `using directive has no library or nonempty function list` | |
| `VariableDeclaration` | partial | `calls only functions declared in the compilation`, `library variables are not supported`, `constants are not supported`, `expected a state variable`, `expected a local variable`, `transient location on a non-state variable`, `immutable variables are not supported`, `declaration values are not supported`, `only public state variables can override functions`, `expected a constant`, `unsupported storage location …`, `a getter can only override external functions`, `state variable of a struct the core cannot hold`, `external getter must name a public state variable`, `state variable type`, `constant`, `immutable`, `initializer`, `getter selector`, `getter type`, `duplicate getters` | |
| `VariableDeclarationStatement` | imported | | |
| `WhileStatement` | imported | | |

## Yul node kinds

| Kind | Status | Importer reasons | Notes |
|---|---|---|---|
| `YulAssignment` | imported | | |
| `YulBlock` | partial | `the runtime object's code block is empty` | as an IR object's runtime code |
| `YulBreak` | imported | | |
| `YulCase` | imported | | |
| `YulCode` | imported | | IR objects only |
| `YulContinue` | imported | | |
| `YulData` | imported | | IR objects only; its payload is not read, so code that refers to a data section fails as an unknown object |
| `YulExpressionStatement` | imported | | |
| `YulForLoop` | imported | | |
| `YulFunctionCall` | partial | `linkersymbol, the address of a linked library`, `call to …, which is neither a builtin nor a function the object defines` | |
| `YulFunctionDefinition` | partial | `unsupported statement YulFunctionDefinition` | below the top level of a code block |
| `YulIdentifier` | imported | | |
| `YulIf` | imported | | |
| `YulLeave` | imported | | |
| `YulLiteral` | partial | `invalid boolean literal …`, `unsupported literal kind …`, `not a hex digit: …`, `empty hex literal …`, `not an integer: …`, `literal does not fit 256 bits: …`, `odd number of hex digits: …` | |
| `YulObject` | partial | `expected exactly one subobject, the runtime object`, `the runtime object's code block is empty`, `duplicate object name`, `expected …` | IR objects only; `expected …` is `expected YulData`, for an object nested in the runtime object, as solc nests the contracts a contract creates |
| `YulSwitch` | partial | `more than one default case` | |
| `YulTypedName` | imported | | |
| `YulVariableDeclaration` | imported | | |

## Attribute values

| Attribute | Status | Importer reasons | Notes |
|---|---|---|---|
| `Assignment.operator` `=` | imported | | |
| `Assignment.operator` `+=` | imported | | |
| `Assignment.operator` `-=` | imported | | |
| `Assignment.operator` `*=` | imported | | |
| `Assignment.operator` `/=` | imported | | |
| `Assignment.operator` `%=` | imported | | |
| `Assignment.operator` `&=` | imported | | |
| `Assignment.operator` `\|=` | imported | | |
| `Assignment.operator` `^=` | imported | | |
| `Assignment.operator` `<<=` | imported | | |
| `Assignment.operator` `>>=` | imported | | |
| `Assignment.operator` `>>>=` | rejected | `unsupported assignment operator …` | not in the language |
| `BinaryOperation.operator` `+` | imported | | |
| `BinaryOperation.operator` `-` | imported | | |
| `BinaryOperation.operator` `*` | imported | | |
| `BinaryOperation.operator` `/` | imported | | |
| `BinaryOperation.operator` `%` | imported | | |
| `BinaryOperation.operator` `**` | imported | | |
| `BinaryOperation.operator` `&` | imported | | |
| `BinaryOperation.operator` `\|` | imported | | |
| `BinaryOperation.operator` `^` | imported | | |
| `BinaryOperation.operator` `<<` | imported | | |
| `BinaryOperation.operator` `>>` | imported | | |
| `BinaryOperation.operator` `>>>` | rejected | `unsupported binary operator …` | not in the language |
| `BinaryOperation.operator` `&&` | imported | | |
| `BinaryOperation.operator` `\|\|` | imported | | |
| `BinaryOperation.operator` `==` | imported | | |
| `BinaryOperation.operator` `!=` | imported | | |
| `BinaryOperation.operator` `<` | imported | | |
| `BinaryOperation.operator` `<=` | imported | | |
| `BinaryOperation.operator` `>` | imported | | |
| `BinaryOperation.operator` `>=` | imported | | |
| `ContractDefinition.contractKind` `contract` | imported | | |
| `ContractDefinition.contractKind` `interface` | imported | | |
| `ContractDefinition.contractKind` `library` | partial | `external library functions are called only through delegate calls`, `library variables are not supported`, `unsupported library member …`, `library function kind`, `library function visibility` | read for the functions the compilation uses |
| `ElementaryTypeName.stateMutability` `nonpayable` | imported | | |
| `ElementaryTypeName.stateMutability` `payable` | imported | | |
| `ElementaryTypeName.stateMutability` `pure` | rejected | `unsupported address mutability …` | not in the language: only `address` and `address payable` |
| `ElementaryTypeName.stateMutability` `view` | rejected | `unsupported address mutability …` | not in the language: only `address` and `address payable` |
| `FunctionCall.kind` `functionCall` | imported | | |
| `FunctionCall.kind` `structConstructorCall` | imported | | |
| `FunctionCall.kind` `typeConversion` | imported | | |
| `FunctionCallOptions.names` `gas` | imported | | |
| `FunctionCallOptions.names` `salt` | partial | `unsupported call options` | read on contract creation, the only call solc admits it on |
| `FunctionCallOptions.names` `value` | imported | | |
| `FunctionDefinition.kind` `constructor` | partial | `library function kind` | in a library |
| `FunctionDefinition.kind` `fallback` | partial | `library function kind` | in a library |
| `FunctionDefinition.kind` `freeFunction` | imported | | |
| `FunctionDefinition.kind` `function` | imported | | |
| `FunctionDefinition.kind` `receive` | partial | `library function kind` | in a library |
| `FunctionDefinition.stateMutability` `nonpayable` | imported | | |
| `FunctionDefinition.stateMutability` `payable` | imported | | |
| `FunctionDefinition.stateMutability` `pure` | imported | | |
| `FunctionDefinition.stateMutability` `view` | imported | | |
| `FunctionDefinition.visibility` `external` | partial | `library function visibility` | in a library |
| `FunctionDefinition.visibility` `internal` | imported | | |
| `FunctionDefinition.visibility` `private` | imported | | |
| `FunctionDefinition.visibility` `public` | imported | | |
| `FunctionTypeName.visibility` `external` | imported | | |
| `FunctionTypeName.visibility` `internal` | imported | | |
| `FunctionTypeName.visibility` `private` | rejected | `unsupported function type visibility` | not in the language |
| `FunctionTypeName.visibility` `public` | rejected | `unsupported function type visibility` | not in the language |
| `InlineAssembly.externalReferences.suffix` `address` | imported | | |
| `InlineAssembly.externalReferences.suffix` `length` | imported | | |
| `InlineAssembly.externalReferences.suffix` `offset` | imported | | |
| `InlineAssembly.externalReferences.suffix` `selector` | imported | | |
| `InlineAssembly.externalReferences.suffix` `slot` | imported | | |
| `Literal.kind` `bool` | imported | | |
| `Literal.kind` `hexString` | imported | | |
| `Literal.kind` `number` | imported | | |
| `Literal.kind` `string` | imported | | |
| `Literal.kind` `unicodeString` | imported | | |
| `Literal.subdenomination` `wei` | imported | | |
| `Literal.subdenomination` `gwei` | imported | | |
| `Literal.subdenomination` `ether` | imported | | |
| `Literal.subdenomination` `seconds` | imported | | |
| `Literal.subdenomination` `minutes` | imported | | |
| `Literal.subdenomination` `hours` | imported | | |
| `Literal.subdenomination` `days` | imported | | |
| `Literal.subdenomination` `weeks` | imported | | |
| `Literal.subdenomination` `years` | rejected | `unsupported literal subdenomination` | not in the language |
| `ModifierInvocation.kind` `baseConstructorSpecifier` | imported | | read with the contract |
| `ModifierInvocation.kind` `modifierInvocation` | imported | | |
| `TryCatchClause.errorName` `""` | partial | `generic catch requires zero parameters or one bytes memory parameter` | `catch { … }` and `catch (bytes memory …)` |
| `TryCatchClause.errorName` `Error` | partial | `Error catch requires one string memory parameter` | |
| `TryCatchClause.errorName` `Panic` | partial | `Panic catch requires one uint256 parameter` | |
| `UnaryOperation.operator` `!` | imported | | |
| `UnaryOperation.operator` `++` | imported | | |
| `UnaryOperation.operator` `-` | imported | | |
| `UnaryOperation.operator` `--` | imported | | |
| `UnaryOperation.operator` `delete` | imported | | |
| `UnaryOperation.operator` `~` | imported | | |
| `VariableDeclaration.mutability` `constant` | partial | `constants are not supported`, `constant` | |
| `VariableDeclaration.mutability` `immutable` | partial | `immutable variables are not supported`, `immutable` | |
| `VariableDeclaration.mutability` `mutable` | imported | | |
| `VariableDeclaration.storageLocation` `calldata` | imported | | |
| `VariableDeclaration.storageLocation` `default` | imported | | |
| `VariableDeclaration.storageLocation` `memory` | imported | | |
| `VariableDeclaration.storageLocation` `storage` | imported | | |
| `VariableDeclaration.storageLocation` `transient` | partial | `transient location on a non-state variable` | |
| `VariableDeclaration.visibility` `external` | partial | `only public state variables can override functions` | |
| `VariableDeclaration.visibility` `internal` | partial | `only public state variables can override functions` | |
| `VariableDeclaration.visibility` `private` | partial | `only public state variables can override functions` | |
| `VariableDeclaration.visibility` `public` | imported | | |
| `YulLiteral.kind` `bool` | imported | | |
| `YulLiteral.kind` `number` | imported | | |
| `YulLiteral.kind` `string` | imported | | |

## Reasons tied to no node kind

Malformed or missing compiler output, the artifact readers, and the parts of the reasons above that the rows leave general:

- `malformed src`
- `negative number …`
- `malformed type identifier …`
- `unknown user-defined value type …`
- `unsupported type name …`
- `expected …`
- `malformed storage slot`
- `malformed struct layout size`
- `missing struct field declaration`
- `internalFunctionIDs key …`
- `a struct record without members`
- `unsupported artifact format …`
- `no deployed bytecode for …: …`
- `no … for …: …`
- `the dialect does not know the builtin …`
- `unsupported … …`, the general form of the decode reasons on the rows above
- `creation bytecode`, `runtime bytecode`: what the elided part of the bytecode reasons on the MemberAccess and NewExpression rows names
