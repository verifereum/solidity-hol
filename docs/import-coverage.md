# Import coverage by solc AST node kind

This table says, for every node kind the pinned solc can put in its JSON AST
and every value of the kind-valued attributes the importer branches on,
whether the importer has an active rejection reason for it. The importer
includes the Solidity and Yul readers and the `valid_src_unit` source check.

- **imported** covers a row with no active reason, including a value the
  checked compiler cannot emit successfully. Notes identify nodes skipped
  during import.
- **partial** covers a row where an active reason can still reject some shapes
  or its reachability remains open.
- **rejected** covers a row where an active reason rejects every shape.

Reasons are quoted as the importer raises them, `…` standing for a part it
computes (a node kind, a name, a value). A reason may be quoted on more than
one row. This association is chosen by hand from the sites that raise it.
Every reason is active unless it appears in the
[exclusion table](#reasons-excluded-on-pinned-compiler-output). An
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
active reasons, a message the importer sources build is quoted nowhere, a
quote is not one of those messages, or the summary is stale. An exclusion
must match the checked pin, profiles and source-site count and carry a
compiler source citation. After a repin, recheck the evidence and regenerate
the list with

```sh
tools/solc_ast_kinds.py --solc /path/to/solidity
```

(a checkout of the solidity repository holding the `SOLIDITY_PIN` commit)
and update the rows the test reports.

## Summary

- Solidity node kinds: 33 imported, 25 partial, 0 rejected
- Yul node kinds: 17 imported, 2 partial, 0 rejected
- attribute values: 101 imported, 4 partial, 2 rejected
- importer reasons: 187
- active importer reasons: 93
- excluded importer reasons: 94

## Solidity node kinds

| Kind | Status | Importer reasons | Notes |
|---|---|---|---|
| `ArrayTypeName` | imported | `array length is not a positive integer constant`, `nonpositive array length` | The [declaration checker][array-length] rejects zero and negative lengths. |
| `Assignment` | partial | `unsupported assignment operator …` | |
| `BinaryOperation` | partial | `calls only functions declared in the compilation`, `unsupported binary operator …`, `an overloaded operator must name a pure free function` | |
| `Block` | imported | | |
| `Break` | imported | | |
| `Conditional` | imported | | |
| `Continue` | imported | | |
| `ContractDefinition` | partial | `duplicate node ids`, `unsupported contract kind …`, `unsupported contract member`, `abstract contract has no bytecode`, `the linearization does not start with the contract itself`, `base contract … is not in the compilation`, `external library functions are called only through delegate calls`, `library variables are not supported`, `unsupported library member …`, `a getter can only override external functions`, `contract scope`, `linearization`, `duplicate bases`, `storage layout`, `immutable`, `initializer`, `duplicate getters`, `getter selector`, `getter type`, `base constructor parameters`, `library function kind`, `library function visibility` | |
| `DoWhileStatement` | imported | | |
| `ElementaryTypeName` | imported | `unsupported address mutability …` | |
| `ElementaryTypeNameExpression` | partial | `unsupported expression …` | read as the callee of a conversion, the argument of `type(…)` or a type in `abi.decode`'s type list |
| `EmitStatement` | partial | `unsupported event name` | |
| `EnumDefinition` | imported | `enum size` | |
| `EnumValue` | imported | | |
| `ErrorDefinition` | partial | `unsupported external declaration` | |
| `EventDefinition` | partial | `unsupported external declaration`, `event parameter` | |
| `ExpressionStatement` | imported | | |
| `ForStatement` | imported | | |
| `FunctionCall` | partial | `try supports only external function calls`, `calls only functions declared in the compilation`, `reverts only with errors declared in the compilation`, `named arguments of a declaration outside the compilation`, `no argument named …`, `named arguments must name every parameter`, `named arguments are not supported here`, `try calls are not supported`, `blockhash takes one argument`, `blobhash takes one argument`, `ecrecover takes four arguments`, `keccak256 takes one argument`, `ripemd160 takes one argument`, `sha256 takes one argument`, `erc7201 takes one argument`, `transfer and send take one argument`, `addmod and mulmod take three arguments`, `selfdestruct takes one argument`, `gasleft takes no arguments`, `built-in … is not supported`, `unsupported built-in arguments`, `a conversion takes one argument`, `expected a type expression`, `unsupported call kind …`, `wrap/unwrap requires a user-defined value type`, `unsupported user-defined value type member`, `wrap/unwrap takes one argument`, `wrap/unwrap type annotation mismatch`, `wrap/unwrap of a fixed-point type`, `unsupported abi.…`, `abi.decode takes data and a list of types`, `abi.decode of this type is not supported`, `encodeCall takes a function and its arguments`, `abi.encodeCall of a function of this type`, `abi.encodeCall takes one argument per parameter`, `abi.encodeCall of an unnamed function`, `encodeCall of a function outside the compilation`, `unsupported encodeCall function`, `unsupported call options`, `… takes one argument`, `calls only declarations in the compilation`, `delegate call must name a public or external library function`, `external getter must name a public state variable`, `unsupported external declaration`, `unsupported state mutability …`, `unresolved super call`, `new takes one argument`, `implicit constructor arguments`, `unsupported constructor mutability …` | |
| `FunctionCallOptions` | partial | `unsupported call options`, `duplicate call options` | read as a callee, or as the function value whose `.address` or `.selector` is read |
| `FunctionDefinition` | partial | `calls only functions declared in the compilation`, `unsupported constructor mutability …`, `function scope`, `library function kind`, `library function visibility`, `unsupported function kind …`, `unsupported visibility …`, `unsupported state mutability …` | |
| `FunctionTypeName` | imported | `unsupported function type visibility` | |
| `Identifier` | partial | `unknown enum declaration`, `built-in … is not supported`, `unsupported user-defined value type name`, `user-defined value type annotation mismatch` | |
| `IdentifierPath` | imported | | |
| `IfStatement` | imported | | |
| `ImportDirective` | imported | | skipped: the compilation's other sources are read directly |
| `IndexAccess` | partial | `array type expressions are not supported` | An array type expression is read as a conversion target or in `abi.decode`'s type list, including `uint[0]`. |
| `IndexRangeAccess` | imported | | |
| `InheritanceSpecifier` | partial | `base constructor parameters` | |
| `InlineAssembly` | partial | `no identifier at …`, `unsupported reference …`, `… names two declarations` | its Yul has its own rows |
| `Literal` | partial | `unsupported literal subdenomination`, `invalid address literal`, `invalid hex string …`, `odd hex string length …`, `unsupported literal kind …` | Address literals admit single underscores between hex digits. |
| `Mapping` | imported | | |
| `MemberAccess` | partial | `calls only functions declared in the compilation`, `delegate call must name a public or external library function`, `unsupported event name`, `unsupported built-in member …`, `selectors of function values are not supported`, `unsupported selector`, `selectors of computed values are not supported`, `unsupported user-defined value type name`, `user-defined value type annotation mismatch`, `unsupported contract type member …`, `unknown contract …`, `no …`, `… has unresolved links`, `empty …`, `contract variable function type annotation mismatch`, `unresolved super call`, `unsupported enum type member`, `unknown enum declaration`, `empty enum declaration`, `type takes one argument`, `… of a non-address`, `unsupported built-in member code`, `calls only declarations in the compilation`, `unsupported call options` | `… of a non-address` is `balance` or `codehash`; the last two fire on the callee of an external call |
| `ModifierDefinition` | partial | `modifier without a body`, `modifier has no declaring contract`, `modifier scope` | |
| `ModifierInvocation` | partial | `unsupported modifier invocation kind …`, `base constructor parameters` | |
| `NewExpression` | partial | `contract creation (new C) is not supported`, `new takes one argument`, `implicit constructor arguments`, `unknown contract …`, `no …`, `… has unresolved links`, `empty …`, `unsupported constructor mutability …` | read as a callee or discarded without a call |
| `OverrideSpecifier` | imported | `only public state variables can override functions` | |
| `ParameterList` | imported | | |
| `PlaceholderStatement` | imported | | |
| `PragmaDirective` | imported | | skipped |
| `Return` | imported | `return without return parameters outside a modifier` | |
| `RevertStatement` | partial | `unsupported error name`, `reverts only with errors declared in the compilation` | |
| `SourceUnit` | partial | `unsupported source unit member …`, `duplicate node ids`, `unit not among its sources`, `no contract … in the source` | |
| `StorageLayoutSpecifier` | imported | | not read: the slots come from solc's storage layout output, which follows it |
| `StructDefinition` | partial | `unsupported external declaration`, `struct layout encoding must be inplace`, `struct scope`, `empty struct`, `struct layout size`, `struct layout` | |
| `StructuredDocumentation` | imported | | ignored |
| `Throw` | imported | `unsupported statement …` | not emitted by solc 0.8 |
| `TryCatchClause` | imported | `unknown catch name …`, `Error catch requires one string memory parameter`, `Panic catch requires one uint256 parameter`, `generic catch requires zero parameters or one bytes memory parameter`, `success clause has an error name` | |
| `TryStatement` | imported | `success clause has an error name`, `try supports only external function calls`, `try requires one to three catch clauses`, `duplicate catch clauses` | |
| `TupleExpression` | imported | | |
| `UnaryOperation` | partial | `calls only functions declared in the compilation`, `unsupported unary operator …`, `an overloaded operator must name a pure free function` | |
| `UncheckedBlock` | imported | | |
| `UserDefinedTypeName` | partial | `only struct user-defined types are supported`, `user-defined value type annotation mismatch` | |
| `UserDefinedValueTypeDefinition` | imported | | |
| `UsingForDirective` | imported | `using directive has no library or nonempty function list` | |
| `VariableDeclaration` | partial | `calls only functions declared in the compilation`, `library variables are not supported`, `constants are not supported`, `expected a state variable`, `expected a local variable`, `transient location on a non-state variable`, `immutable variables are not supported`, `declaration values are not supported`, `only public state variables can override functions`, `expected a constant`, `unsupported storage location …`, `a getter can only override external functions`, `external getter must name a public state variable`, `immutable`, `initializer`, `getter selector`, `getter type`, `duplicate getters` | |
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
| `YulFunctionCall` | partial | `linkersymbol, the address of a linked library`, `call to …, which is neither a builtin nor a function in scope` | |
| `YulFunctionDefinition` | imported | | Nested definitions are hoisted after resolving lexical calls |
| `YulIdentifier` | imported | | |
| `YulIf` | imported | | |
| `YulLeave` | imported | | |
| `YulLiteral` | imported | `invalid boolean literal …`, `unsupported literal kind …`, `not a hex digit: …`, `empty hex literal …`, `not an integer: …`, `literal does not fit 256 bits: …`, `odd number of hex digits: …` | |
| `YulObject` | imported | | The runtime is selected by name. Child code references use the compiled object extents in each frame |
| `YulSwitch` | imported | `more than one default case` | |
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
| `Assignment.operator` `>>>=` | rejected | `unsupported assignment operator …` | solc emits it for fixed-point assignments in uncalled functions |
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
| `BinaryOperation.operator` `>>>` | rejected | `unsupported binary operator …` | solc emits it for fixed-point operations in uncalled functions |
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
| `ElementaryTypeName.stateMutability` `pure` | imported | `unsupported address mutability …` | not in the language: only `address` and `address payable` |
| `ElementaryTypeName.stateMutability` `view` | imported | `unsupported address mutability …` | not in the language: only `address` and `address payable` |
| `FunctionCall.kind` `functionCall` | imported | | |
| `FunctionCall.kind` `structConstructorCall` | imported | | |
| `FunctionCall.kind` `typeConversion` | imported | | |
| `FunctionCallOptions.names` `gas` | imported | | |
| `FunctionCallOptions.names` `salt` | partial | `unsupported call options` | read on contract creation, the only call solc admits it on |
| `FunctionCallOptions.names` `value` | imported | | |
| `FunctionDefinition.kind` `constructor` | imported | `library function kind` | in a library |
| `FunctionDefinition.kind` `fallback` | imported | `library function kind` | in a library |
| `FunctionDefinition.kind` `freeFunction` | imported | | |
| `FunctionDefinition.kind` `function` | imported | | |
| `FunctionDefinition.kind` `receive` | imported | `library function kind` | in a library |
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
| `FunctionTypeName.visibility` `private` | imported | `unsupported function type visibility` | not in the language |
| `FunctionTypeName.visibility` `public` | imported | `unsupported function type visibility` | not in the language |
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
| `Literal.subdenomination` `years` | imported | `unsupported literal subdenomination` | not in the language |
| `ModifierInvocation.kind` `baseConstructorSpecifier` | imported | | read with the contract |
| `ModifierInvocation.kind` `modifierInvocation` | imported | | |
| `TryCatchClause.errorName` `""` | imported | `generic catch requires zero parameters or one bytes memory parameter` | `catch { … }` and `catch (bytes memory …)` |
| `TryCatchClause.errorName` `Error` | imported | `Error catch requires one string memory parameter` | |
| `TryCatchClause.errorName` `Panic` | imported | `Panic catch requires one uint256 parameter` | |
| `UnaryOperation.operator` `!` | imported | | |
| `UnaryOperation.operator` `++` | imported | | |
| `UnaryOperation.operator` `-` | imported | | |
| `UnaryOperation.operator` `--` | imported | | |
| `UnaryOperation.operator` `delete` | imported | | |
| `UnaryOperation.operator` `~` | imported | | |
| `VariableDeclaration.mutability` `constant` | imported | `constants are not supported` | |
| `VariableDeclaration.mutability` `immutable` | partial | `immutable variables are not supported`, `immutable` | |
| `VariableDeclaration.mutability` `mutable` | imported | | |
| `VariableDeclaration.storageLocation` `calldata` | imported | | |
| `VariableDeclaration.storageLocation` `default` | imported | | |
| `VariableDeclaration.storageLocation` `memory` | imported | | |
| `VariableDeclaration.storageLocation` `storage` | imported | | |
| `VariableDeclaration.storageLocation` `transient` | imported | `transient location on a non-state variable` | |
| `VariableDeclaration.visibility` `external` | imported | `only public state variables can override functions` | |
| `VariableDeclaration.visibility` `internal` | imported | `only public state variables can override functions` | |
| `VariableDeclaration.visibility` `private` | imported | `only public state variables can override functions` | |
| `VariableDeclaration.visibility` `public` | imported | | |
| `YulLiteral.kind` `bool` | imported | | |
| `YulLiteral.kind` `number` | imported | | |
| `YulLiteral.kind` `string` | imported | | |

## Reasons tied to no node kind

Artifact readers, checks spanning several kinds, and details of the
reasons above that the rows leave general:

- `duplicate function name …`
- `duplicate object name …`
- `missing runtime object …`
- `unsupported subobject …`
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
- `state variable type`, `constant`, `struct member`, `parameter type`, `return type`, `modifier parameter type`, `state variable of a struct the core cannot hold` check whether the core admits a declaration's type.
- `creation bytecode`, `runtime bytecode`: what the elided part of the bytecode reasons on the MemberAccess and NewExpression rows names

## Reasons excluded on pinned compiler output

Checked scope: `f401782df49be312ea4ef52a2d467cf5183b5906`, `solc-0.8.37-via-ir-osaka-optimized.json@41af5411c357fd4010ec0608060f5b7475c842716b4479239d85841b644795ab`, `solc-0.8.37-via-ir-osaka.json@0461373008686e5f3be86caabda2a343135b966b394809da3c2caa0e3c152dbb`.

Each entry covers all sites that can produce its reason. The check compares
the site counts against the readers and the source validator and checks the
profile SHA-256 digests. The evidence applies to successful compiler output
under those profiles. An excluded reason stays quoted in the node and
attribute rows that reference it.

| Importer reason | Sites | Evidence |
|---|---:|---|
| `a conversion takes one argument` | 1 | Explicit conversions require exactly one argument ([conversion][conversion]). |
| `a getter can only override external functions` | 1 | A public variable may override only an external function. Error 5225 covers the visibility check ([getter override][getter-override]). |
| `a struct record without members` | 1 | The [struct AST exporter][struct-export] supplies the declaration to [`struct_declaration`](../syntax/solidityImportLib.sml#L2251-L2286), which always sets the HOL record's `struct_members` field. [`members_representable`](../syntax/solidityImportLib.sml#L2386-L2391) looks up that field. |
| `abi.decode takes data and a list of types` | 1 | The ABI decode checker enforces the two-argument shape before the importer reads the type expression ([decode][abi-decode]). |
| `addmod and mulmod take three arguments` | 1 | Both builtins have exactly three parameters in [the global declaration table][global]. The [call checker][call-arity] requires the declared arity. |
| `an overloaded operator must name a pure free function` | 1 | User-defined operator resolution rejects anything other than a pure free function ([operator definitions][operators]). |
| `array length is not a positive integer constant` | 1 | The [declaration checker][array-length] and [array type expression checker][index-type] require integer constants. The [array identifier][array-id] supplies the evaluated dimension for a non-rational length on a declaration. |
| `blobhash takes one argument` | 1 | The global declaration for `blobhash` takes one argument ([Osaka globals][global-extra]). The [call checker][call-arity] requires the declared arity. |
| `blockhash takes one argument` | 1 | The global declaration for `blockhash` takes one argument ([global declarations][global]). The [call checker][call-arity] requires the declared arity. |
| `constants are not supported` | 1 | The [declaration checker][var-mutability] permits constants only at source-unit or state scope. The [Solidity reader](../syntax/solidityImportLib.sml) handles those in the constant table before calling `declaration` for mutable state and local declarations. |
| `contract creation (new C) is not supported` | 1 | The [type checker][array-new] requires a user-defined new type to name a contract. In the [Solidity reader](../syntax/solidityImportLib.sml), `expr` routes every such new callee to `creation_call` before the array allocation branch can see it. |
| `contract scope` | 1 | The [exporter][contract-export] writes the declaration's source unit scope. In the [Solidity reader](../syntax/solidityImportLib.sml), `import_unit` imports the contract only from that source unit's own nodes. |
| `duplicate bases` | 1 | The [C3 merge][c3-merge] removes each selected base from all lists before the next selection. `contract` in the [Solidity reader](../syntax/solidityImportLib.sml) deduplicates extra scopes and filters inherited declarations out of them. |
| `duplicate call options` | 1 | The [call-option checker][call-option] rejects unknown options and uses a separate duplicate check for each of gas, value and salt. |
| `duplicate catch clauses` | 1 | The [try checker][catch] rejects a second catch of any of the three allowed kinds. |
| `duplicate getters` | 1 | `contract` in the [Solidity reader](../syntax/solidityImportLib.sml) collects one getter per declared variable in the unique [C3 base list][c3-merge]. |
| `ecrecover takes four arguments` | 1 | The global declaration for `ecrecover` takes four arguments ([global declarations][global]). The [call checker][call-arity] requires the declared arity. |
| `empty enum declaration` | 1 | The [parser][nonempty-enum] rejects an enum with no members. |
| `empty hex literal …` | 1 | The [scanner][hex-scanner] requires a digit after `0x` and the [Yul parser][yul-literal-parser] rejects incomplete number tokens. The [Yul converter][yul-literal] exports numeric hints as parsed or formats an unhinted u256 in decimal. |
| `empty struct` | 1 | The [syntax checker][nonempty-struct] rejects all empty structs. |
| `encodeCall takes a function and its arguments` | 1 | The [encodeCall checker][abi-encodecall] requires exactly two arguments. |
| `enum size` | 1 | The [parser][nonempty-enum] rejects an empty enum. The [declaration checker][enum-size] rejects more than 256 members. |
| `erc7201 takes one argument` | 1 | The [global declaration][global] takes one argument, and the [call checker][call-arity] requires the declared arity. |
| `Error catch requires one string memory parameter` | 1 | The [try checker][catch] requires exactly one `string memory` parameter for an Error catch. |
| `expected a constant` | 1 | The inputs to `constant_declaration` are base declarations filtered by their [constant flag][variable-export] and reached declarations from a library or file scope. Solc requires constants in [libraries][library-state] and at [file scope][var-mutability]. |
| `expected a local variable` | 1 | The [AST exporter][variable-export] uses the state flag of each declaration. The [Solidity reader](../syntax/solidityImportLib.sml) sends parameters, members of structs and block-local declarations to `declaration false`, and direct state declarations to `declaration true`. |
| `expected a state variable` | 1 | The [contract parser][contract-parser] creates state variables for all direct variable declarations. The [Solidity reader](../syntax/solidityImportLib.sml) sends only those to `declaration true`. |
| `gasleft takes no arguments` | 1 | The global declaration for `gasleft` takes no arguments ([global declarations][global]). The [call checker][call-arity] requires the declared arity. |
| `generic catch requires zero parameters or one bytes memory parameter` | 1 | The [try checker][catch] enforces exactly this signature for a generic catch. |
| `getter selector` | 1 | The [declaration exporter][variable-export] writes a selector for each public state variable. [Selector generation][selector] emits a four-byte identifier. |
| `immutable variables are not supported` | 1 | The [declaration checker][var-mutability] limits immutables to state variables. The [Solidity reader](../syntax/solidityImportLib.sml) permits immutables on its state path. Constants are handled by `constant_declaration`. |
| `implicit constructor arguments` | 1 | The [constructor function type][create-type] has zero parameters when no constructor is declared, and the [call checker][call-arity] requires that arity. |
| `internalFunctionIDs key …` | 1 | The [AST exporter][internal-ids] always uses the decimal ID of the function definition as the object key. |
| `invalid address literal` | 1 | The [scanner][hex-scanner] requires a hex digit immediately after `0x`, and the [syntax checker][number-separators] rejects trailing or doubled underscores. The [literal classifier][address-literal] identifies hex address candidates. The [type checker][address-literal-type] requires exactly 40 digits after removing separators for a successful address literal. Other numeric literals get a [rational type][literal-type]. The [AST exporter][solidity-literal] preserves the spelling, and the importer removes the separators before checking the length. |
| `invalid boolean literal …` | 1 | The [Yul converter][yul-literal] validates the literal before exporting. A boolean's hint must match `true` or `false`, the only values also emitted by [the formatter][yul-format] without a hint ([Yul validation][yul-bool]). |
| `keccak256 takes one argument` | 1 | The global declaration for `keccak256` takes one argument ([global declarations][global]). The [call checker][call-arity] requires the declared arity. |
| `library function kind` | 1 | Solc rejects [constructors][library-ctor], [fallback][library-fallback] and [receive][library-receive] in libraries. The [function-kind exporter][function-export] marks ordinary functions as `function` and reached file-level functions as `freeFunction`. The [reader](../syntax/solidityImportLib.sml#L127-L134) maps both to `FunctionKind`. |
| `library variables are not supported` | 1 | The [reader's declaration table](../syntax/solidityImportLib.sml#L2933-L2942) includes both library and file-level variables. Solc requires constants in [libraries][library-state] and at [file scope][var-mutability]. |
| `linearization` | 1 | The [resolver][c3] puts the contract itself at the head of the inheritance merge input. It reports an error if the merge yields no result. The importer keeps that order. |
| `literal does not fit 256 bits: …` | 1 | [Yul validation][yul-number] rejects hints larger than 256 bits and no-hint numbers already have u256 values. The [converter][yul-literal] validates them before emission. |
| `malformed src` | 2 | Both the [Solidity exporter][src] and [Yul converter][yul-src] format this field as three colon-separated decimal integers, including `-1` for unavailable fields. This reason is for a malformed field, while negative integers are checked separately. |
| `malformed storage slot` | 1 | The [storage layout exporter][layout-slot] serializes the u256 slot with `.str()`, which `storage_entry` in the [Solidity reader](../syntax/solidityImportLib.sml) reads as a decimal integer. |
| `malformed struct layout size` | 1 | The [storage layout exporter][layout] serializes the byte count as a decimal u256 string. |
| `modifier has no declaring contract` | 1 | `contract` in the [Solidity reader](../syntax/solidityImportLib.sml) gets its modifier definitions from bases or reached library members, both taken from the same declared contracts the scope lookup searches. The [exporter][contract-export] includes each contract's direct nodes. |
| `more than one default case` | 1 | The [Yul parser][yul-default] rejects a second default. The [converter][yul-switch] copies existing cases and their empty values. [Switch simplification][yul-switch-optim] removes cases and checks for an existing default before it transforms the case list. |
| `new takes one argument` | 1 | The `expr` branch follows the earlier handling of contract creation and therefore sees only array allocation. The [array creation type][array-new] has one parameter and the [call checker][call-arity] checks the arity. |
| `nonpositive array length` | 1 | The [declaration checker][array-length] rejects zero and negative dimensions on `ArrayTypeName`. |
| `not a hex digit: …` | 1 | Yul string payloads are exported with `toHex` ([converter][yul-literal]). A numeric hex hint must pass [Yul literal validation][yul-number]. |
| `not an integer: …` | 1 | [Yul validation][yul-number] requires a valid decimal or hex hint. `word_term` in the [Yul reader](../syntax/yulImportLib.sml) selects the hex parser for a hex hint. [The Yul formatter][yul-format] emits a decimal u256 when there is no hint. |
| `odd hex string length …` | 1 | The [AST exporter][solidity-literal] serializes strings from bytes. The [selector exporter][selector-export] uses [four bytes][selector] for errors, as for functions and getters, and [32 bytes][uint256-hex] for events. The importer checks address length before decoding. The [bytecode exporter][export-bytecode] emits either two digits per byte or a fixed 40-character link placeholder. |
| `odd number of hex digits: …` | 1 | The [Yul converter][yul-literal] produces string payloads with `toHex`, two digits per byte. |
| `only public state variables can override functions` | 2 | The [Solidity parser][var-override] only allows an override specifier in a state variable declaration. The [override checker][public-override] rejects one on a nonpublic variable. Both declaration readers enforce the same rule. |
| `only struct user-defined types are supported` | 1 | The [declaration checker][udt] enumerates struct, enum, contract, and user-defined value types. `type_name` in the [Solidity reader](../syntax/solidityImportLib.sml) selects the last three separately before its struct fallback. |
| `Panic catch requires one uint256 parameter` | 1 | The [try checker][catch] requires exactly one `uint256` parameter for a Panic catch. |
| `return without return parameters outside a modifier` | 1 | The [resolver][return-resolve] supplies the return parameter list of the current function even for a bare return. The [exporter][return-export] serializes its ID. The importer explicitly allows absence in modifier bodies. |
| `ripemd160 takes one argument` | 1 | The global declaration for `ripemd160` takes one argument ([global declarations][global]). The [call checker][call-arity] requires the declared arity. |
| `selectors of computed values are not supported` | 1 | Only function types declare `selector` ([function members][function-members]). Every kind but `External` needs the named declaration, which only an `Identifier` or `MemberAccess` carries: a [mobile function type][function-mobile] drops it, so a [conditional][conditional-type] has none, and [call options][call-options-type] apply only to external, creation and bare calls. An `External` operand that is not a contract member is read as a function value. A one-component grouping [keeps its component's type][tuple-type], and [`without_receiver_parentheses`](../syntax/solidityImportLib.sml#L863-L880) drops it around a `.selector` operand. |
| `selfdestruct takes one argument` | 1 | The global declaration for `selfdestruct` takes one argument ([global declarations][global]). The [call checker][call-arity] requires the declared arity. |
| `sha256 takes one argument` | 1 | The global declaration for `sha256` takes one argument ([global declarations][global]). The [call checker][call-arity] requires the declared arity. |
| `struct layout encoding must be inplace` | 1 | The [storage layout exporter][layout] always marks a struct record as `inplace`. |
| `success clause has an error name` | 1 | The [parser][try-parser] constructs the success clause with an empty name and the [exporter][try-export] copies it. |
| `the linearization does not start with the contract itself` | 1 | The [resolver][c3] puts the derived contract first in the only input head preceding its direct bases. The [exporter][contract-export] serializes the resulting order. |
| `transfer and send take one argument` | 1 | Each [payable address member][address-members] has exactly one parameter. The [call checker][call-arity] requires the declared arity. |
| `transient location on a non-state variable` | 1 | The [parser][transient] sets transient location only on state declarations. The [exporter][variable-export] emits that location and the state flag. |
| `try calls are not supported` | 1 | The [type checker][try-call] sets the flag only on the direct argument of `TryStatement`. The [Solidity reader](../syntax/solidityImportLib.sml) sends that node to its own call handlers through `stmt` and uses `expr` on its operands only. |
| `try requires one to three catch clauses` | 1 | The [parser][try-parser] constructs at least one catch after the success clause. The [try checker][catch] permits only three catch kinds with at most one clause each. |
| `try supports only external function calls` | 1 | The [try checker][try-call] requires a FunctionCall of kind `functionCall` and sets its try flag, including in contract creation and library calls. |
| `type takes one argument` | 1 | The [metatype checker][type-arity] requires exactly one argument. |
| `unit not among its sources` | 1 | The [standard JSON exporter][sources] writes each AST under `sources`. Regardless of selection, `import_unit` in the [Solidity reader](../syntax/solidityImportLib.sml) prepends the selected unit to the list before recording its IDs. |
| `unknown catch name …` | 1 | The [try checker][catch] accepts only a generic, Error, or Panic catch. |
| `unsupported abi.…` | 1 | The [ABI member table][abi-members] contains the five encode forms and decode. The latter is selected before the `abi_encode` branch in the [Solidity reader](../syntax/solidityImportLib.sml). |
| `unsupported address mutability …` | 2 | The [declaration checker][address-mut] allows only payable and nonpayable address types. The other site in `address_type_name` in the [Solidity reader](../syntax/solidityImportLib.sml) supplies a constant nonpayable tag. |
| `unsupported call kind …` | 1 | The [Solidity exporter][call-kinds] emits exactly the three tags handled by `expr` in the [Solidity reader](../syntax/solidityImportLib.sml). |
| `unsupported constructor mutability …` | 2 | The [Solidity exporter][function-export] uses the [four mutability tags][mutability] admitted by `mutabilities`. The no-constructor branch in `creation_call` supplies the constant nonpayable tag. |
| `unsupported contract kind …` | 2 | The [Solidity exporter][contract-kinds] emits only contract, interface and library. The [inheritance checker][inheritance-kind] prevents a library in a contract's base list, and `import_unit` filters interfaces and libraries before requiring a contract. |
| `unsupported contract member` | 1 | The [contract parser][contract-parser] only adds contract declarations covered by the Solidity reader. The storage layout specifier is emitted outside the nodes list in [the contract object][contract-export]. |
| `unsupported contract type member …` | 1 | The [metatype member table][contract-metatype] lists only creationCode, runtimeCode, name and interfaceId for contract arguments. |
| `unsupported enum type member` | 1 | The [metatype member table][enum-metatype] gives an enum argument only min and max. |
| `unsupported function kind …` | 1 | The [parser][fun-parser] constructs functions, constructors, fallback and receive declarations. The [exporter][function-export] uses those tags and the separate `freeFunction` tag, all in the importer dispatch. |
| `unsupported function type visibility` | 1 | The [declaration checker][function-type] admits only internal and external function types. |
| `unsupported literal kind …` | 3 | The [Solidity exporter][solidity-literal-kind] and [Yul converter][yul-literal] emit exactly the tags in their reader tables. The synthesised branch in `contract_type_member` in the [Solidity reader](../syntax/solidityImportLib.sml) supplies `string`. |
| `unsupported literal subdenomination` | 1 | The [parser][denom-parser] allows units only on numbers. [The type checker][denom-check] rejects years and hexadecimal denominations. The other [unit tokens][denom-tokens] are in the importer table. |
| `unsupported modifier invocation kind …` | 1 | The [exporter][modifier-kinds] writes only `modifierInvocation` and `baseConstructorSpecifier`. The importer checks the first only after filtering the second. |
| `unsupported source unit member …` | 1 | The [source parser][unit-parser] only attaches declarations covered by `import_unit` in the [Solidity reader](../syntax/solidityImportLib.sml). |
| `unsupported state mutability …` | 2 | Both uses decode the four [exported enum tags][mutability] admitted by `mutabilities` in the [Solidity reader](../syntax/solidityImportLib.sml). |
| `unsupported statement …` | 2 | The [Solidity statement classes][sol-statements] all have branches in `stmt` except `Throw`, which the [syntax checker][throw] rejects. `import_statement` covers the [Yul statement variant][yul-forms] after `import_block` handles functions. |
| `unsupported storage location …` | 1 | `variable_record` in the [Solidity reader](../syntax/solidityImportLib.sml) handles all five [location tags][locations], including default and transient before decoding the rest. |
| `unsupported subobject …` | 1 | The [Yul object exporter][yul-objects] serializes subobjects through the [object hierarchy][yul-object-types]. Its concrete nodes are `Object` and `Data`, serialized as YulObject and YulData. |
| `unsupported unary operator …` | 1 | The [parser][unary] accepts only [unary or count tokens][unary-traits] and rejects unary plus. The [unary token range][unary-tokens] and [minus][minus-token] are in `unary_operators` in the Solidity reader. |
| `unsupported user-defined value type member` | 1 | [Native member resolution][wrap] makes only wrap and unwrap functions with those kinds for user-defined value types. |
| `unsupported visibility …` | 1 | The [AST visibility conversion][visibility] emits the four names in `visibilities` in the [Solidity reader](../syntax/solidityImportLib.sml) for actual declarations. Default visibility is normalized before the [function exporter][function-export] writes it. |
| `using directive has no library or nonempty function list` | 1 | The [parser][using] always reads at least one path. The [exporter][using-export] writes a function list or a library name. |
| `wrap/unwrap takes one argument` | 1 | Both [native members][wrap] have one parameter. The [call checker][call-arity] enforces the declared arity. |
| `… takes one argument` | 1 | The guarded names in `low_level_call` are [address members][address-members] that take one bytes argument. The [call checker][call-arity] checks the arity. |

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
