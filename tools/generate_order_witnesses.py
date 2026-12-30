#!/usr/bin/env python3
"""Enumerate elaboration ordering witnesses against solc bytecode.

The source programs trace evaluations and expose values after aliasing writes.
The suite expectations are recorded independently by pyrevm. Run
``python3 tools/run_differential.py --write-theories --no-hol`` afterwards
for the kernel-checked differential witness theories.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path
from typing import Iterator, Literal

from export_solc_artifacts import build_artifact_from_sources, write_json_atomic
from generate_solidity_programs import indent, mix
from run_differential_fuzz import (
    Call, Case, Recording, SENDER, Target, deployed_code_at, encode_tuple, screen, signature,
)

ROOT = Path(__file__).resolve().parents[1]
PROFILE = ROOT / 'profiles/ce47f2c8e97779e7df8b844648d3c14f6e4af292/unoptimized.json'
Location = Literal['storage', 'memory', 'calldata']
Argument = int | bytes | tuple['Argument', ...]
Root = Literal['local', 'state', 'call']
Consumer = Literal['read', 'write', 'compound', 'delete', 'pointer_binding']

# Each path template selects a scalar; an aggregate template additionally
# selects a place that can be bound to a storage pointer.
@dataclass(frozen=True)
class Shape:
    name: str
    type: str
    locations: tuple[Location, ...]
    scalar: str
    direct: str
    storage_init: tuple[str, ...]
    memory_init: str | None = None
    memory_setup: tuple[str, ...] = ()
    calldata_arg: Argument | None = None
    aggregate: str | None = None
    byte: bool = False
    push: bool = False

SHAPES = (
    Shape("member", "Box", ("storage", "memory", "calldata"), ".x", ".x",
          ("data.x = 7;", "data.child.x = 8;"), "Box(7, Leaf(8))",
          calldata_arg=(7, (8,)), aggregate=".child"),
    Shape("array", "uint256[]", ("storage", "memory", "calldata"), "[mark(2, 0)]", "[0]",
          ("data.push(7);", "data.push(8);"), "new uint256[](2)",
          ("data[0] = 7;", "data[1] = 8;"), (7, 8)),
    Shape("aggregate_array", "Leaf[]", ("storage",), "[mark(2, 0)].x", "[0].x",
          ("data.push().x = 7;",), aggregate="[mark(2, 0)]"),
    Shape("mapping", "mapping(uint256 => Leaf)", ("storage",), "[mark(2, 0)].x", "[0].x",
          ("data[0].x = 7;",), aggregate="[mark(2, 0)]"),
    Shape("bytes_mapping", "mapping(bytes => Leaf)", ("storage",),
          '[abi.encodePacked(bytes1(uint8(mark(2, 7))))].x', '[hex"07"].x',
          ('data[hex"07"].x = 7;',),
          aggregate='[abi.encodePacked(bytes1(uint8(mark(2, 7))))]'),
    Shape("bytes", "bytes", ("storage", "memory", "calldata"), "[mark(2, 0)]", "[0]",
          ('data = hex"0708";',), 'hex"0708"', calldata_arg=bytes.fromhex("0708"), byte=True),
    Shape("push", "Leaf[]", ("storage",), ".push().x", "[data.length - 1].x",
          (), aggregate=".push()", push=True),
    Shape("bytes_push", "bytes", ("storage",), ".push()", "[data.length - 1]",
          (), byte=True, push=True),
)

@dataclass(frozen=True)
class Witness:
    name: str
    source: str
    arguments: tuple[Argument, ...]
    reverts: bool = False
    deploy: bool = False

@dataclass(frozen=True)
class Group:
    name: str
    fields: list[str]
    helpers: list[str]
    witnesses: list[Witness]
    prelude: str = ('// Generated access-order witnesses.\n'
                    'struct Leaf { uint256 x; }\nstruct Box { uint256 x; Leaf child; }\n')
    contract: str = "AccessWitnesses"
    inheritance: str = ""
    library_addresses: tuple[tuple[str, str], ...] = ()

    def source(self) -> str:
        body = ["uint256 trace;", *self.fields,
                f"function mark(uint256 code, uint256 v) internal returns (uint256) {{ {mix(10, 'code')} return v; }}",
                *self.helpers, *[w.source for w in self.witnesses]]
        return ('// SPDX-License-Identifier: MIT\npragma solidity ^0.8.37;\n'
                + self.prelude + f'contract {self.contract}{self.inheritance} {{\n'
                + "\n".join(indent(body)) + "\n}\n")


@dataclass(frozen=True)
class FormPlan:
    constructor: str
    step: int
    families: tuple[str, ...] = ()
    reason: str = ""


# Every constructor has a row. Later steps fill or extend the witness families
# as their rules move onto the new layer.
FORM_PLAN = (
    FormPlan("SrcIdentifier", 1, reason="a leaf, with roots exercised by all access families"),
    FormPlan("SrcArrayLength", 3, ("expression_aggregates",), "receiver evaluated even for a fixed length"),
    FormPlan("SrcMemberAccess", 1, ("access_member", "access_aggregate_array", "access_mapping", "access_bytes_mapping", "access_push")),
    FormPlan("SrcArrayMember", 1, reason="callee syntax, ordered by the push or pop rule"),
    FormPlan("SrcLiteral", 3, reason="literal leaves do not order effects"),
    FormPlan("SrcLibraryAddress", 3, reason="specializes to an address leaf"),
    FormPlan("SrcUnaryOperation", 1, ("access_assignments", "expression_operators"),
             "increment, decrement, delete including memory default before target capture; ordinary operators evaluate their operand before applying the operation"),
    FormPlan("SrcBinaryOperation", 3, ("expression_operators",), "short-circuit phases, left snapshot, arithmetic and comparisons"),
    FormPlan("SrcConditional", 3, ("expression_operators", "expression_aggregates",), "only the selected arm runs and converts its values"),
    FormPlan("SrcAssignment", 1, ("access_assignments", "access_member", "access_array", "access_bytes", "access_mapping", "access_bytes_mapping", "access_aggregate_array", "access_push", "access_bytes_push"),
             "reference-valued memory element assignment rechecks the index after the write"),
    FormPlan("SrcIndexAccess", 1, ("access_array", "access_aggregate_array", "access_mapping", "access_bytes_mapping", "access_bytes", "access_fixed_bytes", "access_assignments")),
    FormPlan("SrcIndexRangeAccess", 3, ("expression_aggregates",), "base before start and end bounds"),
    FormPlan("SrcTupleExpression", 1, ("access_assignments", "expression_operators"), "parentheses, tuple targets and value snapshots"),
    FormPlan("SrcInlineArray", 3, ("expression_aggregates",), "allocation before all elements; each element written before the next"),
    FormPlan("SrcFunctionCall", 1, ("access_push", "access_bytes_push", "access_assignments", "call_internal")),
    FormPlan("SrcBaseCall", 2, ("call_base",), "explicit base and super"),
    FormPlan("SrcStaticFunction", 2, reason="a leaf that binds a resolved procedure"),
    FormPlan("SrcAttachedFunction", 2, ("call_internal",), "discarded receiver and early conversion"),
    FormPlan("SrcBuiltinCall", 3, ("expression_builtins",), "condition before eager failure-message evaluation"),
    FormPlan("SrcRequireError", 3, ("expression_builtins",), "condition before error operands and failure encoding"),
    FormPlan("SrcTypeConversion", 3, ("expression_aggregates", "expression_operators",), "operand before conversion"),
    FormPlan("SrcEnvironment", 3, reason="leaf reading one environment value"),
    FormPlan("SrcExternalCall", 2, ("call_external", "call_internal"), "target, options and positional or named operands"),
    FormPlan("SrcTypeMember", 3, reason="leaf binding a compile-time type bound"),
    FormPlan("SrcNew", 3, ("expression_aggregates",), "length before allocation"),
    FormPlan("SrcCreate", 2, ("call_creation",), "options and constructor operands"),
    FormPlan("SrcStructConstructor", 3, ("expression_aggregates",), "arguments before allocation, followed by conversions and writes in field order"),
    FormPlan("SrcEnumValue", 3, reason="leaf binding a compile-time enum member"),
    FormPlan("SrcBuiltinOperation", 3, ("expression_builtins",), "operand evaluation before conversion and operation"),
    FormPlan("SrcModular", 3, ("expression_builtins",), "operand evaluation before modulus check"),
    FormPlan("SrcSelector", 3, ("expression_abi",), "receiver before selector binding"),
    FormPlan("SrcContractCode", 3, reason="one code copy without operands"),
    FormPlan("SrcLinkedContractCode", 3, reason="specializes to one code copy without operands"),
    FormPlan("SrcExternalFunction", 2, ("call_external",), "receiver at function value construction"),
    FormPlan("SrcFunctionMember", 2, ("call_external",), "one receiver before projecting address or selector"),
    FormPlan("SrcExternalFunctionCall", 2, ("call_external",), "capture the address and selector before arguments"),
    FormPlan("SrcCallOptions", 2, ("call_external",), "discarding a value with options still evaluates them"),
    FormPlan("SrcAbiEncode", 3, ("expression_abi",), "selector or receiver before arguments; encoding after operand evaluation"),
    FormPlan("SrcAbiDecode", 3, ("expression_abi",), "source before decoding"),
    FormPlan("SrcLowLevelCall", 2, ("call_low_level",), "target, options and data"),
    FormPlan("SrcTransfer", 2, ("call_low_level",), "receiver before amount for transfer and send"),
    FormPlan("SrcUnsupportedExpr", 3, reason="refuses and collects children, with no emitted code"),
    FormPlan("SrcBlock", 4, ("statement_control",), "statements execute in order"),
    FormPlan("SrcUncheckedBlock", 4, ("statement_control",), "sequential statements in unchecked mode"),
    FormPlan("SrcExpressionStatement", 4, ("statement_control",), "expression effects before next statement"),
    FormPlan("SrcVariableDeclarationStatement", 4, ("statement_control", "statement_results"), "initializer effects before conversions, then conversions in declaration order"),
    FormPlan("SrcIfStatement", 4, ("statement_control",), "condition then selected branch"),
    FormPlan("SrcTryStatement", 2, ("call_external", "call_creation"), "operands, success and catch order"),
    FormPlan("SrcWhileStatement", 4, ("statement_control",), "condition before each iteration; continue and break"),
    FormPlan("SrcDoWhileStatement", 4, ("statement_control",), "body first; continue goes to condition"),
    FormPlan("SrcForStatement", 4, ("statement_control",), "init, condition, body, increment; continue and break"),
    FormPlan("SrcBreak", 4, ("statement_control",), "skips remaining body and increment"),
    FormPlan("SrcContinue", 4, ("statement_control",), "skips remaining body and resumes loop"),
    FormPlan("SrcReturn", 4, ("statement_results",), "evaluate list then convert, and stop body"),
    FormPlan("SrcEmit", 4, ("statement_results",), "argument order and encoding of the resulting values"),
    FormPlan("SrcRevertError", 4, ("statement_results",), "argument order in the error payload"),
    FormPlan("SrcInlineAssembly", 4, ("statement_control",), "assembly effects in statement order"),
    FormPlan("SrcPlaceholder", 4, ("statement_modifiers",), "modifier arguments, frames, and placeholder invocation"),
    FormPlan("SrcUnsupportedStmt", 4, reason="refuses and collects children, with no emitted code"),
    FormPlan("SrcCatchClause", 2, ("call_external", "call_creation"), "only the selected catch body runs"),
)


def scalar_value(expr: str, byte: bool) -> str:
    return f"uint256(uint8({expr}))" if byte else expr

def render(shape: Shape, location: Location) -> Group:
    storage = location == "storage"
    calldata = location == "calldata"
    loc_type = f"{shape.type} {location}"
    if calldata and shape.calldata_arg is None:
        raise ValueError(f"missing calldata input for {shape.name}")
    arguments = (shape.calldata_arg,) if calldata and shape.calldata_arg is not None else ()
    param = f"{loc_type} data" if calldata else ""
    scalar_type = "bytes1" if shape.byte else "uint256"
    rhs_value = "bytes1(uint8(v))" if shape.byte else "v"
    value9 = "hex\"09\"" if shape.byte else "9"
    if storage:
        fields = [f"{shape.type} data;"]
        receiver_param = ""
        receiver_arg = ""
        setup = list(shape.storage_init)
    else:
        fields = []
        receiver_param = f"{loc_type} r"
        receiver_arg = "data"
        setup = [] if calldata else [f"{loc_type} data = {shape.memory_init};", *shape.memory_setup]
    receiver = "data" if storage else "r"
    helpers = [f"function receiver({receiver_param}) internal returns ({loc_type}) {{ mark(1, 0); return {receiver}; }}"]
    if calldata:
        rhs = "mark(3, 5)"
        if shape.byte:
            rhs = "bytes1(uint8(mark(3, 5)))"
    else:
        rhs_param = "" if storage else f"{loc_type} r, "
        rhs_arg = "" if storage else "data, "
        ref = "data" if storage else "r"
        if shape.push:
            mutation = f"{ref}.push({value9});" if shape.byte else f"{ref}.push().x = {value9};"
        else:
            mutation = f"{ref}{shape.direct} = {value9};"
        helpers.append(f"function rhs({rhs_param}uint256 v) internal returns ({scalar_type}) {{ mark(3, 0); {mutation} return {rhs_value}; }}")
        rhs = f"rhs({rhs_arg}5)"
    roots: tuple[Root, ...] = ("state", "local", "call") if storage else ("local", "call")
    consumers: list[Consumer] = ["read"] if calldata else ["read", "write", "compound", "delete"]
    if storage and shape.aggregate:
        consumers += ["pointer_binding"]
    witnesses = []
    for root in roots:
        for consumer in consumers:
            statements = list(setup)
            if root == "state":
                base = "data"
            elif root == "call":
                base = f"receiver({receiver_arg})"
            elif storage:
                statements.append(f"{loc_type} local = data;")
                base = "local"
            else:
                base = "data"
            access = base + shape.scalar
            direct = "data" + shape.direct
            if consumer == "read":
                statements += [f"uint256 value = {scalar_value(access, shape.byte)} + {scalar_value(rhs, shape.byte)};", "return (trace, value);"]
            elif consumer == "write":
                statements += [f"{access} = {rhs};", f"return (trace, {scalar_value(direct, shape.byte)});"]
            elif consumer == "compound":
                op = "^=" if shape.byte else "+="
                statements += [f"{access} {op} {rhs};", f"return (trace, {scalar_value(direct, shape.byte)});"]
            elif consumer == "delete":
                statements += [f"delete {access};", f"return (trace, {scalar_value(direct, shape.byte)});"]
            elif consumer == "pointer_binding":
                statements += [f"Leaf storage alias_ = {base}{shape.aggregate};", "alias_.x = mark(3, 9);", "return (trace, alias_.x);"]
            name = f"{root}_{consumer}"
            body = f"function {name}({param}) external returns (uint256, uint256) {{\n" + "\n".join(indent(statements)) + "\n}"
            witnesses.append(Witness(name, body, arguments))
    return Group("witness_access_" + shape.name + "_" + location, fields, helpers, witnesses)


def extra_groups() -> Iterator[Group]:
    fixed_helpers = [
        "function receiver() internal returns (bytes2) { mark(1, 0); return data; }",
        "function replace() internal returns (uint256) { mark(2, 0); data = hex\"0900\"; return 0; }",
    ]
    fixed = [
        Witness("state_read", """function state_read() external returns (uint256, uint256) {
    data = hex"0708";
    uint256 v = uint8(data[replace()]);
    return (trace, v);
}""", ()),
        Witness("local_read", """function local_read() external returns (uint256, uint256) {
    bytes2 local = hex"0708";
    uint256 v = uint8(local[mark(2, uint16(local = hex"0900") % 2)]);
    return (trace, v);
}""", ()),
        Witness("call_read", """function call_read() external returns (uint256, uint256) {
    data = hex"0708";
    uint256 v = uint8(receiver()[replace()]);
    return (trace, v);
}""", ()),
    ]
    yield Group("witness_access_fixed_bytes", ["bytes2 data;"], fixed_helpers, fixed)

    assignment_body = {
        "compound_alias": [
            "scalar = 7;", "scalar += changeScalar(3, 5);",
            "return (trace, scalar);"],
        "plain_assignment_index": [
            "uint256[] memory a = new uint256[](2);", "uint256 i = 0;",
            "a[mark(2, i = 1)] = mark(3, i = 0) + 7;",
            "return (trace, a[0] * 10 + a[1] + i);"],
        "prefix_postfix": [
            "data.push(7);",
            "uint256 old = data[mark(1, 0)]++;",
            "uint256 next = ++data[mark(2, 0)];",
            "uint256 old2 = data[mark(3, 0)]--;",
            "uint256 next2 = --data[mark(4, 0)];",
            "return (trace, old * 1000 + next * 100 + old2 * 10 + next2);"],
        "tuple_storage_alias": [
            "data.push(0);",
            "(data[mark(1, 0)], data[mark(2, 0)]) = (mark(3, 7), mark(4, 8));",
            "return (trace, data[0]);"],
        "tuple_memory_index": [
            "uint256[] memory a = new uint256[](2);", "uint256 i = 0;",
            "(a[mark(1, i)], a[mark(2, i = 1)]) = (mark(3, 7), mark(4, 8));",
            "return (trace, a[0] * 10 + a[1]);"],
        "tuple_memory_receiver": [
            "Leaf memory a = Leaf(0);", "Leaf memory b = Leaf(0);",
            "Leaf memory p = a;",
            "(p.x, (p = b).x) = (mark(3, 7), mark(4, 8));",
            "return (trace, a.x * 10 + b.x);"],
        "tuple_nested": [
            "data.push(0); data.push(0);",
            "((data[mark(1, 0)],), data[mark(2, 1)]) = ((mark(3, 7), mark(4, 9)), mark(5, 8));",
            "return (trace, data[0] * 10 + data[1]);"],
        "storage_pointer_index": [
            "data.push(7); other.push(9);", "uint256[] storage p = data;",
            "uint256 v = p[mark(2, (p = other).length - 1)];",
            "return (trace, v);"],
        "memory_pointer_index": [
            "uint256[] memory a = new uint256[](1);",
            "uint256[] memory b = new uint256[](1);",
            "a[0] = 7; b[0] = 9;", "uint256[] memory p = a;",
            "uint256 v = p[mark(2, (p = b).length - 1)];",
            "return (trace, v);"],
        "nested_storage_bytes": [
            'chunks.push(hex"0708");', 'chunks.push(hex"090a");',
            'chunks[mark(1, 0)][mark(2, 1)] = bytes1(uint8(mark(3, 11)));',
            'uint256 v = uint8(chunks[mark(4, 0)][mark(5, 1)]);',
            "return (trace, v);"],
        "parenthesized_target": [
            "data.push(7);", "((data)[mark(2, 0)]) = mark(3, 8);",
            "return (trace, (data)[0]);"],
        "push_and_pop": [
            "data.push(7);", "arrayReceiver().push(mark(2, 8));", "arrayReceiver().pop();",
            "return (trace, data.length * 10 + data[0]);"],
        "tuple_memory_array_receiver": [
            "uint256[] memory a = new uint256[](1);", "uint256[] memory b = new uint256[](1);",
            "uint256[] memory p = a;", "(p[0], (p = b)[0]) = (mark(3, 7), mark(4, 8));",
            "return (trace, a[0] * 10 + b[0]);"],
        "tuple_memory_bytes_receiver": [
            'bytes memory a = hex"00";', 'bytes memory b = hex"00";',
            "bytes memory p = a;", "(p[0], (p = b)[0]) = (bytes1(uint8(mark(3, 7))), bytes1(uint8(mark(4, 8))));",
            "return (trace, uint8(a[0]) * 10 + uint8(b[0]));"],
        "delete_aggregate": [
            "structs.push().x = 7;",
            "delete structs[mark(2, 0)];",
            "return (trace, structs[0].x);"],
    }
    assignments = [Witness(name,
        f"function {name}() external returns (uint256, uint256) {{\n" +
        "\n".join(indent(body)) + "\n}", ())
        for name, body in assignment_body.items()]
    assignments.append(Witness("tuple_bounds", """function tuple_bounds() external returns (uint256, uint256) {
    uint256[] memory a = new uint256[](1);
    (a[mark(1, 1)], a[mark(2, 0)]) = (mark(3, 7), mark(4, 8));
    return (trace, a[0]);
}""", (), reverts=True))
    assignments.append(Witness("tuple_bounds_phase", """function tuple_bounds_phase() external returns (uint256, uint256) {
    uint256[] memory a = new uint256[](1);
    (a[1], a[failingIndex()]) = (mark(3, 7), mark(4, 8));
    return (trace, a[0]);
}""", (), reverts=True))
    assignments.append(Witness("delete_memory_default_phase", """function delete_memory_default_phase() external pure {
    Leaf[] memory a = new Leaf[](0);
    assembly { mstore(0x40, 0xffffffffffffffff) }
    delete a[0];
}""", (), reverts=True))
    assignments.append(Witness("assignment_memory_result_phase", """function assignment_memory_result_phase() external pure returns (uint256[] memory) {
    uint256[][] memory a = new uint256[][](0);
    uint256[] memory b = new uint256[](0);
    assembly { mstore(a, not(0)) }
    return a[type(uint256).max / 32] = b;
}""", (), reverts=True))
    yield Group("witness_access_assignments", [
        "uint256 scalar;", "uint256[] data;", "uint256[] other;",
        "bytes[] chunks;", "Leaf[] structs;"], [
        "function changeScalar(uint256 code, uint256 value) internal returns (uint256) { mark(code, 0); scalar = 9; return value; }",
        "function arrayReceiver() internal returns (uint256[] storage) { mark(1, 0); return data; }",
        'function failingIndex() internal pure returns (uint256) { revert("target index"); }'], assignments)

def call_witness(name: str, *body: str) -> Witness:
    source = [f"function {name}() external returns (uint256, uint256) {{",
              *indent(list(body)), "}"]
    return Witness(name, "\n".join(source), ())


def call_groups() -> Iterator[Group]:
    yield Group("witness_call_internal", ["bytes saved;", "using CallLibrary for bytes;", "using LinkedCalls for bytes;"], [
        "function pair(uint256 a, uint256 b) internal pure returns (uint256) { return 10 * a + b; }",
        "function other(uint256 a, uint256 b) internal pure returns (uint256) { return a + b; }",
        "function change() internal returns (uint256) { saved[0] = 0x09; return mark(2, 3); }",
        "function bytesReceiver() internal returns (bytes storage) { mark(1, 0); return saved; }",
        "function copyAfter(bytes memory a, uint256 b) internal pure returns (uint256) { return uint8(a[0]) + b; }",
        """function copyOrder(bytes memory a, bytes memory b) internal pure returns (uint256 earlier) {
    assembly { earlier := lt(a, b) }
}""",
    ], [
        call_witness("positional", "uint256 r = pair(mark(1, 4), mark(2, 5));", "return (trace, r);"),
        call_witness("named", "uint256 r = pair({b: mark(1, 5), a: mark(2, 4)});", "return (trace, r);"),
        call_witness("named_conversion_order", "saved = hex'07';",
                     "uint256 r = copyOrder({b: bytesReceiver(), a: saved});", "return (trace, r);"),
        call_witness("statically_bound", "uint256 r = (pair)(mark(1, 4), mark(2, 5));",
                     "return (trace, r);"),
        call_witness("function_value",
                     "function(uint256, uint256) internal pure returns (uint256) f = pair;",
                     "uint256 r = f(mark(1, (f = other) == other ? 4 : 0), mark(2, 5));",
                     "return (trace, r);"),
        call_witness("attached", "saved = hex'07';", "uint256 r = bytesReceiver().withNumber(change());",
                     "return (trace, r);"),
        call_witness("bound_library", "saved = hex'07';", "uint256 r = bytesReceiver().linkedNumber(change());",
                     "return (trace, r);"),
        call_witness("discarded_attached", "saved = hex'07';", "bytesReceiver().withNumber;",
                     "return (trace, uint8(saved[0]));"),
        call_witness("convert_after_all", "saved = hex'07';", "uint256 r = copyAfter(bytesReceiver(), change());",
                     "return (trace, r);"),
    ], """// Generated internal call witnesses.
library CallLibrary {
    function withNumber(bytes memory self, uint256 b) internal pure returns (uint256) {
        return uint8(self[0]) + b;
    }
}
library LinkedCalls {
    function linkedNumber(bytes memory self, uint256 b) external pure returns (uint256) {
        return uint8(self[0]) + b;
    }
}
""", "InternalCallWitnesses", library_addresses=(
        ("CallLibrary", "0x0000000000000000000000000000000000100015"),
        ("LinkedCalls", "0x0000000000000000000000000000000000100029"),
    ))

    yield Group("witness_call_base", [], [], [
        call_witness("base_named", "uint256 r = CallBase.basePair({b: mark(1, 5), a: mark(2, 4)});",
                     "return (trace, r);"),
        call_witness("super_positional", "uint256 r = super.basePair(mark(1, 4), mark(2, 5));",
                     "return (trace, r);"),
    ], """// Generated base call witnesses.
contract CallBase {
    function basePair(uint256 a, uint256 b) internal pure returns (uint256) {
        return 10 * a + b;
    }
}
""", "BaseCallWitnesses", " is CallBase")

    yield Group("witness_call_external", [], [
        "error ExpectedFailure();",
        "function peer() internal returns (ExternalCallWitnesses) { mark(1, 0); return this; }",
        "function echo(uint256 a, uint256 b) external payable returns (uint256) { return 10 * a + b; }",
        "function other(uint256 a, uint256 b) external payable returns (uint256) { return a + b; }",
        "function fail(uint256) external payable returns (uint256) { revert ExpectedFailure(); }",
    ], [
        call_witness("options_and_named", "uint256 r = peer().echo{value: mark(2, 0), gas: mark(3, 100000)}"
                     "({b: mark(4, 5), a: mark(5, 4)});", "return (trace, r);"),
        call_witness("receiver_alias",
                     "ExternalCallWitnesses target = peer();",
                     "uint256 r = target.echo{value: mark(2, uint160(address(target = "
                     "ExternalCallWitnesses(address(0)))))}(mark(3, 4), mark(4, 5));",
                     "return (trace, r);"),
        call_witness("function_value",
                     "function(uint256, uint256) external payable returns (uint256) f = peer().echo;",
                     "uint256 r = f{gas: mark(2, 100000), value: mark(3, 0)}"
                     "(mark(4, (f = this.other).selector == this.other.selector ? 4 : 0), mark(5, 5));",
                     "return (trace, r);"),
        call_witness("function_members", "address target = peer().echo.address;",
                     "bytes4 selector = peer().echo.selector;",
                     "return (trace, target == address(this) && selector == this.echo.selector ? 1 : 0);"),
        call_witness("discarded_options", "peer().echo{gas: mark(2, 100000), value: mark(3, 0)};",
                     "return (trace, 0);"),
        call_witness("try_success", "uint256 r;",
                     "try peer().echo{gas: mark(2, 100000)}(mark(3, 4), mark(4, 5)) "
                     "returns (uint256 v) { r = mark(5, v); } catch { r = mark(6, 0); }",
                     "return (trace, r);"),
        call_witness("try_failure", "uint256 r;",
                     "function(uint256) external payable returns (uint256) f = peer().fail;",
                     "try f{gas: mark(2, 100000)}(mark(3, 4)) returns (uint256 v) { r = mark(4, v); } "
                     "catch Error(string memory) { r = mark(5, 0); } "
                     "catch Panic(uint256) { r = mark(6, 0); } "
                     "catch (bytes memory data) { r = mark(7, data.length); }",
                     "return (trace, r);"),
    ], "// Generated external call witnesses.\n", "ExternalCallWitnesses")

    yield Group("witness_call_low_level", [], [
        "function peer() internal returns (address payable) { mark(1, 0); return payable(address(this)); }",
        "function data() internal returns (bytes memory) { mark(4, 0); return hex''; }",
        "receive() external payable {}",
    ], [
        call_witness("call_order", "(bool ok,) = peer().call{value: mark(2, 0), gas: mark(3, 100000)}(data());",
                     "return (trace, ok ? 1 : 0);"),
        call_witness("static_order", "(bool ok,) = peer().staticcall{gas: mark(3, 100000)}(data());",
                     "return (trace, ok ? 1 : 0);"),
        call_witness("delegate_order", "(bool ok,) = peer().delegatecall{gas: mark(3, 100000)}(data());",
                     "return (trace, ok ? 1 : 0);"),
        call_witness("transfer_order", "peer().transfer(mark(2, 0));", "return (trace, 0);"),
        call_witness("send_order", "bool ok = peer().send(mark(2, 0));", "return (trace, ok ? 1 : 0);"),
    ], "// Generated low-level call witnesses.\n", "LowLevelCallWitnesses")

    yield Group("witness_call_creation", [], [], [
        call_witness("new_order", "Created c = new Created{salt: bytes32(mark(1, 1)), value: mark(2, 0)}"
                     "({b: mark(3, 5), a: mark(4, 4)});", "return (trace, c.result());"),
        call_witness("base_constructor", "Derived c = new Derived();", "return (trace, c.result());"),
        call_witness("try_new", "uint256 r;",
                     "try new Created{value: mark(1, 0)}(mark(2, 0), mark(3, 5)) returns (Created c) "
                     "{ r = mark(4, c.result()); } catch { r = mark(5, 0); }", "return (trace, r);"),
    ], """// Generated creation call witnesses.
contract Created {
    uint256 public result;
    constructor(uint256 a, uint256 b) payable {
        require(a != 0);
        result = 10 * a + b;
    }
}
contract ConstructorBase {
    bytes internal saved;
    uint256 public result;
    constructor(bytes memory a, uint256 b) {
        result = 10 * uint8(a[0]) + b;
    }
}
contract Derived is ConstructorBase {
    constructor() ConstructorBase(first(), second()) {}
    function first() private returns (bytes storage) {
        saved = hex'07';
        return saved;
    }
    function second() private returns (uint256) {
        saved[0] = 0x09;
        return 3;
    }
}
""", "CreationCallWitnesses")


def expression_groups() -> Iterator[Group]:
    yield Group("witness_expression_operators", [], [
        "function truth(uint256 code, bool value) internal returns (bool) { mark(code, 0); return value; }",
        "function pair(uint256 code) internal returns (uint256, uint256) { return (mark(code, 5), mark(code + 1, 6)); }",
    ], [
        call_witness("conditional_true", "uint256 r = truth(1, true) ? mark(2, 7) : mark(3, 9);", "return (trace, r);"),
        call_witness("conditional_false", "uint256 r = truth(1, false) ? mark(2, 7) : mark(3, 9);", "return (trace, r);"),
        call_witness("tuple_true", "(uint256 a, uint256 b) = truth(1, true) ? pair(2) : pair(4);", "return (trace, 10 * a + b);"),
        call_witness("tuple_false", "(uint256 a, uint256 b) = truth(1, false) ? pair(2) : pair(4);", "return (trace, 10 * a + b);"),
        call_witness("tuple_alias", "uint256 a = 7;", "(uint256 x, uint256 y) = (a, a = uint256(mark(1, 9)));", "return (trace, 10 * x + y);"),
        call_witness("and_skips", "bool r = truth(1, false) && truth(2, true);", "return (trace, r ? 1 : 0);"),
        call_witness("and_runs", "bool r = truth(1, true) && truth(2, false);", "return (trace, r ? 1 : 0);"),
        call_witness("or_skips", "bool r = truth(1, true) || truth(2, false);", "return (trace, r ? 1 : 0);"),
        call_witness("or_runs", "bool r = truth(1, false) || truth(2, true);", "return (trace, r ? 1 : 0);"),
        call_witness("logical_alias", "bool a = true;", "bool r = a && (a = truth(2, false));", "return (trace, r ? 1 : 0);"),
        call_witness("arithmetic_order", "uint256 r = mark(1, 13) - mark(2, 3);", "return (trace, r);"),
        call_witness("compare_order", "bool r = mark(1, 7) >= mark(2, 6);", "return (trace, r ? 1 : 0);"),
        call_witness("binary_alias", "uint256 a = 7;", "uint256 r = a + (a = mark(2, 9));", "return (trace, r);"),
        call_witness("shift_order", "uint256 r = mark(1, 3) << mark(2, 1);", "return (trace, r);"),
        call_witness("unary_order", "uint256 r = uint256(-int256(mark(1, 7)));", "return (trace, r);"),
    ], "// Generated operator witnesses.\n", "OperatorWitnesses")

    yield Group("witness_expression_aggregates", ["bytes saved;", "bytes otherSaved;"], [
        "function freePointer() internal pure returns (uint256 n) { assembly { n := mload(0x40) } }",
        "function markedPointer(uint256 code) internal returns (uint256) { mark(code, 0); return freePointer(); }",
        "function priorElement() internal returns (uint256 value) { mark(2, 0); assembly { value := mload(sub(mload(0x40), 64)) } }",
        "function bytesReceiver() internal returns (bytes storage) { mark(1, 0); return saved; }",
        "function memoryReceiver() internal returns (bytes memory) { mark(2, 0); return saved; }",
        "function secondReceiver() internal returns (bytes storage) { mark(2, 0); return otherSaved; }",
        "function change() internal returns (uint256) { saved[0] = 0x09; return mark(2, 3); }",
        "function receiver(bytes calldata b) internal returns (bytes calldata) { mark(1, 0); return b; }",
        "function pair(bytes memory a, bytes memory b) internal pure returns (uint256 result) { assembly { result := lt(a, b) } }",
    ], [
        call_witness("inline_allocation", "uint256 beforePtr = freePointer();",
                     "uint256[2] memory r = [markedPointer(1), markedPointer(2)];",
                     "return (trace, (r[0] - beforePtr) * 1000 + r[1] - beforePtr);"),
        call_witness("inline_element_write", "uint256[2] memory r = [mark(1, 7), priorElement()];", "return (trace, r[1]);"),
        call_witness("inline_element_conversion", "saved = hex'07';",
                     "bytes[2] memory r = [bytes(bytesReceiver()), abi.encodePacked(uint8(change()))];",
                     "return (trace, uint8(r[0][0]));"),
        call_witness("struct_arguments", "uint256 beforePtr = freePointer();",
                     "Numbers memory r = Numbers(markedPointer(1), markedPointer(2));",
                     "return (trace, (r.a - beforePtr) * 1000 + r.b - beforePtr);"),
        call_witness("struct_conversion", "saved = hex'07';", "Record memory r = Record(bytesReceiver(), change());",
                     "return (trace, 10 * uint8(r.data[0]) + r.value);"),
        call_witness("struct_field_order", "saved = hex'07'; otherSaved = hex'09';",
                     "BytePair memory r = BytePair({b: secondReceiver(), a: bytesReceiver()});",
                     "return (trace, pair(r.a, r.b));"),
        call_witness("struct_allocation_before_copy", "saved = hex'07'; otherSaved = hex'09';",
                     "BytePair memory r = BytePair(bytesReceiver(), secondReceiver());",
                     "bytes memory a = r.a; bytes memory b = r.b; uint256 beforeFields;",
                     "assembly { beforeFields := and(lt(r, a), lt(r, b)) }", "return (trace, beforeFields);"),
        call_witness("struct_named", "Numbers memory r = Numbers({b: mark(1, 7), a: mark(2, 9)});",
                     "return (trace, 10 * r.a + r.b);"),
        call_witness("new_array", "uint256 beforePtr = freePointer();", "uint256[] memory r = new uint256[](mark(1, 2));",
                     "return (trace, 1000 * r.length + freePointer() - beforePtr);"),
        call_witness("new_empty_array", "uint256[] memory r = new uint256[](mark(1, 0));", "return (trace, r.length);"),
        call_witness("dynamic_length_receiver", "saved = hex'0708';", "uint256 r = bytesReceiver().length;", "return (trace, r);"),
        call_witness("new_bytes", "bytes memory r = new bytes(mark(1, 3));", "return (trace, r.length);"),
        call_witness("fixed_length_receiver", "uint256 r = bytes4(uint32(mark(1, 7))).length;", "return (trace, r);"),
        call_witness("conditional_copy", "saved = hex'07';", "bytes memory unused = hex'09';",
                     "bytes memory r = mark(1, 1) == 1 ? memoryReceiver() : unused;",
                     "return (trace, uint8(r[0]));"),
        call_witness("conditional_skips_copy", "saved = hex'07';", "bytes memory other = hex'09';",
                     "uint256 beforePtr = freePointer();",
                     "bytes memory r = mark(1, 0) == 1 ? saved : other;",
                     "return (trace, 1000 * (freePointer() - beforePtr) + uint8(r[0]));"),
        call_witness("conditional_storage", "saved = hex'07'; otherSaved = hex'09';",
                     "bytes storage r = mark(1, 1) == 1 ? bytesReceiver() : otherSaved;",
                     "return (trace, uint8(r[0]));"),
        call_witness("tuple_conditional_copy", "saved = hex'07';", "bytes memory other = hex'05';",
                     "(bytes memory r, uint256 value) = mark(1, 1) == 1 ? (saved, change()) : (other, uint256(5));",
                     "return (trace, 10 * uint8(r[0]) + value);"),
        call_witness("tuple_conditional_copy_order", "saved = hex'07'; otherSaved = hex'09';",
                     "bytes memory m1 = hex'05'; bytes memory m2 = hex'06';",
                     "(bytes memory a, bytes memory b) = mark(1, 1) == 1 ? (saved, otherSaved) : (m1, m2);",
                     "return (trace, pair(a, b));"),
        Witness("slice_bounds", """function slice_bounds(bytes calldata data) external returns (uint256, uint256) {
    bytes calldata r = receiver(data)[mark(2, 1):mark(3, 3)];
    return (trace, uint8(r[0]));
}""", (bytes.fromhex("070809"),)),
        Witness("slice_base_alias", """function slice_base_alias(bytes calldata data, bytes calldata other) external returns (uint256, uint256) {
    bytes calldata r = data[0:(data = other).length];
    return (trace, uint8(r[0]));
}""", (bytes.fromhex("070809"), bytes.fromhex("0506"))),
        Witness("slice_start_alias", """function slice_start_alias(bytes calldata data, uint256 index) external returns (uint256, uint256) {
    bytes calldata r = data[index:index = 3];
    return (trace, r.length);
}""", (bytes.fromhex("070809"), 1)),
        Witness("slice_start", """function slice_start(bytes calldata data) external returns (uint256, uint256) {
    bytes calldata r = receiver(data)[mark(2, 1):];
    return (trace, r.length);
}""", (bytes.fromhex("070809"),)),
        Witness("slice_full", """function slice_full(bytes calldata data) external returns (uint256, uint256) {
    bytes calldata r = receiver(data)[:];
    return (trace, r.length);
}""", (bytes.fromhex("070809"),)),
        Witness("slice_end", """function slice_end(bytes calldata data) external returns (uint256, uint256) {
    bytes calldata r = receiver(data)[:mark(2, 1)];
    return (trace, r.length);
}""", (bytes.fromhex("070809"),)),
    ], """// Generated aggregate witnesses.
struct Numbers { uint256 a; uint256 b; }
struct Record { bytes data; uint256 value; }
struct BytePair { bytes a; bytes b; }
""", "AggregateWitnesses")

    yield Group("witness_expression_abi", ["bytes saved;", "string storedSignature;"], [
        "function receiver() internal returns (Receiver) { mark(1, 0); return Receiver(address(this)); }",
        "function chooseSelector() internal returns (bytes4) { mark(1, 0); return Receiver.consume.selector; }",
        "function chooseSignature() internal returns (string memory) { mark(1, 0); return \"consume(uint256,uint256)\"; }",
        "function changeSignature() internal returns (uint256) { storedSignature = \"b()\"; return mark(2, 7); }",
        "function bytesReceiver() internal returns (bytes storage) { mark(1, 0); return saved; }",
        "function change() internal returns (uint256) { saved[0] = 0x09; return mark(2, 3); }",
        "function encoded() internal returns (bytes memory) { mark(1, 0); return abi.encode(uint256(7), uint256(9)); }",
        "function consume(uint256 a, uint256 b) external pure returns (uint256) { return 10 * a + b; }",
    ], [
        call_witness("plain_order", "bytes memory r = abi.encode(mark(1, 7), mark(2, 9));",
                     "(uint256 a, uint256 b) = abi.decode(r, (uint256, uint256));", "return (trace, 10 * a + b);"),
        call_witness("packed_order", "bytes memory r = abi.encodePacked(uint8(mark(1, 7)), uint8(mark(2, 9)));", "return (trace, 10 * uint8(r[0]) + uint8(r[1]));"),
        call_witness("selector_order", "bytes memory r = abi.encodeWithSelector(chooseSelector(), mark(2, 7), mark(3, 9));", "return (trace, r.length);"),
        call_witness("signature_order", "bytes memory r = abi.encodeWithSignature(chooseSignature(), mark(2, 7), mark(3, 9));", "return (trace, r.length);"),
        call_witness("signature_live_reference", 'storedSignature = "a()";',
                     "bytes memory r = abi.encodeWithSignature(storedSignature, changeSignature());",
                     "return (trace, uint32(bytes4(r)));"),
        call_witness("encode_call_receiver", "bytes memory r = abi.encodeCall(receiver().consume, (mark(2, 7), mark(3, 9)));", "return (trace, r.length);"),
        call_witness("selector_receiver", "bytes4 r = receiver().consume.selector;", "return (trace, uint32(r));"),
        call_witness("live_abi_reference", "saved = hex'07';", "bytes memory r = abi.encode(bytesReceiver(), change());",
                     "(bytes memory value, uint256 k) = abi.decode(r, (bytes, uint256));", "return (trace, 10 * uint8(value[0]) + k);"),
        Witness("decode_calldata", """function decode_calldata(bytes calldata data) external returns (uint256, uint256) {
    (uint256 a, uint256 b) = abi.decode(data, (uint256, uint256));
    return (trace, 10 * a + b);
}""", ((7).to_bytes(32, "big") + (9).to_bytes(32, "big"),)),
        call_witness("decode_receiver", "(uint256 a, uint256 b) = abi.decode(encoded(), (uint256, uint256));", "return (trace, 10 * a + b);"),
        call_witness("string_concat", "string memory r = string.concat(chooseSignature(), string(abi.encodePacked(uint8(mark(2, 7)))));",
                     "return (trace, bytes(r).length);"),
    ], """// Generated ABI witnesses.
interface Receiver { function consume(uint256 a, uint256 b) external pure returns (uint256); }
""", "AbiWitnesses")

    yield Group("witness_expression_builtins", [], [
        "error Failure(uint256 a, uint256 b);",
        "function message() internal returns (string memory) { mark(2, 0); return string(abi.encodePacked(uint8(trace))); }",
        "function stop(uint256 k) internal pure returns (uint256) { if (k == 0) revert Failure(7, 9); return k; }",
    ], [
        call_witness("require_eager_message", "require(mark(1, 1) == 1, message());", "return (trace, 0);"),
        call_witness("require_named_error", "require(mark(1, 1) == 1, Failure({b: mark(2, 7), a: mark(3, 9)}));", "return (trace, 0);"),
        call_witness("require_eager_error", "require(mark(1, 1) == 1, Failure(mark(2, 7), mark(3, 9)));", "return (trace, 0);"),
        Witness("require_failure", """function require_failure() external {
    require(mark(1, 0) == 1, message());
}""", (), True),
        Witness("require_error_failure", """function require_error_failure() external {
    require(mark(1, 0) == 1, Failure(mark(2, trace), mark(3, trace)));
}""", (), True),
        Witness("require_condition_snapshot", """function require_condition_snapshot() external {
    bool condition = mark(1, 0) == 1;
    require(condition, Failure({b: (condition = true) ? 7 : 8, a: mark(2, 9)}));
}""", (), True),
        Witness("revert_message", """function revert_message() external {
    revert(message());
}""", (), True),
        Witness("selfdestruct_beneficiary", """function selfdestruct_beneficiary() external {
    selfdestruct(payable(address(uint160(mark(1, 7)))));
}""", ()),
        call_witness("assert_condition", "assert(mark(1, 1) == 1);", "return (trace, 0);"),
        call_witness("addmod_order", "uint256 r = addmod(mark(1, 7), mark(2, 9), mark(3, 11));", "return (trace, r);"),
        call_witness("mulmod_order", "uint256 r = mulmod(mark(1, 7), mark(2, 9), mark(3, 11));", "return (trace, r);"),
        Witness("modular_operand_failure", """function modular_operand_failure(uint256 k) external returns (uint256) {
    return mulmod(mark(1, 7), stop(k), k);
}""", (0,), True),
        call_witness("ecrecover_order", "address r = ecrecover(bytes32(mark(1, 7)), uint8(mark(2, 0)), bytes32(mark(3, 9)), bytes32(mark(4, 11)));", "return (trace, uint160(r));"),
        call_witness("keccak_argument", "bytes32 r = keccak256(bytes(message()));", "return (trace, uint256(r));"),
        call_witness("balance_argument", "uint256 r = address(uint160(mark(1, 7))).balance;", "return (trace, r);"),
    ], "// Generated builtin witnesses.\n", "BuiltinWitnesses")


def statement_groups() -> Iterator[Group]:
    yield Group("witness_statement_control", [], [
        "function truth(uint256 code, bool value) internal returns (bool) { mark(code, 0); return value; }",
    ], [
        call_witness("blocks", "mark(1, 0); { mark(2, 0); mark(3, 0); }",
                     "unchecked { mark(4, 0); mark(5, 0); }", "return (trace, 0);"),
        call_witness("declaration", "(uint256 a, uint256 b) = (mark(1, 7), mark(2, 9));",
                     "uint256 c = mark(3, a * 10 + b);", "return (trace, c);"),
        call_witness("if_true", "uint256 v; if (truth(1, true)) v = mark(2, 7); else v = mark(3, 9);",
                     "return (trace, v);"),
        call_witness("if_false", "uint256 v; if (truth(1, false)) v = mark(2, 7); else v = mark(3, 9);",
                     "return (trace, v);"),
        call_witness("while_order", "uint256 i; while (truth(1, i < 2)) { mark(2, ++i); }",
                     "return (trace, i);"),
        call_witness("while_control", "uint256 i; while (truth(1, i < 3)) { ++i; mark(2, 0); if (i == 1) continue; if (i == 2) break; mark(3, 0); }",
                     "return (trace, i);"),
        call_witness("do_while_order", "uint256 i; do { mark(1, ++i); } while (truth(2, i < 2));",
                     "return (trace, i);"),
        call_witness("do_while_control", "uint256 i; do { ++i; mark(1, 0); if (i == 1) continue; if (i == 2) break; mark(3, 0); } while (truth(2, i < 3));",
                     "return (trace, i);"),
        call_witness("for_order", "uint256 total; for (uint256 i = mark(1, 0); truth(2, i < 2); i = mark(4, i + 1)) { total += mark(3, i); }",
                     "return (trace, total);"),
        call_witness("for_control", "uint256 total; for (uint256 i = mark(1, 0); truth(2, i < 3); i = mark(4, i + 1)) { mark(3, 0); if (i == 0) continue; if (i == 1) break; ++total; }",
                     "return (trace, total);"),
        call_witness("for_omissions", "uint256 i; for (;;) { mark(1, ++i); if (i == 1) continue; break; }",
                     "return (trace, i);"),
        call_witness("assembly_order", "uint256 a = mark(1, 7); assembly { a := add(a, 2) }",
                     "uint256 b = mark(2, a);", "return (trace, b);"),
    ], "// Generated statement control witnesses.\n", "StatementControlWitnesses")

    yield Group("witness_statement_results", ["bytes saved;", "bytes other;"], [
        "event Observed(uint256 indexed a, uint256 b);",
        "event Copied(bytes a, uint256 b);",
        "error Failure(uint256 a, uint256 b);",
        "function receiver() internal returns (bytes storage) { mark(1, 0); return saved; }",
        "function change() internal returns (uint256) { saved[0] = 0x09; return mark(2, 3); }",
        "function returned() internal returns (bytes memory, uint256) { return (receiver(), change()); }",
        "function secondReceiver() internal returns (bytes storage) { mark(2, 0); return other; }",
        "function returnedBoth() internal returns (bytes memory, bytes memory) { return (receiver(), secondReceiver()); }",
        "function copyOrder(bytes memory a, bytes memory b) internal pure returns (uint256 earlier) { assembly { earlier := lt(a, b) } }",
    ], [
        call_witness("declaration_copy_order", "saved = hex'07'; other = hex'08'; (bytes memory a, bytes memory b) = (receiver(), secondReceiver());",
                     "return (trace, copyOrder(a, b));"),
        call_witness("declaration_conversion_after_all", "saved = hex'07'; (bytes memory a, uint256 b) = (receiver(), change());",
                     "return (trace, uint8(a[0]) * 10 + b);"),
        call_witness("return_copy_order", "saved = hex'07'; other = hex'08'; (bytes memory a, bytes memory b) = returnedBoth();",
                     "return (trace, copyOrder(a, b));"),
        call_witness("return_order", "return (mark(1, 7), mark(2, 9));"),
        call_witness("return_alias", "uint256 a = 7; return (a, a = mark(1, 9));"),
        call_witness("return_conversion", "saved = hex'07'; (bytes memory a, uint256 b) = returned();",
                     "return (trace, uint8(a[0]) * 10 + b);"),
        call_witness("emit_order", "emit Observed(mark(1, 7), mark(2, 9));", "return (trace, 0);"),
        call_witness("emit_named", "emit Observed({b: mark(1, 9), a: mark(2, 7)});", "return (trace, 0);"),
        call_witness("emit_alias", "uint256 a = 7; emit Observed(a, a = mark(1, 9));", "return (trace, a);"),
        call_witness("emit_conversion", "saved = hex'07'; emit Copied(receiver(), change());", "return (trace, 0);"),
        Witness("revert_order", "function revert_order() external { revert Failure(mark(1, trace), mark(2, trace)); }", (), True),
        Witness("revert_named", "function revert_named() external { revert Failure({b: mark(1, trace), a: mark(2, trace)}); }", (), True),
        Witness("revert_alias", "function revert_alias() external { uint256 a = 7; revert Failure(a, a = mark(1, 9)); }", (), True),
    ], "// Generated declaration, return, event and error witnesses.\n", "StatementResultWitnesses")

    yield Group("witness_statement_modifiers", ["bytes saved;", "uint256 seen;"], [
        "function receiver() internal returns (bytes storage) { mark(1, 0); saved = hex'07'; return saved; }",
        "function change() internal returns (uint256) { saved[0] = 0x09; return mark(2, 3); }",
        "modifier record(bytes memory a, uint256 b) { seen = uint8(a[0]) * 10 + b; mark(3, 0); _; mark(5, 0); }",
        "modifier gate(uint256 v) { mark(2, 0); if (v > 10) _; }",
        "modifier twice(uint256) { mark(2, 0); _; mark(4, 0); _; }",
    ], [
        Witness("modifier_conversion", "function modifier_conversion() external record(receiver(), change()) returns (uint256, uint256) { mark(4, 0); return (trace, seen); }", ()),
        Witness("modifier_skips", "function modifier_skips() external gate(r = mark(1, 7)) returns (uint256 r) { r += mark(3, 1); }", ()),
        Witness("modifier_runs", "function modifier_runs() external gate(r = mark(1, 11)) returns (uint256 r) { r += mark(3, 1); }", ()),
        Witness("modifier_twice", "function modifier_twice() external twice(r = mark(1, 7)) returns (uint256 r) { r += mark(3, 1); }", ()),
        Witness("modifier_nested_twice", "function modifier_nested_twice() external twice(mark(1, 0)) gate(mark(3, 11)) returns (uint256 r) { r += mark(5, 1); }", ()),
    ], "// Generated modifier argument and placeholder witnesses.\n", "StatementModifierWitnesses")

    yield Group("witness_statement_creation", ["uint256 own = markBase(6, 4);"], [], [
        Witness("base_argument_order", "constructor(uint256 k) Mid(markBase(1, k)) { markBase(7, 0); }", (7,), deploy=True),
    ], """// Generated base argument and constructor execution witness.
abstract contract Base {
    uint256 traceBase;
    bytes saved;
    uint256 result;
    uint256 initial = markBase(4, 3);
    function markBase(uint256 code, uint256 v) internal returns (uint256) { traceBase = traceBase * 10 + code; return v; }
    constructor(bytes memory a, uint256 b) { result = uint8(a[0]) * 10 + b; markBase(5, 0); }
}
abstract contract Mid is Base {
    constructor(uint256 k) Base(first(k), second()) {}
    function first(uint256 k) internal returns (bytes storage) { markBase(2, 0); saved = abi.encodePacked(uint8(k)); return saved; }
    function second() internal returns (uint256) { saved[0] = 0x09; return markBase(3, 2); }
}
""", "StatementCreationWitnesses", " is Mid")


def record_deployment(target: Target, witness: Witness) -> Case:
    import json
    import pyrevm

    artifact = json.loads(target.artifact_path.read_text())
    contract = artifact["output"]["contracts"][target.entry["source"]][target.entry["contract"]]
    constructor = next(entry for entry in contract["abi"] if entry["type"] == "constructor")
    arguments = encode_tuple(constructor["inputs"], list(witness.arguments))
    code = deployed_code_at(contract["evm"]["bytecode"], 0, target.entry.get("link_addresses", {})) + arguments
    evm = pyrevm.EVM()
    sender = f"0x{SENDER:040x}"
    evm.set_balance(sender, 10**18)
    for address, library in target.libraries:
        evm.insert_account_info(f"0x{address:040x}", pyrevm.AccountInfo(code=library))
    deployed = evm.deploy(sender, code, gas=10**7, gas_price=0)
    slots = {int(variable["slot"]) for variable in target.layout["storage"]}
    storage = {slot: int(evm.storage(deployed, slot)) for slot in sorted(slots)}
    recording = Recording({"returned": "0x"}, {slot: value for slot, value in storage.items() if value}, [])
    call = Call("constructor", "typed", arguments, SENDER, 0, {}, {})
    return Case(witness.name, call, recording)


def groups() -> Iterator[Group]:
    for shape in SHAPES:
        for location in shape.locations:
            yield render(shape, location)
    yield from extra_groups()
    yield from call_groups()
    yield from expression_groups()
    yield from statement_groups()


def record(group: Group, solc: Path, out: Path) -> None:
    import pyrevm

    source = f"testdata/differential/{group.name}.sol"
    artifact = f"testdata/differential/expected/{group.name}.json"
    content = group.source()
    source_path = out / source
    source_path.parent.mkdir(parents=True, exist_ok=True)
    source_path.write_text(content)
    artifact_path = out / artifact
    write_json_atomic(artifact_path, build_artifact_from_sources(solc, {source: content}, PROFILE))
    suite = {"name": group.name, "source": source, "contract": group.contract, "artifact": artifact}
    if group.library_addresses:
        suite["link_addresses"] = {source: dict(group.library_addresses)}
    target = Target(suite, 10000, artifact_path=artifact_path)
    functions = {f["name"]: f for f in target.functions}
    cases = []
    for witness in group.witnesses:
        if witness.deploy:
            case = record_deployment(target, witness).suite_case(metadata=False)
            del case["storage"]
            case["deploy"] = True
            cases.append(case)
            continue
        f = functions[witness.name]
        sig = signature(f)
        calldata = target.selectors[sig] + encode_tuple(f["inputs"], list(witness.arguments))
        call = Call(sig, "typed", calldata, SENDER, 0, {}, {})
        recording = screen(pyrevm, target, call)
        expected = "revert" if witness.reverts else "returned"
        if expected not in recording.expect:
            raise ValueError(f"{group.name}.{witness.name}: {recording.expect}")
        cases.append(Case(witness.name, call, recording).suite_case(metadata=False))
    write_json_atomic(out / f"testdata/differential/suites/{group.name}.json", {**suite, "cases": cases})
    print(f"{group.name}: {len(cases)} witnesses", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solc", type=Path, required=True)
    parser.add_argument("--output", type=Path, default=ROOT)
    args = parser.parse_args()
    for group in groups():
        record(group, args.solc, args.output)


if __name__ == "__main__":
    main()
