#!/usr/bin/env python3
"""Enumerate access-path and assignment ordering witnesses against solc bytecode.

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
from run_differential_fuzz import Call, Case, SENDER, Target, encode_tuple, screen, signature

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

@dataclass(frozen=True)
class Group:
    name: str
    fields: list[str]
    helpers: list[str]
    witnesses: list[Witness]

    def source(self) -> str:
        body = ["uint256 trace;", *self.fields,
                f"function mark(uint256 code, uint256 v) internal returns (uint256) {{ {mix(10, 'code')} return v; }}",
                *self.helpers, *[w.source for w in self.witnesses]]
        return ('// SPDX-License-Identifier: MIT\npragma solidity ^0.8.37;\n'
                '// Generated access-order witnesses.\n'
                'struct Leaf { uint256 x; }\nstruct Box { uint256 x; Leaf child; }\n'
                'contract AccessWitnesses {\n' + "\n".join(indent(body)) + "\n}\n")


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
    FormPlan("SrcArrayLength", 3),
    FormPlan("SrcMemberAccess", 1, ("member", "aggregate_array", "mapping", "bytes_mapping", "push")),
    FormPlan("SrcArrayMember", 1, reason="callee syntax, ordered by the push or pop rule"),
    FormPlan("SrcLiteral", 3),
    FormPlan("SrcUnaryOperation", 1, ("assignments",),
             "increment, decrement, delete including memory default before target capture; remaining operators step 3"),
    FormPlan("SrcBinaryOperation", 3),
    FormPlan("SrcConditional", 3),
    FormPlan("SrcAssignment", 1, ("assignments", "member", "array", "bytes", "mapping", "bytes_mapping", "aggregate_array", "push", "bytes_push"),
             "reference-valued memory element assignment rechecks the index after the write"),
    FormPlan("SrcIndexAccess", 1, ("array", "aggregate_array", "mapping", "bytes_mapping", "bytes", "fixed_bytes", "assignments")),
    FormPlan("SrcIndexRangeAccess", 3),
    FormPlan("SrcTupleExpression", 1, ("assignments",), "parentheses and tuple targets; ordinary tuples step 3"),
    FormPlan("SrcInlineArray", 3),
    FormPlan("SrcFunctionCall", 1, ("push", "bytes_push", "assignments"), "array members; remaining calls step 2"),
    FormPlan("SrcBaseCall", 2),
    FormPlan("SrcStaticFunction", 2),
    FormPlan("SrcAttachedFunction", 2),
    FormPlan("SrcBuiltinCall", 3),
    FormPlan("SrcRequireError", 3),
    FormPlan("SrcTypeConversion", 3),
    FormPlan("SrcEnvironment", 3),
    FormPlan("SrcExternalCall", 2),
    FormPlan("SrcTypeMember", 3),
    FormPlan("SrcNew", 3),
    FormPlan("SrcCreate", 2),
    FormPlan("SrcStructConstructor", 3),
    FormPlan("SrcEnumValue", 3),
    FormPlan("SrcBuiltinOperation", 3),
    FormPlan("SrcModular", 3),
    FormPlan("SrcSelector", 3),
    FormPlan("SrcContractCode", 3),
    FormPlan("SrcExternalFunction", 2),
    FormPlan("SrcFunctionMember", 2),
    FormPlan("SrcExternalFunctionCall", 2),
    FormPlan("SrcCallOptions", 2),
    FormPlan("SrcAbiEncode", 3),
    FormPlan("SrcAbiDecode", 3),
    FormPlan("SrcLowLevelCall", 2),
    FormPlan("SrcTransfer", 2),
    FormPlan("SrcUnsupportedExpr", 3),
    FormPlan("SrcBlock", 4),
    FormPlan("SrcUncheckedBlock", 4),
    FormPlan("SrcExpressionStatement", 4),
    FormPlan("SrcVariableDeclarationStatement", 4),
    FormPlan("SrcIfStatement", 4),
    FormPlan("SrcTryStatement", 2),
    FormPlan("SrcWhileStatement", 4),
    FormPlan("SrcDoWhileStatement", 4),
    FormPlan("SrcForStatement", 4),
    FormPlan("SrcBreak", 4),
    FormPlan("SrcContinue", 4),
    FormPlan("SrcReturn", 4),
    FormPlan("SrcEmit", 4),
    FormPlan("SrcRevertError", 4),
    FormPlan("SrcInlineAssembly", 4),
    FormPlan("SrcPlaceholder", 4),
    FormPlan("SrcUnsupportedStmt", 4),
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

def groups() -> Iterator[Group]:
    for shape in SHAPES:
        for location in shape.locations:
            yield render(shape, location)
    yield from extra_groups()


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
    suite = {"name": group.name, "source": source, "contract": "AccessWitnesses", "artifact": artifact}
    target = Target(suite, 10000, artifact_path=artifact_path)
    functions = {f["name"]: f for f in target.functions}
    cases = []
    for witness in group.witnesses:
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
