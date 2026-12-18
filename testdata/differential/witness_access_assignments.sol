// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated access-order witnesses.
struct Leaf { uint256 x; }
struct Box { uint256 x; Leaf child; }
contract AccessWitnesses {
    uint256 trace;
    uint256 scalar;
    uint256[] data;
    uint256[] other;
    bytes[] chunks;
    Leaf[] structs;
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    function changeScalar(uint256 code, uint256 value) internal returns (uint256) { mark(code, 0); scalar = 9; return value; }
    function arrayReceiver() internal returns (uint256[] storage) { mark(1, 0); return data; }
    function failingIndex() internal pure returns (uint256) { revert("target index"); }
    function compound_alias() external returns (uint256, uint256) {
        scalar = 7;
        scalar += changeScalar(3, 5);
        return (trace, scalar);
    }
    function plain_assignment_index() external returns (uint256, uint256) {
        uint256[] memory a = new uint256[](2);
        uint256 i = 0;
        a[mark(2, i = 1)] = mark(3, i = 0) + 7;
        return (trace, a[0] * 10 + a[1] + i);
    }
    function prefix_postfix() external returns (uint256, uint256) {
        data.push(7);
        uint256 old = data[mark(1, 0)]++;
        uint256 next = ++data[mark(2, 0)];
        uint256 old2 = data[mark(3, 0)]--;
        uint256 next2 = --data[mark(4, 0)];
        return (trace, old * 1000 + next * 100 + old2 * 10 + next2);
    }
    function tuple_storage_alias() external returns (uint256, uint256) {
        data.push(0);
        (data[mark(1, 0)], data[mark(2, 0)]) = (mark(3, 7), mark(4, 8));
        return (trace, data[0]);
    }
    function tuple_memory_index() external returns (uint256, uint256) {
        uint256[] memory a = new uint256[](2);
        uint256 i = 0;
        (a[mark(1, i)], a[mark(2, i = 1)]) = (mark(3, 7), mark(4, 8));
        return (trace, a[0] * 10 + a[1]);
    }
    function tuple_memory_receiver() external returns (uint256, uint256) {
        Leaf memory a = Leaf(0);
        Leaf memory b = Leaf(0);
        Leaf memory p = a;
        (p.x, (p = b).x) = (mark(3, 7), mark(4, 8));
        return (trace, a.x * 10 + b.x);
    }
    function tuple_nested() external returns (uint256, uint256) {
        data.push(0); data.push(0);
        ((data[mark(1, 0)],), data[mark(2, 1)]) = ((mark(3, 7), mark(4, 9)), mark(5, 8));
        return (trace, data[0] * 10 + data[1]);
    }
    function storage_pointer_index() external returns (uint256, uint256) {
        data.push(7); other.push(9);
        uint256[] storage p = data;
        uint256 v = p[mark(2, (p = other).length - 1)];
        return (trace, v);
    }
    function memory_pointer_index() external returns (uint256, uint256) {
        uint256[] memory a = new uint256[](1);
        uint256[] memory b = new uint256[](1);
        a[0] = 7; b[0] = 9;
        uint256[] memory p = a;
        uint256 v = p[mark(2, (p = b).length - 1)];
        return (trace, v);
    }
    function nested_storage_bytes() external returns (uint256, uint256) {
        chunks.push(hex"0708");
        chunks.push(hex"090a");
        chunks[mark(1, 0)][mark(2, 1)] = bytes1(uint8(mark(3, 11)));
        uint256 v = uint8(chunks[mark(4, 0)][mark(5, 1)]);
        return (trace, v);
    }
    function parenthesized_target() external returns (uint256, uint256) {
        data.push(7);
        ((data)[mark(2, 0)]) = mark(3, 8);
        return (trace, (data)[0]);
    }
    function push_and_pop() external returns (uint256, uint256) {
        data.push(7);
        arrayReceiver().push(mark(2, 8));
        arrayReceiver().pop();
        return (trace, data.length * 10 + data[0]);
    }
    function tuple_memory_array_receiver() external returns (uint256, uint256) {
        uint256[] memory a = new uint256[](1);
        uint256[] memory b = new uint256[](1);
        uint256[] memory p = a;
        (p[0], (p = b)[0]) = (mark(3, 7), mark(4, 8));
        return (trace, a[0] * 10 + b[0]);
    }
    function tuple_memory_bytes_receiver() external returns (uint256, uint256) {
        bytes memory a = hex"00";
        bytes memory b = hex"00";
        bytes memory p = a;
        (p[0], (p = b)[0]) = (bytes1(uint8(mark(3, 7))), bytes1(uint8(mark(4, 8))));
        return (trace, uint8(a[0]) * 10 + uint8(b[0]));
    }
    function delete_aggregate() external returns (uint256, uint256) {
        structs.push().x = 7;
        delete structs[mark(2, 0)];
        return (trace, structs[0].x);
    }
    function tuple_bounds() external returns (uint256, uint256) {
        uint256[] memory a = new uint256[](1);
        (a[mark(1, 1)], a[mark(2, 0)]) = (mark(3, 7), mark(4, 8));
        return (trace, a[0]);
    }
    function tuple_bounds_phase() external returns (uint256, uint256) {
        uint256[] memory a = new uint256[](1);
        (a[1], a[failingIndex()]) = (mark(3, 7), mark(4, 8));
        return (trace, a[0]);
    }
    function delete_memory_default_phase() external pure {
        Leaf[] memory a = new Leaf[](0);
        assembly { mstore(0x40, 0xffffffffffffffff) }
        delete a[0];
    }
    function assignment_memory_result_phase() external pure returns (uint256[] memory) {
        uint256[][] memory a = new uint256[][](0);
        uint256[] memory b = new uint256[](0);
        assembly { mstore(a, not(0)) }
        return a[type(uint256).max / 32] = b;
    }
}
