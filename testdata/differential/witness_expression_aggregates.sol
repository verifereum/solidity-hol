// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated aggregate witnesses.
struct Numbers { uint256 a; uint256 b; }
struct Record { bytes data; uint256 value; }
struct BytePair { bytes a; bytes b; }
contract AggregateWitnesses {
    uint256 trace;
    bytes saved;
    bytes otherSaved;
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    function freePointer() internal pure returns (uint256 n) { assembly { n := mload(0x40) } }
    function markedPointer(uint256 code) internal returns (uint256) { mark(code, 0); return freePointer(); }
    function priorElement() internal returns (uint256 value) { mark(2, 0); assembly { value := mload(sub(mload(0x40), 64)) } }
    function bytesReceiver() internal returns (bytes storage) { mark(1, 0); return saved; }
    function memoryReceiver() internal returns (bytes memory) { mark(2, 0); return saved; }
    function secondReceiver() internal returns (bytes storage) { mark(2, 0); return otherSaved; }
    function change() internal returns (uint256) { saved[0] = 0x09; return mark(2, 3); }
    function receiver(bytes calldata b) internal returns (bytes calldata) { mark(1, 0); return b; }
    function pair(bytes memory a, bytes memory b) internal pure returns (uint256 result) { assembly { result := lt(a, b) } }
    function inline_allocation() external returns (uint256, uint256) {
        uint256 beforePtr = freePointer();
        uint256[2] memory r = [markedPointer(1), markedPointer(2)];
        return (trace, (r[0] - beforePtr) * 1000 + r[1] - beforePtr);
    }
    function inline_element_write() external returns (uint256, uint256) {
        uint256[2] memory r = [mark(1, 7), priorElement()];
        return (trace, r[1]);
    }
    function inline_element_conversion() external returns (uint256, uint256) {
        saved = hex'07';
        bytes[2] memory r = [bytes(bytesReceiver()), abi.encodePacked(uint8(change()))];
        return (trace, uint8(r[0][0]));
    }
    function struct_arguments() external returns (uint256, uint256) {
        uint256 beforePtr = freePointer();
        Numbers memory r = Numbers(markedPointer(1), markedPointer(2));
        return (trace, (r.a - beforePtr) * 1000 + r.b - beforePtr);
    }
    function struct_conversion() external returns (uint256, uint256) {
        saved = hex'07';
        Record memory r = Record(bytesReceiver(), change());
        return (trace, 10 * uint8(r.data[0]) + r.value);
    }
    function struct_field_order() external returns (uint256, uint256) {
        saved = hex'07'; otherSaved = hex'09';
        BytePair memory r = BytePair({b: secondReceiver(), a: bytesReceiver()});
        return (trace, pair(r.a, r.b));
    }
    function struct_allocation_before_copy() external returns (uint256, uint256) {
        saved = hex'07'; otherSaved = hex'09';
        BytePair memory r = BytePair(bytesReceiver(), secondReceiver());
        bytes memory a = r.a; bytes memory b = r.b; uint256 beforeFields;
        assembly { beforeFields := and(lt(r, a), lt(r, b)) }
        return (trace, beforeFields);
    }
    function struct_named() external returns (uint256, uint256) {
        Numbers memory r = Numbers({b: mark(1, 7), a: mark(2, 9)});
        return (trace, 10 * r.a + r.b);
    }
    function new_array() external returns (uint256, uint256) {
        uint256 beforePtr = freePointer();
        uint256[] memory r = new uint256[](mark(1, 2));
        return (trace, 1000 * r.length + freePointer() - beforePtr);
    }
    function new_empty_array() external returns (uint256, uint256) {
        uint256[] memory r = new uint256[](mark(1, 0));
        return (trace, r.length);
    }
    function dynamic_length_receiver() external returns (uint256, uint256) {
        saved = hex'0708';
        uint256 r = bytesReceiver().length;
        return (trace, r);
    }
    function new_bytes() external returns (uint256, uint256) {
        bytes memory r = new bytes(mark(1, 3));
        return (trace, r.length);
    }
    function fixed_length_receiver() external returns (uint256, uint256) {
        uint256 r = bytes4(uint32(mark(1, 7))).length;
        return (trace, r);
    }
    function conditional_copy() external returns (uint256, uint256) {
        saved = hex'07';
        bytes memory unused = hex'09';
        bytes memory r = mark(1, 1) == 1 ? memoryReceiver() : unused;
        return (trace, uint8(r[0]));
    }
    function conditional_skips_copy() external returns (uint256, uint256) {
        saved = hex'07';
        bytes memory other = hex'09';
        uint256 beforePtr = freePointer();
        bytes memory r = mark(1, 0) == 1 ? saved : other;
        return (trace, 1000 * (freePointer() - beforePtr) + uint8(r[0]));
    }
    function conditional_storage() external returns (uint256, uint256) {
        saved = hex'07'; otherSaved = hex'09';
        bytes storage r = mark(1, 1) == 1 ? bytesReceiver() : otherSaved;
        return (trace, uint8(r[0]));
    }
    function tuple_conditional_copy() external returns (uint256, uint256) {
        saved = hex'07';
        bytes memory other = hex'05';
        (bytes memory r, uint256 value) = mark(1, 1) == 1 ? (saved, change()) : (other, uint256(5));
        return (trace, 10 * uint8(r[0]) + value);
    }
    function tuple_conditional_copy_order() external returns (uint256, uint256) {
        saved = hex'07'; otherSaved = hex'09';
        bytes memory m1 = hex'05'; bytes memory m2 = hex'06';
        (bytes memory a, bytes memory b) = mark(1, 1) == 1 ? (saved, otherSaved) : (m1, m2);
        return (trace, pair(a, b));
    }
    function slice_bounds(bytes calldata data) external returns (uint256, uint256) {
        bytes calldata r = receiver(data)[mark(2, 1):mark(3, 3)];
        return (trace, uint8(r[0]));
    }
    function slice_base_alias(bytes calldata data, bytes calldata other) external returns (uint256, uint256) {
        bytes calldata r = data[0:(data = other).length];
        return (trace, uint8(r[0]));
    }
    function slice_start_alias(bytes calldata data, uint256 index) external returns (uint256, uint256) {
        bytes calldata r = data[index:index = 3];
        return (trace, r.length);
    }
    function slice_start(bytes calldata data) external returns (uint256, uint256) {
        bytes calldata r = receiver(data)[mark(2, 1):];
        return (trace, r.length);
    }
    function slice_full(bytes calldata data) external returns (uint256, uint256) {
        bytes calldata r = receiver(data)[:];
        return (trace, r.length);
    }
    function slice_end(bytes calldata data) external returns (uint256, uint256) {
        bytes calldata r = receiver(data)[:mark(2, 1)];
        return (trace, r.length);
    }
}
