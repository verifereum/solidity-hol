// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated access-order witnesses.
struct Leaf { uint256 x; }
struct Box { uint256 x; Leaf child; }
contract AccessWitnesses {
    uint256 trace;
    mapping(bytes => Leaf) data;
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    function receiver() internal returns (mapping(bytes => Leaf) storage) { mark(1, 0); return data; }
    function rhs(uint256 v) internal returns (uint256) { mark(3, 0); data[hex"07"].x = 9; return v; }
    function state_read() external returns (uint256, uint256) {
        data[hex"07"].x = 7;
        uint256 value = data[abi.encodePacked(bytes1(uint8(mark(2, 7))))].x + rhs(5);
        return (trace, value);
    }
    function state_write() external returns (uint256, uint256) {
        data[hex"07"].x = 7;
        data[abi.encodePacked(bytes1(uint8(mark(2, 7))))].x = rhs(5);
        return (trace, data[hex"07"].x);
    }
    function state_compound() external returns (uint256, uint256) {
        data[hex"07"].x = 7;
        data[abi.encodePacked(bytes1(uint8(mark(2, 7))))].x += rhs(5);
        return (trace, data[hex"07"].x);
    }
    function state_delete() external returns (uint256, uint256) {
        data[hex"07"].x = 7;
        delete data[abi.encodePacked(bytes1(uint8(mark(2, 7))))].x;
        return (trace, data[hex"07"].x);
    }
    function state_pointer_binding() external returns (uint256, uint256) {
        data[hex"07"].x = 7;
        Leaf storage alias_ = data[abi.encodePacked(bytes1(uint8(mark(2, 7))))];
        alias_.x = mark(3, 9);
        return (trace, alias_.x);
    }
    function local_read() external returns (uint256, uint256) {
        data[hex"07"].x = 7;
        mapping(bytes => Leaf) storage local = data;
        uint256 value = local[abi.encodePacked(bytes1(uint8(mark(2, 7))))].x + rhs(5);
        return (trace, value);
    }
    function local_write() external returns (uint256, uint256) {
        data[hex"07"].x = 7;
        mapping(bytes => Leaf) storage local = data;
        local[abi.encodePacked(bytes1(uint8(mark(2, 7))))].x = rhs(5);
        return (trace, data[hex"07"].x);
    }
    function local_compound() external returns (uint256, uint256) {
        data[hex"07"].x = 7;
        mapping(bytes => Leaf) storage local = data;
        local[abi.encodePacked(bytes1(uint8(mark(2, 7))))].x += rhs(5);
        return (trace, data[hex"07"].x);
    }
    function local_delete() external returns (uint256, uint256) {
        data[hex"07"].x = 7;
        mapping(bytes => Leaf) storage local = data;
        delete local[abi.encodePacked(bytes1(uint8(mark(2, 7))))].x;
        return (trace, data[hex"07"].x);
    }
    function local_pointer_binding() external returns (uint256, uint256) {
        data[hex"07"].x = 7;
        mapping(bytes => Leaf) storage local = data;
        Leaf storage alias_ = local[abi.encodePacked(bytes1(uint8(mark(2, 7))))];
        alias_.x = mark(3, 9);
        return (trace, alias_.x);
    }
    function call_read() external returns (uint256, uint256) {
        data[hex"07"].x = 7;
        uint256 value = receiver()[abi.encodePacked(bytes1(uint8(mark(2, 7))))].x + rhs(5);
        return (trace, value);
    }
    function call_write() external returns (uint256, uint256) {
        data[hex"07"].x = 7;
        receiver()[abi.encodePacked(bytes1(uint8(mark(2, 7))))].x = rhs(5);
        return (trace, data[hex"07"].x);
    }
    function call_compound() external returns (uint256, uint256) {
        data[hex"07"].x = 7;
        receiver()[abi.encodePacked(bytes1(uint8(mark(2, 7))))].x += rhs(5);
        return (trace, data[hex"07"].x);
    }
    function call_delete() external returns (uint256, uint256) {
        data[hex"07"].x = 7;
        delete receiver()[abi.encodePacked(bytes1(uint8(mark(2, 7))))].x;
        return (trace, data[hex"07"].x);
    }
    function call_pointer_binding() external returns (uint256, uint256) {
        data[hex"07"].x = 7;
        Leaf storage alias_ = receiver()[abi.encodePacked(bytes1(uint8(mark(2, 7))))];
        alias_.x = mark(3, 9);
        return (trace, alias_.x);
    }
}
