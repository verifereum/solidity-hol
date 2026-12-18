// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated access-order witnesses.
struct Leaf { uint256 x; }
struct Box { uint256 x; Leaf child; }
contract AccessWitnesses {
    uint256 trace;
    bytes data;
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    function receiver() internal returns (bytes storage) { mark(1, 0); return data; }
    function rhs(uint256 v) internal returns (bytes1) { mark(3, 0); data[0] = hex"09"; return bytes1(uint8(v)); }
    function state_read() external returns (uint256, uint256) {
        data = hex"0708";
        uint256 value = uint256(uint8(data[mark(2, 0)])) + uint256(uint8(rhs(5)));
        return (trace, value);
    }
    function state_write() external returns (uint256, uint256) {
        data = hex"0708";
        data[mark(2, 0)] = rhs(5);
        return (trace, uint256(uint8(data[0])));
    }
    function state_compound() external returns (uint256, uint256) {
        data = hex"0708";
        data[mark(2, 0)] ^= rhs(5);
        return (trace, uint256(uint8(data[0])));
    }
    function state_delete() external returns (uint256, uint256) {
        data = hex"0708";
        delete data[mark(2, 0)];
        return (trace, uint256(uint8(data[0])));
    }
    function local_read() external returns (uint256, uint256) {
        data = hex"0708";
        bytes storage local = data;
        uint256 value = uint256(uint8(local[mark(2, 0)])) + uint256(uint8(rhs(5)));
        return (trace, value);
    }
    function local_write() external returns (uint256, uint256) {
        data = hex"0708";
        bytes storage local = data;
        local[mark(2, 0)] = rhs(5);
        return (trace, uint256(uint8(data[0])));
    }
    function local_compound() external returns (uint256, uint256) {
        data = hex"0708";
        bytes storage local = data;
        local[mark(2, 0)] ^= rhs(5);
        return (trace, uint256(uint8(data[0])));
    }
    function local_delete() external returns (uint256, uint256) {
        data = hex"0708";
        bytes storage local = data;
        delete local[mark(2, 0)];
        return (trace, uint256(uint8(data[0])));
    }
    function call_read() external returns (uint256, uint256) {
        data = hex"0708";
        uint256 value = uint256(uint8(receiver()[mark(2, 0)])) + uint256(uint8(rhs(5)));
        return (trace, value);
    }
    function call_write() external returns (uint256, uint256) {
        data = hex"0708";
        receiver()[mark(2, 0)] = rhs(5);
        return (trace, uint256(uint8(data[0])));
    }
    function call_compound() external returns (uint256, uint256) {
        data = hex"0708";
        receiver()[mark(2, 0)] ^= rhs(5);
        return (trace, uint256(uint8(data[0])));
    }
    function call_delete() external returns (uint256, uint256) {
        data = hex"0708";
        delete receiver()[mark(2, 0)];
        return (trace, uint256(uint8(data[0])));
    }
}
