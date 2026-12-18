// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated access-order witnesses.
struct Leaf { uint256 x; }
struct Box { uint256 x; Leaf child; }
contract AccessWitnesses {
    uint256 trace;
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    function receiver(bytes memory r) internal returns (bytes memory) { mark(1, 0); return r; }
    function rhs(bytes memory r, uint256 v) internal returns (bytes1) { mark(3, 0); r[0] = hex"09"; return bytes1(uint8(v)); }
    function local_read() external returns (uint256, uint256) {
        bytes memory data = hex"0708";
        uint256 value = uint256(uint8(data[mark(2, 0)])) + uint256(uint8(rhs(data, 5)));
        return (trace, value);
    }
    function local_write() external returns (uint256, uint256) {
        bytes memory data = hex"0708";
        data[mark(2, 0)] = rhs(data, 5);
        return (trace, uint256(uint8(data[0])));
    }
    function local_compound() external returns (uint256, uint256) {
        bytes memory data = hex"0708";
        data[mark(2, 0)] ^= rhs(data, 5);
        return (trace, uint256(uint8(data[0])));
    }
    function local_delete() external returns (uint256, uint256) {
        bytes memory data = hex"0708";
        delete data[mark(2, 0)];
        return (trace, uint256(uint8(data[0])));
    }
    function call_read() external returns (uint256, uint256) {
        bytes memory data = hex"0708";
        uint256 value = uint256(uint8(receiver(data)[mark(2, 0)])) + uint256(uint8(rhs(data, 5)));
        return (trace, value);
    }
    function call_write() external returns (uint256, uint256) {
        bytes memory data = hex"0708";
        receiver(data)[mark(2, 0)] = rhs(data, 5);
        return (trace, uint256(uint8(data[0])));
    }
    function call_compound() external returns (uint256, uint256) {
        bytes memory data = hex"0708";
        receiver(data)[mark(2, 0)] ^= rhs(data, 5);
        return (trace, uint256(uint8(data[0])));
    }
    function call_delete() external returns (uint256, uint256) {
        bytes memory data = hex"0708";
        delete receiver(data)[mark(2, 0)];
        return (trace, uint256(uint8(data[0])));
    }
}
