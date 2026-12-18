// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated access-order witnesses.
struct Leaf { uint256 x; }
struct Box { uint256 x; Leaf child; }
contract AccessWitnesses {
    uint256 trace;
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    function receiver(bytes calldata r) internal returns (bytes calldata) { mark(1, 0); return r; }
    function local_read(bytes calldata data) external returns (uint256, uint256) {
        uint256 value = uint256(uint8(data[mark(2, 0)])) + uint256(uint8(bytes1(uint8(mark(3, 5)))));
        return (trace, value);
    }
    function call_read(bytes calldata data) external returns (uint256, uint256) {
        uint256 value = uint256(uint8(receiver(data)[mark(2, 0)])) + uint256(uint8(bytes1(uint8(mark(3, 5)))));
        return (trace, value);
    }
}
