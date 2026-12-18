// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated access-order witnesses.
struct Leaf { uint256 x; }
struct Box { uint256 x; Leaf child; }
contract AccessWitnesses {
    uint256 trace;
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    function receiver(uint256[] calldata r) internal returns (uint256[] calldata) { mark(1, 0); return r; }
    function local_read(uint256[] calldata data) external returns (uint256, uint256) {
        uint256 value = data[mark(2, 0)] + mark(3, 5);
        return (trace, value);
    }
    function call_read(uint256[] calldata data) external returns (uint256, uint256) {
        uint256 value = receiver(data)[mark(2, 0)] + mark(3, 5);
        return (trace, value);
    }
}
