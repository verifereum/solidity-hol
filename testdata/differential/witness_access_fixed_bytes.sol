// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated access-order witnesses.
struct Leaf { uint256 x; }
struct Box { uint256 x; Leaf child; }
contract AccessWitnesses {
    uint256 trace;
    bytes2 data;
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    function receiver() internal returns (bytes2) { mark(1, 0); return data; }
    function replace() internal returns (uint256) { mark(2, 0); data = hex"0900"; return 0; }
    function state_read() external returns (uint256, uint256) {
        data = hex"0708";
        uint256 v = uint8(data[replace()]);
        return (trace, v);
    }
    function local_read() external returns (uint256, uint256) {
        bytes2 local = hex"0708";
        uint256 v = uint8(local[mark(2, uint16(local = hex"0900") % 2)]);
        return (trace, v);
    }
    function call_read() external returns (uint256, uint256) {
        data = hex"0708";
        uint256 v = uint8(receiver()[replace()]);
        return (trace, v);
    }
}
