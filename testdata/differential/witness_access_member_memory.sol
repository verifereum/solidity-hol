// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated access-order witnesses.
struct Leaf { uint256 x; }
struct Box { uint256 x; Leaf child; }
contract AccessWitnesses {
    uint256 trace;
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    function receiver(Box memory r) internal returns (Box memory) { mark(1, 0); return r; }
    function rhs(Box memory r, uint256 v) internal returns (uint256) { mark(3, 0); r.x = 9; return v; }
    function local_read() external returns (uint256, uint256) {
        Box memory data = Box(7, Leaf(8));
        uint256 value = data.x + rhs(data, 5);
        return (trace, value);
    }
    function local_write() external returns (uint256, uint256) {
        Box memory data = Box(7, Leaf(8));
        data.x = rhs(data, 5);
        return (trace, data.x);
    }
    function local_compound() external returns (uint256, uint256) {
        Box memory data = Box(7, Leaf(8));
        data.x += rhs(data, 5);
        return (trace, data.x);
    }
    function local_delete() external returns (uint256, uint256) {
        Box memory data = Box(7, Leaf(8));
        delete data.x;
        return (trace, data.x);
    }
    function call_read() external returns (uint256, uint256) {
        Box memory data = Box(7, Leaf(8));
        uint256 value = receiver(data).x + rhs(data, 5);
        return (trace, value);
    }
    function call_write() external returns (uint256, uint256) {
        Box memory data = Box(7, Leaf(8));
        receiver(data).x = rhs(data, 5);
        return (trace, data.x);
    }
    function call_compound() external returns (uint256, uint256) {
        Box memory data = Box(7, Leaf(8));
        receiver(data).x += rhs(data, 5);
        return (trace, data.x);
    }
    function call_delete() external returns (uint256, uint256) {
        Box memory data = Box(7, Leaf(8));
        delete receiver(data).x;
        return (trace, data.x);
    }
}
