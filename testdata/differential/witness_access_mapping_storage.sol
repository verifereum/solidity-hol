// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated access-order witnesses.
struct Leaf { uint256 x; }
struct Box { uint256 x; Leaf child; }
contract AccessWitnesses {
    uint256 trace;
    mapping(uint256 => Leaf) data;
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    function receiver() internal returns (mapping(uint256 => Leaf) storage) { mark(1, 0); return data; }
    function rhs(uint256 v) internal returns (uint256) { mark(3, 0); data[0].x = 9; return v; }
    function state_read() external returns (uint256, uint256) {
        data[0].x = 7;
        uint256 value = data[mark(2, 0)].x + rhs(5);
        return (trace, value);
    }
    function state_write() external returns (uint256, uint256) {
        data[0].x = 7;
        data[mark(2, 0)].x = rhs(5);
        return (trace, data[0].x);
    }
    function state_compound() external returns (uint256, uint256) {
        data[0].x = 7;
        data[mark(2, 0)].x += rhs(5);
        return (trace, data[0].x);
    }
    function state_delete() external returns (uint256, uint256) {
        data[0].x = 7;
        delete data[mark(2, 0)].x;
        return (trace, data[0].x);
    }
    function state_pointer_binding() external returns (uint256, uint256) {
        data[0].x = 7;
        Leaf storage alias_ = data[mark(2, 0)];
        alias_.x = mark(3, 9);
        return (trace, alias_.x);
    }
    function local_read() external returns (uint256, uint256) {
        data[0].x = 7;
        mapping(uint256 => Leaf) storage local = data;
        uint256 value = local[mark(2, 0)].x + rhs(5);
        return (trace, value);
    }
    function local_write() external returns (uint256, uint256) {
        data[0].x = 7;
        mapping(uint256 => Leaf) storage local = data;
        local[mark(2, 0)].x = rhs(5);
        return (trace, data[0].x);
    }
    function local_compound() external returns (uint256, uint256) {
        data[0].x = 7;
        mapping(uint256 => Leaf) storage local = data;
        local[mark(2, 0)].x += rhs(5);
        return (trace, data[0].x);
    }
    function local_delete() external returns (uint256, uint256) {
        data[0].x = 7;
        mapping(uint256 => Leaf) storage local = data;
        delete local[mark(2, 0)].x;
        return (trace, data[0].x);
    }
    function local_pointer_binding() external returns (uint256, uint256) {
        data[0].x = 7;
        mapping(uint256 => Leaf) storage local = data;
        Leaf storage alias_ = local[mark(2, 0)];
        alias_.x = mark(3, 9);
        return (trace, alias_.x);
    }
    function call_read() external returns (uint256, uint256) {
        data[0].x = 7;
        uint256 value = receiver()[mark(2, 0)].x + rhs(5);
        return (trace, value);
    }
    function call_write() external returns (uint256, uint256) {
        data[0].x = 7;
        receiver()[mark(2, 0)].x = rhs(5);
        return (trace, data[0].x);
    }
    function call_compound() external returns (uint256, uint256) {
        data[0].x = 7;
        receiver()[mark(2, 0)].x += rhs(5);
        return (trace, data[0].x);
    }
    function call_delete() external returns (uint256, uint256) {
        data[0].x = 7;
        delete receiver()[mark(2, 0)].x;
        return (trace, data[0].x);
    }
    function call_pointer_binding() external returns (uint256, uint256) {
        data[0].x = 7;
        Leaf storage alias_ = receiver()[mark(2, 0)];
        alias_.x = mark(3, 9);
        return (trace, alias_.x);
    }
}
