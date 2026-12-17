// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated access-order witnesses.
struct Leaf { uint256 x; }
struct Box { uint256 x; Leaf child; }
contract AccessWitnesses {
    uint256 trace;
    Box data;
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    function receiver() internal returns (Box storage) { mark(1, 0); return data; }
    function rhs(uint256 v) internal returns (uint256) { mark(3, 0); data.x = 9; return v; }
    function state_read() external returns (uint256, uint256) {
        data.x = 7;
        data.child.x = 8;
        uint256 value = data.x + rhs(5);
        return (trace, value);
    }
    function state_write() external returns (uint256, uint256) {
        data.x = 7;
        data.child.x = 8;
        data.x = rhs(5);
        return (trace, data.x);
    }
    function state_compound() external returns (uint256, uint256) {
        data.x = 7;
        data.child.x = 8;
        data.x += rhs(5);
        return (trace, data.x);
    }
    function state_delete() external returns (uint256, uint256) {
        data.x = 7;
        data.child.x = 8;
        delete data.x;
        return (trace, data.x);
    }
    function state_pointer_binding() external returns (uint256, uint256) {
        data.x = 7;
        data.child.x = 8;
        Leaf storage alias_ = data.child;
        alias_.x = mark(3, 9);
        return (trace, alias_.x);
    }
    function local_read() external returns (uint256, uint256) {
        data.x = 7;
        data.child.x = 8;
        Box storage local = data;
        uint256 value = local.x + rhs(5);
        return (trace, value);
    }
    function local_write() external returns (uint256, uint256) {
        data.x = 7;
        data.child.x = 8;
        Box storage local = data;
        local.x = rhs(5);
        return (trace, data.x);
    }
    function local_compound() external returns (uint256, uint256) {
        data.x = 7;
        data.child.x = 8;
        Box storage local = data;
        local.x += rhs(5);
        return (trace, data.x);
    }
    function local_delete() external returns (uint256, uint256) {
        data.x = 7;
        data.child.x = 8;
        Box storage local = data;
        delete local.x;
        return (trace, data.x);
    }
    function local_pointer_binding() external returns (uint256, uint256) {
        data.x = 7;
        data.child.x = 8;
        Box storage local = data;
        Leaf storage alias_ = local.child;
        alias_.x = mark(3, 9);
        return (trace, alias_.x);
    }
    function call_read() external returns (uint256, uint256) {
        data.x = 7;
        data.child.x = 8;
        uint256 value = receiver().x + rhs(5);
        return (trace, value);
    }
    function call_write() external returns (uint256, uint256) {
        data.x = 7;
        data.child.x = 8;
        receiver().x = rhs(5);
        return (trace, data.x);
    }
    function call_compound() external returns (uint256, uint256) {
        data.x = 7;
        data.child.x = 8;
        receiver().x += rhs(5);
        return (trace, data.x);
    }
    function call_delete() external returns (uint256, uint256) {
        data.x = 7;
        data.child.x = 8;
        delete receiver().x;
        return (trace, data.x);
    }
    function call_pointer_binding() external returns (uint256, uint256) {
        data.x = 7;
        data.child.x = 8;
        Leaf storage alias_ = receiver().child;
        alias_.x = mark(3, 9);
        return (trace, alias_.x);
    }
}
