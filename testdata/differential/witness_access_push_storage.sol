// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated access-order witnesses.
struct Leaf { uint256 x; }
struct Box { uint256 x; Leaf child; }
contract AccessWitnesses {
    uint256 trace;
    Leaf[] data;
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    function receiver() internal returns (Leaf[] storage) { mark(1, 0); return data; }
    function rhs(uint256 v) internal returns (uint256) { mark(3, 0); data.push().x = 9; return v; }
    function state_read() external returns (uint256, uint256) {
        uint256 value = data.push().x + rhs(5);
        return (trace, value);
    }
    function state_write() external returns (uint256, uint256) {
        data.push().x = rhs(5);
        return (trace, data[data.length - 1].x);
    }
    function state_compound() external returns (uint256, uint256) {
        data.push().x += rhs(5);
        return (trace, data[data.length - 1].x);
    }
    function state_delete() external returns (uint256, uint256) {
        delete data.push().x;
        return (trace, data[data.length - 1].x);
    }
    function state_pointer_binding() external returns (uint256, uint256) {
        Leaf storage alias_ = data.push();
        alias_.x = mark(3, 9);
        return (trace, alias_.x);
    }
    function local_read() external returns (uint256, uint256) {
        Leaf[] storage local = data;
        uint256 value = local.push().x + rhs(5);
        return (trace, value);
    }
    function local_write() external returns (uint256, uint256) {
        Leaf[] storage local = data;
        local.push().x = rhs(5);
        return (trace, data[data.length - 1].x);
    }
    function local_compound() external returns (uint256, uint256) {
        Leaf[] storage local = data;
        local.push().x += rhs(5);
        return (trace, data[data.length - 1].x);
    }
    function local_delete() external returns (uint256, uint256) {
        Leaf[] storage local = data;
        delete local.push().x;
        return (trace, data[data.length - 1].x);
    }
    function local_pointer_binding() external returns (uint256, uint256) {
        Leaf[] storage local = data;
        Leaf storage alias_ = local.push();
        alias_.x = mark(3, 9);
        return (trace, alias_.x);
    }
    function call_read() external returns (uint256, uint256) {
        uint256 value = receiver().push().x + rhs(5);
        return (trace, value);
    }
    function call_write() external returns (uint256, uint256) {
        receiver().push().x = rhs(5);
        return (trace, data[data.length - 1].x);
    }
    function call_compound() external returns (uint256, uint256) {
        receiver().push().x += rhs(5);
        return (trace, data[data.length - 1].x);
    }
    function call_delete() external returns (uint256, uint256) {
        delete receiver().push().x;
        return (trace, data[data.length - 1].x);
    }
    function call_pointer_binding() external returns (uint256, uint256) {
        Leaf storage alias_ = receiver().push();
        alias_.x = mark(3, 9);
        return (trace, alias_.x);
    }
}
