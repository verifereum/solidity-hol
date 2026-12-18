// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated access-order witnesses.
struct Leaf { uint256 x; }
struct Box { uint256 x; Leaf child; }
contract AccessWitnesses {
    uint256 trace;
    uint256[] data;
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    function receiver() internal returns (uint256[] storage) { mark(1, 0); return data; }
    function rhs(uint256 v) internal returns (uint256) { mark(3, 0); data[0] = 9; return v; }
    function state_read() external returns (uint256, uint256) {
        data.push(7);
        data.push(8);
        uint256 value = data[mark(2, 0)] + rhs(5);
        return (trace, value);
    }
    function state_write() external returns (uint256, uint256) {
        data.push(7);
        data.push(8);
        data[mark(2, 0)] = rhs(5);
        return (trace, data[0]);
    }
    function state_compound() external returns (uint256, uint256) {
        data.push(7);
        data.push(8);
        data[mark(2, 0)] += rhs(5);
        return (trace, data[0]);
    }
    function state_delete() external returns (uint256, uint256) {
        data.push(7);
        data.push(8);
        delete data[mark(2, 0)];
        return (trace, data[0]);
    }
    function local_read() external returns (uint256, uint256) {
        data.push(7);
        data.push(8);
        uint256[] storage local = data;
        uint256 value = local[mark(2, 0)] + rhs(5);
        return (trace, value);
    }
    function local_write() external returns (uint256, uint256) {
        data.push(7);
        data.push(8);
        uint256[] storage local = data;
        local[mark(2, 0)] = rhs(5);
        return (trace, data[0]);
    }
    function local_compound() external returns (uint256, uint256) {
        data.push(7);
        data.push(8);
        uint256[] storage local = data;
        local[mark(2, 0)] += rhs(5);
        return (trace, data[0]);
    }
    function local_delete() external returns (uint256, uint256) {
        data.push(7);
        data.push(8);
        uint256[] storage local = data;
        delete local[mark(2, 0)];
        return (trace, data[0]);
    }
    function call_read() external returns (uint256, uint256) {
        data.push(7);
        data.push(8);
        uint256 value = receiver()[mark(2, 0)] + rhs(5);
        return (trace, value);
    }
    function call_write() external returns (uint256, uint256) {
        data.push(7);
        data.push(8);
        receiver()[mark(2, 0)] = rhs(5);
        return (trace, data[0]);
    }
    function call_compound() external returns (uint256, uint256) {
        data.push(7);
        data.push(8);
        receiver()[mark(2, 0)] += rhs(5);
        return (trace, data[0]);
    }
    function call_delete() external returns (uint256, uint256) {
        data.push(7);
        data.push(8);
        delete receiver()[mark(2, 0)];
        return (trace, data[0]);
    }
}
