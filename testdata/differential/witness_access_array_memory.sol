// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated access-order witnesses.
struct Leaf { uint256 x; }
struct Box { uint256 x; Leaf child; }
contract AccessWitnesses {
    uint256 trace;
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    function receiver(uint256[] memory r) internal returns (uint256[] memory) { mark(1, 0); return r; }
    function rhs(uint256[] memory r, uint256 v) internal returns (uint256) { mark(3, 0); r[0] = 9; return v; }
    function local_read() external returns (uint256, uint256) {
        uint256[] memory data = new uint256[](2);
        data[0] = 7;
        data[1] = 8;
        uint256 value = data[mark(2, 0)] + rhs(data, 5);
        return (trace, value);
    }
    function local_write() external returns (uint256, uint256) {
        uint256[] memory data = new uint256[](2);
        data[0] = 7;
        data[1] = 8;
        data[mark(2, 0)] = rhs(data, 5);
        return (trace, data[0]);
    }
    function local_compound() external returns (uint256, uint256) {
        uint256[] memory data = new uint256[](2);
        data[0] = 7;
        data[1] = 8;
        data[mark(2, 0)] += rhs(data, 5);
        return (trace, data[0]);
    }
    function local_delete() external returns (uint256, uint256) {
        uint256[] memory data = new uint256[](2);
        data[0] = 7;
        data[1] = 8;
        delete data[mark(2, 0)];
        return (trace, data[0]);
    }
    function call_read() external returns (uint256, uint256) {
        uint256[] memory data = new uint256[](2);
        data[0] = 7;
        data[1] = 8;
        uint256 value = receiver(data)[mark(2, 0)] + rhs(data, 5);
        return (trace, value);
    }
    function call_write() external returns (uint256, uint256) {
        uint256[] memory data = new uint256[](2);
        data[0] = 7;
        data[1] = 8;
        receiver(data)[mark(2, 0)] = rhs(data, 5);
        return (trace, data[0]);
    }
    function call_compound() external returns (uint256, uint256) {
        uint256[] memory data = new uint256[](2);
        data[0] = 7;
        data[1] = 8;
        receiver(data)[mark(2, 0)] += rhs(data, 5);
        return (trace, data[0]);
    }
    function call_delete() external returns (uint256, uint256) {
        uint256[] memory data = new uint256[](2);
        data[0] = 7;
        data[1] = 8;
        delete receiver(data)[mark(2, 0)];
        return (trace, data[0]);
    }
}
