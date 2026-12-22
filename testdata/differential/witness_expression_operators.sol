// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated operator witnesses.
contract OperatorWitnesses {
    uint256 trace;
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    function truth(uint256 code, bool value) internal returns (bool) { mark(code, 0); return value; }
    function pair(uint256 code) internal returns (uint256, uint256) { return (mark(code, 5), mark(code + 1, 6)); }
    function conditional_true() external returns (uint256, uint256) {
        uint256 r = truth(1, true) ? mark(2, 7) : mark(3, 9);
        return (trace, r);
    }
    function conditional_false() external returns (uint256, uint256) {
        uint256 r = truth(1, false) ? mark(2, 7) : mark(3, 9);
        return (trace, r);
    }
    function tuple_true() external returns (uint256, uint256) {
        (uint256 a, uint256 b) = truth(1, true) ? pair(2) : pair(4);
        return (trace, 10 * a + b);
    }
    function tuple_false() external returns (uint256, uint256) {
        (uint256 a, uint256 b) = truth(1, false) ? pair(2) : pair(4);
        return (trace, 10 * a + b);
    }
    function tuple_alias() external returns (uint256, uint256) {
        uint256 a = 7;
        (uint256 x, uint256 y) = (a, a = uint256(mark(1, 9)));
        return (trace, 10 * x + y);
    }
    function and_skips() external returns (uint256, uint256) {
        bool r = truth(1, false) && truth(2, true);
        return (trace, r ? 1 : 0);
    }
    function and_runs() external returns (uint256, uint256) {
        bool r = truth(1, true) && truth(2, false);
        return (trace, r ? 1 : 0);
    }
    function or_skips() external returns (uint256, uint256) {
        bool r = truth(1, true) || truth(2, false);
        return (trace, r ? 1 : 0);
    }
    function or_runs() external returns (uint256, uint256) {
        bool r = truth(1, false) || truth(2, true);
        return (trace, r ? 1 : 0);
    }
    function logical_alias() external returns (uint256, uint256) {
        bool a = true;
        bool r = a && (a = truth(2, false));
        return (trace, r ? 1 : 0);
    }
    function arithmetic_order() external returns (uint256, uint256) {
        uint256 r = mark(1, 13) - mark(2, 3);
        return (trace, r);
    }
    function compare_order() external returns (uint256, uint256) {
        bool r = mark(1, 7) >= mark(2, 6);
        return (trace, r ? 1 : 0);
    }
    function binary_alias() external returns (uint256, uint256) {
        uint256 a = 7;
        uint256 r = a + (a = mark(2, 9));
        return (trace, r);
    }
    function shift_order() external returns (uint256, uint256) {
        uint256 r = mark(1, 3) << mark(2, 1);
        return (trace, r);
    }
    function unary_order() external returns (uint256, uint256) {
        uint256 r = uint256(-int256(mark(1, 7)));
        return (trace, r);
    }
}
