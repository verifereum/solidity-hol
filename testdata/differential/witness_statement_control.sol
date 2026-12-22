// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated statement control witnesses.
contract StatementControlWitnesses {
    uint256 trace;
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    function truth(uint256 code, bool value) internal returns (bool) { mark(code, 0); return value; }
    function blocks() external returns (uint256, uint256) {
        mark(1, 0); { mark(2, 0); mark(3, 0); }
        unchecked { mark(4, 0); mark(5, 0); }
        return (trace, 0);
    }
    function declaration() external returns (uint256, uint256) {
        (uint256 a, uint256 b) = (mark(1, 7), mark(2, 9));
        uint256 c = mark(3, a * 10 + b);
        return (trace, c);
    }
    function if_true() external returns (uint256, uint256) {
        uint256 v; if (truth(1, true)) v = mark(2, 7); else v = mark(3, 9);
        return (trace, v);
    }
    function if_false() external returns (uint256, uint256) {
        uint256 v; if (truth(1, false)) v = mark(2, 7); else v = mark(3, 9);
        return (trace, v);
    }
    function while_order() external returns (uint256, uint256) {
        uint256 i; while (truth(1, i < 2)) { mark(2, ++i); }
        return (trace, i);
    }
    function while_control() external returns (uint256, uint256) {
        uint256 i; while (truth(1, i < 3)) { ++i; mark(2, 0); if (i == 1) continue; if (i == 2) break; mark(3, 0); }
        return (trace, i);
    }
    function do_while_order() external returns (uint256, uint256) {
        uint256 i; do { mark(1, ++i); } while (truth(2, i < 2));
        return (trace, i);
    }
    function do_while_control() external returns (uint256, uint256) {
        uint256 i; do { ++i; mark(1, 0); if (i == 1) continue; if (i == 2) break; mark(3, 0); } while (truth(2, i < 3));
        return (trace, i);
    }
    function for_order() external returns (uint256, uint256) {
        uint256 total; for (uint256 i = mark(1, 0); truth(2, i < 2); i = mark(4, i + 1)) { total += mark(3, i); }
        return (trace, total);
    }
    function for_control() external returns (uint256, uint256) {
        uint256 total; for (uint256 i = mark(1, 0); truth(2, i < 3); i = mark(4, i + 1)) { mark(3, 0); if (i == 0) continue; if (i == 1) break; ++total; }
        return (trace, total);
    }
    function for_omissions() external returns (uint256, uint256) {
        uint256 i; for (;;) { mark(1, ++i); if (i == 1) continue; break; }
        return (trace, i);
    }
    function assembly_order() external returns (uint256, uint256) {
        uint256 a = mark(1, 7); assembly { a := add(a, 2) }
        uint256 b = mark(2, a);
        return (trace, b);
    }
}
