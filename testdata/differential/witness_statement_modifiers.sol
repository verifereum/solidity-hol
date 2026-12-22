// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated modifier argument and placeholder witnesses.
contract StatementModifierWitnesses {
    uint256 trace;
    bytes saved;
    uint256 seen;
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    function receiver() internal returns (bytes storage) { mark(1, 0); saved = hex'07'; return saved; }
    function change() internal returns (uint256) { saved[0] = 0x09; return mark(2, 3); }
    modifier record(bytes memory a, uint256 b) { seen = uint8(a[0]) * 10 + b; mark(3, 0); _; mark(5, 0); }
    modifier gate(uint256 v) { mark(2, 0); if (v > 10) _; }
    modifier twice(uint256) { mark(2, 0); _; mark(4, 0); _; }
    function modifier_conversion() external record(receiver(), change()) returns (uint256, uint256) { mark(4, 0); return (trace, seen); }
    function modifier_skips() external gate(r = mark(1, 7)) returns (uint256 r) { r += mark(3, 1); }
    function modifier_runs() external gate(r = mark(1, 11)) returns (uint256 r) { r += mark(3, 1); }
    function modifier_twice() external twice(r = mark(1, 7)) returns (uint256 r) { r += mark(3, 1); }
    function modifier_nested_twice() external twice(mark(1, 0)) gate(mark(3, 11)) returns (uint256 r) { r += mark(5, 1); }
}
