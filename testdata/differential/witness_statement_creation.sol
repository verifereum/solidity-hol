// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated base argument and constructor execution witness.
abstract contract Base {
    uint256 traceBase;
    bytes saved;
    uint256 result;
    uint256 initial = markBase(4, 3);
    function markBase(uint256 code, uint256 v) internal returns (uint256) { traceBase = traceBase * 10 + code; return v; }
    constructor(bytes memory a, uint256 b) { result = uint8(a[0]) * 10 + b; markBase(5, 0); }
}
abstract contract Mid is Base {
    constructor(uint256 k) Base(first(k), second()) {}
    function first(uint256 k) internal returns (bytes storage) { markBase(2, 0); saved = abi.encodePacked(uint8(k)); return saved; }
    function second() internal returns (uint256) { saved[0] = 0x09; return markBase(3, 2); }
}
contract StatementCreationWitnesses is Mid {
    uint256 trace;
    uint256 own = markBase(6, 4);
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    constructor(uint256 k) Mid(markBase(1, k)) { markBase(7, 0); }
}
