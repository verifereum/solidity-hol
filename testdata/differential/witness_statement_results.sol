// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated return, event and error witnesses.
contract StatementResultWitnesses {
    uint256 trace;
    bytes saved;
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    event Observed(uint256 indexed a, uint256 b);
    event Copied(bytes a, uint256 b);
    error Failure(uint256 a, uint256 b);
    function receiver() internal returns (bytes storage) { mark(1, 0); return saved; }
    function change() internal returns (uint256) { saved[0] = 0x09; return mark(2, 3); }
    function returned() internal returns (bytes memory, uint256) { return (receiver(), change()); }
    function return_order() external returns (uint256, uint256) {
        return (mark(1, 7), mark(2, 9));
    }
    function return_alias() external returns (uint256, uint256) {
        uint256 a = 7; return (a, a = mark(1, 9));
    }
    function return_conversion() external returns (uint256, uint256) {
        saved = hex'07'; (bytes memory a, uint256 b) = returned();
        return (trace, uint8(a[0]) * 10 + b);
    }
    function emit_order() external returns (uint256, uint256) {
        emit Observed(mark(1, 7), mark(2, 9));
        return (trace, 0);
    }
    function emit_named() external returns (uint256, uint256) {
        emit Observed({b: mark(1, 9), a: mark(2, 7)});
        return (trace, 0);
    }
    function emit_alias() external returns (uint256, uint256) {
        uint256 a = 7; emit Observed(a, a = mark(1, 9));
        return (trace, a);
    }
    function emit_conversion() external returns (uint256, uint256) {
        saved = hex'07'; emit Copied(receiver(), change());
        return (trace, 0);
    }
    function revert_order() external { revert Failure(mark(1, trace), mark(2, trace)); }
    function revert_named() external { revert Failure({b: mark(1, trace), a: mark(2, trace)}); }
    function revert_alias() external { uint256 a = 7; revert Failure(a, a = mark(1, 9)); }
}
