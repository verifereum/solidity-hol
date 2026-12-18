// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated base call witnesses.
contract CallBase {
    function basePair(uint256 a, uint256 b) internal pure returns (uint256) {
        return 10 * a + b;
    }
}
contract BaseCallWitnesses is CallBase {
    uint256 trace;
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    function base_named() external returns (uint256, uint256) {
        uint256 r = CallBase.basePair({b: mark(1, 5), a: mark(2, 4)});
        return (trace, r);
    }
    function super_positional() external returns (uint256, uint256) {
        uint256 r = super.basePair(mark(1, 4), mark(2, 5));
        return (trace, r);
    }
}
