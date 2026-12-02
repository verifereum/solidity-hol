// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

// The compiler accepts these shifts of fixed-point values but omits the
// functions from its code; the importer refuses them.
contract FixedPointShifts {
    function shift(ufixed128x18 x) internal pure returns (ufixed128x18) {
        return x >>> 1;
    }

    function shiftAssign(ufixed128x18 x) internal pure returns (ufixed128x18) {
        x >>>= 1;
        return x;
    }

    function supported() external pure returns (uint256) { return 42; }
}
