// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

// The compiler accepts these implicit conversions to fixed-point types but
// omits the functions from its code, since it generates no code for
// fixed-point values. They are the source that reaches the elaborator's
// conversion refusal.
contract FixedPointConversions {
    function intToFixedReturn(uint8 a) internal pure returns (ufixed128x18) {
        return a;
    }

    function intToFixedLocal(uint8 a) internal pure returns (ufixed128x18) {
        ufixed128x18 x = a;
        return x;
    }

    function fixedWiden(ufixed64x10 a) internal pure returns (ufixed128x18) {
        return a;
    }

    function fixedCompare(ufixed128x18 x, uint8 a) internal pure returns (bool) {
        return x == a;
    }

    function supported() external pure returns (uint256) { return 42; }
}
