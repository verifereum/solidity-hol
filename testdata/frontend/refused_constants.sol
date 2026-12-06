// SPDX-License-Identifier: GPL-3.0
pragma solidity ^0.8.0;

contract RefusedConstants {
    ufixed64x10 constant K = ufixed64x10(1);
    bool constant B = ufixed64x10(1) == ufixed64x10(1);
    bool constant C = B;
    bool constant OTHER = ufixed64x10(2) == ufixed64x10(2);
    bool constant LATE = OTHER;
    bool constant MIXED = B && LATE;
    bool constant BOTH = (ufixed64x10(3) == ufixed64x10(3)) && B;
    bool constant REPEATED = C && C;

    bool initialized;

    function supported() external pure returns (uint256) { return 7; }
    function scalar() internal pure returns (ufixed64x10) { return K; }
    function flag() internal pure returns (bool) { return B; }
    function transitiveFlag() internal pure returns (bool) { return C; }
    function mixed() internal pure returns (bool) { return MIXED; }
    function both() internal pure returns (bool) { return BOTH; }
    function repeated() internal pure returns (bool) { return REPEATED && REPEATED; }
}
