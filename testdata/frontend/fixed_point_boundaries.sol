// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;
interface FixedTarget {
    function fixedParam(ufixed128x18 x) external;
}
contract FixedPointBoundaries {
    struct F { ufixed128x18 a; uint256 b; }
    error E(ufixed128x18 x);
    event Seen(ufixed128x18 x);
    F private p;
    function rational() internal pure {
        ufixed128x18 z = 0.5;
    }
    function conditional(bool c, ufixed128x18 x) internal view returns (uint256) {
        return (c ? p : F(x, 1)).b;
    }
    function inlineArray(ufixed128x18 x) internal pure {
        [x, x];
    }
    function structConstructor(ufixed128x18 x) internal pure {
        F(x, 1);
    }
    function encodeCall(FixedTarget target, ufixed128x18 x) internal pure {
        abi.encodeCall(target.fixedParam, (x));
    }
    function encodeStruct() internal view {
        abi.encode(p);
    }
    function requireError(bool c, ufixed128x18 x) internal pure {
        require(c, E(x));
    }
    function revertError(ufixed128x18 x) internal pure {
        revert E(x);
    }
    function emitEvent(ufixed128x18 x) internal {
        emit Seen(x);
    }
    function supported() external pure returns (uint256) { return 42; }
}
