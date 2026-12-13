// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;

library Pick {
    function either(mapping(uint256 => uint256) storage a, mapping(uint256 => uint256) storage b, bool c)
        internal pure returns (mapping(uint256 => uint256) storage)
    {
        return c ? a : b;
    }
}

// Constant folding through fractional intermediates, a function-typed state
// variable named through its contract, storage roots that are values (a
// conversion, an assignment, a conditional), and conditionals over mappings.
contract StorageValueRoots {
    mapping(uint256 => uint256) a;
    mapping(uint256 => uint256) b;
    string text;
    uint256[] first;
    uint256[] second;
    function() internal returns (uint256) hook;
    uint256 public constant HALF = (1 / 2) * 2;
    uint256 public constant THIRD = (1 / 3) * 3;

    function folded() external pure returns (int256, uint256) {
        return (int256((-(-5.2 % 3)) * 5), uint256(0.5 * 4 + 2.5 * 2));
    }

    function two() internal pure returns (uint256) {
        return 2;
    }

    function viaContract() external returns (uint256) {
        StorageValueRoots.hook = two;
        uint256 r = StorageValueRoots.hook() + hook();
        delete hook;
        return r;
    }

    function choose(bool c) internal view returns (mapping(uint256 => uint256) storage) {
        return c ? a : b;
    }

    function mappingConditional(bool c, uint256 v) external returns (uint256, uint256) {
        choose(c)[1] = v;
        Pick.either(a, b, !c)[2] = v + 1;
        return (a[1] + a[2], b[1] + b[2]);
    }

    function conversionRoot() external returns (uint256, bytes1) {
        bytes(text).push(0x41);
        bytes(text).push(0x42);
        bytes(text)[0] = 0x43;
        return (bytes(text).length, bytes(text)[0]);
    }

    function assignmentRoot() external returns (uint256, uint256, uint256) {
        mapping(uint256 => uint256) storage m = a;
        m[1] = 42;
        (m = b)[2] = 21;
        uint256[] storage r = first;
        (r = second).push(5);
        return (a[1] * 100 + a[2], b[2], second.length * 10 + first.length);
    }

    function reboundRoot() external returns (uint256, uint256) {
        mapping(uint256 => uint256) storage m = b;
        mapping(uint256 => uint256) storage r = a;
        mapping(uint256 => uint256) storage s = b;
        (m = r)[(r = s)[0] + 1] = 42;
        r[2] = 7;
        return (a[1] * 10 + a[2], b[1] * 10 + b[2]);
    }
}
