// SPDX-License-Identifier: CC0-1.0
pragma solidity ^0.8.37;

struct t_enum$_x {
    uint256 value;
}

struct Outer {
    t_enum$_x inner;
    uint256 other;
}

contract StorageLayoutNames {
    t_enum$_x private direct;
    Outer private outer;
    t_enum$_x[2] private items;
    mapping(uint256 => t_enum$_x) private byKey;

    function write(uint256 x) external returns (uint256, uint256, uint256, uint256) {
        direct.value = x;
        outer.inner.value = x + 1;
        items[1].value = x + 2;
        return (direct.value, outer.inner.value, items[1].value, byKey[x].value);
    }
}
