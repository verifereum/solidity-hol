// SPDX-License-Identifier: CC0-1.0
pragma solidity ^0.8.37;

struct Big {
    uint256[2**251] items;
}

struct BigWithTail {
    Big head;
    uint256 tail;
}

contract WrappedStructLayout {
    Big private big;
    BigWithTail[2] private larger;

    function write(uint256 x) external returns (uint256, uint256, uint256) {
        big.items[2**251 - 1] = x;
        larger[0].head.items[0] = x + 1;
        larger[1].tail = x + 2;
        return (big.items[2**251 - 1], larger[0].head.items[0], larger[1].tail);
    }
}
