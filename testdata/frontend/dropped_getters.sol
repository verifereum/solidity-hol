// SPDX-License-Identifier: GPL-3.0
pragma solidity ^0.8.0;

// Public constants whose initializers fold through fractional intermediates
// elaborate, so none of their getters is dropped.
contract DroppedGetters {
    uint256 public constant HALF = (1 / 2) * 2;
    uint256 public constant THIRD = (1 / 3) * 3;
    uint256 public constant THREE = 3;

    function add(uint256 x) external pure returns (uint256) {
        return x + THREE;
    }
}
