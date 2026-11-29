// SPDX-License-Identifier: GPL-3.0
pragma solidity ^0.8.0;

// A modifier argument reads the function's return variable, unless an
// argument assigns: then the return variables are out of scope and only that
// function fails to elaborate.
contract ModifierReturnAssign {
    uint256 public seen;

    modifier record(uint256 v) {
        seen = v;
        _;
    }

    function reads() external record(r) returns (uint256 r) {
        r = 1;
    }

    function assigns() external record(r++) returns (uint256 r) {
        r = 1;
    }
}
