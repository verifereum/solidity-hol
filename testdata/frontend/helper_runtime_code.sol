// SPDX-License-Identifier: GPL-3.0
pragma solidity ^0.8.0;

// The helper is embedded only through type(..).runtimeCode.
contract RuntimeCodeHelper {
    uint256 public x = 1;
}

contract RuntimeCodeMain {
    function size() public pure returns (uint256) {
        return type(RuntimeCodeHelper).runtimeCode.length;
    }
}
