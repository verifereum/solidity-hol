// SPDX-License-Identifier: GPL-3.0
pragma solidity ^0.8.0;

// type(..).name embeds no code: both contracts are deployable.
contract NameHelper {
    uint256 public x = 1;
}

contract NameMain {
    function helperName() public pure returns (string memory) {
        return type(NameHelper).name;
    }
}
