// SPDX-License-Identifier: GPL-3.0
pragma solidity ^0.8.0;

// The helper is created only in a free function the main contract calls.
contract FreeFunctionHelper {
    uint256 public x = 1;
}

function makeHelper() returns (FreeFunctionHelper) {
    return new FreeFunctionHelper();
}

contract FreeFunctionMain {
    function make() public returns (address) {
        return address(makeHelper());
    }
}
