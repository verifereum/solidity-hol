// SPDX-License-Identifier: GPL-3.0
pragma solidity ^0.8.0;

// An abstract contract nothing inherits embeds the only concrete contract's
// code, which is deployed nonetheless.
contract UnusedAbstractMain {
    uint256 public x = 1;
}

abstract contract UnusedAbstractEmbedder {
    function code() public pure returns (bytes memory) {
        return type(UnusedAbstractMain).creationCode;
    }
}
