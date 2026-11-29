// SPDX-License-Identifier: GPL-3.0
pragma solidity ^0.8.0;

// A library nothing deploys embeds the only concrete contract's code, which
// is deployed nonetheless.
contract LibraryMain {
    uint256 public x = 1;
}

library LibraryEmbedder {
    function code() public pure returns (bytes memory) {
        return type(LibraryMain).creationCode;
    }
}
