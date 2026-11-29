// SPDX-License-Identifier: GPL-3.0
pragma solidity ^0.8.0;

// The helper is embedded only through type(..).creationCode, in a base.
contract CreationCodeHelper {
    uint256 public x = 1;
}

abstract contract CreationCodeBase {
    function code() public pure returns (bytes memory) {
        return type(CreationCodeHelper).creationCode;
    }
}

contract CreationCodeMain is CreationCodeBase {}
