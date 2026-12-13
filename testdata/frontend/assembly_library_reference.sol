// SPDX-License-Identifier: CC0-1.0
pragma solidity ^0.8.37;

library Library {}

contract AssemblyLibraryReference {
    function libraryWord() internal pure returns (uint256 word) {
        assembly {
            word := Library
        }
    }

    function supported() external pure returns (uint256) {
        return 7;
    }
}
