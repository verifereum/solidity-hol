// SPDX-License-Identifier: CC0-1.0
pragma solidity ^0.8.37;

contract CallcodePeer {
    fallback() external payable {
        assembly {
            if iszero(calldatasize()) {
                mstore(0, 0x2a)
                return(0, 0x20)
            }
            let input := calldataload(0)
            sstore(0, input)
            if iszero(input) {
                mstore(0, 0x1234)
                revert(0, 0x20)
            }
            mstore(0, address())
            mstore(0x20, caller())
            mstore(0x40, callvalue())
            return(0, 0x60)
        }
    }
}
