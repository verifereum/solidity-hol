// SPDX-License-Identifier: CC0-1.0
pragma solidity ^0.8.37;

contract AssemblyCallcode {
    function stipend(uint suppliedValue) external payable returns (bool success, uint output) {
        assembly {
            success := callcode(0, 0x5000, suppliedValue, 0, 0, 0, 0x20)
            output := mload(0)
        }
    }

    function invoke(uint suppliedValue, uint input)
        external payable returns (bool success, uint size, uint first, uint sender,
                                  uint childValue, uint ownBalance, uint peerBalance)
    {
        assembly {
            let peer := 0x5000
            let p := mload(0x40)
            mstore(p, input)
            success := callcode(gas(), peer, suppliedValue, p, 0x20, p, 0x60)
            size := returndatasize()
            first := mload(p)
            sender := mload(add(p, 0x20))
            childValue := mload(add(p, 0x40))
            ownBalance := selfbalance()
            peerBalance := balance(peer)
        }
    }
}
