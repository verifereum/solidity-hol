// SPDX-License-Identifier: CC0-1.0
pragma solidity ^0.8.37;

contract AbiDecodeOperands {
    function literal() external pure returns (uint256 value, uint256 allocated) {
        uint256 beforeDecode;
        assembly { beforeDecode := mload(0x40) }
        value = abi.decode(
            hex"000000000000000000000000000000000000000000000000000000000000002a",
            (uint256)
        );
        assembly { allocated := sub(mload(0x40), beforeDecode) }
    }

    function emptyCalldata(bytes calldata data) external pure {
        abi.decode(data, ());
    }

    function emptyMemory(bool negativeLength) external pure returns (uint256 allocated) {
        bytes memory data = new bytes(0);
        uint256 beforeDecode;
        assembly {
            beforeDecode := mload(0x40)
            if negativeLength { mstore(data, shl(255, 1)) }
        }
        abi.decode(data, ());
        assembly { allocated := sub(mload(0x40), beforeDecode) }
    }

    function emptyLengthAtFreePointer() external pure returns (uint256 pointer) {
        bytes memory data;
        assembly { data := 0x40 }
        abi.decode(data, ());
        assembly { pointer := mload(0x40) }
    }
}
