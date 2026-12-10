// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.37;

contract AbiZeroLengthArrays {
    function decodeLength(bytes memory data) external pure returns (uint256) {
        return abi.decode(data, (uint256[0])).length;
    }

    function decodeLeadingArray(bytes calldata data) external pure returns (uint256) {
        (, uint256 value) = abi.decode(data, (uint256[0], uint256));
        return value;
    }

    function decodeTrailingArray(bytes calldata data) external pure returns (uint256) {
        (uint256 value,) = abi.decode(data, (uint256, uint256[0]));
        return value;
    }

    function encodeArray(bytes calldata data) external pure returns (bytes memory) {
        return abi.encode(abi.decode(data, (uint256[0])));
    }

    function encodeLeadingArray(bytes calldata data) external pure returns (bytes memory) {
        return abi.encode(abi.decode(data, (uint256[0])), uint256(7));
    }

    function encodePackedArray(bytes calldata data) external pure returns (bytes memory) {
        return abi.encodePacked(abi.decode(data, (uint256[0])), uint8(7));
    }

    function encodeDynamicElementArray(bytes calldata data) external pure returns (bytes memory) {
        return abi.encode(abi.decode(data, (bytes[0])));
    }

    function encodeBeforeEmptyTail(bytes calldata data) external pure {
        abi.encode(data, abi.decode(data, (bytes[0])));
    }
}
