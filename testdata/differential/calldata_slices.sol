// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

contract CalldataSlices {
    bytes private stored;
    function slice(bytes calldata data, uint256 start, uint256 end) external pure returns (bytes memory) {
        return data[start:end];
    }

    function omitted(bytes calldata data, uint256 index) external pure returns (bytes memory, bytes memory, bytes memory) {
        return (data[:index], data[index:], data[:]);
    }

    function nested(bytes calldata data, uint256 a, uint256 b) external pure returns (bytes memory) {
        return data[a:][1:b];
    }

    function prefix(bytes calldata data, uint256 end) external pure returns (bytes4) {
        return bytes4(data[:end]);
    }

    function conditionalSlice(bytes calldata data, uint256 a, uint256 b, bool selected) external pure returns (bytes4) {
        return selected ? bytes4(data[a:b]) : bytes4(hex"11223344");
    }

    function shortCircuitSlice(bytes calldata data, uint256 a, uint256 b, bool selected) external pure returns (bool) {
        return selected && bytes4(data[a:b]) != bytes4(0);
    }

    function selector() external pure returns (bytes4) {
        return bytes4(msg.data[:4]);
    }

    function word(bytes calldata data) external pure returns (uint256) {
        return abi.decode(data[1:], (uint256));
    }

    function array(uint256[] calldata data, uint256 a, uint256 b) external pure returns (uint256[] memory) {
        return data[a:b];
    }

    function fixedElements(uint256[2][] calldata data, uint256 a, uint256 b) external pure returns (uint256) {
        return data[a:b][0][1];
    }

    function _first(uint256[] calldata data) internal pure returns (uint256) {
        return data[0];
    }

    function passSlice(uint256[] calldata data) external pure returns (uint256) {
        return _first(data[1:]);
    }

    function order(bytes calldata data, uint256 index) external pure returns (bytes memory, uint256) {
        bytes calldata result = data[index:index = 3];
        return (result, index);
    }

    function emptyIndex(bytes calldata data) external pure returns (bytes1) {
        return data[1:1][0];
    }

    function baseBeforeBounds(bytes calldata data, bytes calldata other) external pure returns (bytes memory) {
        return data[0:(data = other).length];
    }

    function fixedFromMemory(bytes memory data) external pure returns (bytes1, bytes32) {
        return (bytes1(data), bytes32(data));
    }

    function fixedFromCalldata(bytes calldata data) external pure returns (bytes32) {
        return bytes32(data);
    }

    function fixedFromStorage() external returns (bytes4) {
        stored = hex"112233";
        return bytes4(stored);
    }

    function storagePrefix() external view returns (bytes4) {
        return bytes4(stored);
    }


    function decodeWithoutAllocation(bytes calldata data) external pure returns (uint256, uint256, uint256) {
        uint256 beforePointer;
        assembly { beforePointer := mload(0x40) }
        uint256 value = abi.decode(data[1:], (uint256));
        uint256 afterPointer;
        assembly { afterPointer := mload(0x40) }
        return (value, beforePointer, afterPointer);
    }

    function stringSlice(string calldata s, uint256 a, uint256 b) external pure returns (string memory) {
        return s[a:b];
    }

    function stringSliceBounds(string calldata s, uint256 i) external pure returns (string memory, string memory, string memory) {
        return (s[:i], s[i:], s[:]);
    }

    function stringSliceAsBytes(string calldata s, uint256 e) external pure returns (bytes memory, string memory) {
        bytes calldata b = bytes(s[:e]);
        return (b, string(b));
    }

    function stringSliceConcat(string calldata s, uint256 i) external pure returns (string memory) {
        return string.concat(s[:i], s[i:]);
    }

    function stringSliceLength(string calldata s, uint256 a) external pure returns (uint256) {
        return bytes(s[a:]).length;
    }

    function arraySliceLength(uint256[] calldata x, uint256 s, uint256 e) external pure returns (uint256) {
        return uint256[](x[s:e]).length;
    }

    function arraySliceOfSlice(uint256[] calldata x, uint256 s, uint256 e, uint256 ss, uint256 ee) external pure returns (uint256) {
        return uint256[](x[s:e][ss:ee]).length;
    }

    function arraySliceOpen(uint256[] calldata x, uint256 s, uint256 e) external pure returns (uint256, uint256) {
        return (uint256[](x[s:]).length, uint256[](x[:e]).length);
    }

    function arraySliceElement(uint256[] calldata x, uint256 s, uint256 e, uint256 i) external pure returns (uint256) {
        return uint256[](x[s:e])[i];
    }

    function arraySliceReturned(uint256[] calldata x, uint256 s) external pure returns (uint256[] memory) {
        return uint256[](x[s:]);
    }
}
