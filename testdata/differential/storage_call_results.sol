// SPDX-License-Identifier: GPL-3.0
pragma solidity >=0.8.0;

library MappingResults {
    function select(mapping(string => mapping(uint256 => uint256)) storage values, uint256 n)
        external pure returns (uint256, mapping(string => mapping(uint256 => uint256)) storage)
    {
        return (n + 1, values);
    }
}

contract StorageCallResults {
    uint256 private padding;
    mapping(string => mapping(uint256 => uint256)) private entries;

    function select(mapping(string => mapping(uint256 => uint256)) storage values, uint256 n)
        internal pure returns (uint256, mapping(string => mapping(uint256 => uint256)) storage)
    {
        return (n + 1, values);
    }

    function writeResult(uint256 key, mapping(string => mapping(uint256 => uint256)) storage values)
        internal returns (uint256)
    {
        values["key"][key] = key + 1;
        return entries["key"][key] + key;
    }

    function direct(uint256 n) external returns (uint256) {
        (uint256 key, mapping(string => mapping(uint256 => uint256)) storage values) =
            select(entries, n);
        return writeResult(key, values);
    }

    function indirect(uint256 n) external returns (uint256) {
        function (mapping(string => mapping(uint256 => uint256)) storage, uint256)
            internal pure returns (uint256, mapping(string => mapping(uint256 => uint256)) storage)
            selectValue = select;
        (uint256 key, mapping(string => mapping(uint256 => uint256)) storage values) =
            selectValue(entries, n);
        return writeResult(key, values);
    }

    function libraryCall(uint256 n) external returns (uint256) {
        (uint256 key, mapping(string => mapping(uint256 => uint256)) storage values) =
            MappingResults.select(entries, n);
        return writeResult(key, values);
    }
}
