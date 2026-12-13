// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;

library MappingResults {
    function lone(mapping(uint256 => uint256) storage m) public pure
        returns (mapping(uint256 => uint256) storage)
    {
        return m;
    }

    function withKey(mapping(uint256 => uint256) storage m, uint256 k) public pure
        returns (mapping(uint256 => uint256) storage, uint256)
    {
        return (m, k);
    }
}

contract LibraryMappingResults {
    mapping(uint256 => uint256) m;

    function loneMapping(uint256 k) external returns (uint256) {
        MappingResults.lone(m)[k] = 1;
        return m[k];
    }

    function mappingAmongResults(uint256 k) external returns (uint256) {
        (mapping(uint256 => uint256) storage r, uint256 key) = MappingResults.withKey(m, k);
        r[key] = 1;
        return m[k];
    }
}
