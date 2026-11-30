// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

abstract contract FixedPointBase {
    ufixed64x10 internal storedPrice;
    ufixed64x10 private immutable basePrice;

    constructor(ufixed64x10 price) {
        basePrice = price;
        delete basePrice;
    }
}

contract CallableTypeShapes is FixedPointBase {
    ufixed64x10 private immutable initialPrice = storedPrice;
    function(ufixed64x10[] memory) internal opaqueCallback;
    mapping(bytes => uint256[])[2] rows;

    constructor() FixedPointBase(storedPrice) {}

    function second(mapping(bytes => uint256[])[2] storage data)
        internal view returns (mapping(bytes => uint256[]) storage)
    {
        return data[1];
    }

    function count(mapping(bytes => uint256[]) storage row)
        internal view returns (uint256)
    {
        return row["key"].length;
    }

    function mappingCallbacks() external view returns (uint256) {
        function(mapping(bytes => uint256[])[2] storage)
            internal view returns (mapping(bytes => uint256[]) storage) pick = second;
        function(mapping(bytes => uint256[]) storage)
            internal view returns (uint256) size = count;
        return size(pick(rows)) + 41;
    }

    function opaqueValues() external view returns (bool) {
        function(ufixed64x10[] memory) internal copy = opaqueCallback;
        return copy == opaqueCallback;
    }
}
