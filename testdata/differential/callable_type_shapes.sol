// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

abstract contract FixedPointBase {
    ufixed64x10 internal storedPrice;
    ufixed64x10 private immutable basePrice;
    uint256 private beforeReset;
    uint256 private afterReset;

    constructor(ufixed64x10 price) {
        basePrice = price;
        // The first reserved immutable word belongs to the base contract.
        assembly { sstore(beforeReset.slot, mload(0x80)) }
        delete basePrice;
        assembly { sstore(afterReset.slot, mload(0x80)) }
    }
}

contract CallableTypeShapes is FixedPointBase {
    ufixed64x10 private immutable initialPrice = storedPrice;
    function(ufixed64x10[] memory) internal opaqueCallback;
    mapping(bytes => mapping(uint256 => uint256[]))[2] rows;
    uint256 private initialized;

    constructor() FixedPointBase(seedPrice()) {
        // The derived contract's immutable occupies the next word.
        assembly { sstore(initialized.slot, mload(0xa0)) }
    }

    function seedPrice() internal returns (ufixed64x10) {
        // storedPrice is the first storage field, at slot zero.
        assembly { sstore(0, 420000000000) }
        return storedPrice;
    }

    function second(mapping(bytes => mapping(uint256 => uint256[]))[2] storage data)
        internal
        view
        returns (mapping(bytes => mapping(uint256 => uint256[])) storage)
    {
        return data[1];
    }

    function count(mapping(bytes => mapping(uint256 => uint256[])) storage row)
        internal view returns (uint256)
    {
        return row["key"][17].length;
    }

    function mappingCallbacks() external view returns (uint256) {
        function(mapping(bytes => mapping(uint256 => uint256[]))[2] storage)
            internal view returns (mapping(bytes => mapping(uint256 => uint256[])) storage)
            pick = second;
        function(mapping(bytes => mapping(uint256 => uint256[])) storage)
            internal view returns (uint256) size = count;
        return size(pick(rows));
    }

    function opaqueValues() external view returns (bool) {
        function(ufixed64x10[] memory) internal copy = opaqueCallback;
        return copy == opaqueCallback;
    }
}
