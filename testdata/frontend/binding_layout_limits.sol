// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

interface FixedPointPeer {
    function take(ufixed64x10 x) external;
    function give() external returns (ufixed64x10);
}

abstract contract FixedPointSource {
    ufixed64x10 public reading;
    mapping(ufixed64x10 => uint256) public weights;
}

contract BindingLayoutLimits {
    struct Pair {
        ufixed64x10 price;
        uint64 count;
    }

    function fixedArray() external pure returns (uint256) {
        ufixed64x10[] memory a = new ufixed64x10[](3);
        return a.length;
    }

    function fixedStruct() external pure returns (uint64) {
        Pair memory p;
        return p.count;
    }

    function fixedAbi(ufixed64x10[] calldata) external pure {}

    function length(ufixed64x10[] memory items) internal pure returns (uint256) {
        return items.length;
    }

    function directFixedCall() external pure returns (uint256) {
        return length(new ufixed64x10[](2));
    }

    function indirectFixedCall() external pure returns (uint256) {
        function(ufixed64x10[] memory) internal pure returns (uint256) f = length;
        return f(new ufixed64x10[](2));
    }

    function fixedResult() internal pure returns (ufixed64x10[] memory) {
        return new ufixed64x10[](2);
    }

    function directFixedReturn() external pure returns (uint256) {
        return fixedResult().length;
    }

    function indirectFixedReturn() external pure returns (uint256) {
        function() internal pure returns (ufixed64x10[] memory) f = fixedResult;
        return f().length;
    }

    function calldataFunctions() internal pure returns (function() internal[] calldata a) {
        assembly { a.offset := 0 a.length := 0 }
    }

    modifier needsCalldata(function() internal[] calldata a) {
        require(a.length == 0);
        _;
    }

    function withCalldataModifier() external pure needsCalldata(calldataFunctions()) {}

    // solc analyses these but omits them from code: it cannot ABI-encode
    // fixed-point values in code it emits.
    function fixedExternalCall(FixedPointPeer peer) internal {
        peer.take(ufixed64x10(1));
    }

    function fixedExternalResult(FixedPointPeer peer) internal returns (ufixed64x10) {
        return peer.give();
    }

    function fixedCaughtResult(FixedPointPeer peer) internal returns (ufixed64x10 r) {
        try peer.give() returns (ufixed64x10 x) { r = x; } catch {}
    }

    function fixedGetterResult(FixedPointSource source) internal view returns (ufixed64x10) {
        return source.reading();
    }

    function fixedCaughtGetter(FixedPointSource source) internal view returns (ufixed64x10 r) {
        try source.reading() returns (ufixed64x10 x) { r = x; } catch {}
    }

    function fixedGetterKey(FixedPointSource source) internal view returns (uint256) {
        return source.weights(ufixed64x10(1));
    }

    function supported() external pure returns (uint256) { return 42; }

    function fixedStructDelete() external pure {
        Pair memory p;
        delete p;
    }

    using FixedPointReceivers for ufixed64x10[];

    ufixed64x10[] fixedValues;
    ufixed64x10[] fixedTarget;
    ufixed64x10[][] fixedRows;

    modifier needsFixed(ufixed64x10[] memory items) {
        require(items.length != 0);
        _;
    }

    function withFixedModifier() external pure needsFixed(new ufixed64x10[](1)) {}

    function fixedFunctionValueCall(FixedPointPeer peer, ufixed64x10 x) internal {
        function(ufixed64x10) external f = peer.take;
        f(x);
    }

    function fixedAttachedReceiver() internal view {
        fixedValues.observe;
    }

    function fixedStorageCopy() internal {
        fixedTarget = fixedValues;
    }

    function fixedStoragePush() internal {
        fixedRows.push(fixedValues);
    }

    function fixedTupleCopy() internal {
        (fixedTarget, fixedValues) = (fixedValues, fixedTarget);
    }

    function fixedArrayCopy() internal view returns (uint256) {
        ufixed64x10[] memory values = fixedValues;
        return values.length;
    }
}

library FixedPointReceivers {
    function observe(ufixed64x10[] memory items) internal pure returns (uint256) {
        return items.length;
    }
}
