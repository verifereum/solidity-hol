// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;

library Refusals {
    function refused(uint256 n) internal pure returns (uint256) {
        return (new ufixed64x10[](n)).length;
    }
}

contract PropagatedRefusals {
    struct Item { uint256 value; }
    struct Batch { Item[] items; }

    mapping(uint256 => Item) stored;

    using {Refusals.refused} for uint256;

    function twice(uint256 n) external pure returns (uint256) {
        return Refusals.refused(n) + Refusals.refused(n);
    }

    function value(uint256 n) external pure returns (uint256) {
        function(uint256) internal pure returns (uint256) f = Refusals.refused;
        return f(n);
    }

    function attached(uint256 n) external pure {
        n.refused;
    }

    function storageMember(uint256 n) external view returns (uint256) {
        return stored[Refusals.refused(n)].value;
    }

    function memoryMember(Batch memory batch, uint256 n) external pure returns (uint256) {
        return batch.items[Refusals.refused(n)].value;
    }

    function memoryDestination(Batch memory batch, uint256 n) external pure {
        batch.items[Refusals.refused(n)].value = 1;
    }

    function supported() external pure returns (uint256) {
        return 42;
    }

    function namedCall(uint256 n) external pure returns (uint256) {
        return Refusals.refused({n: (new ufixed64x10[](n)).length});
    }
}

contract RefusedConstructor {
    constructor(uint256 n) {
        require((new ufixed64x10[](n)).length == n);
    }
}
