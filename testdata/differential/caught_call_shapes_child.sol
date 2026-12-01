// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.37;

type ShapeUnit is uint64;

enum ShapeKind { Low, High }

struct ShapeParams {
    uint256 a;
    bytes b;
}

contract ShapeChild {
    uint256 private immutable sum;

    constructor(
        ShapeUnit u,
        ShapeKind kind,
        address owner,
        function (uint256) external view returns (uint256) reader,
        ShapeParams memory p,
        uint256[] memory xs
    ) payable {
        require(p.a != 13, "rejected");
        sum = ShapeUnit.unwrap(u) + uint256(kind) + uint256(uint160(owner) & 0xff) +
            reader(p.a) + p.b.length + xs.length + msg.value;
    }

    function total() external view returns (uint256) {
        return sum;
    }
}
