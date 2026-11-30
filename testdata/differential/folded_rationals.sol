// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

contract FoldedRationals {
    function discard() external pure returns (uint256) {
        uint256 n = 1;
        1.5;
        for ((-5.2 % 3); n < 2; (-1.5)) {
            ++n;
        }
        ((n += 2, -(1.5)), n *= 3);
        return n;
    }

    function holes() external pure returns (uint256, uint256) {
        (, uint256 n) = (1.5, 2);
        uint256 m;
        (m,) = (n + 1, ((n *= 4), -(5.2 % 3)));
        return (m, n);
    }

    function integralFold() external pure returns (int256) {
        return int256((-(-5.2 % 3)) * 5);
    }
}
