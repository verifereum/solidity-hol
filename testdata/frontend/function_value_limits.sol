// SPDX-License-Identifier: GPL-3.0
pragma solidity >=0.8.0;

contract FunctionValueBase {
    struct Entry {
        function(uint256) internal pure returns (uint256) operation;
    }

    function check(Entry calldata) internal pure returns (uint256) {
        return 1;
    }
}

contract FunctionValueLimits is FunctionValueBase {
    function baseValue() public pure returns (uint256) {
        function(Entry calldata) internal pure returns (uint256) f = FunctionValueBase.check;
        f;
        return 2;
    }

    function superValue() public pure returns (uint256) {
        function(Entry calldata) internal pure returns (uint256) f = super.check;
        f;
        return 3;
    }

    function supported() public pure returns (uint256) {
        return 4;
    }
}
