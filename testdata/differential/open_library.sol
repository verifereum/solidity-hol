pragma solidity >=0.8.0;

library Dbl {
    function twice(uint256 x) external pure returns (uint256) {
        return x * 2;
    }
}

contract User {
    function go(uint256 x) external pure returns (uint256) {
        return Dbl.twice(x);
    }

    function where_() external pure returns (address) {
        return address(Dbl);
    }
}
