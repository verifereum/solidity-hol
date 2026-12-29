pragma solidity >=0.8.0;

library Dbl {
    function twice(uint256 n) external pure returns (uint256) {
        return n + n;
    }
}

contract User {
    function go(uint256 n) external pure returns (uint256) {
        return Dbl.twice(n);
    }
}

contract ViaConstant {
    bytes public constant CODE = type(User).creationCode;
}
