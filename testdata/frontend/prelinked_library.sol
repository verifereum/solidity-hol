pragma solidity >=0.8.0;

library Dbl {
    function twice(uint256 n) external pure returns (uint256) {
        return n + n;
    }

    function twiceInternal(uint256 n) internal pure returns (uint256) {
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

contract WithMemorySize {
    function selector() external pure returns (bytes4) {
        return Dbl.twice.selector;
    }

    function memorySize() external pure returns (uint256 result) {
        assembly { result := msize() }
    }
}

contract WithInternalUsing {
    using Dbl for uint256;

    function measure(uint256 n) external pure returns (uint256, uint256 result) {
        assembly { result := msize() }
        return (n.twiceInternal(), result);
    }
}
