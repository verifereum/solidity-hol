pragma solidity >=0.8.0;

library LibraryTarget {
    event Called();
    uint256 public constant answer = 42;

    using {increment} for uint256;

    function increment(uint256 x) private pure returns (uint256) {
        return x + 1;
    }

    function f(uint256 x) public pure returns (uint256) {
        return x.increment();
    }

    function emitEvent() external {
        emit Called();
    }
}
