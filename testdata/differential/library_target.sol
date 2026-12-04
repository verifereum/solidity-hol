pragma solidity >=0.8.0;

library LibraryTarget {
    struct Cell { uint256 value; }

    event Called();
    uint256 public constant answer = 42;

    using {increment} for uint256;

    function increment(uint256 x) private pure returns (uint256) {
        return x + 1;
    }

    function f(uint256 x) public pure returns (uint256) {
        return x.increment();
    }

    function read(Cell storage cell) external view returns (uint256) {
        return cell.value;
    }

    function same(Cell storage cell) external pure returns (Cell storage) {
        return cell;
    }

    function write(Cell storage cell, uint256 value) external returns (Cell storage, uint256) {
        cell.value = value;
        return (cell, cell.value);
    }

    function emitEvent() external {
        emit Called();
    }

    function emitBytes(bytes memory data) external {
        if (data.length != 0) emit Called();
    }
}
