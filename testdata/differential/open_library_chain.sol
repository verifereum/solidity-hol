pragma solidity >=0.8.0;

library Dbl {
    function twice(uint256 x) external pure returns (uint256) {
        return x * 2;
    }
}

library Chain {
    function twice(uint256 x) external pure returns (uint256) {
        return Dbl.twice(x);
    }
}

contract Child {
    address public saved;

    constructor() {
        saved = address(Dbl);
    }

    function go(uint256 x) external pure returns (uint256) {
        return Chain.twice(x);
    }
}

contract User {
    address public saved;

    constructor() {
        saved = address(Chain);
    }

    function go(uint256 x) external pure returns (uint256) {
        return Chain.twice(x);
    }

    function make(uint256 x) external returns (uint256, address) {
        Child child = new Child();
        return (child.go(x), child.saved());
    }

    function initCode() external pure returns (bytes memory) {
        return type(Child).creationCode;
    }

    function runtimeCode() external pure returns (bytes memory) {
        return type(Child).runtimeCode;
    }
}
