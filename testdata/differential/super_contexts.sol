// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;

abstract contract Root {
    uint256 public baseArgument;

    constructor(uint256 arg) {
        baseArgument = arg;
    }

    function parts() internal pure virtual returns (uint256) {
        return 1;
    }

    function initializerParts() internal pure virtual returns (uint256) {
        return 5;
    }

    function constructorParts() internal pure virtual returns (uint256) {
        return 7;
    }

    modifier selectedBody() {
        _;
    }

    function selected() public pure virtual selectedBody returns (uint256) {
        return 1;
    }
}

abstract contract Left is Root {
    function parts() internal pure virtual override returns (uint256) {
        return 2;
    }

    function initializerParts() internal pure virtual override returns (uint256) {
        return 6;
    }

    function constructorParts() internal pure virtual override returns (uint256) {
        return 8;
    }
}

abstract contract Right is Root {
    uint256 public initializer = super.initializerParts();

    constructor() Root(super.constructorParts()) {}

    modifier readParts(uint256 argument) {
        output = 10 * super.parts() + argument;
        _;
    }

    uint256 internal output;

    function parts() internal pure virtual override returns (uint256) {
        return 3;
    }
}

contract SuperContexts is Left, Right {
    function parts() internal pure override(Left, Right) returns (uint256) {
        return 4;
    }

    function initializerParts() internal pure override(Left, Root) returns (uint256) {
        return 9;
    }

    function constructorParts() internal pure override(Left, Root) returns (uint256) {
        return 10;
    }

    function modifierResult() external readParts(super.parts()) returns (uint256) {
        return output;
    }

    function selected() public pure override returns (uint256) {
        return 4;
    }

    function selector() external pure returns (bytes4) {
        return super.selected.selector;
    }
}
