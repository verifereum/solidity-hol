// SPDX-License-Identifier: GPL-3.0
pragma solidity >=0.8.0;

function addOffset(uint value, uint offset) pure returns (uint) {
    return value + offset;
}

abstract contract Root {
    uint public baseArgument;

    constructor(uint argument) {
        baseArgument = argument;
    }

    function tag(uint ones, uint tens) internal pure virtual returns (uint) {
        return 100 + ones + 10 * tens;
    }
}

abstract contract Right is Root {
    function tag(uint low, uint high) internal pure virtual override returns (uint) {
        return 200 + low + 10 * high;
    }
}

abstract contract Left is Root {
    uint public initialized = super.tag({tens: 3, ones: 2});

    modifier viaSuper(uint expected) {
        require(super.tag({tens: 3, ones: 2}) == expected);
        function(uint, uint) internal pure returns (uint) target = super.tag;
        require(target(2, 3) == expected);
        _;
    }

    function tag(uint low, uint high) internal pure virtual override returns (uint) {
        return 300 + low + 10 * high;
    }
}

contract Probe is Root(super.tag(5, 4)), Right, Left {
    using {addOffset} for uint;

    function tag(uint low, uint high) internal pure override(Root, Right, Left) returns (uint) {
        return 400 + low + 10 * high;
    }

    function run() external pure viaSuper(232) returns (uint, uint, uint, uint) {
        return (tag(2, 3), Root.tag(2, 3), (super.tag)(2, 3), uint(10).addOffset(7));
    }
}
