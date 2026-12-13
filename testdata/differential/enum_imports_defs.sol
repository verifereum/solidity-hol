// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;

// Enums enum_imports.sol takes from another file: one at file scope, one in a
// contract and one in a library, with a library function and a free function
// that use them.

enum Level { Low, Mid, High }

abstract contract Holder {
    enum Kind { X, Y }
}

library Modes {
    enum Mode { Off, On }

    function pick(Level l) internal pure returns (uint8) {
        return l == Level.High ? uint8(type(Level).max) : uint8(Mode.On);
    }
}

function topLevel() pure returns (Level) {
    return type(Level).max;
}
