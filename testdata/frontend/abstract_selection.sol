// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

// The compiler accepts an abstract contract with a bodyless modifier and a
// fixed-point getter, since it generates no code for it. Selecting it is
// refused.
abstract contract AbstractSelection {
    ufixed128x18 public rate;

    modifier gate() virtual;

    function guarded() public gate returns (uint256) { return 1; }
}
