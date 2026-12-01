// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;

// Modifiers whose only invokers calls reach indirectly: an overridden
// implementation a super call runs, one a modifier body names statically, one
// a state variable initializer names statically, and a modifier whose only
// invoker is overridden, so it never runs. A library modifier named by its
// qualified name comes with the internal library function that invokes it.
library ReachLib {
    modifier positive(uint256 x) { require(x > 0); _; }
    function twice(uint256 x) internal pure ReachLib.positive(x) returns (uint256) { return 2 * x; }
}

abstract contract ReachBase {
    uint256 internal trace;
    uint256 internal initialized = ReachBase.initial();

    modifier viaSuper() { trace = trace * 10 + 1; _; }
    modifier viaStatic() { trace = trace * 10 + 2; _; }
    modifier viaInitializer() { trace = trace * 10 + 3; _; }
    modifier neverRuns() { trace = trace * 10 + 8; _; }
    modifier callsStatic() { ReachBase.hook(); _; }

    function initial() internal virtual viaInitializer returns (uint256) { return 5; }
    function hook() internal virtual viaStatic { trace = trace * 10 + 4; }
    function step() public virtual viaSuper returns (uint256) {
        trace = trace * 10 + 5;
        return trace;
    }
    function replaced() public virtual neverRuns returns (uint256) { return 1; }
}

contract ModifierReach is ReachBase {
    function initial() internal pure override returns (uint256) { return 9; }
    function hook() internal override { trace = trace * 10 + 7; }
    function step() public override returns (uint256) {
        trace = trace * 10 + 6;
        return super.step();
    }
    function replaced() public pure override returns (uint256) { return 2; }
    function staticFromModifier() public callsStatic returns (uint256) {
        hook();
        return trace;
    }
    function libraryTwice(uint256 x) public pure returns (uint256) { return ReachLib.twice(x); }
}
