// SPDX-License-Identifier: GPL-3.0
pragma solidity ^0.8.37;

// Parentheses around the operand of .selector change nothing: a declaration
// gives its selector and evaluates its receiver when the compiler does, a
// function value is evaluated and gives its own selector.
interface Target {
    function h(uint256) external returns (uint256);
}

library Pure {
    function f(uint256 x) public pure returns (uint256) {
        return x;
    }
}

struct Named {
    uint256 selector;
}

abstract contract Base {
    uint256 public v;

    event Logged(uint256);

    error Failed(uint256);

    function g() public pure virtual returns (uint256) {
        return 1;
    }
}

contract ParenthesizedSelectors is Base {
    uint256 public trace;
    Target[] targets;

    function k(uint256 x) external pure returns (uint256) {
        return x;
    }

    function m(uint256 x) external pure returns (uint256) {
        return x + 1;
    }

    function bump(uint256 x) internal returns (uint256) {
        trace = trace * 10 + x;
        return x;
    }

    function target(uint256 x) internal returns (Target) {
        bump(x);
        return Target(address(this));
    }

    function self(uint256 x) internal returns (ParenthesizedSelectors) {
        bump(x);
        return this;
    }

    function declarations() external view returns (bytes4, bytes4, bytes4, bytes4, bytes4, bool) {
        return ((g).selector, ((g)).selector, (Base.g).selector, (super.g).selector,
                (this.g).selector,
                (g).selector == g.selector && (Base.g).selector == Base.g.selector &&
                (super.g).selector == super.g.selector && (this.g).selector == this.g.selector);
    }

    function members() external view returns (bytes4, bytes4, bytes32, bytes4, bytes4, bytes4, bool) {
        return ((this.v).selector, ((this).v).selector, (Logged).selector, (Failed).selector,
                (Pure.f).selector, (Target.h).selector,
                (this.v).selector == this.v.selector && (Logged).selector == Logged.selector &&
                (Failed).selector == Failed.selector && (Pure.f).selector == Pure.f.selector &&
                (Target.h).selector == Target.h.selector);
    }

    function namedMember(uint256 x) external pure returns (uint256) {
        Named memory n = Named(x);
        return (n).selector + n.selector;
    }

    function evaluatedReceivers() external returns (bytes4 a, bytes4 b, bytes4 c, uint256 t) {
        a = (target(1).h).selector;
        b = ((target(2)).h).selector;
        c = target(3).h.selector;
        t = trace;
    }

    function panickingReceiver(uint256 i) external view returns (bytes4) {
        return (targets[i].h).selector;
    }

    function panickingBareReceiver(uint256 i) external view returns (bytes4) {
        return targets[i].h.selector;
    }

    function functionValues(bool c) external returns (bytes4 a, bytes4 b, bytes4 d, uint256 t, bool same) {
        function(uint256) external returns (uint256) fv = this.k;
        a = (fv).selector;
        b = ((c ? this.k : this.m)).selector;
        d = (self(4).m{gas: bump(5)}).selector;
        same = a == fv.selector && b == (c ? this.k : this.m).selector &&
               d == self(6).m{gas: bump(7)}.selector;
        t = trace;
    }
}
