// SPDX-License-Identifier: GPL-3.0
pragma solidity ^0.8.37;

// An external function value with call options, used as a value: its
// address and selector are those of the function, and the base, then the
// options in source order, are evaluated first.
contract CallOptionsValues {
    uint256 public trace;

    function g() external {}

    function h() external payable {}

    function bump(uint256 v) internal returns (uint256) {
        trace = trace * 10 + v;
        return v;
    }

    function self(uint256 v) internal returns (CallOptionsValues) {
        bump(v);
        return this;
    }

    // The assertions of semanticTests' stack_height_check_on_adding_gas_variable_to_function.
    function sameAsWithout() external view returns (bool) {
        return this.g.address == this.g.address &&
            this.g{gas: 42}.address == this.g.address &&
            this.g{gas: 42}.selector == this.g.selector &&
            this.h{gas: 42}.address == this.h.address &&
            this.h{gas: 42}.selector == this.h.selector &&
            this.h{gas: 42, value: 5}.address == this.h.address &&
            this.h{gas: 42, value: 5}.selector == this.h.selector;
    }

    function members() external view returns (address, bytes4, address, bytes4, bytes4) {
        return (this.g{gas: 42}.address, this.g{gas: 42}.selector,
                this.h{value: 5}.address, this.h{value: 5}.selector,
                this.h{value: 1, gas: 2}.selector);
    }

    function order() external returns (address a, bytes4 s, uint256 t) {
        a = this.h{value: bump(1), gas: bump(2)}.address;
        s = self(4).h{gas: bump(3)}.selector;
        t = trace;
    }

    function throughVariable() external returns (address a, bytes4 s, uint256 t) {
        function() external payable f = this.h;
        a = f{value: bump(6)}.address;
        s = f{gas: bump(7), value: bump(8)}.selector;
        t = trace;
    }

    // The base's value is taken before an option reassigns its variable.
    function reassignedInOption() external returns (bytes4 s, bytes4 later) {
        function() external payable f = this.h;
        s = f{value: (f = this.k).selector == bytes4(0) ? 1 : 2}.selector;
        later = f.selector;
    }

    function k() external payable {}

    function paid() external payable returns (uint256) {
        return msg.value;
    }

    // Parentheses around a value with options change nothing: a call
    // through them still sends the options, and its members read through them.
    function parenthesized() external payable returns (uint256 sent, address a, bytes4 s) {
        sent = (this.paid{value: 3})();
        a = (this.h{gas: 1}).address;
        s = (this.h{value: 2}).selector;
    }

    function otherPaid() external payable returns (uint256) {
        return 100 + msg.value;
    }

    function optionsAfterConditional(bool first) external payable returns (uint256) {
        return (first ? self(1).paid : self(2).otherPaid){value: bump(3)}();
    }

    function optionReverts(uint256 x) external returns (address) {
        bump(9);
        return this.g{gas: x + 1}.address;
    }
}
