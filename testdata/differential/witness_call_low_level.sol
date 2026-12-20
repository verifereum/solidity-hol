// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated low-level call witnesses.
contract LowLevelCallWitnesses {
    uint256 trace;
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    function peer() internal returns (address payable) { mark(1, 0); return payable(address(this)); }
    function data() internal returns (bytes memory) { mark(4, 0); return hex''; }
    receive() external payable {}
    function call_order() external returns (uint256, uint256) {
        (bool ok,) = peer().call{value: mark(2, 0), gas: mark(3, 100000)}(data());
        return (trace, ok ? 1 : 0);
    }
    function static_order() external returns (uint256, uint256) {
        (bool ok,) = peer().staticcall{gas: mark(3, 100000)}(data());
        return (trace, ok ? 1 : 0);
    }
    function delegate_order() external returns (uint256, uint256) {
        (bool ok,) = peer().delegatecall{gas: mark(3, 100000)}(data());
        return (trace, ok ? 1 : 0);
    }
    function transfer_order() external returns (uint256, uint256) {
        peer().transfer(mark(2, 0));
        return (trace, 0);
    }
    function send_order() external returns (uint256, uint256) {
        bool ok = peer().send(mark(2, 0));
        return (trace, ok ? 1 : 0);
    }
}
