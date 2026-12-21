// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated builtin witnesses.
contract BuiltinWitnesses {
    uint256 trace;
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    error Failure(uint256 a, uint256 b);
    function message() internal returns (string memory) { mark(2, 0); return string(abi.encodePacked(uint8(trace))); }
    function stop(uint256 k) internal pure returns (uint256) { if (k == 0) revert Failure(7, 9); return k; }
    function require_eager_message() external returns (uint256, uint256) {
        require(mark(1, 1) == 1, message());
        return (trace, 0);
    }
    function require_named_error() external returns (uint256, uint256) {
        require(mark(1, 1) == 1, Failure({b: mark(2, 7), a: mark(3, 9)}));
        return (trace, 0);
    }
    function require_eager_error() external returns (uint256, uint256) {
        require(mark(1, 1) == 1, Failure(mark(2, 7), mark(3, 9)));
        return (trace, 0);
    }
    function require_failure() external {
        require(mark(1, 0) == 1, message());
    }
    function require_error_failure() external {
        require(mark(1, 0) == 1, Failure(mark(2, trace), mark(3, trace)));
    }
    function require_condition_snapshot() external {
        bool condition = mark(1, 0) == 1;
        require(condition, Failure({b: (condition = true) ? 7 : 8, a: mark(2, 9)}));
    }
    function revert_message() external {
        revert(message());
    }
    function selfdestruct_beneficiary() external {
        selfdestruct(payable(address(uint160(mark(1, 7)))));
    }
    function assert_condition() external returns (uint256, uint256) {
        assert(mark(1, 1) == 1);
        return (trace, 0);
    }
    function addmod_order() external returns (uint256, uint256) {
        uint256 r = addmod(mark(1, 7), mark(2, 9), mark(3, 11));
        return (trace, r);
    }
    function mulmod_order() external returns (uint256, uint256) {
        uint256 r = mulmod(mark(1, 7), mark(2, 9), mark(3, 11));
        return (trace, r);
    }
    function modular_operand_failure(uint256 k) external returns (uint256) {
        return mulmod(mark(1, 7), stop(k), k);
    }
    function ecrecover_order() external returns (uint256, uint256) {
        address r = ecrecover(bytes32(mark(1, 7)), uint8(mark(2, 0)), bytes32(mark(3, 9)), bytes32(mark(4, 11)));
        return (trace, uint160(r));
    }
    function keccak_argument() external returns (uint256, uint256) {
        bytes32 r = keccak256(bytes(message()));
        return (trace, uint256(r));
    }
    function balance_argument() external returns (uint256, uint256) {
        uint256 r = address(uint160(mark(1, 7))).balance;
        return (trace, r);
    }
}
