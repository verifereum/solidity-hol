// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated internal call witnesses.
library CallLibrary {
    function withNumber(bytes memory self, uint256 b) internal pure returns (uint256) {
        return uint8(self[0]) + b;
    }
}
library LinkedCalls {
    function linkedNumber(bytes memory self, uint256 b) external pure returns (uint256) {
        return uint8(self[0]) + b;
    }
}
contract InternalCallWitnesses {
    uint256 trace;
    bytes saved;
    using CallLibrary for bytes;
    using LinkedCalls for bytes;
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    function pair(uint256 a, uint256 b) internal pure returns (uint256) { return 10 * a + b; }
    function other(uint256 a, uint256 b) internal pure returns (uint256) { return a + b; }
    function change() internal returns (uint256) { saved[0] = 0x09; return mark(2, 3); }
    function bytesReceiver() internal returns (bytes storage) { mark(1, 0); return saved; }
    function copyAfter(bytes memory a, uint256 b) internal pure returns (uint256) { return uint8(a[0]) + b; }
    function copyOrder(bytes memory a, bytes memory b) internal pure returns (uint256 earlier) {
        assembly { earlier := lt(a, b) }
    }
    function positional() external returns (uint256, uint256) {
        uint256 r = pair(mark(1, 4), mark(2, 5));
        return (trace, r);
    }
    function named() external returns (uint256, uint256) {
        uint256 r = pair({b: mark(1, 5), a: mark(2, 4)});
        return (trace, r);
    }
    function named_conversion_order() external returns (uint256, uint256) {
        saved = hex'07';
        uint256 r = copyOrder({b: bytesReceiver(), a: saved});
        return (trace, r);
    }
    function statically_bound() external returns (uint256, uint256) {
        uint256 r = (pair)(mark(1, 4), mark(2, 5));
        return (trace, r);
    }
    function function_value() external returns (uint256, uint256) {
        function(uint256, uint256) internal pure returns (uint256) f = pair;
        uint256 r = f(mark(1, (f = other) == other ? 4 : 0), mark(2, 5));
        return (trace, r);
    }
    function attached() external returns (uint256, uint256) {
        saved = hex'07';
        uint256 r = bytesReceiver().withNumber(change());
        return (trace, r);
    }
    function bound_library() external returns (uint256, uint256) {
        saved = hex'07';
        uint256 r = bytesReceiver().linkedNumber(change());
        return (trace, r);
    }
    function discarded_attached() external returns (uint256, uint256) {
        saved = hex'07';
        bytesReceiver().withNumber;
        return (trace, uint8(saved[0]));
    }
    function convert_after_all() external returns (uint256, uint256) {
        saved = hex'07';
        uint256 r = copyAfter(bytesReceiver(), change());
        return (trace, r);
    }
}
