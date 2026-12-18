// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated external call witnesses.
contract ExternalCallWitnesses {
    uint256 trace;
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    error ExpectedFailure();
    function peer() internal returns (ExternalCallWitnesses) { mark(1, 0); return this; }
    function echo(uint256 a, uint256 b) external payable returns (uint256) { return 10 * a + b; }
    function other(uint256 a, uint256 b) external payable returns (uint256) { return a + b; }
    function fail(uint256) external payable returns (uint256) { revert ExpectedFailure(); }
    function options_and_named() external returns (uint256, uint256) {
        uint256 r = peer().echo{value: mark(2, 0), gas: mark(3, 100000)}({b: mark(4, 5), a: mark(5, 4)});
        return (trace, r);
    }
    function receiver_alias() external returns (uint256, uint256) {
        ExternalCallWitnesses target = peer();
        uint256 r = target.echo{value: mark(2, uint160(address(target = ExternalCallWitnesses(address(0)))))}(mark(3, 4), mark(4, 5));
        return (trace, r);
    }
    function function_value() external returns (uint256, uint256) {
        function(uint256, uint256) external payable returns (uint256) f = peer().echo;
        uint256 r = f{gas: mark(2, 100000), value: mark(3, 0)}(mark(4, (f = this.other).selector == this.other.selector ? 4 : 0), mark(5, 5));
        return (trace, r);
    }
    function function_members() external returns (uint256, uint256) {
        address target = peer().echo.address;
        bytes4 selector = peer().echo.selector;
        return (trace, target == address(this) && selector == this.echo.selector ? 1 : 0);
    }
    function discarded_options() external returns (uint256, uint256) {
        peer().echo{gas: mark(2, 100000), value: mark(3, 0)};
        return (trace, 0);
    }
    function try_success() external returns (uint256, uint256) {
        uint256 r;
        try peer().echo{gas: mark(2, 100000)}(mark(3, 4), mark(4, 5)) returns (uint256 v) { r = mark(5, v); } catch { r = mark(6, 0); }
        return (trace, r);
    }
    function try_failure() external returns (uint256, uint256) {
        uint256 r;
        function(uint256) external payable returns (uint256) f = peer().fail;
        try f{gas: mark(2, 100000)}(mark(3, 4)) returns (uint256 v) { r = mark(4, v); } catch Error(string memory) { r = mark(5, 0); } catch Panic(uint256) { r = mark(6, 0); } catch (bytes memory data) { r = mark(7, data.length); }
        return (trace, r);
    }
}
