// SPDX-License-Identifier: GPL-3.0
pragma solidity ^0.8.37;

type Price is uint128;

// try through an external function value: a local, a conditional and an
// assignment as the callee. The callee is evaluated first, then its call
// options, then its arguments. A failed call runs a catch clause; the success
// clause's results it binds are defaults, never read.
contract TryFunctionValues {
    uint256 public trace;

    function twice(uint256 x) external pure returns (uint256) {
        return 2 * x;
    }

    function fail(uint256) external pure returns (uint256) {
        revert("failed");
    }

    function f() external pure returns (uint256, bool) {
        return (1, true);
    }

    function g() external pure returns (uint256, bool) {
        return (2, false);
    }

    function price() external pure returns (Price) {
        revert();
    }

    function bump(uint256 v) internal returns (uint256) {
        trace = trace * 10 + v;
        return v;
    }

    function throughLocal(uint256 x, bool ok) external view returns (uint256 r, bool caught) {
        function(uint256) external pure returns (uint256) fv = ok ? this.twice : this.fail;
        try fv(x) returns (uint256 v) {
            r = v;
        } catch {
            caught = true;
        }
    }

    function throughConditional(bool c) external view returns (uint256 a, bool b) {
        try (c ? this.f : this.g)() returns (uint256 x, bool y) {
            (a, b) = (x, y);
        } catch {
            a = 99;
        }
    }

    function throughAssignment() external view returns (uint256 a, bytes4 s) {
        function() external pure returns (uint256, bool) fv = this.f;
        try (fv = this.g)() returns (uint256 x, bool) {
            a = x;
        } catch {
            a = 99;
        }
        s = fv.selector;
    }

    function userValueResult() external view returns (bool caught) {
        function() external pure returns (Price) fv = this.price;
        try fv() returns (Price) {
        } catch {
            caught = true;
        }
    }

    function errorMessage() external view returns (string memory m) {
        function(uint256) external pure returns (uint256) fv = this.fail;
        try fv(1) returns (uint256) {
        } catch Error(string memory e) {
            m = e;
        }
    }

    function operandOrder() external returns (uint256 r, uint256 t) {
        try (bump(1) > 0 ? this.twice : this.fail){gas: bump(2) * 100000}(bump(3))
        returns (uint256 v) {
            r = v;
        } catch {
            r = 99;
        }
        t = trace;
    }
}
