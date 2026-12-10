// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;

// Modifier arguments that write: the compiler's modifier frame keeps the
// return values from before its arguments, and its placeholder passes on
// what the arguments wrote.
contract ModifierReturnArguments {
    uint256 public seen;

    modifier record(uint256 a, uint256 b) {
        seen = a * 100 + b;
        _;
    }

    modifier pass(uint256) {
        _;
    }

    modifier gate(uint256 v) {
        if (v > 10) _;
    }

    modifier twice(uint256) {
        _;
        _;
    }

    // one argument writes a parameter, another reads a return variable
    function parameterWrite(uint256 x) external record(x++, r) returns (uint256 r) {
        r = x;
    }

    function returnWrites() external pass(x = 2) pass(y = 3) returns (uint256 x, uint256 y) {
    }

    // without the placeholder, the value from before the argument
    function returnWriteGated(uint256 v) external gate(r = v) returns (uint256 r) {
        r += 1;
    }

    // an inner frame that skips its placeholder returns the outer argument's write
    function outerWriteInnerGate() external pass(r = 4) gate(r) returns (uint256 r) {
        r += 1;
    }

    // each run of the placeholder starts from what the argument wrote
    function returnWriteTwice() external twice(r += 1) returns (uint256 r) {
        r += 10;
    }

    // a rebound memory return variable, kept only when the placeholder runs
    function memoryRebind(bool open) external pure returns (uint256, uint256) {
        uint256[] memory r = rebind(open);
        return (r.length, r.length > 0 ? r[0] : 0);
    }

    function rebind(bool open) internal pure gate((r = fresh()).length - (open ? 0 : 5))
        returns (uint256[] memory r)
    {
        r[0] += 1;
    }

    function fresh() internal pure returns (uint256[] memory a) {
        a = new uint256[](11);
        a[0] = 7;
    }
}
