// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

// Slices of calldata arrays whose elements are statically encoded: each
// element keeps the array's stride, and reading one validates it as indexing
// the whole array does.
contract CalldataSliceElements {
    enum Kind { A, B, C }
    type Small is uint64;
    struct Pair { uint8 a; bool b; address c; }
    struct Nested { Pair p; uint16[3] xs; bytes4 tag; }
    struct Deep { Nested[2] ns; int32 z; }
    struct Rows { uint256[] xs; uint256 k; }

    function narrow(uint8[] calldata x, uint256 s, uint256 i) external pure returns (uint8) {
        return x[s:][i];
    }

    function flags(bool[] calldata x, uint256 s, uint256 i) external pure returns (bool) {
        return x[s:][i];
    }

    function kinds(Kind[] calldata x, uint256 s, uint256 i) external pure returns (Kind) {
        return x[s:][i];
    }

    function signed(int16[] calldata x, uint256 s, uint256 i) external pure returns (int16) {
        return x[s:][i];
    }

    function wrapped(Small[] calldata x, uint256 s, uint256 i) external pure returns (uint64) {
        return Small.unwrap(x[s:][i]);
    }

    function selectors(function () external[] calldata x, uint256 s, uint256 i) external pure returns (address, bytes4) {
        return (x[s:][i].address, x[s:][i].selector);
    }

    function grid(uint8[2][3][] calldata x, uint256 s, uint256 i) external pure returns (uint8) {
        return x[s:][i][2][1];
    }

    function regrid(uint8[2][3][] calldata x, uint256 s, uint256 t, uint256 i) external pure returns (uint8) {
        return x[s:][t:][i][2][1];
    }

    function repairs(Pair[] calldata x, uint256 s, uint256 t, uint256 i) external pure returns (address) {
        return x[s:][t:][i].c;
    }

    function pairs(Pair[] calldata x, uint256 s, uint256 i) external pure returns (uint8, bool, address) {
        Pair calldata p = x[s:][i];
        return (p.a, p.b, p.c);
    }

    function nested(Nested[] calldata x, uint256 s, uint256 e) external pure returns (Nested[] memory) {
        return x[s:e];
    }

    function deep(Deep[] calldata x, uint256 s, uint256 i) external pure returns (int32, uint16, bytes4) {
        Deep calldata d = x[s:][i];
        return (d.z, d.ns[1].xs[2], d.ns[1].tag);
    }

    function encoded(Pair[] calldata x, uint256 s) external pure returns (bytes memory) {
        return abi.encode(x[s:]);
    }

    function fieldRows(Rows calldata r, uint256 s) external pure returns (uint256, uint256) {
        return (r.xs[s:][0], r.k);
    }

    function innerRow(uint256[][] calldata x, uint256 s) external pure returns (uint256) {
        return x[1][s:][0];
    }

    function conditionalBase(bool c, uint8[2][] calldata x, uint8[2][] calldata y, uint256 s) external pure returns (uint8) {
        return (c ? x : y)[s:][0][1];
    }

    function _same(Pair[] calldata x) internal pure returns (Pair[] calldata) {
        return x;
    }

    function calledBase(Pair[] calldata x, uint256 s) external pure returns (address) {
        return _same(x)[s:][0].c;
    }

    function convertedBase(string calldata t, uint256 s) external pure returns (bytes memory, bytes1) {
        return (bytes(t)[s:], bytes(t)[s:][0]);
    }

    function _last(Pair[] calldata x) internal pure returns (address) {
        return x[x.length - 1].c;
    }

    function passPairs(Pair[] calldata x, uint256 s, uint256 e) external pure returns (address) {
        return _last(x[s:e]);
    }
}
