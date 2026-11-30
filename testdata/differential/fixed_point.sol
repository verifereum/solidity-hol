// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

function keep(ufixed64x10 v) pure returns (ufixed64x10) {
    return v;
}

library FixedPass {
    function pick(bool c, fixed a, fixed b) internal pure returns (fixed) {
        return c ? a : b;
    }
}

contract FixedPoint {
    struct Pair {
        ufixed64x10 price;
        uint64 count;
        fixed delta;
    }

    ufixed64x10 constant UNUSED = 1.5;
    ufixed64x10 immutable zero;

    ufixed64x10 price;
    uint64 count;
    fixed delta;
    uint8 flag;
    Pair pair;
    ufixed64x10[] prices;
    ufixed64x10[3] window;
    mapping(uint256 => ufixed64x10) byIndex;
    mapping(ufixed128x18 => uint256) byPrice;
    fixed8x0 tiny;
    ufixed256x80 wide;
    ufixed64x10 transient pending;

    modifier priced(ufixed64x10 v) {
        ufixed64x10 w = v;
        _;
    }

    function swap(ufixed64x10 a, ufixed64x10 b) internal pure returns (ufixed64x10, ufixed64x10) {
        (a, b) = (b, a);
        return (a, b);
    }

    function setCount(uint64 c) external {
        count = c;
    }

    function setFlag(uint8 f) external {
        flag = f;
    }

    function readAll(bool c) external view priced(price) returns (uint64) {
        ufixed64x10 p = price;
        ufixed64x10 q = c ? p : zero;
        (p, q) = swap(p, keep(q));
        fixed d = FixedPass.pick(c, delta, pair.delta);
        ufixed64x10 e = window[2];
        ufixed64x10 m = byIndex[7];
        ufixed64x10 t = pending;
        fixed8x0 s = tiny;
        ufixed256x80 w = wide;
        ufixed64x10 same = ufixed64x10(p);
        delete p;
        return pair.count;
    }

    function grow() external returns (uint256) {
        prices.push();
        return prices.length;
    }

    function readElement(uint256 i) external view returns (uint256) {
        ufixed64x10 v = prices[i];
        return prices.length;
    }

    function clearPair() external {
        delete pair;
    }

    function clearWindow() external {
        delete window;
    }
}
