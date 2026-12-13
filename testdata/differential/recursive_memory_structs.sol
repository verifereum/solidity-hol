// SPDX-License-Identifier: GPL-3.0
pragma solidity ^0.8.37;

contract RecursiveMemoryStructs {
    struct S { S[] x; uint256 v; }
    struct A { B[] bs; uint256 v; }
    struct B { A a; uint256 w; }

    S stored;
    S target;

    function defaults() external pure returns (uint256, uint256) {
        S memory s;
        return (s.x.length, s.v);
    }

    function newArray(uint256 n) external pure returns (uint256, uint256, uint256) {
        S memory s;
        s.x = new S[](n);
        s.x[n - 1].v = 7;
        return (s.x.length, s.x[0].x.length, s.x[n - 1].v);
    }

    function inlineArray() external pure returns (uint256, uint256) {
        S[1] memory val = [S(new S[](42), 5)];
        return (val[0].x.length, val[0].v);
    }

    function deleteMemory() external pure returns (uint256, uint256, uint256) {
        S memory s;
        s.x = new S[](10);
        s.v = 3;
        S memory alias_ = s;
        delete s;
        return (s.x.length, s.v, alias_.x.length);
    }

    function mutual() external pure returns (uint256, uint256, uint256, uint256) {
        A memory a;
        a.bs = new B[](2);
        a.bs[1].a.bs = new B[](3);
        a.bs[1].w = 6;
        return (a.bs.length, a.bs[1].a.bs.length, a.bs[1].w, a.bs[0].a.bs.length);
    }

    // A storage tree three structs deep, with one struct declaration.
    function build() internal {
        stored.v = 1;
        stored.x.push();
        stored.x.push();
        stored.x[0].v = 2;
        stored.x[1].x.push();
        stored.x[1].x[0].v = 3;
        stored.x[1].x[0].x.push();
        stored.x[1].x[0].x[0].v = 4;
    }

    function toMemory() external returns (uint256, uint256, uint256, uint256, uint256, uint256) {
        build();
        S memory m;
        m = stored;
        stored.x[1].x[0].v = 30;
        return (m.v, m.x.length, m.x[0].v, m.x[1].x.length, m.x[1].x[0].v, m.x[1].x[0].x[0].v);
    }

    function deleteStorage() external returns (uint256, uint256) {
        build();
        delete stored;
        return (stored.x.length, stored.v);
    }

    function toStorage() external returns (uint256, uint256, uint256, uint256) {
        S memory s;
        s.v = 9;
        s.x = new S[](2);
        s.x[1].x = new S[](3);
        s.x[1].x[2].v = 8;
        target = s;
        return (target.x.length, target.x[1].x.length, target.x[1].x[2].v, target.v);
    }

    function storageToStorage() external returns (uint256, uint256, uint256) {
        build();
        target = stored;
        return (target.x.length, target.x[1].x[0].x[0].v, target.x[1].x[0].v);
    }

    // Copying a shallow tree over a deep one clears the deep one's tail.
    function overwriteDeep() external returns (uint256, uint256, uint256) {
        build();
        target = stored;
        S memory s;
        s.x = new S[](1);
        target = s;
        target.x.push();
        target.x.push();
        return (target.x.length, target.x[1].x.length, target.x[1].v);
    }
}
