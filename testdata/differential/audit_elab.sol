// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.37;

interface ElabTarget {
    function poke() external;
}

abstract contract ElabBase {
    function() internal pure returns (uint256) internal pointer;

    function g() internal pure virtual returns (uint256) {
        return 1;
    }

    function only() internal pure virtual returns (uint256) {
        return 3;
    }

    function ext(uint256 x) external pure returns (uint256) {
        return x + 1;
    }

    function pick() internal view virtual returns (function (uint256) external pure returns (uint256)) {
        return this.ext;
    }

    function target() internal view virtual returns (ElabTarget) {
        revert("base receiver");
    }
}

abstract contract ElabMid is ElabBase {
    function g() internal pure virtual override returns (uint256) {
        return 5;
    }
}

contract AuditElab is ElabMid {
    struct S {
        mapping(uint256 => uint256) m;
    }

    uint256[] a;
    mapping(uint256 => uint256) m;
    S s;
    uint256 public seen;
    string public constant NAME = "abc";
    bytes public constant RAW = hex"0102";

    modifier twice() {
        _;
        _;
    }

    modifier record(uint256 v) {
        seen = seen * 10 + v + 1;
        _;
    }

    function g() internal pure override returns (uint256) {
        return 2;
    }

    function target() internal view override returns (ElabTarget) {
        return ElabTarget(address(this));
    }

    function only() internal pure override returns (uint256) {
        return 4;
    }

    function other(uint256 x) external pure returns (uint256) {
        return x;
    }

    function pick() internal view override returns (function (uint256) external pure returns (uint256)) {
        return this.other;
    }

    function get() internal view returns (uint256[] storage) {
        return a;
    }

    function holder() internal view returns (S storage) {
        return s;
    }

    function pushThrough() external returns (uint256) {
        function() internal view returns (uint256[] storage) fp = get;
        fp().push(7);
        fp()[0] = 9;
        return a[0] + fp().length;
    }

    function mappingThrough(uint256 k) external returns (uint256) {
        function() internal view returns (S storage) h = holder;
        h().m[k] = 5;
        return s.m[k];
    }

    function parenMapping() external returns (uint256) {
        mapping(uint256 => uint256) storage p = (m);
        p[1] = 5;
        return m[1];
    }

    function constantGetters() external view returns (string memory, bytes memory) {
        return (this.NAME(), this.RAW());
    }

    function modifierSeesReturn() external twice record(r) returns (uint256 r) {
        r = r + 1;
    }

    function staticValues() external pure returns (uint256, uint256, uint256) {
        function() internal pure returns (uint256) b = ElabBase.g;
        function() internal pure returns (uint256) sp = super.g;
        function() internal pure returns (uint256) own = g;
        return (b(), sp(), own());
    }

    function baseValueOnly() external pure returns (uint256) {
        function() internal pure returns (uint256) b = ElabBase.only;
        return b();
    }

    function baseSelector() external view returns (bytes4) {
        return ElabBase.pick().selector;
    }

    function qualifiedPointer() external returns (uint256) {
        pointer = only;
        function() internal pure returns (uint256) p = ElabBase.pointer;
        delete pointer;
        return p();
    }

    function receiverSelector() external view returns (bytes4) {
        return ElabBase.target().poke.selector;
    }
}
