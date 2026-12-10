// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.37;

interface ILength {
    function f() external;
}

// `.length` over each receiver type and data location: dynamic and fixed
// arrays, byte arrays and fixed-size byte arrays, in storage, memory and
// calldata, reached through state variables, storage pointers, struct
// fields, mapping values, indexes, parentheses, conditionals and calls.
contract LengthReceivers {
    struct S {
        uint256[] a;
        bytes b;
        uint256[3] f;
        bytes4 k;
    }

    uint256[] dyn;
    uint256[4] fixd;
    uint256[][] nested;
    uint256[2][] rows;
    bytes sb;
    bytes7 sk;
    S st;
    mapping(uint256 => uint256[]) ma;
    mapping(uint256 => bytes) mb;
    mapping(uint256 => S) ms;
    bytes4[] keys;

    function storageLengths(uint256 n) external returns (uint256[16] memory r) {
        for (uint256 j = 0; j < n; j++) {
            dyn.push(j);
            sb.push(0x01);
            st.a.push(j);
            ma[7].push(j);
            ms[7].b.push(0x02);
        }
        nested.push();
        nested[0].push(n);
        rows.push();
        st.b = "abc";
        mb[7] = "hello";
        keys.push(0x01020304);
        uint256[] storage p = dyn;
        bytes storage q = sb;
        S storage t = st;
        r[0] = dyn.length;
        r[1] = fixd.length;
        r[2] = nested.length + nested[0].length;
        r[3] = rows.length + rows[0].length;
        r[4] = sb.length;
        r[5] = sk.length;
        r[6] = st.a.length + st.f.length;
        r[7] = st.b.length + st.k.length;
        r[8] = ma[7].length + ma[8].length;
        r[9] = mb[7].length;
        r[10] = ms[7].a.length + ms[7].b.length + ms[7].f.length;
        r[11] = keys[0].length;
        r[12] = p.length + q.length;
        r[13] = t.a.length + t.b.length;
        r[14] = (dyn).length + (t.f).length;
        r[15] = (n > 1 ? dyn : nested[0]).length;
    }

    function memoryLengths(uint256 n) external pure returns (uint256[10] memory r) {
        uint256[] memory m = new uint256[](n);
        bytes memory b = new bytes(n + 1);
        S memory s;
        s.a = new uint256[](n + 2);
        s.b = "xy";
        uint256[2][] memory mm = new uint256[2][](n);
        r[0] = m.length;
        r[1] = b.length;
        r[2] = s.a.length + s.b.length;
        r[3] = s.f.length + s.k.length;
        r[4] = mm.length + (n > 0 ? mm[0].length : 0);
        r[5] = new uint256[](3).length + new bytes(5).length;
        r[6] = abi.encode(n).length + abi.encodePacked(uint8(1), n).length;
        r[7] = bytes.concat(b, "q").length + bytes(string.concat("a", "bc")).length;
        r[8] = (b).length + (n > 2 ? m : new uint256[](1)).length;
        r[9] = returned(n).length + returnedBytes().length;
    }

    function calldataLengths(uint256[] calldata c, bytes calldata b, uint256[][] calldata cn)
        external pure returns (uint256 x, uint256 y, uint256 z, uint256 w)
    {
        x = c.length;
        y = b.length;
        z = cn.length + (cn.length > 0 ? cn[0].length : 0);
        w = msg.data.length;
    }

    // `push()` returns a reference to the new element; its length is read
    // through that value, and the push stays.
    function pushedLengths() external returns (uint256[4] memory r) {
        r[0] = nested.push().length;
        r[1] = rows.push().length;
        nested[0].push(9);
        r[2] = nested.length + rows.length;
        r[3] = nested[0].length;
    }

    function fixedCalldataLengths(uint256[3] calldata f, uint256[2][] calldata g)
        external pure returns (uint256 x, uint256 y)
    {
        x = f.length;
        y = g.length + (g.length > 0 ? g[0].length : 0);
    }

    function fixedBytesLengths(bytes memory data) external pure returns (uint256[8] memory r) {
        bytes4 k = 0x12345678;
        r[0] = k.length;
        r[1] = bytes32(0).length;
        r[2] = bytes1(0x01).length;
        r[3] = msg.sig.length;
        r[4] = this.fixedBytesLengths.selector.length + type(ILength).interfaceId.length;
        r[5] = returnedKey().length;
        r[6] = abi.decode(data, (bytes4)).length;
        r[7] = abi.decode(hex"1234567800000000000000000000000000000000000000000000000000000000", (bytes4)).length;
    }

    function decodedArrayLength(bytes memory data) external pure returns (uint256) {
        return abi.decode(data, (uint256[])).length;
    }

    function returned(uint256 n) internal pure returns (uint256[] memory a) {
        a = new uint256[](n);
    }

    function returnedBytes() internal pure returns (bytes memory) {
        return "abcd";
    }

    function returnedKey() internal pure returns (bytes8) {
        return 0;
    }
}
