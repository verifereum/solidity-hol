// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;

library ArrayMemberLib {
    function self(uint256[] storage p) internal pure returns (uint256[] storage) {
        return p;
    }

    function aliasOf(uint256[] storage p) public pure returns (uint256[] storage) {
        return p;
    }

    function pushTwice(uint256[] storage p, uint256 x) internal {
        p.push(x);
        p.push() = x + 1;
    }
}

// push and pop through the storage receiver forms the compiler accepts:
// parenthesized receivers and parenthesized pushed elements as locations,
// conditionals, internal calls returning arrays and bytes, function values,
// attached internal and external library calls, returned storage pointers,
// byte views of strings, mappings, assembly-set pointers, empty
// named-argument lists, tuple destinations, and pushed elements of struct,
// nested, fixed-array, user-defined and enum types.
contract ArrayMemberReceivers {
    using ArrayMemberLib for uint256[];

    type Word is uint64;
    enum Kind { A, B, C }

    struct Item {
        uint256 x;
        uint256[] ys;
    }

    uint256[] a;
    uint256[] b;
    uint256[][] nested;
    uint256[2][] pairs;
    Item[] items;
    bytes data;
    bytes other;
    string text;
    mapping(uint256 => uint256[]) lists;
    mapping(uint256 => bytes) blobs;
    Word[] words;
    Kind[] kinds;

    function pick() internal view returns (uint256[] storage) {
        return a;
    }

    function textRef() internal view returns (string storage) {
        return text;
    }

    function dataRef() internal view returns (bytes storage) {
        return data;
    }

    function lastNested() internal returns (uint256[] storage r) {
        r = nested.push();
        r.push(7);
    }

    function parenthesizedPush(uint256 v) external returns (uint256, uint256) {
        (a.push()) = v;
        ((a.push())) = v + 1;
        return (a.length, a[1]);
    }

    function parenthesizedMember(uint256 v) external returns (uint256, uint256) {
        (items.push()).x = v;
        (items.push()).ys.push(v + 1);
        return (items[0].x, items[1].ys[0]);
    }

    function parenthesizedIndex(uint256 v) external returns (uint256, uint256) {
        (pairs.push())[1] = v;
        return (pairs.length, pairs[0][1]);
    }

    function parenthesizedNested(uint256 v) external returns (uint256, uint256, uint256) {
        (nested.push()).push(v);
        (nested.push()).push() = v + 1;
        (nested[0]).pop();
        return (nested[0].length, nested[1].length, nested[1][0]);
    }

    function parenthesizedReceiver(uint256 v) external returns (uint256, uint256) {
        (a).push(v);
        (a).push() = v + 1;
        (a).pop();
        return (a.length, a[0]);
    }

    function conditionalReceiver(bool c, uint256 v) external returns (uint256, uint256, uint256) {
        (c ? a : b).push(v);
        (c ? a : b).push() = v + 1;
        (c ? b : a).push(v + 2);
        (c ? b : a).pop();
        return (a.length, b.length, c ? a[1] : b[1]);
    }

    function callReceiver(uint256 v) external returns (uint256, uint256) {
        pick().push(v);
        (pick()).push() = v + 1;
        pick().push() = v + 2;
        pick().pop();
        return (a.length, a[1]);
    }

    function functionValueReceiver(uint256 v) external returns (uint256, uint256) {
        function() internal view returns (uint256[] storage) f = pick;
        f().push(v);
        f().push() = v + 1;
        return (a.length, a[1]);
    }

    function attachedReceiver(uint256 v) external returns (uint256, uint256, uint256) {
        a.self().push(v);
        a.self().push() = v + 1;
        a.self().pushTwice(v + 2);
        a.self().pop();
        return (a.length, a[1], a[2]);
    }

    function externalLibraryReceiver(uint256 v) external returns (uint256, uint256, uint256) {
        a.aliasOf().push(v);
        (a.aliasOf()).push() = v + 1;
        ArrayMemberLib.aliasOf(a).push() = v + 2;
        a.aliasOf().pop();
        return (a.length, a[0], a[1]);
    }

    function bytesCallReceiver(bytes1 v) external returns (uint256, bytes1, bytes1) {
        dataRef().push(v);
        (dataRef()).push() = 0x07;
        dataRef().push() = 0x08;
        dataRef().pop();
        return (data.length, data[0], data[1]);
    }

    function returnedPointer() external returns (uint256, uint256) {
        lastNested().push() = 8;
        return (nested[0].length, nested[0][1]);
    }

    function bytesReceivers(bytes1 v) external returns (uint256, bytes1, uint256, bytes1) {
        bytes(text).push(v);
        (bytes(text)).push() = 0x02;
        bytes(textRef()).push(0x03);
        bytes(textRef()).pop();
        data.push(v);
        (data.push()) = 0x04;
        return (bytes(text).length, bytes(text)[1], data.length, data[1]);
    }

    function conditionalBytes(bool c, bytes1 v) external returns (uint256, uint256) {
        (c ? data : other).push(v);
        (c ? data : other).push() = v;
        (c ? other : data).push();
        (c ? other : data).pop();
        return (data.length, other.length);
    }

    function mappingReceivers(uint256 k, uint256 v) external returns (uint256, uint256, uint256, bytes1) {
        lists[k].push() = v;
        (lists[k]).push(v + 1);
        blobs[k].push(0x05);
        (blobs[k].push()) = 0x06;
        return (lists[k].length, lists[k][1], blobs[k].length, blobs[k][1]);
    }

    function storagePointers(uint256 v) external returns (uint256, uint256) {
        uint256[] storage p = b;
        p.push(v);
        uint256[] storage q;
        assembly { q.slot := a.slot }
        q.push() = v + 1;
        (q).push(v + 2);
        return (b[0], a[1]);
    }

    function emptyNamedArguments(uint256 v) external returns (uint256, uint256, uint256) {
        a.push({}) = v;
        a.push({});
        a.push({});
        a.pop({});
        nested.push({}).push({}) = v + 1;
        return (a.length, a[0], nested[0][0]);
    }

    function tupleDestinations(uint256 x, uint256 y) external returns (uint256, uint256, uint256) {
        (a.push(), (b.push())) = (x, y);
        (a.push(), a[0]) = (y, x + y);
        return (a[0], a[1], b[0]);
    }

    function pushedReferences(uint256 v) external returns (uint256, uint256) {
        uint256[] storage r = nested.push();
        r.push(v);
        Item storage s = items.push();
        s.x = v + 1;
        return (nested[0][0], items[0].x);
    }

    function compoundOnPush(uint256 v) external returns (uint256, uint256, uint256) {
        a.push() += v;
        (a.push())++;
        delete a.push();
        return (a[0], a[1], a.length);
    }

    function elementTypes(uint64 w) external returns (uint64, uint64, uint8) {
        words.push() = Word.wrap(w);
        (words.push()) = Word.wrap(w + 1);
        words.push(Word.wrap(w + 2));
        kinds.push() = Kind.B;
        (kinds.push()) = Kind.C;
        return (Word.unwrap(words[1]), Word.unwrap(words[2]), uint8(kinds[1]));
    }

    function parenthesizedPopEmpty() external {
        (a).pop();
    }
}
