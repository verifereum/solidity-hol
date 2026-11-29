// SPDX-License-Identifier: GPL-3.0
pragma solidity >=0.8.0;

library StorageReturns {
    struct Pair {
        uint256 a;
        uint256 b;
        mapping(uint256 => uint256) m;
    }

    function pick(Pair storage x, Pair storage y, bool first) public pure returns (Pair storage) {
        return first ? x : y;
    }

    function entry(mapping(uint256 => mapping(uint256 => uint256)) storage m, uint256 key)
        external view returns (mapping(uint256 => uint256) storage)
    {
        return m[key];
    }

    function grow(uint256[] storage xs, uint256 v) external returns (uint256[] storage) {
        xs.push(v);
        return xs;
    }

    function split(uint256[] storage xs) public view returns (uint256[] storage, uint256) {
        return (xs, xs.length);
    }

    function pickOrFail(Pair storage x, bool ok) public pure returns (Pair storage) {
        require(ok, "no");
        return x;
    }

    function atSlot(uint256 slot) public pure returns (Pair storage p) {
        assembly { p.slot := slot }
    }

    function checked(uint256 t, bool ok) public pure returns (uint256) {
        if (ok) return t;
        revert("failure");
    }

    function plus(uint256 a, uint256 b) public pure returns (uint256) {
        if (b > 100) revert("big");
        return a * 1000 + b;
    }

    function field(Pair storage p, bool ok) public view returns (uint256) {
        if (ok) return p.a;
        revert("no");
    }
}

contract LibraryStorageReturns {
    using StorageReturns for StorageReturns.Pair;
    using StorageReturns for uint256[];
    using StorageReturns for uint256;

    StorageReturns.Pair p;
    StorageReturns.Pair q;
    mapping(uint256 => mapping(uint256 => uint256)) nested;
    uint256[] xs;

    // A returned storage struct is written through.
    function writeThrough(bool first, uint256 v) public returns (uint256, uint256) {
        StorageReturns.Pair storage r = StorageReturns.pick(p, q, first);
        r.a = v;
        r.m[1] = v + 1;
        return (p.a + p.m[1], q.a + q.m[1]);
    }

    // A returned mapping as a destination and as a value.
    function mappingDestination(uint256 k, uint256 v) public returns (uint256) {
        StorageReturns.entry(nested, k)[2] = v;
        return StorageReturns.entry(nested, k)[2] + nested[k][2];
    }

    // A bound call returning a storage array.
    function boundGrow(uint256 v) public returns (uint256, uint256) {
        uint256[] storage ys = xs.grow(v);
        ys.push(v + 1);
        return (xs.length, xs[xs.length - 1]);
    }

    // A storage return beside a scalar one.
    function storageAndScalar() public returns (uint256, uint256) {
        xs.push(5);
        (uint256[] storage ys, uint256 n) = StorageReturns.split(xs);
        ys.push(6);
        return (n, xs.length);
    }

    // The returned word is the slot.
    function slotWord() public returns (uint256 s) {
        StorageReturns.Pair storage r = StorageReturns.atSlot(4);
        r.a = 9;
        assembly { s := r.slot }
        s = s * 100 + q.b;
    }

    function tryDirect(bool ok) public returns (uint256) {
        try StorageReturns.checked(7, ok) returns (uint256 x) {
            return x;
        } catch Error(string memory m) {
            return 100 + bytes(m).length;
        }
    }

    function tryBound(bool ok) public returns (uint256) {
        p.a = 11;
        try p.field(ok) returns (uint256 x) {
            return x;
        } catch Error(string memory m) {
            return 200 + bytes(m).length;
        }
    }

    // The bound receiver is read before the argument that writes it.
    function tryBoundOrder(bool ok) public returns (uint256) {
        uint256 x = 7;
        try x.plus(ok ? x++ : (x += 200)) returns (uint256 r) {
            return r;
        } catch Error(string memory m) {
            return x + bytes(m).length;
        }
    }

    // A caught call whose storage return the success clause doesn't bind.
    function tryStorageReturn(bool ok) public returns (uint256) {
        try StorageReturns.pickOrFail(p, ok) {
            return 1;
        } catch {
            return 2;
        }
    }
}
