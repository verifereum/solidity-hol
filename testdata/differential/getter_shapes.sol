// SPDX-License-Identifier: CC0-1.0
pragma solidity ^0.8.37;

// Getters whose types the compiler derives from user-defined value types,
// contract types, external function types and structs declared in a library,
// an interface and at file level: a key per mapping, an index per array, and
// the outer struct's members in order, its mappings and non-byte arrays
// skipped (one that makes it recursive too), a nested struct returned whole.
type Price is uint64;

library Shapes {
    type Delta is int128;
    enum Kind { None, Small, Large }
    struct Leaf {
        Kind kind;
        bytes payload;
    }
}

interface IHolder {
    struct Branch {
        Shapes.Leaf leaf;
        uint16[] counts;
        Price price;
    }
}

struct Root {
    IHolder.Branch branch;
    string note;
}

contract GetterShapes {
    struct Wrapped {
        Price price;
        Shapes.Delta delta;
        GetterShapes owner;
        function(uint256) external view returns (uint256) hook;
        Root root;
        mapping(uint256 => uint256) skippedMapping;
        Wrapped[] skippedSelf;
    }

    Wrapped public wrapped;
    mapping(Price => Shapes.Delta) public deltas;
    mapping(GetterShapes => Price) public prices;
    mapping(Shapes.Kind => Price) public kindPrices;
    mapping(Shapes.Kind => mapping(Price => Root[])) public roots;
    mapping(uint256 => function() external view returns (uint256)) public hooks;
    GetterShapes[] public owners;
    bytes[] public blobs;
    string[2][] public names;
    mapping(bytes => string[]) public labels;

    function fill() external {
        Root memory root = Root(
            IHolder.Branch(Shapes.Leaf(Shapes.Kind.Large, hex"c0ffee"), new uint16[](2), Price.wrap(9)),
            "a note longer than thirty-one bytes, stored in its own slots");
        root.branch.counts[1] = 513;
        wrapped.price = Price.wrap(77);
        wrapped.delta = Shapes.Delta.wrap(-5);
        wrapped.owner = this;
        wrapped.hook = this.next;
        wrapped.root = root;
        wrapped.skippedMapping[1] = 1;
        wrapped.skippedSelf.push();
        deltas[Price.wrap(3)] = Shapes.Delta.wrap(-300);
        prices[this] = Price.wrap(12);
        kindPrices[Shapes.Kind.Large] = Price.wrap(21);
        roots[Shapes.Kind.Small][Price.wrap(3)].push(root);
        hooks[4] = this.answer;
        owners.push(this);
        blobs.push(hex"01");
        blobs.push("a byte sequence longer than thirty-one bytes");
        names.push(["first", "second"]);
        labels["key"].push("label");
    }

    function next(uint256 x) external pure returns (uint256) {
        return x + 1;
    }

    function answer() external pure returns (uint256) {
        return 42;
    }
}
