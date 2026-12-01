// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.37;
import "./caught_call_shapes_child.sol";

// Call, creation and try shapes: library calls (direct, bound, named, with
// storage parameters and results) inside and outside try, getters under try,
// creation with options and named arguments, call options with named
// arguments, and success clauses whose types solc normalizes.
library ShapeTree {
    struct Node {
        Node[] children;
        uint256 value;
    }

    function size(Node storage n) public view returns (uint256) {
        return n.children.length;
    }

    function sum(mapping(uint256 => Node) storage m, uint256[] memory keys) external view returns (uint256 t) {
        for (uint256 i = 0; i < keys.length; i++) t += m[keys[i]].value;
    }

    function bump(Node storage n, uint256 by) public returns (Node storage) {
        n.value += by;
        return n;
    }

    function check(uint256 a, uint256 b) public pure returns (uint256) {
        require(a >= b, "below");
        return a - b;
    }
}

contract CaughtCallShapes {
    using ShapeTree for ShapeTree.Node;
    using ShapeTree for uint256;

    struct Entry {
        function (uint256) external view returns (uint256) reader;
        uint256 weight;
        mapping(uint256 => uint256) skipped;
        uint256[] alsoSkipped;
    }

    bytes32 public constant TAG = "shapes";
    ShapeTree.Node root;
    mapping(uint256 => ShapeTree.Node) nodes;
    mapping(bytes => Entry[]) public entries;
    mapping(ShapeKind => mapping(int8 => uint256[3])) public grid;

    function triple(uint256 x) external pure returns (uint256) {
        return 3 * x;
    }

    function libraryStorage(uint256 k) external returns (uint256 r) {
        root.children.push();
        nodes[k].value = 5;
        nodes[k + 1].value = 7;
        uint256[] memory keys = new uint256[](2);
        keys[0] = k;
        keys[1] = k + 1;
        r = root.size() + ShapeTree.sum(nodes, keys) + root.bump(3).value;
        try ShapeTree.size(root) returns (uint256 s) { r = 100 * r + s; } catch { r = 0; }
        try root.bump(10) { r = 100 * r + root.value; } catch { r = 0; }
        try ShapeTree.bump(nodes[k], 1) { r = 100 * r + nodes[k].value; } catch { r = 0; }
    }

    function caughtLibrary(uint256 a, uint256 b) external pure returns (uint256 bound, uint256 named) {
        try a.check(b) returns (uint256 d) { bound = d; } catch Error(string memory why) { bound = 1000 + bytes(why).length; }
        try ShapeTree.check({b: b, a: a}) returns (uint256 d) { named = d; } catch (bytes memory data) { named = 2000 + data.length; }
    }

    function caughtGetters(uint256 k, uint256 i) external returns (uint256 r) {
        bytes memory key = abi.encodePacked(k);
        Entry storage e = entries[key].push();
        e.reader = this.triple;
        e.weight = k;
        grid[ShapeKind.High][-1][2] = k + 1;
        try this.entries(key, i) returns (function (uint256) external view returns (uint256) reader, uint256 weight) {
            r = reader(weight);
        } catch {
            r = 999;
        }
        try this.grid(ShapeKind.High, -1, 2) returns (uint256 g) { r = 1000 * r + g; } catch { r = 0; }
        try this.TAG() returns (bytes32 tag) { r = 1000 * r + uint8(tag[0]); } catch { r = 0; }
    }

    function caughtCreate(uint256 a, bool pay) external payable returns (uint256 r) {
        uint256[] memory xs = new uint256[](2);
        ShapeParams memory p = ShapeParams(a, "xy");
        try new ShapeChild{value: pay ? 1 : 0}({
            xs: xs, p: p, reader: this.triple, owner: address(0x42), kind: ShapeKind.High, u: ShapeUnit.wrap(4)
        }) returns (ShapeChild child) {
            r = child.total();
        } catch Error(string memory why) {
            r = 1000 + bytes(why).length;
        }
        ShapeChild salted = new ShapeChild{salt: bytes32(a), value: 0}(ShapeUnit.wrap(1), ShapeKind.Low, address(0), this.triple, ShapeParams(1, ""), xs);
        r = 10000 * r + salted.total();
    }

    function paid(uint256 a, uint256 b) external payable returns (uint256) {
        return a * 10 + b + msg.value;
    }

    function optionsNamed(uint256 x) external payable returns (uint256 r) {
        r = this.paid{gas: 50000, value: 1}({b: 2, a: x});
        try this.paid{value: 2, gas: 60000}({b: x, a: 3}) returns (uint256 v) { r = 1000 * r + v; } catch { r = 0; }
        try this.paid{gas: 1}({a: 1, b: 1}) returns (uint256 v) { r = v; } catch { r = 1000 * r + 7; }
    }

    function self() external view returns (CaughtCallShapes) {
        return this;
    }

    function kind(uint256 x) external pure returns (ShapeKind) {
        return x == 0 ? ShapeKind.Low : ShapeKind.High;
    }

    function unit(uint64 x) external pure returns (ShapeUnit) {
        return ShapeUnit.wrap(x);
    }

    function echo(bytes calldata data) external pure returns (bytes calldata, uint256[2][] memory) {
        return (data[1:], new uint256[2][](data.length));
    }

    function caughtReturns(uint256 x) external view returns (uint256 r) {
        try this.self() returns (CaughtCallShapes c) { r = uint160(address(c)); } catch {}
        try this.kind(x) returns (ShapeKind k) { r = 10 * r + uint256(k); } catch {}
        try this.unit(uint64(x)) returns (ShapeUnit u) { r = 10 * r + ShapeUnit.unwrap(u); } catch {}
        try this.echo(abi.encodePacked(uint16(x))) returns (bytes memory tail, uint256[2][] memory rows) {
            r = 10 * r + tail.length + rows.length + uint8(tail[0]);
        } catch {}
        function (uint256) external view returns (uint256) f = this.triple;
        try f(x) returns (uint256 t) { r = 10 * r + t; } catch {}
    }
}
