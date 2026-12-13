// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;

contract RecursiveStorageCopies {
    struct Node {
        uint256 value;
        Node[] children;
    }

    struct Tree {
        uint256 x;
        Tree[] children;
        uint256 y;
    }

    struct Pair {
        uint256 left;
        uint256 right;
    }

    Node[] private sourceNodes;
    Node[] private targetNodes;
    Pair[2] private sourcePairs;
    Pair[] private targetPairs;
    Node private sourceRoot;
    Node private targetRoot;

    Node private initialSource;
    Node private initialCopy = seedInitialSource();

    Tree private tree;
    Node[] private forest;
    Node[2] private fixedSource;
    Node[3] private fixedTarget;
    Node[] private dynamicTarget;
    Node private guardedRoot;
    Node[] private pushTargets;

    function seedInitialSource() private returns (Node storage) {
        initialSource.value = 11;
        initialSource.children.push().value = 12;
        return initialSource;
    }

    function copyDynamicArray() external returns (uint256, uint256, uint256) {
        Node storage node = sourceNodes.push();
        node.value = 2;
        node.children.push().value = 3;
        targetNodes = sourceNodes;
        return (targetNodes.length, targetNodes[0].value, targetNodes[0].children[0].value);
    }

    function copyFixedArray() external returns (uint256, uint256, uint256) {
        sourcePairs[0].left = 5;
        sourcePairs[1].right = 7;
        targetPairs = sourcePairs;
        return (targetPairs.length, targetPairs[0].left, targetPairs[1].right);
    }

    function copyDisjoint() external returns (uint256 beforeCopy, uint256 afterCopy, uint256 value) {
        sourceRoot.children.push().value = 9;
        assembly { beforeCopy := mload(0x40) }
        targetRoot = sourceRoot;
        assembly { afterCopy := mload(0x40) }
        value = targetRoot.children[0].value;
    }

    function assignFromOwnChild() external returns (uint256, uint256, uint256, uint256) {
        tree.x = 1;
        tree.y = 2;
        Tree storage child = tree.children.push();
        child.x = 3;
        child.y = 4;
        child.children.push().x = 5;
        tree = tree.children[0];
        return (tree.x, tree.y, tree.children.length, tree.children[0].x);
    }

    function assignFromElementChildren() external returns (uint256, uint256, uint256, uint256) {
        Node storage first = forest.push();
        first.value = 1;
        first.children.push().value = 2;
        Node storage second = first.children.push();
        second.value = 3;
        second.children.push().value = 4;
        forest.push().value = 5;
        forest = forest[0].children;
        return (forest.length, forest[0].value, forest[1].value, forest[1].children[0].value);
    }

    function copyFixedNodes() external returns (uint256, uint256, uint256, uint256, uint256) {
        fixedSource[0].value = 6;
        fixedSource[1].value = 7;
        fixedSource[1].children.push().value = 8;
        fixedTarget[2].value = 9;
        fixedTarget = fixedSource;
        dynamicTarget = fixedSource;
        return (
            fixedTarget[1].children[0].value,
            fixedTarget[2].value,
            dynamicTarget.length,
            dynamicTarget[0].value,
            dynamicTarget[1].children[0].value
        );
    }

    function guardedCopyFreePointer() external returns (uint256 beforeCopy, uint256 afterCopy, uint256 value) {
        guardedRoot.value = 1;
        guardedRoot.children.push().value = 2;
        guardedRoot.children[0].children.push().value = 3;
        assembly { beforeCopy := mload(0x40) }
        guardedRoot = guardedRoot.children[0];
        assembly { afterCopy := mload(0x40) }
        value = guardedRoot.children[0].value;
    }

    function pushOverSeededSlots() external returns (uint256, uint256, uint256, uint256) {
        pushTargets.push().value = 1;
        Node storage source = pushTargets[0];
        assembly {
            mstore(0, pushTargets.slot)
            let next := add(keccak256(0, 32), 2)
            sstore(add(next, 1), 1)
            mstore(0, add(next, 1))
            let inner := keccak256(0, 32)
            sstore(inner, 7)
            sstore(add(inner, 1), 2)
            mstore(0, add(inner, 1))
            let grandchildren := keccak256(0, 32)
            sstore(grandchildren, 5)
            sstore(add(grandchildren, 2), 6)
            source.slot := inner
        }
        pushTargets.push(source);
        Node storage pushed = pushTargets[1];
        if (pushed.children.length < 2) return (pushed.value, pushed.children.length, 0, 0);
        return (pushed.value, pushed.children.length, pushed.children[0].value, pushed.children[1].value);
    }
}
