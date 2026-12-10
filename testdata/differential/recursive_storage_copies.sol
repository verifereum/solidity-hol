// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;

contract RecursiveStorageCopies {
    struct Node {
        uint256 value;
        Node[] children;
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
}
