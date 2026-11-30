// SPDX-License-Identifier: GPL-3.0
pragma solidity 0.8.37;

contract RecursiveStorageDelete {
    struct Node {
        uint256 value;
        Node[] children;
        mapping(uint256 => uint256) entries;
    }

    Node root;

    function clear() external returns (uint256, uint256, uint256, uint256, uint256, uint256) {
        root.value = 1;
        root.entries[0] = 2;
        Node storage child = root.children.push();
        child.value = 3;
        child.entries[0] = 4;
        child.children.push().value = 5;

        delete root;
        uint256 lengthAfterDelete = root.children.length;
        Node storage reused = root.children.push();
        // Deletion clears ordinary fields even when their mapping entries survive.
        return (
            lengthAfterDelete, root.value, reused.value, reused.children.length,
            root.entries[0], reused.entries[0]
        );
    }
}
