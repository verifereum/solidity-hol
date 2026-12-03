// SPDX-License-Identifier: CC0-1.0
pragma solidity ^0.8.37;

struct Item {
    uint256 value;
}

library SelectorLibrary {
    function choose(uint256 value) public pure returns (uint256) {
        return value;
    }

    function chooseItem(Item memory item) public pure returns (uint256) {
        return item.value;
    }
}

contract AttachedLibrarySelectors {
    using SelectorLibrary for uint256;
    using SelectorLibrary for Item;

    uint256 private hits;
    Item private stored;

    function next() internal returns (uint256) {
        return ++hits;
    }

    function scalar() external returns (bytes4, uint256) {
        bytes4 selected = (next().choose).selector;
        return (selected, hits);
    }

    function aggregate() external view returns (bytes4 selected, uint256 pointer) {
        selected = stored.chooseItem.selector;
        assembly {
            pointer := mload(0x40)
        }
    }
}
