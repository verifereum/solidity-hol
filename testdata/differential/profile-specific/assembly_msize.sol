// SPDX-License-Identifier: CC0-1.0
pragma solidity 0.8.37;

contract AssemblyMsize {
    function expansion() external pure returns (uint entry, uint written, uint copied) {
        assembly {
            entry := msize()
            mstore8(0x100, 1)
            written := msize()
            calldatacopy(0x1000, 0, 0)
            copied := msize()
        }
    }

    function afterEncoding(uint value) external pure returns (bool) {
        bytes memory data = abi.encode(value);
        bool covered;
        assembly {
            let end := add(data, 0x40)
            let beforeHash := msize()
            let hash := keccak256(0, 0x40)
            covered := and(iszero(lt(beforeHash, end)), eq(beforeHash, msize()))
            if iszero(hash) { revert(0, 0) }
        }
        return covered;
    }
}
