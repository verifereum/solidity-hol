// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;

import "./no_value_statements_module.sol" as M;

library Lib {
    struct S { uint256 a; }
    enum E { X, Y }

    function twice(uint256 x) public pure returns (uint256) {
        return 2 * x;
    }

    function increment(uint256 x) internal pure returns (uint256) {
        require(x == 6);
        return x + 1;
    }

    function measure(bytes calldata x) external pure returns (uint256) {
        return x.length;
    }

    function lookup(mapping(uint256 => uint256) storage x) internal view returns (uint256) {
        return x[0];
    }
}

type Wrapped is uint256;

contract Base {
    function f() public virtual returns (uint256) {
        return 1;
    }
}

// Expression statements whose expression has no value: only their value
// operands run.
contract NoValueStatements is Base {
    using Lib for uint256;
    using Lib for bytes;
    using Lib for mapping(uint256 => uint256);

    uint256[] data;
    bytes raw;
    uint256 calls;
    uint256 dispatchResult;
    mapping(uint256 => uint256) values;

    constructor() {
        uint256 x = 6;
        x.increment;
        function(uint256) internal pure returns (uint256) selected;
        // increment is the only internal function named as a value in creation.
        assembly { selected := 1 }
        dispatchResult = selected(x);
    }

    function rooted() internal returns (uint256[] storage) {
        calls += 1;
        return data;
    }

    function names() external returns (uint256) {
        Lib;
        Lib.twice;
        Lib.E;
        Lib.S;
        Lib.S[3][];
        uint256;
        Wrapped.wrap;
        (Wrapped).unwrap;
        keccak256;
        (sha256);
        (msg, (block, tx));
        abi;
        abi.encode;
        abi.encodePacked;
        abi.encodeWithSelector;
        abi.encodeWithSignature;
        abi.decode;
        return 7 + (abi).encode((msg).sender, (block).number, (tx).origin).length;
    }

    function f() public override returns (uint256) {
        super;
        return 2;
    }

    function members() external returns (uint256) {
        data.push(1);
        data.pop;
        raw.pop;
        rooted().pop;
        payable(address(this)).transfer;
        payable(address(this)).send;
        return calls * 100 + data.length;
    }

    function moduleConditional(bool b, bool c) external returns (uint256) {
        bool p;
        bool q;
        ((p = b) ? ((q = c) ? M : M) : M).Unused[2][];
        return (p ? 2 : 0) + (q ? 1 : 0);
    }

    function typesAndCreations() external pure returns (uint256) {
        type(uint256);
        type(Base);
        new Base;
        new uint256[];
        return 3;
    }

    function next() internal returns (uint256) {
        return ++calls;
    }

    function mappingRoot() internal returns (mapping(uint256 => uint256) storage) {
        ++calls;
        return values;
    }

    function attachedMembers() external returns (uint256) {
        (next().increment);
        for (uint256 i; i < 2; next().increment) {
            ++i;
        }
        mappingRoot().lookup;
        return calls;
    }

    function attachedMemory(bytes calldata input) external pure returns (uint256 size) {
        uint256 beforeCopy;
        uint256 afterCopy;
        assembly { beforeCopy := mload(0x40) }
        input.measure;
        assembly { afterCopy := mload(0x40) }
        return afterCopy - beforeCopy;
    }

    function loop() external pure returns (uint256 i) {
        for (abi.encode; i < 3; Lib.twice) {
            i++;
        }
    }
}
