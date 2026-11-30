// SPDX-License-Identifier: MIT
pragma solidity 0.8.37;

import "./no_value_statements_module.sol" as M;

library Lib {
    struct S { uint256 a; }
    enum E { X, Y }

    function twice(uint256 x) public pure returns (uint256) {
        return 2 * x;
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
    uint256[] data;
    bytes raw;
    uint256 calls;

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
        abi.encode;
        abi.encodePacked;
        abi.encodeWithSelector;
        abi.encodeWithSignature;
        abi.decode;
        return 7;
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

    function loop() external pure returns (uint256 i) {
        for (abi.encode; i < 3; Lib.twice) {
            i++;
        }
    }
}
