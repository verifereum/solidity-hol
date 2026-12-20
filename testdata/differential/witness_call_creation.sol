// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated creation call witnesses.
contract Created {
    uint256 public result;
    constructor(uint256 a, uint256 b) payable {
        require(a != 0);
        result = 10 * a + b;
    }
}
contract ConstructorBase {
    bytes internal saved;
    uint256 public result;
    constructor(bytes memory a, uint256 b) {
        result = 10 * uint8(a[0]) + b;
    }
}
contract Derived is ConstructorBase {
    constructor() ConstructorBase(first(), second()) {}
    function first() private returns (bytes storage) {
        saved = hex'07';
        return saved;
    }
    function second() private returns (uint256) {
        saved[0] = 0x09;
        return 3;
    }
}
contract CreationCallWitnesses {
    uint256 trace;
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    function new_order() external returns (uint256, uint256) {
        Created c = new Created{salt: bytes32(mark(1, 1)), value: mark(2, 0)}({b: mark(3, 5), a: mark(4, 4)});
        return (trace, c.result());
    }
    function base_constructor() external returns (uint256, uint256) {
        Derived c = new Derived();
        return (trace, c.result());
    }
    function try_new() external returns (uint256, uint256) {
        uint256 r;
        try new Created{value: mark(1, 0)}(mark(2, 0), mark(3, 5)) returns (Created c) { r = mark(4, c.result()); } catch { r = mark(5, 0); }
        return (trace, r);
    }
}
