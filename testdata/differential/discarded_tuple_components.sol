// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.37;

contract D {
    constructor() payable {
        assert(false);
    }
}

contract DiscardedTupleComponents {
    uint[] data;
    uint order;

    function names() external view returns (uint) {
        (abi.encode, 1);
        (uint[], 1);
        (bytes.concat, 1);
        (uint, 1);
        (new D, 1);
        (data.pop, 1);
        (address(this).call, 1);
        return data.length + (type)(uint8).max;
    }

    function record(uint digit) internal returns (uint) {
        order = 10 * order + digit;
        return order;
    }

    function arrayRef() internal returns (uint[] storage) {
        record(2);
        return data;
    }

    function nested() external returns (uint) {
        ((record(1), (arrayRef().pop)), (uint[], record(3)));
        return order;
    }

    function options() external returns (uint) {
        new D{value: record(1), salt: bytes32(record(2))};
        ((new D{salt: bytes32(record(3))}), record(4));
        new D{salt: bytes32(record(5)), value: record(6)};
        address(uint160(record(7))).call{gas: record(8)};
        return order;
    }

    function optionPanic(uint divisor) external {
        new D{salt: bytes32(1 / divisor)};
    }

    function holes() external returns (uint, uint) {
        uint assigned;
        (, assigned) = (new D{value: record(1), salt: bytes32(record(2))}, order);
        (, uint local) = ((arrayRef().pop, new D{salt: bytes32(record(3))}), order);
        return (assigned, local);
    }
}
