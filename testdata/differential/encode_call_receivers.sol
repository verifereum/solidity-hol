// SPDX-License-Identifier: GPL-3.0
pragma solidity >=0.8.0;

interface IEncodeTarget {
    function t(uint8) external;
}

type Key is uint16;

contract EncodeCallReceivers {
    uint256 public order;
    uint256 public x;
    mapping(Key key => uint256[]) public entries;
    mapping(string key => uint256) public labels;

    IEncodeTarget constant TARGET = IEncodeTarget(address(0x1234));
    uint160 constant ZERO = 0;
    IEncodeTarget constant BAD = IEncodeTarget(address(uint160(1) / ZERO));

    function computed(address a) external pure returns (bytes memory) {
        return abi.encodeCall(IEncodeTarget(a).t, (1));
    }

    function receiver(address a) internal returns (IEncodeTarget) {
        order = 1;
        return IEncodeTarget(a);
    }

    function argument() internal returns (uint8) {
        order = order * 10 + 2;
        return uint8(order);
    }

    function ordered(address a) external returns (bytes memory) {
        return abi.encodeCall(receiver(a).t, (argument()));
    }

    function constantReceiver() external pure returns (bytes memory) {
        return abi.encodeCall(TARGET.t, (1));
    }

    function panickingConstant(uint8 n) external pure returns (bytes memory) {
        return abi.encodeCall(BAD.t, (n + 1));
    }

    function getter() external view returns (bytes memory) {
        return abi.encodeCall(this.x, ());
    }

    function indexedGetter(Key k, uint256 i) external view returns (bytes memory) {
        return abi.encodeCall(this.entries, (k, i));
    }

    function stringKeyGetter(string memory k) external view returns (bytes memory) {
        return abi.encodeCall(this.labels, (k));
    }
}
