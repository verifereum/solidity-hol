// SPDX-License-Identifier: MIT
pragma solidity >=0.8.37 <0.10.0;
uint256 constant FILE = 7;
library Values { uint256 internal constant LIB = 11; }
contract Parent {
    uint256 internal constant INHERITED = 17;
    modifier plus(uint256 n) { x += n; _; }
    uint256 internal x;
}
contract Probe is Parent {
    uint256 internal constant LOCAL = 13;
    function run(uint256 n) external plus(2) returns (uint256) {
        uint256 m;
        assembly ("memory-safe") { m := mload(0x40) }
        return FILE + Values.LIB + LOCAL + INHERITED + x + n + m;
    }
}
