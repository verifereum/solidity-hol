// SPDX-License-Identifier: CC0-1.0
pragma solidity ^0.8.37;

type Unsigned is ufixed64x10;
type Signed is fixed64x10;

contract AssemblyFixedPoint {
    function roundTrip(uint256 u, uint256 s) external pure returns (uint256 unsignedWord, uint256 signedWord) {
        Unsigned a;
        Signed b;
        assembly {
            a := u
            b := s
        }
        Unsigned copiedA = a;
        Signed copiedB = b;
        assembly {
            unsignedWord := copiedA
            signedWord := copiedB
        }
    }
}
