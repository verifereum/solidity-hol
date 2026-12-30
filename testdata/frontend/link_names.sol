// SPDX-License-Identifier: MIT
pragma solidity >=0.8.37 <0.10.0;

import {L as Other} from "./link_names_other.sol";

library L {
    function value() external pure returns (uint256) { return 11; }
}

contract LinkNames {
    function addresses() external pure returns (address, address) {
        return (address(L), address(Other));
    }

    function total() external pure returns (uint256) {
        return L.value() + Other.value();
    }
}
