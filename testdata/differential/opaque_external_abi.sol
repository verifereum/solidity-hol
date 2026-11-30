// SPDX-License-Identifier: CC0-1.0
pragma solidity ^0.8.0;

contract OpaqueExternalAbi {
    event Seen(
        function(fixed256x18[] memory, ufixed128x9[] calldata) external returns (ufixed128x9[2] memory)
            indexed first,
        function(fixed256x18[] memory, ufixed128x9[] calldata) external returns (ufixed128x9[2] memory)[2]
            indexed indexedValues,
        function(fixed256x18[] memory, ufixed128x9[] calldata) external returns (ufixed128x9[2] memory)[2]
            values
    );

    error Bad(
        uint256 reason,
        function(fixed256x18[] memory, ufixed128x9[] calldata) external returns (ufixed128x9[2] memory)[2]
            values
    );

    function encode(
        function(fixed256x18[] memory, ufixed128x9[] calldata) external returns (ufixed128x9[2] memory)[2]
            calldata values
    ) external pure returns (bytes memory ordinary, bytes memory packed) {
        return (abi.encode(values), abi.encodePacked(values[0], values));
    }

    function record(
        function(fixed256x18[] memory, ufixed128x9[] calldata) external returns (ufixed128x9[2] memory)[2]
            calldata values
    ) external {
        emit Seen(values[0], values, values);
    }

    function check(
        function(fixed256x18[] memory, ufixed128x9[] calldata) external returns (ufixed128x9[2] memory)[2]
            calldata values,
        uint256 mode
    ) external pure {
        if (mode == 0) revert Bad({values: values, reason: 7});
        require(mode > 1, Bad({values: values, reason: 8}));
    }
}
