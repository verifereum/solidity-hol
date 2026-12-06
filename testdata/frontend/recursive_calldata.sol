pragma solidity >=0.8.0;

library RecursiveReceiver {
    struct R { R[] children; uint256 number; }
    function read(R calldata r) internal pure returns (uint256) { return r.number; }
}

contract RecursiveCalldata {
    using RecursiveReceiver for RecursiveReceiver.R;

    modifier withR(RecursiveReceiver.R calldata r) {
        require(r.number == 7);
        _;
    }

    function forge() internal pure returns (RecursiveReceiver.R calldata r) {
        assembly { r := 4 }
    }

    function readRoot() external pure returns (uint256) {
        RecursiveReceiver.R calldata r;
        assembly { r := 4 }
        return r.number;
    }

    function callReader() external pure returns (uint256) {
        return RecursiveReceiver.read(forge());
    }

    function callValue() external pure returns (uint256) {
        function(RecursiveReceiver.R calldata) internal pure returns (uint256) f = RecursiveReceiver.read;
        return f(forge());
    }

    function modified() external pure withR(forge()) returns (uint256) { return 7; }

    function discardMember(RecursiveReceiver.R calldata r) internal pure {
        r.read;
    }

    function supported() external pure returns (uint256) { return 7; }

    function conditional(bool pick, RecursiveReceiver.R calldata a, RecursiveReceiver.R calldata b)
        internal pure returns (uint256)
    {
        return (pick ? a : b).number;
    }
}
