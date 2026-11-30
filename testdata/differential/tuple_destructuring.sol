// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

contract TupleDestructuring {
    mapping(uint256 => uint256) private left;
    mapping(uint256 => uint256) private right;
    uint256[4] private slots;
    uint256 private counter;

    function _pair(uint256 x) internal returns (uint256, uint256) {
        counter += 1;
        return (x, x + 1);
    }

    function _next() internal returns (uint256) {
        counter += 1;
        return counter;
    }

    function _digit(uint256 d) internal returns (uint256) {
        counter = counter * 10 + d;
        return d;
    }

    function parenthesizedTuple() external pure returns (uint256, bool) {
        uint256 a;
        bool b;
        ((a, b)) = (2, true);
        return (a, b);
    }

    function nestedHoles() external pure returns (uint256, uint256) {
        uint256 a;
        uint256 b;
        (((a, ), )) = ((1, 2), 3);
        (((, b), )) = ((4, 5), 6);
        return (a, b);
    }

    function holesOverValues() external returns (uint256, uint256) {
        uint256 a;
        ((, ), ) = ((_next(), 8), _next());
        (a, ) = (4, (_next(), 16, _next()));
        return (a, counter);
    }

    function mappingPointer(bool toRight) external returns (uint256, uint256) {
        mapping(uint256 => uint256) storage m = left;
        uint256 v;
        if (toRight) {
            (m, v) = (right, 21);
        } else {
            (m, v) = (left, 12);
        }
        m[1] = v;
        return (left[1], right[1]);
    }

    function nestedBytes() external pure returns (bytes memory, bytes memory, bytes memory) {
        bytes memory a;
        bytes memory b;
        bytes memory c;
        (a, (b, c)) = ("0", ("1", "2"));
        return (a, b, c);
    }

    function callInTuple() external returns (uint256, uint256, uint256, uint256) {
        uint256 a;
        uint256 b;
        uint256 c;
        ((a, b), c) = (_pair(5), 3);
        return (a, b, c, counter);
    }

    function holeOverMiddle() external pure returns (uint256, uint256) {
        uint256 a;
        uint256 c;
        (a, , c) = (1, (2, 3), 4);
        return (a, c);
    }

    function destinationOrder() external returns (uint256, uint256, uint256, uint256) {
        (slots[_next()], (slots[_next()], slots[_next()])) = (10, (20, 30));
        return (slots[0], slots[1], slots[2], slots[3]);
    }

    function valuesBeforeDestinations() external returns (uint256, uint256, uint256, uint256) {
        uint256 a;
        uint256 b;
        (slots[_next()], (a, b)) = (_next(), (_next(), 1));
        return (slots[3], a, b, counter);
    }

    function nestedSnapshot() external pure returns (uint256, uint256, uint256) {
        uint256 x = 1;
        uint256 p;
        uint256 q;
        uint256 r;
        ((p, q), r) = ((x, 2), (x = 7));
        return (p, q, r);
    }

    function valueOrder() external pure returns (uint256, uint256, uint256) {
        uint256 x = 1;
        uint256 p;
        uint256 q;
        uint256 r;
        (p, (q, r)) = (x, ((x = 7), x));
        return (p, q, r);
    }

    function holeOverCall() external returns (uint256, uint256, uint256) {
        uint256 a;
        uint256 b;
        (a, , b) = (1, _pair(7), 4);
        return (a, b, counter);
    }

    function conditionalSpread(bool flag) external pure returns (uint256, uint256, uint256) {
        uint256 a;
        uint256 b;
        uint256 c;
        (a, (b, c)) = (1, flag ? (uint256(2), uint256(3)) : (uint256(4), uint256(5)));
        return (a, b, c);
    }

    function discardedOrder() external returns (uint256, uint256) {
        uint256 a;
        ((, a), ) = ((_digit(1), _digit(2)), _digit(3));
        return (a, counter);
    }
}
