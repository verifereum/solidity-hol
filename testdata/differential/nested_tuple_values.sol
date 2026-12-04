contract NestedTupleValues {
    mapping(uint256 => uint256) private first;
    mapping(uint256 => uint256) private second;
    uint256[] private data;

    function grow() external pure returns (uint256, uint256, uint256) {
        bytes memory a;
        bytes memory b;
        bytes memory c;
        (a, (b, c)) = ("0", ("1", "2"));
        return (uint8(a[0]), uint8(b[0]), uint8(c[0]));
    }

    function pair(uint256 n) internal pure returns (uint256, uint256) {
        return (n, n + 1);
    }

    function calls(bool choose) external pure returns (uint256 a, uint256 b) {
        ((a, (a, b))) = choose ? (uint256(4), pair(8)) : (uint256(5), pair(12));
    }

    function nested(bool choose) external pure returns (uint256 a, uint256 b, uint256 c, uint256 d) {
        (a, (b, (c, d))) = choose
            ? (uint256(1), (uint256(2), pair(3)))
            : (uint256(5), (uint256(6), (uint256(7), uint256(8))));
    }

    function snapshots(bool choose) external pure returns (uint256 a, uint256 b, uint256 c) {
        a = 10;
        (a, (b, c)) = choose ? (a, (++a, a += 2)) : (a, (a += 3, a += 4));
    }

    function holes(bool choose) external pure returns (uint256, uint256, uint256) {
        uint256 step;
        (uint256 x,) = choose ? (uint256(1), (++step, ++step)) : (uint256(2), (step += 4, step += 8));
        uint256 y;
        (y,) = choose ? (uint256(3), (step += 16, step += 32)) : (uint256(4), (step += 1, step += 2));
        (choose ? (uint256(0), (step += 64, step += 128)) : (uint256(0), (step += 4, step += 8)));
        return (x, y, step);
    }

    function parenthesized() external returns (uint256, uint256, uint256) {
        uint256 step;
        (uint256 x,) = ((++step, type(uint256)));
        uint256 y;
        (y,) = ((++step, data.pop));
        ((++step, data.pop));
        return (x, y, step);
    }

    function references(bool choose) external returns (uint256, uint256, uint256) {
        mapping(uint256 => uint256) storage selected = first;
        bytes memory label;
        uint256 key;
        (key, (selected, label)) = choose ? (0, (first, bytes("A"))) : (0, (second, bytes("B")));
        selected[key] = 9;
        return (first[key], second[key], uint8(label[0]));
    }
}
