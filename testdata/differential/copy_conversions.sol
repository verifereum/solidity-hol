// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

// The conversions and copies the compiler accepts between locations, nearest
// the elaborator's conversion and copy rejections: string literals into
// fixed bytes, memory and storage byte sequences (in nested tuples, pushes,
// elements, keys and conditionals); copies into storage that widen elements,
// lengthen fixed arrays, drop address payability and upcast contracts;
// calldata slices copied into memory and storage; and storage, memory and
// calldata objects and literals passed as external, event and error operands.

abstract contract Animal {}
abstract contract Dog is Animal {}

contract CopyConversions {
    struct Pair { uint64 a; uint16[] b; }

    event Encoded(uint256[] a, bytes b, string s, bytes32 h);
    error Rejected(uint256[] a, bytes b, string s, bytes32 h);

    string s1;
    string s2;
    bytes b1;
    uint256 u;
    string[] strings;
    bytes[] byteArrays;
    Pair pair;
    mapping(string => uint256) byString;
    mapping(bytes => uint256) byBytes;
    mapping(bytes32 => uint256) byWord;
    uint8[] narrow;
    uint16[] wide;
    uint16[][] wideRows;
    uint256[3] three;
    address payable[] payables;
    address[] addresses;
    Dog[] dogs;
    Animal[] animals;
    uint256[] words;
    Pair[] pairs;

    function tupleLiterals()
        external
        returns (string memory, string memory, string memory, bytes memory, uint256)
    {
        (s1, s2) = ("a", "a string literal longer than one storage word");
        string memory long = s2;
        ((s2, u), b1) = (("nested", 7), hex"0102");
        return (s1, long, s2, b1, u);
    }

    function memoryTupleLiterals()
        external
        pure
        returns (string memory, bytes memory, bytes4, bytes4, bytes8, uint256)
    {
        string memory x;
        bytes memory y;
        bytes4 e;
        bytes4 f;
        bytes8 g;
        uint256 z;
        ((x, z), (y, e)) = (("abc", 2), (hex"00ff", "ab"));
        (g, f) = (hex"0102", hex"03");
        return (x, y, e, f, g, z);
    }

    function literalElements() external returns (string memory, bytes memory, bytes memory, uint256) {
        strings.push("first");
        strings.push();
        strings[1] = "second, long enough to need its own data slots";
        byteArrays.push(hex"0102");
        byteArrays.push("x");
        return (strings[1], byteArrays[0], byteArrays[1], strings.length);
    }

    function literalKeys() external returns (uint256, uint256, uint256) {
        byString["k"] = 1;
        byBytes[hex"6b"] = 2;
        byWord["k"] = 3;
        return (byString["k"], byBytes["k"], byWord[bytes32("k")]);
    }

    function literalConditional(bool c) external returns (string memory, string memory) {
        s1 = c ? "short" : "a long alternative that spans more than one word";
        return (s1, c ? "x" : s1);
    }

    function widen(uint8[] memory x) external returns (uint16[] memory) {
        wide = x;
        return wide;
    }

    function widenRows(uint8[][] memory x) external returns (uint16[] memory, uint256) {
        wideRows = x;
        return (wideRows[wideRows.length - 1], wideRows.length);
    }

    function widenStorage(uint8[] calldata x) external returns (uint16[] memory, uint16[] memory) {
        wide = x;
        uint16[] memory fromCalldata = wide;
        narrow = x;
        narrow.push(5);
        wide = narrow;
        return (fromCalldata, wide);
    }

    function lengthen(uint256[2] memory x) external returns (uint256[3] memory) {
        three[2] = 9;
        three = x;
        return three;
    }

    function dropPayable(address payable[] calldata p) external returns (address[] memory) {
        payables = p;
        addresses = payables;
        return addresses;
    }

    function upcast(Dog d) external returns (Animal, uint256) {
        dogs.push(d);
        dogs.push(d);
        animals = dogs;
        return (animals[1], animals.length);
    }

    function slices(uint256[] calldata x, bytes calldata y) external returns (uint256[] memory, bytes memory, uint256[] memory) {
        words = x[1:];
        b1 = y[1:];
        uint256[] memory m = x[:1];
        return (words, b1, m);
    }

    function structCopies(Pair calldata p) external returns (uint64, uint16[] memory, uint256) {
        pair = p;
        pairs.push(p);
        pairs.push(pair);
        Pair memory m = pairs[1];
        return (m.a, m.b, pairs.length);
    }

    function takeBytes(bytes calldata b) external pure returns (bytes memory) {
        return b;
    }

    function takeWords(uint256[] calldata a) external pure returns (uint256[] memory) {
        return a;
    }

    function externalOperands(uint256[] calldata x)
        external
        returns (bytes memory, bytes memory, uint256[] memory, uint256[] memory)
    {
        b1 = hex"010203";
        words = x;
        return (this.takeBytes(b1), this.takeBytes("lit"), this.takeWords(words), this.takeWords(x[1:]));
    }

    function emitOperands(uint256[] calldata x, bytes calldata y) external {
        s1 = "stored";
        emit Encoded(x[1:], y[1:], s1, "h");
        words = x[:2];
        emit Encoded(words, "literal", "s", hex"01");
    }

    function revertOperands(uint256[] calldata x, bytes calldata y) external {
        s1 = "stored before reverting";
        revert Rejected(x[1:], y[:1], s1, "r");
    }
}
