pragma solidity >=0.8.0;

struct Leaf {
    uint32 value;
    function(uint256) external returns (uint256) callback;
}
struct Outer { Leaf leaf; }

contract StructBindings {
    function local() external pure returns (uint32) {
        Outer memory x;
        delete x.leaf;
        x.leaf.value = 7;
        return x.leaf.value;
    }

    function slotUses() internal {
        Outer[2] storage xs;
        assembly { xs.slot := 0 }
        xs[0].leaf.value = 7;
        xs[0] = xs[1];
        delete xs[0];
    }

    function supported() external pure returns (uint256) { return 7; }
}

contract StructState {
    Outer private current;

    function clear() external { delete current; }
    function write() external { current.leaf.value = 7; }
    function read() external view returns (uint32) { return current.leaf.value; }
}

contract StructParameter {
    function parameter(Outer memory x) internal pure returns (uint32) {
        return x.leaf.value;
    }

    function supported() external pure returns (uint256) { return 7; }
}

contract StructModifier {
    modifier hasLayout(Outer memory x) {
        x.leaf.value = 7;
        _;
    }

    function id(uint256 x) external pure returns (uint256) { return x; }
    function invoke() external hasLayout(Outer(Leaf(0, this.id))) {}
}

interface StructProvider {
    function get() external returns (Outer memory, Outer memory);
}

contract StructTry {
    function read(StructProvider provider) external returns (uint32) {
        try provider.get() returns (Outer memory x, Outer memory y) { return x.leaf.value + y.leaf.value; }
        catch { return 0; }
    }
}

contract StructImmutable {
    function(Outer memory) internal pure returns (uint32) private immutable callback;
}

struct Other { uint32 sample; }
struct Deep { Outer parent; }
struct Diamond {
    Deep route;
    Other shortPath;
    Leaf repeated;
    Diamond[] children;
}

contract StructDependencies {
    Diamond private current;
}

contract StructReturn {
    function result() external pure returns (Outer memory output) {
        output.leaf.value = 7;
    }
}
