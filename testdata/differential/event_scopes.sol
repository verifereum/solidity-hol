// SPDX-License-Identifier: CC0-1.0
pragma solidity 0.8.37;

type Amount is uint256;

event Step(uint256 which);
event Step(bool flag);
event Spent(uint256 amount);

interface IScopes {
    event Made(address indexed by, uint256 seed);
    event Pair(uint256 value);
    event Pair(bytes32 hash);
}

function freeStep(uint256 v) {
    emit Step(v + 100);
}

function spend(Amount a) {
    emit Spent(Amount.unwrap(a));
}

using {spend} for Amount global;

library Notes {
    event Noted(uint256 indexed v);

    modifier noted(uint256 v) {
        emit Step(v);
        _;
    }

    function own(uint256 v) internal {
        emit Noted(v);
    }

    function tagged(uint256 v) internal noted(v) returns (uint256) {
        emit IScopes.Pair(v);
        return v + 1;
    }
}

library Relay {
    function relay(uint256 v) internal {
        Notes.own(v + 1);
    }
}

abstract contract Root {
    modifier made() {
        emit IScopes.Made(address(this), 0);
        _;
    }

    constructor(uint256 s) made {
        emit Step(s);
    }

    function f() public virtual {
        emit Step(1);
    }

    function g() internal virtual {
        emit Step(10);
    }

    function h(uint256 v) internal virtual {
        emit Step(v + 20);
    }
}

abstract contract Left is Root {
    function f() public virtual override {
        emit Step(2);
        super.f();
    }

    modifier viaStatic() {
        Root.g();
        _;
    }
}

abstract contract Right is Root {
    function f() public virtual override {
        emit Step(3);
        super.f();
    }

    modifier viaSuper() {
        super.g();
        _;
    }
}

contract EventScopes is Left, Right {
    uint256 public seeded = seed(7);

    constructor() Root(base()) {
        emit IScopes.Made(msg.sender, seeded);
    }

    function seed(uint256 v) internal returns (uint256) {
        emit Step(v);
        return v;
    }

    function base() internal returns (uint256) {
        emit IScopes.Pair(bytes32(uint256(9)));
        return 9;
    }

    function f() public override(Left, Right) {
        super.f();
    }

    function g() internal override {
        emit Step(11);
    }

    function h(uint256 v) internal override {
        emit Step(v + 30);
    }

    function statics() external viaStatic viaSuper {
        g();
    }

    function pointer(uint256 v) external {
        function (uint256) internal p = Root.h;
        p(v);
        h(v);
    }

    function libraries(uint256 v) external returns (uint256) {
        Notes.own(v);
        Relay.relay(v);
        emit Notes.Noted(v + 2);
        return Notes.tagged(v);
    }

    function free(uint256 v) external {
        freeStep(v);
        Amount.wrap(v).spend();
    }

    function overloads() external {
        emit Step(uint256(5));
        emit Step(true);
        emit IScopes.Pair(6);
        emit IScopes.Pair(bytes32(uint256(7)));
    }
}
