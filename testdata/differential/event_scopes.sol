// SPDX-License-Identifier: CC0-1.0
pragma solidity ^0.8.37;

// Each path below emits an event that no other code refers to, so the event
// reaches the contract only through that path.

type Amount is uint256;

event Constructed(uint256 seed);
event ArgumentEvaluated(uint256 value);
event ListedArgument(uint256 value);
event SeededWith(uint256 seed);
event Initialized(uint256 value);
event RootF();
event LeftF();
event RightF();
event StaticG();
event SuperK();
event ValueH(uint256 v);
event ModifierNoted(uint256 v);
event Relayed(uint256 v);
event FreeStep(uint256 v);
event Spent(uint256 amount);
event Over(uint256 v);
event Over(bool flag);

interface IScopes {
    event Made(address indexed by);
    event Deployed(address indexed by, uint256 seed);
    event Tagged(uint256 value);
    event Twice(uint256 value);
    event Twice(bytes32 hash);
}

function freeStep(uint256 v) {
    emit FreeStep(v + 100);
}

function spend(Amount a) {
    emit Spent(Amount.unwrap(a));
}

using {spend} for Amount global;

library Notes {
    event Noted(uint256 indexed v);
    event Direct(uint256 indexed v);

    modifier noted(uint256 v) {
        emit ModifierNoted(v);
        _;
    }

    function own(uint256 v) internal {
        emit Noted(v);
    }

    function relayed(uint256 v) internal {
        emit Relayed(v);
    }

    function tagged(uint256 v) internal noted(v) returns (uint256) {
        emit IScopes.Tagged(v);
        return v + 1;
    }
}

library Relay {
    function relay(uint256 v) internal {
        Notes.relayed(v + 1);
    }
}

abstract contract Root {
    modifier made() {
        emit IScopes.Made(address(this));
        _;
    }

    constructor(uint256 s) made {
        emit Constructed(s);
    }

    // Overridden below: reached only through the creation expressions.
    function arg() internal virtual returns (uint256) {
        emit ArgumentEvaluated(9);
        return 9;
    }

    function init() internal virtual returns (uint256) {
        emit Initialized(7);
        return 7;
    }

    // Overridden below: reached only through super and static calls.
    function f() public virtual {
        emit RootF();
    }

    function g() internal virtual {
        emit StaticG();
    }

    function k() internal virtual {
        emit SuperK();
    }

    function h(uint256 v) internal virtual {
        emit ValueH(v);
    }
}

abstract contract Seeded {
    constructor(uint256 s) {
        emit SeededWith(s);
    }

    // Overridden below: reached only through the inheritance list's argument.
    function listed() internal virtual returns (uint256) {
        emit ListedArgument(3);
        return 3;
    }
}

abstract contract Left is Root {
    function f() public virtual override {
        emit LeftF();
        super.f();
    }

    modifier viaStatic() {
        Root.g();
        _;
    }
}

abstract contract Right is Root {
    function f() public virtual override {
        emit RightF();
        super.f();
    }

    modifier viaSuper() {
        super.k();
        _;
    }
}

contract EventScopes is Left, Right, Seeded(Seeded.listed()) {
    uint256 public seeded = Root.init();

    constructor() Root(Root.arg()) {
        emit IScopes.Deployed(msg.sender, seeded);
    }

    function arg() internal pure override returns (uint256) {
        return 0;
    }

    function init() internal pure override returns (uint256) {
        return 0;
    }

    function listed() internal pure override returns (uint256) {
        return 0;
    }

    function f() public override(Left, Right) {
        super.f();
    }

    function g() internal pure override {}

    function k() internal pure override {}

    function h(uint256) internal pure override {}

    function statics() external viaStatic viaSuper {
        g();
        k();
    }

    function pointer(uint256 v) external {
        function (uint256) internal p = Root.h;
        p(v);
        h(v);
    }

    function libraries(uint256 v) external returns (uint256) {
        Notes.own(v);
        Relay.relay(v);
        emit Notes.Direct(v + 2);
        return Notes.tagged(v);
    }

    function free(uint256 v) external {
        freeStep(v);
        Amount.wrap(v).spend();
    }

    function overloads() external {
        emit Over(uint256(5));
        emit Over(true);
        emit IScopes.Twice(6);
        emit IScopes.Twice(bytes32(uint256(7)));
    }
}
