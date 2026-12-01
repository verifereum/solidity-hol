// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;

// Unsupported functions invoking modifiers, still elaborated for their
// reasons: one with an unsupported body, one invoking a modifier whose body
// is unsupported, and an override whose super call runs an unsupported base
// implementation. Each names its own reason, never a missing modifier.
abstract contract FailedModifierBase {
    uint256 internal log;

    modifier mark() { log = log * 10 + 1; _; }
    modifier baseOnly() { log = log * 10 + 3; _; }
    modifier fixedBody() { ufixed128x18 z = 1.5; z = z + z; _; }

    function doubled(ufixed128x18 a) internal mark returns (ufixed128x18) { return a + a; }
    function failedModifier() internal fixedBody { log = log * 10 + 2; }
    function base() internal virtual baseOnly returns (uint256) {
        doubled(1.5);
        return 1;
    }
}

contract FailedModifierInvoker is FailedModifierBase {
    function base() internal override mark returns (uint256) { return super.base(); }
    function supported() public mark returns (uint256) { return log; }
}
