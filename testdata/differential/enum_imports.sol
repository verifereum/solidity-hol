// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;

import {Level as Tier, Holder as H, Modes as Lib, topLevel} from "./enum_imports_defs.sol";
import "./enum_imports_defs.sol" as M;
import * as S from "./enum_imports_defs.sol";
import "./enum_imports_module.sol" as Outer;

abstract contract EnumImportsBase {
    enum Grade { P, Q, R, T }
}

// Enum members and type(E).min/max of enums declared in another file, named
// through an import alias, a module alias, a star import, a nested module
// alias, a contract or library qualifier, or inherited from a base.
contract EnumImports is EnumImportsBase {
    Tier constant DEFAULT = M.Level.Mid;
    Tier immutable top = type(Tier).max;

    modifier notLow(Tier t) {
        require(t != Tier.Low);
        _;
    }

    constructor() notLow(M.Level.High) {}

    function aliased() external pure returns (uint8, uint8, uint8) {
        return (uint8(Tier.Mid), uint8(type(Tier).min), uint8(type(Tier).max));
    }

    function module() external pure returns (uint8, uint8) {
        return (uint8(M.Level.High), uint8(type(M.Level).max));
    }

    function star() external pure returns (uint8, uint8) {
        return (uint8(S.Level.Mid), uint8(type(S.Level).min));
    }

    function nested() external pure returns (uint8, uint8) {
        return (uint8(Outer.Defs.Level.Mid), uint8(type(Outer.Defs.Level).max));
    }

    function qualified() external pure returns (uint8, uint8, uint8) {
        return (uint8(H.Kind.Y), uint8(type(M.Holder.Kind).max), uint8(Lib.Mode.On));
    }

    function inherited() external pure returns (uint8, uint8, uint8) {
        return (uint8(Grade.T), uint8(EnumImportsBase.Grade.R), uint8(type(Grade).max));
    }

    function viaLibrary(Tier t) external pure returns (uint8) {
        return Lib.pick(t);
    }

    function viaFree() external pure returns (uint8) {
        return uint8(topLevel());
    }

    function stored() external view returns (uint8, uint8) {
        return (uint8(DEFAULT), uint8(top));
    }

    function same(Tier t) external pure returns (bool) {
        return t == M.Level.Mid && S.Level.Mid == Outer.Defs.Level.Mid;
    }

    function guarded(Tier t) external pure notLow(t) returns (uint8) {
        return uint8(t);
    }
}
