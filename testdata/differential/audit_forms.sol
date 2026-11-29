// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.37;

interface Target {
    function g(uint256 x) external returns (uint256);
}

library PubMath {
    function twice(uint256 x) public pure returns (uint256) {
        return x * 2;
    }
}

library Counter {
    function inc(uint256 x) internal pure returns (uint256) {
        return x + 1;
    }
}

contract Made {
    uint256 public n;

    constructor(uint256 m) payable {
        n = m + msg.value;
    }
}

abstract contract FormsBase {
    uint256 public baseValue = 7;

    function g() internal pure virtual returns (uint256) {
        return 10;
    }
}

contract AuditForms is FormsBase, Target {
    error Bad(uint256 code);

    struct Hook {
        function (uint256) external returns (uint256) f;
    }

    function (uint256) external returns (uint256) stored;
    Hook hook;

    function g() internal pure override returns (uint256) {
        return 20;
    }

    function g(uint256 x) external pure returns (uint256) {
        return x * 2;
    }

    function maxValue() external pure returns (uint256) {
        return (type(uint8)).max;
    }

    function selector() external pure returns (bytes4) {
        return (Target).g.selector;
    }

    function libraryCall(uint256 x) external pure returns (uint256) {
        return (Counter).inc(x);
    }

    function externalLibraryCall(uint256 x) external pure returns (uint256) {
        return (PubMath).twice(x);
    }

    function send(address payable a, bytes calldata data) external payable returns (bool) {
        (bool ok, ) = (a.call){value: msg.value}(data);
        return ok;
    }

    function bases() external view returns (uint256, uint256, uint256) {
        return ((FormsBase).g(), (super).g(), (FormsBase).baseValue);
    }

    function check(bool ok) external pure returns (uint256) {
        require(ok, (Bad(3)));
        return 1;
    }

    function make(uint256 m) external payable returns (uint256) {
        Made made = (new Made){value: msg.value}(m);
        return made.n();
    }

    function tryMake(uint256 m) external returns (uint256) {
        try (new Made)(m) returns (Made made) {
            return made.n();
        } catch {
            return 0;
        }
    }

    function encodeLocal(uint256 x) external view returns (bytes memory) {
        function (uint256) external returns (uint256) f = this.g;
        return abi.encodeCall(f, (x));
    }

    function encodeStored(uint256 x) external view returns (bytes memory) {
        return abi.encodeCall(stored, x);
    }

    function encodeField(uint256 x) external view returns (bytes memory) {
        return abi.encodeCall(hook.f, (x));
    }
}
