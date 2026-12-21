// SPDX-License-Identifier: MIT
pragma solidity ^0.8.37;
// Generated ABI witnesses.
interface Receiver { function consume(uint256 a, uint256 b) external pure returns (uint256); }
contract AbiWitnesses {
    uint256 trace;
    bytes saved;
    string storedSignature;
    function mark(uint256 code, uint256 v) internal returns (uint256) { trace = trace % 1000003 * 10 + code; return v; }
    function receiver() internal returns (Receiver) { mark(1, 0); return Receiver(address(this)); }
    function chooseSelector() internal returns (bytes4) { mark(1, 0); return Receiver.consume.selector; }
    function chooseSignature() internal returns (string memory) { mark(1, 0); return "consume(uint256,uint256)"; }
    function changeSignature() internal returns (uint256) { storedSignature = "b()"; return mark(2, 7); }
    function bytesReceiver() internal returns (bytes storage) { mark(1, 0); return saved; }
    function change() internal returns (uint256) { saved[0] = 0x09; return mark(2, 3); }
    function encoded() internal returns (bytes memory) { mark(1, 0); return abi.encode(uint256(7), uint256(9)); }
    function consume(uint256 a, uint256 b) external pure returns (uint256) { return 10 * a + b; }
    function plain_order() external returns (uint256, uint256) {
        bytes memory r = abi.encode(mark(1, 7), mark(2, 9));
        (uint256 a, uint256 b) = abi.decode(r, (uint256, uint256));
        return (trace, 10 * a + b);
    }
    function packed_order() external returns (uint256, uint256) {
        bytes memory r = abi.encodePacked(uint8(mark(1, 7)), uint8(mark(2, 9)));
        return (trace, 10 * uint8(r[0]) + uint8(r[1]));
    }
    function selector_order() external returns (uint256, uint256) {
        bytes memory r = abi.encodeWithSelector(chooseSelector(), mark(2, 7), mark(3, 9));
        return (trace, r.length);
    }
    function signature_order() external returns (uint256, uint256) {
        bytes memory r = abi.encodeWithSignature(chooseSignature(), mark(2, 7), mark(3, 9));
        return (trace, r.length);
    }
    function signature_live_reference() external returns (uint256, uint256) {
        storedSignature = "a()";
        bytes memory r = abi.encodeWithSignature(storedSignature, changeSignature());
        return (trace, uint32(bytes4(r)));
    }
    function encode_call_receiver() external returns (uint256, uint256) {
        bytes memory r = abi.encodeCall(receiver().consume, (mark(2, 7), mark(3, 9)));
        return (trace, r.length);
    }
    function selector_receiver() external returns (uint256, uint256) {
        bytes4 r = receiver().consume.selector;
        return (trace, uint32(r));
    }
    function live_abi_reference() external returns (uint256, uint256) {
        saved = hex'07';
        bytes memory r = abi.encode(bytesReceiver(), change());
        (bytes memory value, uint256 k) = abi.decode(r, (bytes, uint256));
        return (trace, 10 * uint8(value[0]) + k);
    }
    function decode_calldata(bytes calldata data) external returns (uint256, uint256) {
        (uint256 a, uint256 b) = abi.decode(data, (uint256, uint256));
        return (trace, 10 * a + b);
    }
    function decode_receiver() external returns (uint256, uint256) {
        (uint256 a, uint256 b) = abi.decode(encoded(), (uint256, uint256));
        return (trace, 10 * a + b);
    }
    function string_concat() external returns (uint256, uint256) {
        string memory r = string.concat(chooseSignature(), string(abi.encodePacked(uint8(mark(2, 7)))));
        return (trace, bytes(r).length);
    }
}
