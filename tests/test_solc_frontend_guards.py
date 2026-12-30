import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

from export_solc_artifacts import (
    OUTPUT_SELECTION,
    ProfileFamily,
    CompilationError,
    build_artifact,
    compile_standard_json,
    compiler_identity,
    read_json,
)


@unittest.skipUnless(os.environ.get("SOLC"), "set SOLC to the pinned solc")
class SolcFrontendGuards(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.solc = Path(os.environ["SOLC"])
        profile = os.environ.get("SOLC_PROFILE")
        family = ProfileFamily.select(Path(profile) if profile else None)
        cls.profiles = (family.unoptimized, family.optimized)
        cls.version = read_json(family.unoptimized)["compilerVersion"]
        compiler_identity(cls.solc, cls.version, family.pin)

    def compile(self, source: str, profile: Path, *,
                selection: dict[str, dict[str, list[str]]] = OUTPUT_SELECTION):
        return compile_standard_json(self.solc, {
            "language": "Solidity",
            "sources": {"C.sol": {"content": source}},
            "settings": {**read_json(profile)["settings"], "outputSelection": selection},
        })

    def assert_rejected(self, source, *codes):
        for profile in self.profiles:
            with self.subTest(profile=profile.name):
                with self.assertRaises(CompilationError) as rejected:
                    self.compile(source, profile)
                self.assertEqual([e["errorCode"] for e in rejected.exception.errors], list(codes))

    def test_builtin_values_and_deprecated_globals(self):
        for body, codes in (
            ("function(bytes memory) internal pure returns (bytes32) f = keccak256;", ("9574",)),
            ("b ? keccak256 : keccak256;", ("9717", "3703")),
            ("msg == msg;", ("2271",)),
            ("now;", ("7359",)),
            ("(sha3)(bytes(''));", ("3557",)),
            ("suicide(payable(msg.sender));", ("8050",)),
        ):
            with self.subTest(body=body):
                self.assert_rejected(f"contract C {{ function f(bool b) external {{ {body} }} }}",
                                     *codes)

    def test_artifact_export_requires_all_imported_sources(self):
        source = ROOT / "testdata/frontend/link_names.sol"
        dependency = source.with_name("link_names_other.sol")
        with self.assertRaisesRegex(CompilationError, dependency.name):
            build_artifact(self.solc, [source], self.profiles[0])
        artifact = build_artifact(self.solc, [source, dependency], self.profiles[0])
        self.assertEqual(set(artifact["output"]["sources"]), set(artifact["input"]["sources"]))

    def test_chained_creation_options(self):
        for expression in ("new D{value: 1}{salt: bytes32(0)}",
                           "(new D{value: 1}){salt: bytes32(0)}"):
            with self.subTest(expression=expression):
                self.assert_rejected(
                    "contract D { constructor() payable {} } "
                    f"contract C {{ function f() external {{ {expression}; }} }}",
                    "1645",
                )

    def test_nonmobile_conditional_arms(self):
        declarations = """
            library L { function read(uint x) internal pure returns (uint) { return x; } }
            contract C {
                using L for uint;
                function target() external payable {}
        """
        for expression in (
            "b ? this.target{value: 1} : this.target{value: 2}",
            "b ? x.read : y.read",
            "b ? (this.target{value: 1}, x) : (this.target{value: 2}, y)",
            "b ? (x.read, x) : (y.read, y)",
        ):
            with self.subTest(expression=expression):
                self.assert_rejected(
                    declarations + f"function f(bool b, uint x, uint y) external {{ {expression}; }} }}",
                    "9717", "3703",
                )

    def test_inline_assembly_reference_resolution(self):
        source = """
            contract C {
                uint stateValue;
                uint constant LIMIT = 9;
                function f(bytes calldata data, function() external target)
                    external view returns (uint result)
                {
                    assembly {
                        function limit() -> v { v := LIMIT }
                        result := add(limit(), LIMIT)
                        result := add(result, add(stateValue.slot, stateValue.offset))
                        result := add(result, add(data.offset, data.length))
                        result := add(result, add(target.address, target.selector))
                    }
                }
            }
        """
        for profile in self.profiles:
            with self.subTest(profile=profile.name):
                output = self.compile(source, profile)
                contract, = output["sources"]["C.sol"]["ast"]["nodes"]
                state, constant, fn = contract["nodes"]
                data, target = fn["parameters"]["parameters"]
                result, = fn["returnParameters"]["parameters"]
                assembly, = fn["body"]["statements"]
                expected = {
                    "LIMIT": (constant["id"], None),
                    "result": (result["id"], None),
                    "stateValue.slot": (state["id"], "slot"),
                    "stateValue.offset": (state["id"], "offset"),
                    "data.offset": (data["id"], "offset"),
                    "data.length": (data["id"], "length"),
                    "target.address": (target["id"], "address"),
                    "target.selector": (target["id"], "selector"),
                }
                identifiers = {node["src"]: node["name"] for node in yul_identifiers(assembly["AST"])}
                names = []
                for ref in assembly["externalReferences"]:
                    name = identifiers[ref["src"]]
                    self.assertEqual((ref["declaration"], ref.get("suffix")), expected[name])
                    names.append(name)
                self.assertEqual(set(names), set(expected))
                self.assertEqual(names.count("LIMIT"), 2)
                self.assertEqual(names.count("result"), 7)

    def test_inline_assembly_rejects_unknown_suffix_and_ambiguous_name(self):
        self.assert_rejected("contract C { uint x; function f() external {"
                             "assembly { let v := x.unknown } } }", "8198")
        self.assert_rejected("contract C { function g() internal {} function g(uint) internal {}"
                             "function f() external { assembly { let v := g } } }", "4718")

    def test_short_calldata_dispatch_predicate(self) -> None:
        source = (ROOT / "testdata/differential/profile-specific/solc09_declarations.sol").read_text()
        output = self.compile(source, self.profiles[0], selection={"*": {"Probe": ["ir"]}})
        predicate = "if gt(calldatasize(), 3) {"
        ir = output["contracts"]["C.sol"]["Probe"]["ir"]
        self.assertTrue(predicate in " ".join(ir.split()), f"expected {predicate}")


def yul_identifiers(node):
    if isinstance(node, dict):
        if node.get("nodeType") == "YulIdentifier":
            yield node
        for child in node.values():
            yield from yul_identifiers(child)
    elif isinstance(node, list):
        for child in node:
            yield from yul_identifiers(child)
