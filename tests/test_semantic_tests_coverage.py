#!/usr/bin/env python3

import json
from pathlib import Path
import sys
import tempfile
import textwrap
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import semantic_tests_coverage as coverage  # noqa: E402

PROFILE = {"settings": {"evmVersion": "osaka", "debug": {"revertStrings": "default"}}}


class ReadTestTests(unittest.TestCase):
    def read(self, text: str) -> coverage.SemanticTest:
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            path = root / "dir" / "t.sol"
            path.parent.mkdir()
            path.write_text(textwrap.dedent(text), encoding="utf-8")
            return coverage.read_test(root, path)

    def test_splits_sources_and_reads_settings(self) -> None:
        test = self.read("""\
            ==== Source: a.sol ====
            contract A {}
            ==== Source: b.sol ====
            import "a.sol";
            // ====
            // EVMVersion: >=cancun
            // compileViaYul: true
            // ----
            // f() -> 1
            """)
        self.assertEqual(test.name, "dir/t.sol")
        self.assertEqual(list(test.sources), ["a.sol", "b.sol"])
        self.assertEqual(test.sources["a.sol"], "contract A {}\n")
        self.assertEqual(test.sources["b.sol"], 'import "a.sol";\n')
        self.assertEqual(test.settings, {"EVMVersion": ">=cancun", "compileViaYul": "true"})
        self.assertEqual(test.main_source, "b.sol")
        self.assertIsNone(coverage.skip_reason(test, PROFILE))

    def test_main_source_is_the_last_source_marker_or_the_test(self) -> None:
        self.assertEqual(self.read("contract C {}\n// ----\n").main_source, "dir/t.sol")
        # An external source is never the main one (solc's TestCaseReader).
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "e.sol").write_text("contract E {}\n", encoding="utf-8")
            (root / "t.sol").write_text("==== Source: a.sol ====\ncontract A {}\n"
                                        "==== ExternalSource: e.sol ====\n// ----\n",
                                        encoding="utf-8")
            self.assertEqual(coverage.read_test(root, root / "t.sol").main_source, "a.sol")

    def test_skips_by_own_settings(self) -> None:
        def reason(settings: str) -> str | None:
            return coverage.skip_reason(
                self.read(f"contract C {{}}\n// ====\n{settings}// ----\n"), PROFILE)

        self.assertIn("legacy", reason("// compileViaYul: false\n"))
        self.assertIn("EVMVersion: <osaka", reason("// EVMVersion: <osaka\n"))
        self.assertIsNone(reason("// EVMVersion: >=osaka\n"))
        self.assertIn("revertStrings: debug", reason("// revertStrings: debug\n"))

    def test_syntax_suites_skip_only_expected_errors(self) -> None:
        def reason(text: str, suite: str = "syntaxTests") -> str | None:
            return coverage.skip_reason(self.read(text), PROFILE, suite)

        warnings = """\
            contract C { function f() public { uint x; } }
            // ====
            // SMTEngine: all
            // optimize-yul: false
            // ----
            // Warning 2072: (37-43): Unused local variable.
            // Info 1391: CHC: 1 verification condition(s) proved safe!
            """
        self.assertEqual(self.read(warnings).settings,
                         {"SMTEngine": "all", "optimize-yul": "false"})
        self.assertIsNone(reason(warnings))
        self.assertIsNone(reason(warnings, "smtCheckerTests"))
        self.assertIsNone(reason("contract C {}\n"))
        self.assertEqual(reason("""\
            contract C { uint x = "a"; }
            // ----
            // Warning 1234: (0-1): W.
            // TypeError 7407: (26-29): Type literal_string "a" is not convertible.
            """), "expected compile error (TypeError)")
        self.assertEqual(reason("contract C {\n// ----\n// ParserError 2314: (13-13): Expected.\n"),
                         "expected compile error (ParserError)")
        self.assertEqual(reason("contract C {}\n// ----\n// UnimplementedFeatureError: Not yet.\n",
                                "smtCheckerTests"),
                         "expected compile error (UnimplementedFeatureError)")
        # Below a second delimiter a runner keeps its own expectations.
        self.assertIsNone(reason("contract C {}\n// ----\n// Warning 1: W.\n// ----\n// TypeError\n"))
        # compileViaYul picks the pipeline solc's syntax runner checks, and
        # semanticTests' expectations are calls, never diagnostics.
        self.assertIsNone(reason("contract C {}\n// ====\n// compileViaYul: false\n// ----\n"))
        self.assertIsNone(reason("contract C {}\n// ----\n// TypeError() -> 1\n", "semanticTests"))
        self.assertIn("EVMVersion: <osaka",
                      reason("contract C {}\n// ====\n// EVMVersion: <osaka\n// ----\n"))

    def test_reads_sources_that_are_not_utf8(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "t.sol"
            path.write_bytes(b'contract C { string s = "\xc0"; }\n// ----\n// SyntaxError 8452: (1-2): X.\n')
            test = coverage.read_test(Path(temporary), path)
        self.assertEqual(coverage.skip_reason(test, PROFILE, "syntaxTests"),
                         "expected compile error (SyntaxError)")


def contract(name: str, kind: str = "contract", abstract: bool = False) -> dict:
    return {"nodeType": "ContractDefinition", "name": name, "contractKind": kind,
            "abstract": abstract}


class TargetTests(unittest.TestCase):
    ARTIFACT = {"output": {"sources": {
        "a.sol": {"ast": {"nodes": [contract("A"), contract("B", abstract=True),
                                    {"nodeType": "FunctionDefinition"}]}},
        "b.sol": {"ast": {"nodes": [contract("H"), contract("I", "interface"),
                                    contract("L", "library")]}},
        "c.sol": {"ast": {"nodes": [{"nodeType": "FunctionDefinition"}]}}}}}

    def semantic_test(self, main: str) -> coverage.SemanticTest:
        return coverage.SemanticTest("t.sol", {}, {}, [], main)

    def test_semantic_tests_judge_the_contract_isoltest_deploys(self) -> None:
        # The last contract definition of the main source, of any kind.
        for main, expected in (("a.sol", "B"), ("b.sol", "L"), ("c.sol", None)):
            with self.subTest(main=main):
                self.assertEqual(coverage.isoltest_target(self.semantic_test(main), self.ARTIFACT),
                                 (main, expected))
                self.assertEqual(coverage.targets(self.semantic_test(main), self.ARTIFACT,
                                                  "semanticTests"), [(main, expected)])

    def test_other_suites_judge_every_concrete_contract(self) -> None:
        self.assertEqual(coverage.targets(self.semantic_test("c.sol"), self.ARTIFACT, "syntaxTests"),
                         [("a.sol", "A"), ("b.sol", "H")])
        no_contract = {"output": {"sources": {
            "a.sol": {"ast": {"nodes": [contract("L", "library")]}},
            "c.sol": {"ast": {"nodes": []}}}}}
        self.assertEqual(coverage.targets(self.semantic_test("c.sol"), no_contract, "smtCheckerTests"),
                         [("a.sol", None), ("c.sol", None)])


class ManifestTests(unittest.TestCase):
    def test_primary_snapshot_requires_the_pinned_corpus_revision(self) -> None:
        # This repository is a Git checkout at a revision other than the solc pin.
        with self.assertRaisesRegex(SystemExit, "test corpus revision .* differs from pin"):
            coverage.main([str(ROOT), "--solc", "unused-solc"])

    def test_names_holding_a_separator_skip_the_test_not_the_batch(self) -> None:
        self.assertIsNone(coverage.manifest_skip_reason("t.sol", [("a.sol", "A"), ("b.sol", None)]))
        for name, unit_targets in (("t\t.sol", [("a.sol", "A")]),
                                   ("t.sol", [("a\tb.sol", "A")]),
                                   ("t.sol", [("a.sol", None), ("b\n.sol", "B")])):
            with self.subTest(name=name, unit_targets=unit_targets):
                self.assertIsNotNone(coverage.manifest_skip_reason(name, unit_targets))

    def test_main_runs_the_batch_without_a_test_whose_source_name_holds_a_tab(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            tests = root / coverage.TESTS_DIR
            tests.mkdir(parents=True)
            (tests / "good.sol").write_text("contract C {}\n")
            (tests / "tab.sol").write_text("==== Source: a\tb.sol ====\ncontract C {}\n")
            artifact = {"output": {"sources": {}}}
            seen: list[str] = []

            def run_hol(holbuild: str, work: Path, units: list, *,
                        family: coverage.exporter.ProfileFamily) -> dict:
                seen.extend(name for name, _, _ in units)
                return {name: {"status": coverage.ADMITTED} for name, _, _ in units}

            with patch.object(coverage.exporter, "compiler_identity"), \
                 patch.object(coverage, "compile_test", return_value=artifact), \
                 patch.object(coverage, "targets",
                              side_effect=lambda test, _a, _s: [(test.main_source, "C")]), \
                 patch.object(coverage, "run_hol", side_effect=run_hol), \
                 patch("sys.stderr"):
                coverage.main([str(root), "--solc", "solc", "-j", "1",
                               "--output", str(root / "report")])
            results = {t["test"]: t for t in
                       json.loads((root / "report.json").read_text())["tests"]}
        self.assertEqual(seen, ["good.sol"])
        self.assertEqual(results["good.sol"]["category"], coverage.ADMITTED)
        self.assertEqual(results["tab.sol"]["category"], coverage.SKIPPED)
        self.assertIn("tab or newline", results["tab.sol"]["reason"])


class CompileTests(unittest.TestCase):
    def test_compilation_retains_artifact_contract_for_preparation(self) -> None:
        metadata = {"storageLayout": {"storage": [{"astId": 3, "slot": "0"}]},
                    "evm": {"deployedBytecode": {"object": "00"}}}
        output = {"sources": {"t.sol": {"ast": {"nodeType": "SourceUnit", "id": 1, "nodes": []}}},
                  "contracts": {"t.sol": {"C": metadata}}}
        artifact = {"format": "solidity-hol-solc-artifact-v1", "compiler": {"pin": "pinned"},
                    "profile": PROFILE, "input": {"settings": PROFILE["settings"]},
                    "output": output}
        with patch.object(coverage.exporter, "build_artifact_from_sources",
                          return_value=artifact):
            result = coverage.compile_test(Path("solc"), coverage.SemanticTest("t.sol", {}, {}),
                                           Path("profile"))
        self.assertEqual(result, artifact)


class FeatureTests(unittest.TestCase):
    def test_reasons_drop_node_ids(self) -> None:
        self.assertEqual(coverage.reason("IndexRangeAccess 12: unsupported expression IndexRangeAccess"),
                         "IndexRangeAccess: unsupported expression IndexRangeAccess")
        self.assertEqual(coverage.reason("InlineAssembly 5: YulFunctionCall 7: call to balance"),
                         "InlineAssembly: YulFunctionCall: call to balance")
        self.assertEqual(coverage.reason("42: unsupported member access"), "unsupported member access")

    def test_lines_are_labelled_by_the_first_matching_pattern(self) -> None:
        self.assertEqual(coverage.feature("TryStatement 3: typed catch clauses are not supported"), "try/catch")
        self.assertEqual(coverage.feature("FunctionDefinition 9: unsupported source unit member "
                                          "FunctionDefinition"), "free functions")

    def test_an_unlabelled_line_is_its_own_feature(self) -> None:
        self.assertEqual(coverage.feature("42: unsupported member access"), "unsupported member access")


class ReportTests(unittest.TestCase):
    def test_classification_keeps_every_blocker(self) -> None:
        result = coverage.classify("t.sol", {"status": "import-rejected", "blockers": [
            "IndexRangeAccess 4: unsupported expression IndexRangeAccess",
            "7: unsupported member access"]})
        self.assertEqual(result.category, coverage.IMPORT_REJECTED)
        self.assertEqual(result.features(), {"array slices", "unsupported member access"})

    def test_unknown_statuses_are_errors(self) -> None:
        with self.assertRaises(ValueError):
            coverage.classify("t.sol", {"status": "skipped"})

    def test_ranking_counts_only_blockers(self) -> None:
        def rejected(name: str, blockers: list[str]) -> coverage.Classification:
            return coverage.classify(name, {"status": "elaboration-rejected", "blockers": blockers})

        slice_ = "IndexRangeAccess 4: unsupported expression IndexRangeAccess"
        report = coverage.Report("pin", "profile", [
            rejected("a.sol", [slice_]),
            rejected("b.sol", [slice_, "InlineAssembly 20: YulFunctionCall: call to balance"]),
        ])
        ranking = {f["feature"]: f for f in report.feature_ranking()}
        self.assertEqual(ranking["array slices"], {"feature": "array slices", "tests": 2, "only_blocker": 1})
        self.assertEqual(ranking["inline assembly"]["only_blocker"], 0)
        self.assertEqual(report.greedy_order(5), [("array slices", 1), ("inline assembly", 2)])

    def test_function_reasons_count_each_reason_once_per_function(self) -> None:
        admitted = coverage.classify("t.sol", {
            "status": "partially-admitted", "functions": 3,
            "unsupported": ["IndexRangeAccess 4: unsupported expression IndexRangeAccess\n"
                            "8: unsupported member access\n9: unsupported member access",
                            "calls an unsupported function"]})
        report = coverage.Report("pin", "profile", [admitted])
        self.assertEqual(report.function_reasons(), {
            "IndexRangeAccess: unsupported expression IndexRangeAccess": 1,
            "unsupported member access": 1, "calls an unsupported function": 1})
        self.assertIn("| unsupported member access | 1 |", report.markdown())

    def test_other_suites_report_valid_programs_and_never_default_to_the_snapshot(self) -> None:
        results = [coverage.Classification("a.sol", coverage.ADMITTED),
                   coverage.Classification("b.sol", coverage.SKIPPED, "expected compile error (TypeError)"),
                   coverage.Classification("c.sol", coverage.COMPILE_FAILURE, "stack too deep")]
        markdown = coverage.Report("pin", "profile", results, "syntaxTests").markdown()
        self.assertIn("# Coverage of solc's syntaxTests", markdown)
        self.assertIn("`test/libsolidity/syntaxTests`", markdown)
        self.assertIn("Of the 1 valid tests, 1 are admitted", markdown)
        self.assertEqual(coverage.Report("pin", "profile", results, "smtCheckerTests").json()["suite"],
                         "smtCheckerTests")
        with patch("sys.stderr"), self.assertRaises(SystemExit):
            coverage.parse_args(["sol", "--solc", "solc", "--suite", "syntaxTests"])
        self.assertEqual(coverage.parse_args(["sol", "--solc", "solc"]).output,
                         coverage.ROOT / "docs" / "semantic-tests-coverage")

    def test_creation_blockers_are_not_functions(self) -> None:
        partial = coverage.classify("t.sol", {
            "status": "partially-admitted", "functions": 1, "unsupported": [],
            "creation": ["51: not a storage location", "60: unsupported expression"]})
        report = coverage.Report("pin", "profile", [partial])
        self.assertEqual(report.json()["functions"], {"total": 1, "unsupported": 0})
        self.assertEqual(report.function_reasons(), {})
        self.assertEqual(report.json()["tests"][0]["creation"],
                         ["51: not a storage location", "60: unsupported expression"])
        self.assertIn("1 are supported and 0 unsupported", report.markdown())
        self.assertIn("- `t.sol`\n  - creation: 51: not a storage location", report.markdown())


if __name__ == "__main__":
    unittest.main()
