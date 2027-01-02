"""Regression examples from upstream isoltest's expectation language."""

from pathlib import Path
import contextlib
import io
import json
import tempfile
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import run_semantic_expectations as runner
import semantic_tests_coverage as census


def compile_fixture(_solc: Path, _root: Path, name: str, dest: Path, **_kwargs: Path):
    path = dest / "retained.json"
    path.write_text("new")
    artifact = dict(output=dict(contracts={"test.sol": {"C": {
        "evm": {"methodIdentifiers": {"f()": "12345678"}},
    }}}))
    return dict(test=name, artifact=str(path), source="test.sol", contract="C"), artifact


class ExpectationTests(unittest.TestCase):
    def test_opt_in_reports_do_not_replace_primary_or_input_reports(self) -> None:
        root = Path(__file__).resolve().parents[1]
        profile = root / "profiles/ce47f2c8e97779e7df8b844648d3c14f6e4af292/unoptimized.json"
        base = ["source", "--solc", "solc", "--profile", str(profile)]
        with tempfile.TemporaryDirectory() as temporary, contextlib.redirect_stderr(io.StringIO()):
            work = Path(temporary)
            coverage_path = work / "input-census.json"
            alias = work / "alias"
            alias.symlink_to(root / "docs", target_is_directory=True)
            replay_args = [*base, "--coverage", str(coverage_path), "--work-dir", temporary]
            for output in (alias / "semantic-expectations", alias / "semantic-tests-coverage"):
                with self.subTest(output=output):
                    with self.assertRaises(SystemExit):
                        census.parse_args([*base, "--output", str(output)])
                    with self.assertRaises(SystemExit):
                        runner.parse_args([*replay_args, "--output", str(output)])
            with self.assertRaises(SystemExit):
                runner.parse_args([*replay_args, "--output", str(coverage_path)])
            cross_suffix = work / "cross-suffix"
            cross_suffix.with_suffix(".md").symlink_to(root / "docs" / "semantic-tests-coverage.json")
            with self.assertRaises(SystemExit):
                census.parse_args([*base, "--output", str(cross_suffix)])
            with self.assertRaises(SystemExit):
                runner.parse_args([*replay_args, "--output", str(cross_suffix)])

    def test_replay_requires_the_semantic_census(self) -> None:
        family = runner.exporter.ProfileFamily.select()
        with tempfile.TemporaryDirectory() as temporary:
            coverage_path = Path(temporary) / "coverage.json"
            coverage_path.write_text(json.dumps(dict(
                solidity_pin=family.pin, profile=family.report_id, suite="syntaxTests", tests=[],
            )))
            with patch.object(runner.exporter, "compiler_identity"), \
                 patch.object(type(family), "check_corpus_revision"):
                with self.assertRaisesRegex(SystemExit, "semanticTests"):
                    runner.admitted_tests(Path("upstream"), Path("solc"), coverage_path)

    def test_existing_replay_is_not_compiled_into_on_rejection(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            work = Path(temporary)
            (work / "manifest.json").write_text("{}")
            retained = work / "retained.json"
            retained.write_text("original")
            upstream = work / "upstream"
            source = upstream / census.TESTS_DIR / "test.sol"
            source.parent.mkdir(parents=True)
            source.touch()
            command = [str(upstream), "--solc", "solc", "--work-dir", temporary]

            with patch.object(runner, "admitted_tests", return_value=["test.sol"]), \
                 patch.object(runner, "compile_admitted", side_effect=compile_fixture):
                for flags in ([], ["--resume"]):
                    with self.subTest(flags=flags), self.assertRaises(SystemExit):
                        runner.main([*command, *flags])
                    self.assertEqual(retained.read_text(), "original")

    def test_implicit_deploy_counts_are_independent(self) -> None:
        with tempfile.TemporaryDirectory() as temporary, contextlib.redirect_stdout(io.StringIO()):
            work = Path(temporary)
            source = work / census.TESTS_DIR / "test.sol"
            source.parent.mkdir(parents=True)
            source.write_text("// ----\n// f() ->\n")
            returned = dict(returned="0x")
            executed = dict(test=source.name, status="executed", actual=returned,
                            logs=[], expected_logs=[], bytecode=returned, bytecode_logs=[])
            with patch.object(runner, "admitted_tests", return_value=[source.name]), \
                 patch.object(runner, "compile_admitted", side_effect=compile_fixture), \
                 patch.object(runner, "run_batches"):
                for source_status in ("executed", "not-runnable"):
                    with self.subTest(source_status=source_status):
                        replay = work / source_status
                        batch = replay / "batch-000"
                        batch.mkdir(parents=True)
                        rows = [dict(executed, index=-1, status=source_status), dict(executed, index=0),
                                dict(test=source.name, kind="complete")]
                        (batch / "results.jsonl").write_text("".join(
                            runner.PREFIX + json.dumps(row) + "\n" for row in rows))
                        output = replay / "report"
                        self.assertEqual(runner.main([
                            str(work), "--solc", "solc", "--work-dir", str(replay),
                            "--output", str(output), "--verify-bytecode",
                        ]), 0)
                        report = json.loads(output.with_suffix(".json").read_text())
                        self.assertEqual(report["bytecode_call_counts"], dict(agree=1))
                        self.assertEqual(
                            report["test_counts"], dict(agree=1) if source_status == "executed"
                            else {"not-runnable": 1})

    def test_bytecode_replay_reports_its_own_mismatch_and_unavailable_sequence(self) -> None:
        calls = runner.parse_expectations('// ----\n// f() ->\n// f() ->\n// f() ->', {"f()": "12345678"}).calls
        returned = {"returned": "0x"}
        valid = dict(status="executed", actual=returned, logs=[], expected_logs=[],
                     bytecode=returned, bytecode_logs=[])
        actual = {
            calls[0].index: valid,
            calls[1].index: {**valid, "bytecode_logs": [{"data": "0x"}]},
            calls[2].index: dict(status="executed", actual=returned, logs=[], expected_logs=[],
                                 bytecode_reason="EVM call left the model"),
            calls[3].index: valid,
        }
        results = runner.classify(calls, actual, verify_bytecode=True)
        self.assertEqual([r["status"] for r in results], ["agree"] * 3)
        self.assertEqual([r["bytecode_status"] for r in results],
                         ["disagree", "not-runnable", "not-runnable"])

    def test_evm_failed_deployment_blocks_later_bytecode_calls(self) -> None:
        for declaration, deploy_key in (("", -1), ("// constructor() ->\n", 0)):
            with self.subTest(declaration=declaration):
                calls = runner.parse_expectations('// ----\n' + declaration + '// f() ->', {"f()": "12345678"}).calls
                executed = {
                    call.index: dict(status="executed", actual={"returned": "0x"},
                                     logs=[], expected_logs=[], bytecode_logs=[],
                                     bytecode={"reverted" if call.index == deploy_key else "returned": "0x"})
                    for call in calls
                }
                results = runner.classify(calls, executed, verify_bytecode=True)
                self.assertEqual([r["bytecode_status"] for r in results], ["disagree", "not-runnable"])
                self.assertEqual([r["status"] for r in results], ["agree", "agree"])

    def test_dynamic_arguments_are_raw_bytes(self) -> None:
        calls = runner.parse_expectations('// ----\n// f(bytes): 0x20, 3, "abc" -> 3', {"f(bytes)": "12345678"}).calls
        self.assertEqual(calls[1].calldata, "0x12345678" + (32).to_bytes(32, "big").hex()
                         + (3).to_bytes(32, "big").hex() + b"abc".ljust(32, b"\0").hex())

    def test_panic_and_empty_revert_are_distinct(self) -> None:
        calls = runner.parse_expectations('// ----\n// f() -> FAILURE, hex"4e487b71", 0x32\n// f() -> FAILURE', {"f()": "12345678"}).calls
        self.assertEqual(calls[1].expected, {"reverted": "0x4e487b71" + (50).to_bytes(32, "big").hex()})
        self.assertEqual(calls[2].expected, {"reverted": "0x"})

    def test_constructor_and_following_calls_share_value_and_sender(self) -> None:
        calls = runner.parse_expectations('// ----\n// constructor(), 1 ether: 7 ->\n// account: 2 -> 0\n// f(), 3 wei ->', {"f()": "12345678"}).calls
        self.assertEqual(len(calls), 3)
        self.assertTrue(calls[0].deploy)
        self.assertEqual(calls[0].value, 10**18)
        self.assertEqual(calls[2].sender, str(runner.ACCOUNT + 8192))
        self.assertEqual(calls[2].value, 3)

    def test_libraries_precede_main_deployment_in_directive_order(self) -> None:
        block = runner.parse_expectations(
            '// ----\n// library: L1\n// library: "a.sol":L2\n// library: :L3\n'
            '// constructor() ->\n// f() -> 7',
            {"f()": "12345678"},
        )
        self.assertEqual([(library.source, library.name) for library in block.libraries],
                         [(None, "L1"), ("a.sol", "L2"), (None, "L3")])
        self.assertEqual(len(block.calls), 2)
        self.assertTrue(block.calls[0].deploy)
        self.assertEqual(block.calls[1].calldata, "0x12345678")

    def test_library_directives_reject_late_deployment_and_attached_observations(self) -> None:
        for lines in ('f() ->\n// library: L', 'library: L\n// gas ir: 10',
                      'library: L\n// ~ emit E()'):
            with self.subTest(lines=lines):
                block = runner.parse_expectations('// ----\n// ' + lines, {"f()": "12345678"})
                self.assertFalse(block.libraries)
                self.assertEqual(len(block.calls), 1)
                self.assertIsNone(block.calls[0].calldata)
                self.assertTrue(block.calls[0].reason)

    def test_invalid_library_directives_do_not_interrupt_other_tests(self) -> None:
        cases = {
            "missing.sol": "// library: Missing\n",
            "ambiguous.sol": "// library: L\n",
            "duplicate.sol": '// library: "a.sol":L\n// library: "a.sol":L\n',
            "valid.sol": '// library: "a.sol":L\n',
        }
        with tempfile.TemporaryDirectory() as temporary, contextlib.redirect_stdout(io.StringIO()):
            root = Path(temporary)
            sources = root / census.TESTS_DIR
            sources.mkdir(parents=True)
            for name, directives in cases.items():
                (sources / name).write_text("// ----\n" + directives + "// f() ->\n")

            def compile_test(_solc: Path, _root: Path, name: str, dest: Path, **_kwargs: Path):
                artifact = {"output": {
                    "contracts": {"test.sol": {"C": {"evm": {"methodIdentifiers": {"f()": "12345678"}}}}},
                    "sources": {source: {"ast": {"nodes": [{
                        "nodeType": "ContractDefinition", "contractKind": "library",
                        "name": "L", "id": index,
                    }]}} for index, source in enumerate(("a.sol", "b.sol"))},
                }}
                path = dest / (name + ".json")
                path.write_text(json.dumps(artifact))
                return dict(test=name, artifact=str(path), source="test.sol", contract="C"), artifact

            def execute(_holbuild, work, tests, **_kwargs):
                rows = []
                for test in tests:
                    name = test["test"]
                    if name == "valid.sol":
                        self.assertIn("a.sol", test["link_addresses"])
                        self.assertNotIn("preparation_error", test)
                        rows.extend(dict(test=name, index=call["index"], status="executed",
                                         actual={"returned": "0x"}, logs=[], expected_logs=[])
                                    for call in test["calls"])
                        rows.append(dict(test=name, kind="complete"))
                    else:
                        self.assertNotIn("link_addresses", test)
                        self.assertIn("library directive", test["preparation_error"])
                        rows.append(dict(test=name, kind="preparation", status="malformed-input",
                                         reason=test["preparation_error"]))
                batch = work / "batch-0000"
                batch.mkdir()
                (batch / "results.jsonl").write_text("".join(
                    runner.PREFIX + json.dumps(row) + "\n" for row in rows))

            output = root / "report"
            with patch.object(runner, "admitted_tests", return_value=list(cases)), \
                 patch.object(runner, "compile_admitted", side_effect=compile_test), \
                 patch.object(runner, "run_batches", side_effect=execute):
                self.assertEqual(runner.main([
                    str(root), "--solc", "solc", "--work-dir", str(root / "work"),
                    "--output", str(output),
                ]), 0)
            report = json.loads(output.with_suffix(".json").read_text())
            self.assertEqual(report["test_counts"], {"not-runnable": 3, "agree": 1})

    def test_multiline_expectations_and_quoted_commas(self) -> None:
        calls = runner.parse_expectations('// ----\n// f(): "a,b",\n// 3 ->\n// "a,b" #comment#\n// gas irOptimized: 25', {"f()": "12345678"}).calls
        self.assertEqual(calls[1].expected, {"returned": "0x" + b"a,b".ljust(32, b"\0").hex()})
        self.assertEqual(calls[1].observations[0]["reason"], "gas is not modeled")

    def test_aligned_continuations_do_not_create_transactions(self) -> None:
        methods = {"f1(bytes32)": "12345678"}
        for alignment in ("left", "right"):
            with self.subTest(alignment=alignment):
                token = f"{alignment}(0xFE)"
                single = runner.parse_expectations(f'// ----\n// f1(bytes32): {token} -> {token}', methods).calls
                wrapped = runner.parse_expectations(f'// ----\n// f1(bytes32):\n// {token}\n// ->\n// {token}', methods).calls
                self.assertEqual(len(wrapped), 2)
                self.assertEqual(wrapped[1].calldata, single[1].calldata)
                self.assertEqual(wrapped[1].expected, single[1].expected)

    def test_uncertain_line_boundaries_make_the_whole_block_unrunnable(self) -> None:
        for suffix in ('left(0xFE)', 'right(0xFE)', '1', 'unknown continuation'):
            with self.subTest(suffix=suffix):
                calls = runner.parse_expectations(f'// ----\n// f() -> 0\n// {suffix}\n// f() ->', {"f()": "12345678"}).calls
                self.assertEqual(len(calls), 1)
                self.assertIsNone(calls[0].calldata)
                self.assertTrue(calls[0].reason)

    def test_other_side_effects_are_observations_not_transactions(self) -> None:
        calls = runner.parse_expectations('// ----\n// f() ->\n// ~ 00001234\n// f() ->', {"f()": "12345678"}).calls
        self.assertEqual(len(calls), 2)
        self.assertTrue(all(c.calldata is None and c.reason == "unsupported side-effect observation" for c in calls))
        self.assertIn("~ 00001234", calls[0].text)

    def test_multiline_comments_cannot_create_calls(self) -> None:
        calls = runner.parse_expectations('// ----\n// f() -> # note\n// g() ->\n// h() -> #', {"f()": "12345678"}).calls
        self.assertEqual(len(calls), 2)
        self.assertEqual(calls[1].calldata, "0x12345678")
        self.assertEqual(calls[1].expected, {"returned": "0x"})
        self.assertIsNone(calls[1].reason)

    def test_adjacent_arrowless_calls_keep_their_own_selectors(self) -> None:
        calls = runner.parse_expectations('// ----\n// f() g()', {"f()": "12345678", "g()": "abcdef01"}).calls
        self.assertEqual([c.calldata for c in calls[1:]], ["0x12345678", "0xabcdef01"])
        self.assertTrue(all(c.expected == {"returned": "0x"} for c in calls))

    def test_signature_whitespace_is_canonical_before_dispatch(self) -> None:
        calls = runner.parse_expectations('// ----\n// constructor( ) ->\n// f(\tuint256): 1 -> 1', {"f(uint256)": "12345678"}).calls
        self.assertEqual(len(calls), 2)
        self.assertTrue(calls[0].deploy)
        self.assertFalse(calls[0].implicit)
        self.assertEqual(calls[1].calldata, "0x12345678" + (1).to_bytes(32, "big").hex())

    def test_newlines_inside_signatures_are_rejected_before_replay(self) -> None:
        calls = runner.parse_expectations('// ----\n// f(\n// uint256): 1 -> 1', {"f(uint256)": "12345678"}).calls
        self.assertEqual(len(calls), 1)
        self.assertIsNone(calls[0].calldata)
        self.assertTrue(calls[0].reason)

    def test_constructor_payload_is_ignored_but_logs_are_compared(self) -> None:
        calls = runner.parse_expectations('// ----\n// constructor() -> FAILURE, 1', {}).calls
        self.assertEqual(calls[0].expected, {"reverted": "0x"})
        actual = {0: {"status": "executed", "actual": {"reverted": "0x"}, "logs": [], "expected_logs": []}}
        self.assertEqual(runner.classify(calls, actual)[0]["status"], "agree")
        actual[0]["logs"] = [{"data": "0x"}]
        self.assertEqual(runner.classify(calls, actual)[0]["status"], "disagree")

    def test_constructor_after_another_call_rejects_before_replay(self) -> None:
        calls = runner.parse_expectations('// ----\n// f() ->\n// constructor() ->', {"f()": "12345678"}).calls
        self.assertEqual(len(calls), 1)
        self.assertIsNone(calls[0].calldata)
        self.assertEqual(calls[0].reason, "constructor must be the first call")

    def test_hex_escape_uses_pinned_scanner_consumption(self) -> None:
        self.assertEqual(runner.decode_string(r"\x1g"), b"\x10")
        self.assertEqual(runner.decode_string(r"\x1"), b"\x01")
        self.assertEqual(runner.encode_bytes(r'"\x1g"'), "0x10" + "00" * 31)

    def test_leading_zero_numerals_reject_the_whole_block(self) -> None:
        for line in ('f(uint256): 010 -> 10', 'f(uint256): 10 -> 010',
                     'f(), 010 wei ->', 'f(uint256): 08 -> 8', 'f() -> -010'):
            with self.subTest(line=line):
                calls = runner.parse_expectations('// ----\n// ' + line, {"f(uint256)": "12345678", "f()": "87654321"}).calls
                self.assertEqual(len(calls), 1)
                self.assertIsNone(calls[0].calldata)
                self.assertIn("leading-zero", calls[0].reason or "")

    def test_events_keep_indexed_markers(self) -> None:
        calls = runner.parse_expectations('// ----\n// f() ->\n// ~ emit E(uint256,uint256): #1, 2', {"f()": "12345678"}).calls
        self.assertEqual(calls[1].events[0]["topics"], ["0x" + (1).to_bytes(32, "big").hex()])
        self.assertEqual(calls[1].events[0]["data"], "0x" + (2).to_bytes(32, "big").hex())

    def test_alignment_and_negative_words(self) -> None:
        self.assertEqual(runner.encode_bytes("left(0x1234)"), "0x1234" + "00" * 30)
        self.assertEqual(runner.encode_bytes("-1"), "0x" + "ff" * 32)
        self.assertEqual(runner.encode_bytes('hex"1234"'), "0x1234")

    def test_hex_alignment_preserves_leading_zero_bytes(self) -> None:
        self.assertEqual(runner.encode_bytes("left(0x0001)"), "0x0001" + "00" * 30)

    def test_strings_use_isoltest_escapes_and_keep_hashes(self) -> None:
        calls = runner.parse_expectations('// ----\n// f(): "#a#" #comment# -> "#b#"', {"f()": "12345678"}).calls
        self.assertEqual(calls[1].expected, {"returned": "0x" + b"#b#".ljust(32, b"\0").hex()})
        self.assertEqual(runner.decode_string(r"a\x00\0"), b"a\0\0")

    def test_consecutive_builtins_are_separate_calls(self) -> None:
        calls = runner.parse_expectations('// ----\n// f() -> 1\n// balance -> 2\n// storageEmpty -> false', {"f()": "12345678"}).calls
        self.assertEqual([c.builtin for c in calls[1:]], [None, "balance", "storageEmpty"])

    def test_out_of_gas_expectation_is_not_executed(self) -> None:
        calls = runner.parse_expectations('// ----\n// f() -> FAILURE # Out-of-gas #', {"f()": "12345678"}).calls
        self.assertIsNone(calls[1].calldata)
        self.assertEqual(calls[1].reason, "out-of-gas expectation: gas is not modeled")

    def test_revert_events_are_compared_and_builtin_events_are_unsupported(self) -> None:
        call = runner.Call(0, "f() -> FAILURE", calldata="0x", expected={"reverted": "0x"})
        actual = {0: {"status": "executed", "actual": {"reverted": "0x"},
                      "logs": [], "expected_logs": [{"data": "0x"}]}}
        self.assertEqual(runner.classify([call], actual)[0]["status"], "disagree")
        builtin = runner.Call(0, "balance -> 0", builtin="balance", expected={"returned": "0x"},
                              events=[{"signature": "E()"}])
        result = runner.classify([builtin], {0: {"status": "executed", "actual": {"returned": "0x"}}})[0]
        self.assertEqual(result["status"], "not-runnable")
        self.assertIn("event observations after builtin", result["reason"])

    def test_unsupported_builtin_output_rejects_before_any_replay(self) -> None:
        calls = runner.parse_expectations('// ----\n// account: 2 -> 0.0\n// balance -> 0.0\n// f() ->', {"f()": "12345678"}).calls
        self.assertEqual(len(calls), 1)
        self.assertIsNone(calls[0].calldata)
        self.assertIsNone(calls[0].builtin)
        self.assertIn("integral decimal", calls[0].reason or "")

    def test_truncated_final_result_keeps_completed_prefix(self) -> None:
        log = ('other output\n' + runner.PREFIX + '{"test":"a", "kind":"complete"}\n'
               + runner.PREFIX + '{"test":"b", "index":')
        self.assertEqual(runner.result_records(log), [{"test": "a", "kind": "complete"}])
        with self.assertRaises(json.JSONDecodeError):
            runner.result_records(runner.PREFIX + '{"test":\n')

    def test_builtin_without_expected_events_observes_previous_transaction_logs(self) -> None:
        calls = runner.parse_expectations('// ----\n// f() ->\n// balance -> 0\n// f() ->\n// balance -> 0', {"f()": "12345678"}).calls
        logs = [{"data": "0x"}]
        empty = {"returned": "0x"}
        zero = {"returned": runner.encode_bytes("0")}
        actual = {-1: {"status": "executed", "actual": empty},
                  0: {"status": "executed", "actual": empty, "logs": logs, "expected_logs": logs},
                  1: {"status": "executed", "actual": zero},
                  2: {"status": "executed", "actual": empty, "logs": [], "expected_logs": []},
                  3: {"status": "executed", "actual": zero}}
        results = runner.classify(calls, actual)
        self.assertEqual([c["status"] for c in results], ["agree", "disagree", "agree", "agree"])
        self.assertEqual(results[1]["logs"], logs)

    def test_unknown_input_is_not_encoded(self) -> None:
        calls = runner.parse_expectations('// ----\n// f(): something -> 1', {"f()": "12345678"}).calls
        self.assertEqual(len(calls), 1)
        self.assertIsNone(calls[0].calldata)
        self.assertIn("expected byte parameter", calls[0].reason or "")

    def test_implicit_deployment_checks_success_without_asserting_logs(self) -> None:
        calls = runner.parse_expectations('// ----\n// f() ->', {"f()": "12345678"}).calls
        actual = {-1: {"status": "executed", "actual": {"returned": "0x"},
                       "logs": [{"data": "0x"}], "expected_logs": []},
                  0: {"status": "executed", "actual": {"returned": "0x"},
                      "logs": [], "expected_logs": []}}
        self.assertEqual([c["status"] for c in runner.classify(calls, actual)], ["agree"])
        actual[-1]["actual"] = {"reverted": "0x"}
        self.assertEqual(runner.classify(calls, actual)[0]["status"], "disagree")


if __name__ == "__main__":
    unittest.main()
