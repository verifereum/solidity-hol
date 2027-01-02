#!/usr/bin/env python3
"""Execute admitted upstream semanticTests outside the per-PR CI sweep."""

from __future__ import annotations

import argparse
from collections import Counter
from collections.abc import Iterator
from concurrent.futures import FIRST_COMPLETED, Future, ThreadPoolExecutor, wait
from contextlib import ExitStack, nullcontext
from dataclasses import asdict, dataclass, field
import hashlib
from itertools import islice
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from threading import Lock
import time
from typing import Any, Callable

import export_solc_artifacts as exporter
import semantic_tests_coverage as coverage
from isoltest_expectations import LibraryDirective, Parser, UnsupportedExpectation, decode_string

ROOT = Path(__file__).resolve().parents[1]
PREFIX = "expectation-result: "
HOL_SCRIPT = ROOT / "tools" / "semantic_expectations.sml"
CONTEXT = "solidityDifferentialTheory"
# Each HOL process bounds the lifetime of preparation/evaluation theorem state.
BATCH_SIZE = 16
NO_COORDINATOR = "run-action --remote-only: no coordinator to run on; pass --remote-exec URL"
# Reissuing a finished run uses its original key and fetches the cached outputs.
NOT_FETCHED = ("could not fetch the outputs of", "could not fetch the results of")
FETCH_ATTEMPTS = 3
ACCOUNT = 0x1212121212121212121212121212120000000012


def hash_runner_sources(root: Path, update: Callable[[bytes], None], *,
                        include_primary_pin: bool) -> None:
    for name in subprocess.check_output(["git", "ls-files"], cwd=root, text=True).splitlines():
        path = root / name
        if path.suffix in (".sml", ".sig", ".py", ".toml") or (
            include_primary_pin and name == exporter.PIN_FILE.name
        ):
            update(name.encode())
            update(path.read_bytes())


def tokens(text: str) -> list[str]:
    """Read a complete comma-separated parameter list without skipping text."""
    parser = Parser(text)
    result = parser.parameters()
    parser.finish()
    return result


def encode_token(token: str) -> bytes:
    """The isoltest language encodes bytes directly, without ABI type inference."""
    alignment = re.fullmatch(r"(left|right)\((.*)\)", token)
    side = "right"
    if alignment:
        side, token = alignment.groups()
    if token.startswith('hex"') and token.endswith('"'):
        if alignment:
            raise UnsupportedExpectation("hex string tokens cannot be aligned")
        try:
            raw = decode_string(token[4:-1]).decode("ascii")
            if not re.fullmatch(r"(?:[0-9a-fA-F]{2})*", raw):
                raise ValueError("only whole literal hex bytes are supported")
            return bytes.fromhex(raw)
        except (ValueError, UnicodeError) as error:
            raise UnsupportedExpectation(f"invalid hex bytes: {token}") from error
    if token.startswith('"') and token.endswith('"'):
        raw = decode_string(token[1:-1])
        if len(raw) > 32:
            raise UnsupportedExpectation("string token exceeds one ABI word")
        return raw.ljust(32, b"\0") if side != "right" or not alignment else raw.rjust(32, b"\0")
    if token in ("true", "false"):
        number = int(token == "true")
    elif re.fullmatch(r"-?(?:0x[0-9a-fA-F]+|[0-9]+)", token):
        number = int(token, 16 if "0x" in token else 10)
    else:
        raise UnsupportedExpectation(f"unsupported byte token: {token}")
    if not -(1 << 255) <= number < 1 << 256:
        raise UnsupportedExpectation(f"integer token outside 256 bits: {token}")
    number %= 1 << 256
    size = ((len(token) - 2 + 1) // 2 if token.startswith("0x")
            else max(1, (number.bit_length() + 7) // 8)) if alignment else 32
    raw = number.to_bytes(size, "big")
    return raw.ljust(32, b"\0") if side == "left" else raw.rjust(32, b"\0")


def encode_bytes(text: str) -> str:
    """Concatenate isoltest tokens as 0x-prefixed raw bytes."""
    return "0x" + b"".join(encode_token(t) for t in tokens(text)).hex()


@dataclass
class Call:
    """A transaction, or an explicitly unsupported directive in sequence."""

    index: int
    text: str
    deploy: bool = False
    value: int = 0
    sender: str = str(ACCOUNT)
    calldata: str | None = None
    expected: dict[str, str] | None = None
    reason: str | None = None
    observations: list[dict[str, str]] = field(default_factory=list)
    implicit: bool = False
    signature: str | None = None
    builtin: str | None = None
    builtin_arg: str | None = None
    events: list[dict[str, Any]] = field(default_factory=list)

    def manifest(self) -> dict[str, Any]:
        return {k: v for k, v in asdict(self).items() if v is not None}


def parse_event(line: str) -> dict[str, Any]:
    """Parse an event's signature and raw indexed/data parameters structurally."""
    anonymous = line.startswith("~ emit <anonymous>")
    fragment = line.replace("<anonymous>", "_anonymous()", 1) if anonymous else line
    parser = Parser(fragment.removeprefix("~").strip(), comments=False)
    parser.expect("emit")
    # The anonymous marker is outside signature syntax.
    signature = parser.signature()
    if anonymous:
        signature = "<anonymous>"
    logger = None
    if parser.accept("from"):
        logger = parser.take().text
        if not re.fullmatch(r"0x[0-9a-fA-F]{40}", logger):
            raise UnsupportedExpectation("event logger must be a 20-byte address")
    topics, data = [], []
    if parser.accept(":"):
        while True:
            indexed = parser.accept("#")
            token = parser.parameter()
            if token is None or token == "FAILURE":
                raise UnsupportedExpectation("expected event byte parameter")
            raw = encode_token(token)
            if indexed:
                if len(raw) != 32:
                    raise UnsupportedExpectation("event topic is not 32 bytes")
                topics.append("0x" + raw.hex())
            else:
                data.append(raw)
            if not parser.accept(","):
                break
    parser.finish()
    return {"signature": signature, "logger": logger, "topics": topics,
            "data": "0x" + b"".join(data).hex()}


def expectation_source(text: str) -> str:
    """Retain line boundaries for side effects; comments are scanned as a block."""
    if "// ----" not in text:
        return ""
    lines = []
    for raw in text.split("// ----", 1)[1].splitlines():
        if not raw.strip():
            continue
        if not raw.lstrip().startswith("//"):
            raise UnsupportedExpectation("non-comment line after expectation separator")
        lines.append(raw.lstrip()[2:].strip())
    return "\n".join(lines)


@dataclass(frozen=True)
class ExpectationBlock:
    libraries: list[LibraryDirective]
    calls: list[Call]


def parse_expectations(text: str, methods: dict[str, str]) -> ExpectationBlock:
    """Validate the entire closed grammar before making any transaction runnable."""
    try:
        return _parse_block(expectation_source(text), methods)
    except (UnsupportedExpectation, RecursionError) as error:
        return ExpectationBlock([], [Call(0, "[unsupported expectation block]", reason=str(error))])


def _parse_block(source: str, methods: dict[str, str]) -> ExpectationBlock:
    parser = Parser(source)
    libraries: list[LibraryDirective] = []
    calls: list[Call] = []
    sender = ACCOUNT
    blocked = None
    builtins = {"account", "balance", "storageEmpty", "isoltest_builtin_test", "isoltest_side_effects_test"}
    while parser.current.kind != "end":
        if parser.current.kind == "newline":
            parser.take()
            continue
        if parser.current.text == "library":
            if calls:
                raise UnsupportedExpectation("libraries must precede the constructor and all calls")
            libraries.append(parser.library_directive())
            continue
        start = parser.current.start
        token_start = parser.position
        if parser.current.text == "gas":
            if not calls:
                raise UnsupportedExpectation("gas observation without a call")
            parser.take()
            mode = parser.identifier()
            if mode not in {"ir", "irOptimized", "legacy", "legacyOptimized", "ssaCFG", "ssaCFGOptimized"}:
                raise UnsupportedExpectation("unknown gas observation mode")
            parser.accept("code")
            parser.expect(":")
            parser.decimal()
            calls[-1].observations.append({"text": source[start:parser.end], "status": "not-runnable",
                                          "reason": "gas is not modeled"})
            continue
        if parser.current.kind == "effect":
            if not calls:
                raise UnsupportedExpectation("side-effect observation without a call")
            line = parser.take().text
            if line.startswith("~ emit "):
                if calls[-1].builtin:
                    raise UnsupportedExpectation("event observations after builtin directives are not supported")
                calls[-1].events.append(parse_event(line))
            else:
                blocked = "unsupported side-effect observation"
                calls[-1].text += " " + line
            continue
        name = parser.current.text
        bare_builtin = name in builtins and parser.tokens[parser.position + 1].text != "("
        signature = parser.take().text if bare_builtin else parser.signature()
        value = 0
        if parser.accept(","):
            value = int(parser.decimal())
            unit = parser.take().text
            if unit not in ("wei", "ether"):
                raise UnsupportedExpectation("call value needs wei or ether")
            value *= 10**18 if unit == "ether" else 1
            if value >= 1 << 256:
                raise UnsupportedExpectation("call value exceeds 256 bits")
        arguments = parser.parameters(required=True) if parser.accept(":") else []
        parser.newline()
        parser.comment()
        parser.newline()
        expected = parser.parameters() if parser.accept("->") else []
        parser.newline()
        parser.comment()
        parser.newline()
        original = " ".join(line.strip() for line in source[start:parser.end].splitlines() if line.strip())
        call = Call(len(calls), original, sender=str(sender), value=value, deploy=signature == "constructor()")
        if call.deploy and calls:
            raise UnsupportedExpectation("constructor must be the first call")
        calls.append(call)
        if "FAILURE" in arguments or "FAILURE" in expected[1:]:
            raise UnsupportedExpectation("FAILURE is supported only at the start of an expected result")
        argument_bytes = "0x" + b"".join(encode_token(t) for t in arguments).hex()
        reverted = bool(expected and expected[0] == "FAILURE")
        payload = "0x" + b"".join(encode_token(t) for t in expected[int(reverted):]).hex()
        call.expected = {"reverted" if reverted else "returned": "0x" if call.deploy else payload}
        if bare_builtin:
            if value:
                raise UnsupportedExpectation("builtin value transfers are not supported")
            call.builtin = signature
            if signature == "account":
                if len(arguments) != 1 or not re.fullmatch(r"[0-9]+", arguments[0]):
                    raise UnsupportedExpectation("account needs one decimal account number")
                if int(arguments[0]) > (1 << 31) - 1:
                    raise UnsupportedExpectation("account number exceeds the pinned host's signed integer range")
                sender = ACCOUNT + int(arguments[0]) * 4096
                if sender >= 1 << 160:
                    raise UnsupportedExpectation("account address exceeds 160 bits")
                call.builtin_arg = str(sender)
            elif signature == "balance":
                if len(arguments) > 1 or (arguments and not re.fullmatch(r"0x[0-9a-fA-F]{40}", arguments[0])):
                    raise UnsupportedExpectation("balance needs an optional 20-byte hex address")
                call.builtin_arg = arguments[0] if arguments else None
            elif signature == "storageEmpty":
                if arguments:
                    raise UnsupportedExpectation("storageEmpty takes no arguments")
            else:
                blocked = "unsupported isoltest builtin directive"
        elif call.deploy or signature == "()":
            call.calldata = argument_bytes
        elif signature in methods:
            call.calldata = "0x" + methods[signature] + argument_bytes[2:]
        else:
            call.signature, call.calldata = signature, argument_bytes
        comments = [token.text for token in parser.tokens[token_start:parser.position] if token.kind == "comment"]
        if any(re.search(r"out[- ]of[- ]gas", comment, re.IGNORECASE) for comment in comments):
            call.reason = "out-of-gas expectation: gas is not modeled"
            call.calldata = None
            call.expected = None
            call.signature = None
    if blocked:
        libraries.clear()
        for call in calls:
            call.calldata = call.builtin = None
            call.reason = blocked
    elif not calls or not calls[0].deploy:
        calls.insert(0, Call(-1, "constructor() [implicit]", deploy=True,
                             calldata="0x", expected={"returned": "0x"}, implicit=True))
    return ExpectationBlock(libraries, calls)


@dataclass(frozen=True)
class _BytecodeVerdict:
    bytecode_status: str
    bytecode_reason: str | None = None


@dataclass
class _BytecodeReplay:
    blocked: str | None = None

    def compare(self, call: Call, *, outcome_matches: bool | None,
                logs_match: bool | None, failed_deployment: bool, reason: str) -> _BytecodeVerdict:
        if self.blocked is not None:
            return _BytecodeVerdict("not-runnable", "earlier transaction not runnable: " + self.blocked)
        if call.builtin:
            return _BytecodeVerdict("not-runnable", "builtin directives are not replayed on bytecode")
        if outcome_matches is None:
            self.blocked = reason
            return _BytecodeVerdict("not-runnable", reason)
        if failed_deployment:
            self.blocked = "bytecode deployment failed"
        if not call.implicit and logs_match is None:
            return _BytecodeVerdict("not-runnable", "missing expected logs")
        return _BytecodeVerdict("agree" if outcome_matches and (call.implicit or logs_match) else "disagree")


def classify(calls: list[Call], executed: dict[int, dict[str, Any]], *,
             verify_bytecode: bool = False) -> list[dict[str, Any]]:
    """Combine parsing and execution evidence; diagnostics never agree."""
    results: list[dict[str, Any]] = []
    transaction_logs: list[dict[str, Any]] = []
    bytecode = _BytecodeReplay()
    for call in calls:
        result = call.manifest()
        actual = executed.get(call.index)
        if actual is None:
            result.update(status="not-runnable", reason="no evaluator result")
        else:
            result.update(actual)
            if actual["status"] == "executed":
                if call.builtin:
                    result["logs"] = transaction_logs
                else:
                    transaction_logs = actual.get("logs", [])
                if call.reason:
                    result.update(status="not-runnable", reason=call.reason)
                elif call.builtin and call.events:
                    result.update(status="not-runnable", reason="event observations after builtin directives are not supported")
                elif (actual["actual"] == call.expected
                      and (call.implicit or result.get("logs", []) == actual.get("expected_logs", []))):
                    result["status"] = "agree"
                else:
                    result["status"] = "disagree"
        if verify_bytecode:
            observed = result.get("bytecode")
            expected_logs = result.get("expected_logs")
            verdict = bytecode.compare(
                call, outcome_matches=None if observed is None else observed == call.expected,
                logs_match=None if expected_logs is None else result.get("bytecode_logs") == expected_logs,
                failed_deployment=call.deploy and observed is not None and "returned" not in observed,
                reason=result.get("bytecode_reason", result.get("reason", "no EVM result")),
            )
            result.update(asdict(verdict))
        if call.implicit and result["status"] == "agree" and (not verify_bytecode or result["bytecode_status"] == "agree"):
            continue
        results.append(result)
    return results


def test_status(calls: list[dict[str, Any]]) -> str:
    """Disagreements take precedence over incomplete replay."""
    statuses = {c["status"] for c in calls if not (c["implicit"] and c["status"] == "agree")}
    if "disagree" in statuses:
        return "disagree"
    if not statuses or "not-runnable" in statuses:
        return "not-runnable"
    return "agree"


def result_records(text: str, prefix: str = PREFIX) -> list[dict[str, Any]]:
    """Read flushed result lines; a truncated final record belongs to an unfinished test."""
    records: list[dict[str, Any]] = []
    for line in text.splitlines(keepends=True):
        if not line.startswith(prefix):
            continue
        try:
            records.append(json.loads(line[len(prefix):]))
        except json.JSONDecodeError:
            if not line.endswith("\n"):
                break
            raise
    return records


def markdown(report: dict[str, Any]) -> str:
    """Render the regenerable summary and per-call evidence."""
    lines = ["# Upstream semanticTests call expectations", "",
             "Generated by `tools/run_semantic_expectations.py`; run separately from per-PR CI.", "",
             f"Solidity pin: `{report['solidity_pin']}`. Core revision: `{report['core_revision']}`.", "",
             "| outcome | tests | calls |", "| --- | ---: | ---: |"]
    for status in ("agree", "disagree", "not-runnable"):
        lines.append(f"| {status} | {report['test_counts'].get(status, 0)} | {report['call_counts'].get(status, 0)} |")
    if "bytecode_call_counts" in report:
        counts = ", ".join(f"{count} {status}"
                           for status, count in sorted(report["bytecode_call_counts"].items()))
        lines += ["", f"Bytecode against expectations (calls): {counts}. "
                  "See the JSON report for each call's bytecode outcome, logs and any unavailable reason."]
    lines += ["", "Calls execute after deployment in order, sharing storage, balances and immutables. "
              "A skipped transaction makes subsequent calls not runnable. A diagnostic is never agreement. "
              "Test categories prioritize disagreement, then not runnable; fully agreeing tests have every call agreeing.", "",
              "Gas observations are recorded separately as untested because the core does not track gas. Agreement covers return/revert bytes and event logs.", "",
              "## Per-test results", "", "| test | outcome | agree / disagree / not runnable |", "| --- | --- | --- |"]
    for test in report["tests"]:
        counts = Counter(c["status"] for c in test["calls"]
                         if not (c["implicit"] and c["status"] == "agree"))
        lines.append(f"| `{test['test']}` | {test['status']} | " + " / ".join(str(counts[s]) for s in ("agree", "disagree", "not-runnable")) + " |")
    lines += ["", "## Calls requiring attention", ""]
    for test in report["tests"]:
        bad = [c for c in test["calls"] if c["status"] != "agree"]
        if not bad:
            continue
        lines += [f"### `{test['test']}`", ""]
        for call in bad:
            lines += [f"- Call {call['index']}: `{call['text']}` — {call['status']}."]
            if call.get("reason"):
                lines.append(f"  {call['reason']}")
            if call["status"] == "disagree":
                lines.append(f"  Expected `{json.dumps(call['expected'])}`; got `{json.dumps(call['actual'])}`.")
                if call.get("logs", []) != call.get("expected_logs", []):
                    lines.append(f"  Expected logs `{json.dumps(call.get('expected_logs', []))}`; got `{json.dumps(call.get('logs', []))}`.")
        lines.append("")
    return "\n".join(lines) + "\n"


def result_files(work: Path) -> list[Path]:
    """Every batch's results; a failed fleet batch leaves none."""
    return sorted(work.glob("batch-*/results.jsonl"))


def completed_tests(work: Path) -> set[str]:
    return {result["test"] for path in result_files(work)
            for result in result_records(path.read_text(errors="replace"))
            if result.get("kind") in ("complete", "preparation")}


@dataclass(frozen=True)
class BatchScript:
    """A HOL script run once per batch of manifest entries. Each entry names an
    `artifact`, and optionally a `peer` with its own, relative to the root."""
    path: Path
    key: str  # the manifest field listing the entries
    manifest_env: str  # names the manifest to a local `holbuild run`
    batch_size: int = BATCH_SIZE
    # A fleet action's wall-clock cap for a batch, counted once the action
    # starts running (not while it queues); None runs it to the end.
    seconds: Callable[[list[dict[str, Any]]], float] | None = None


EXPECTATIONS = BatchScript(HOL_SCRIPT, "tests", "SEMANTIC_EXPECTATIONS_MANIFEST")


class ActionFailed(SystemExit):
    """A fleet action that ran and failed; `reason` is holbuild's (`memory`, say)."""

    def __init__(self, batch: Path, reason: str, message: str) -> None:
        super().__init__(message)
        self.batch = batch
        self.reason = reason


class ActionTimedOut(ActionFailed):
    """A fleet action stopped at its batch script's wall-clock cap."""


def wait_capped(process: subprocess.Popen[bytes], log: Path, seconds: float | None,
                poll: float = 5.0) -> int | None:
    """The holbuild call's exit status, or None once it has run `seconds`
    past the log's line that its action is running. SIGTERM, not SIGKILL,
    stops it: the wrapper then cancels the remote batch."""
    if seconds is None:
        return process.wait()
    # A retried attempt's line carries its details: "running (unavailable: ...), attempts 2".
    running = re.compile(rf"^holbuild: remote solidity-hol:{CONTEXT}: running(?:$| \(|,)", re.M)
    started = None
    while (status := process.poll()) is None:
        if started is None and running.search(log.read_text(encoding="utf-8", errors="replace")):
            started = time.monotonic()
        if started is not None and time.monotonic() - started > seconds:
            process.terminate()
            process.wait()
            return None
        time.sleep(poll)
    return status


def stage_entry(batch: Path, index: int, entry: dict[str, Any]) -> tuple[dict[str, Any], list[Path]]:
    """Copy an entry's artifacts into the batch; the copy names them there."""
    artifact = batch / f"{index}.json"
    shutil.copyfile(ROOT / entry["artifact"], artifact)
    staged = {**entry, "artifact": artifact.name}
    if "peer" not in entry:
        return staged, [artifact]
    peer = batch / f"{index}.peer.json"
    shutil.copyfile(ROOT / entry["peer"]["artifact"], peer)
    return {**staged, "peer": {**entry["peer"], "artifact": peer.name}}, [artifact, peer]


class _FleetDispatchStopped(Exception):
    pass


class _FleetDispatch:
    def __init__(self) -> None:
        self.startup_lock = Lock()
        # Record failures between launches, even while a client holds the startup lock.
        self.launch_lock = Lock()
        self.failure: BaseException | None = None

    def run(self, run_batch: Callable[[int, _FleetStartup], bool], offset: int) -> bool:
        with self.launch_lock:
            if self.failure is not None:
                return False
        startup = _FleetStartup(self)
        with startup.stack:
            try:
                run_batch(offset, startup)
            except _FleetDispatchStopped:
                return False
            except BaseException as failure:
                with self.launch_lock:
                    if self.failure is None:
                        self.failure = failure
                raise
        return True


@dataclass
class _FleetStartup:
    dispatch: _FleetDispatch
    stack: ExitStack = field(default_factory=ExitStack)


def _start_fleet_action(command: list[str], log: Path,
                        startup: _FleetStartup | None) -> subprocess.Popen[bytes]:
    dispatch = startup.dispatch if startup else None
    if startup is not None:
        startup.stack.enter_context(startup.dispatch.startup_lock)
    launch_lock = dispatch.launch_lock if dispatch else nullcontext()
    with log.open("w", encoding="utf-8") as stream:
        with launch_lock:
            if dispatch is not None and dispatch.failure is not None:
                raise _FleetDispatchStopped
            process = subprocess.Popen(command, cwd=ROOT, stdin=subprocess.DEVNULL,
                                       stdout=stream, stderr=subprocess.STDOUT)
        if startup is not None:
            # holbuild releases the project lock before reporting submission.
            # On a pre-submission exit, classify the result before the next launch.
            while process.poll() is None:
                if re.search(r"^holbuild: remote batch ", log.read_text(errors="replace"), re.M):
                    startup.stack.close()
                    break
                time.sleep(0.05)
    return process


def run_fleet_batch(holbuild: str, batch: Path, entries: list[dict[str, Any]],
                    script: BatchScript = EXPECTATIONS, *,
                    family: exporter.ProfileFamily | None = None,
                    startup: _FleetStartup | None = None) -> bool:
    """Run one batch as a cached action; False means no coordinator was configured."""
    staged = []
    supports = []
    for index, entry in enumerate(entries):
        staged_entry, files = stage_entry(batch, index, entry)
        staged.append(staged_entry)
        supports.extend(files)
    manifest = batch / "batch.json"
    family = family or exporter.ProfileFamily.select()
    _write_batch_manifest(manifest, script, staged, family.opt_in_pin)
    supports.append(manifest)
    supports.extend(family.stage(batch))
    staged_script = batch / script.path.name
    shutil.copyfile(script.path, staged_script)
    command = [holbuild, "-j1", "run-action", "--remote-only", "--skip-checkpoints",
               "--skip-proof-steps", "--script", str(staged_script),
               "--load", "solidityDifferentialLib", "--output", "results.jsonl",
               "--outputs-dir", str(batch / "outputs")]
    for support in supports:
        command.extend(["--support", str(support)])
    command.append(CONTEXT)
    log = batch / "hol.log"
    seconds = script.seconds(entries) if script.seconds else None
    for attempt in range(1, FETCH_ATTEMPTS + 1):
        process = _start_fleet_action(command, log, startup)
        status = wait_capped(process, log, seconds)
        action_log = log.read_text(encoding="utf-8", errors="replace")
        if (status != 75 or not any(message in action_log for message in NOT_FETCHED)
                or attempt == FETCH_ATTEMPTS):
            break
        log.replace(batch / f"hol.{attempt}.log")
        print(f"{batch.name}: holbuild could not fetch the action's outputs; "
              f"trying again ({attempt + 1}/{FETCH_ATTEMPTS})", file=sys.stderr)
        if startup is not None:
            startup.stack.close()
    if status is None:
        raise ActionTimedOut(batch, "timeout",
                             f"the HOL fleet action ran past its {seconds:.0f}s cap; see {log}")
    if status == 75 and NO_COORDINATOR in action_log:
        return False
    output = batch / "outputs/solidity-hol" / CONTEXT
    completed = re.search(rf"^solidity-hol:{CONTEXT} [0-9a-f]{{64}} (?:done|cached)\b",
                          action_log, re.M)
    if status != 0 or completed is None or not (output / "results.jsonl").is_file():
        reported = re.search(rf"^solidity-hol:{CONTEXT} [0-9a-f]{{64}} failed (\S+)", action_log, re.M)
        raise ActionFailed(batch, reported[1] if reported else f"status {status}",
                           f"the HOL fleet action failed (status {status}); see {log} "
                           f"and {output / 'LOG'}:\n{action_log}")
    shutil.copyfile(output / "results.jsonl", batch / "results.jsonl")
    return True


def _write_batch_manifest(path: Path, script: BatchScript, entries: list[dict[str, Any]],
                          pin: str | None) -> None:
    exporter.write_json_atomic(
        path, {script.key: entries, "compiler_pin": pin} if pin else {script.key: entries}
    )


def run_local_batch(holbuild: str, batch: Path, entries: list[dict[str, Any]],
                    script: BatchScript = EXPECTATIONS, *,
                    family: exporter.ProfileFamily | None = None) -> None:
    manifest = batch / "batch.json"
    _write_batch_manifest(manifest, script, entries, family.opt_in_pin if family else None)
    # Results stream to the batch's results file, so a resume keeps finished entries.
    with (batch / "results.jsonl").open("w") as stream:
        status = subprocess.run([holbuild, "-j1", "run", str(script.path)],
                                cwd=ROOT, stdin=subprocess.DEVNULL, stdout=stream, stderr=subprocess.STDOUT,
                                env={**os.environ, script.manifest_env: str(manifest)}).returncode
    if status:
        raise SystemExit(f"HOL run failed: status {status}; see {batch / 'results.jsonl'}")


def _run_parallel_batches(offsets: Iterator[int], jobs: int,
                          run_batch: Callable[[int, _FleetStartup], bool],
                          report: Callable[[int], None], dispatch: _FleetDispatch) -> None:
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        active: dict[Future[bool], int] = {}
        while True:
            with dispatch.launch_lock:
                if dispatch.failure is None:
                    for offset in islice(offsets, jobs - len(active)):
                        active[pool.submit(dispatch.run, run_batch, offset)] = offset
            if not active:
                break
            finished, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in finished:
                offset = active.pop(future)
                if future.exception() is None and future.result():
                    report(offset)
    if dispatch.failure is not None:
        raise dispatch.failure


def run_batches(holbuild: str, work: Path, pending: list[dict[str, Any]],
                script: BatchScript = EXPECTATIONS,
                failed: Callable[[ActionFailed, list[dict[str, Any]]], None] | None = None, *,
                family: exporter.ProfileFamily | None = None, jobs: int = 1) -> None:
    """Run bounded batches on the fleet, or locally without remote configuration.
    A fleet action that fails stops the run, unless `failed` records it for its
    entries and the run goes on."""
    subprocess.run([holbuild, "-j4", "build", "solidityDifferentialLib"], cwd=ROOT, check=True)
    help_text = subprocess.run([holbuild, "--help"], cwd=ROOT, check=True,
                               capture_output=True, text=True).stdout
    configured = coverage.remote_configured()
    fleet = "run-action" in help_text
    if configured and not fleet:
        raise SystemExit("holbuild has no run-action support; upgrade holbuild to use the "
                         "configured remote execution/cache instead of running locally")
    first = 1 + max((int(path.name.split("-")[1]) for path in work.glob("batch-*")), default=-1)
    offsets = iter(range(0, len(pending), script.batch_size))
    dispatch = _FleetDispatch() if jobs > 1 and fleet else None
    executed = 0

    def report(offset: int) -> None:
        nonlocal executed
        executed += min(script.batch_size, len(pending) - offset)
        print(f"Executed {executed}/{len(pending)} pending {script.key}",
              file=sys.stderr, flush=True)

    def run_batch(offset: int, startup: _FleetStartup | None = None) -> bool:
        index = first + offset // script.batch_size
        entries = pending[offset:offset + script.batch_size]
        batch = work / f"batch-{index:04d}"
        batch.mkdir()
        if fleet:
            try:
                if run_fleet_batch(holbuild, batch, entries, script, family=family,
                                   startup=startup):
                    return True
            except ActionFailed as failure:
                if failed is None:
                    raise
                failed(failure, entries)
                return True
            if configured:
                raise SystemExit("the HOL fleet action failed: remote configuration exists but "
                                 "no coordinator was selected")
            if offset:
                raise SystemExit("the HOL fleet action failed: coordinator disappeared "
                                 "after the first batch")
        run_local_batch(holbuild, batch, entries, script, family=family)
        return False

    if dispatch is not None and not configured:
        offset = next(offsets, None)
        if offset is None:
            return
        fleet = run_batch(offset)
        report(offset)
    if not fleet or dispatch is None:
        for offset in offsets:
            fleet = run_batch(offset)
            report(offset)
        return

    _run_parallel_batches(offsets, jobs, run_batch, report, dispatch)


def admitted_tests(solidity: Path, solc: Path, coverage_path: Path,
                   categories: tuple[str, ...] = (coverage.ADMITTED,), *,
                   family: exporter.ProfileFamily | None = None) -> list[str]:
    """The tests of a coverage report in the given categories, after checking
    that the compiler, the test corpus and the report match this checkout's pin."""
    family = family or exporter.ProfileFamily.select()
    profile = exporter.read_json(family.unoptimized)
    exporter.compiler_identity(solc, profile["compilerVersion"], family.pin)
    report = exporter.read_json(coverage_path)
    if report["suite"] != "semanticTests":
        raise SystemExit("replay needs a semanticTests census")
    if report["solidity_pin"] != family.pin or report["profile"] != family.report_id:
        raise SystemExit("coverage report compiler pin/profile differs from this checkout")
    family.check_corpus_revision(solidity)
    return [t["test"] for t in report["tests"] if t["category"] in categories]


def fixture_library_addresses(output: dict[str, Any]) -> dict[str, dict[str, str]]:
    """Historical addresses for concrete test deployments."""
    return {
        source: {node["name"]: f"0x{0x100000 + node['id']:040x}" for node in libraries}
        for source, value in output.get("sources", {}).items()
        if (libraries := [node for node in value["ast"]["nodes"]
                          if node.get("nodeType") == "ContractDefinition"
                          and node.get("contractKind") == "library"])
    }


def _replay_links(artifact: dict[str, Any], directives: list[LibraryDirective]) -> dict[str, dict[str, str]]:
    fixture_addresses = fixture_library_addresses(artifact["output"])
    assignment: dict[str, dict[str, str]] = {}
    for directive in directives:
        matches = [
            (source, names[directive.name]) for source, names in fixture_addresses.items()
            if directive.name in names and directive.source in (None, source)
        ]
        if len(matches) != 1:
            raise UnsupportedExpectation(f"unresolved library directive: {directive.name}")
        source, address = matches[0]
        entries = assignment.setdefault(source, {})
        if directive.name in entries:
            raise UnsupportedExpectation(f"duplicate library directive: {directive.name}")
        entries[directive.name] = address
    return assignment


def compile_admitted(solc: Path, tests_root: Path, name: str, work: Path, *,
                     profile: Path | None = None) -> tuple[dict[str, Any], dict[str, Any]]:
    """Compile a test into work: its entry (test, artifact, source, contract),
    the contract being the one isoltest deploys, as the coverage census
    judges it, and the artifact."""
    test = coverage.read_test(tests_root, tests_root / name)
    artifact = coverage.compile_test(solc, test, profile)
    path = work / (hashlib.sha256(name.encode()).hexdigest()[:16] + ".json")
    exporter.write_json_atomic(path, artifact)
    source, contract = coverage.isoltest_target(test, artifact)
    if contract is None:
        raise SystemExit(f"{name}: no deployable contract")
    return {"test": name, "artifact": str(path), "source": source, "contract": contract}, artifact


def parse_args(argv: list[str] | None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solidity", type=Path)
    parser.add_argument("--solc", type=Path, required=True)
    parser.add_argument("--profile", type=Path)
    parser.add_argument("--coverage", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--work-dir", type=Path, required=True, help="retain manifests, compiler artifacts and HOL log")
    parser.add_argument("--match", default="", help="run only test names containing this string")
    parser.add_argument("--resume", action="store_true", help="reuse completed tests from the same input and runner sources")
    parser.add_argument("--holbuild", default="holbuild")
    parser.add_argument("--verify-bytecode", action="store_true", help="also execute compiled bytecode for mismatch triage")
    parser.add_argument("-j", type=int, default=4,
                        help="maximum concurrent compiler jobs and fleet batches (default: %(default)s)")
    args = parser.parse_args(argv)
    if args.j < 1:
        parser.error("-j must be positive")
    family = exporter.ProfileFamily.select(args.profile)
    if family.optimized_selected:
        parser.error("--profile must name an unoptimized profile")
    if family.opt_in_pin and (args.coverage is None or args.output is None
                              or coverage.primary_report_destination(args.output)):
        parser.error("an opt-in profile needs --coverage and --output outside the primary report paths")
    args.family = family
    args.coverage = args.coverage or coverage.PRIMARY_COVERAGE_REPORT.with_suffix(".json")
    args.output = args.output or coverage.PRIMARY_EXPECTATIONS_REPORT
    if args.coverage.resolve() in (args.output.with_suffix(suffix).resolve() for suffix in (".json", ".md")):
        parser.error("replay output must not overwrite its input census")
    return args


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    family = args.family
    work = args.work_dir.resolve()
    work.mkdir(parents=True, exist_ok=True)
    manifest = work / "manifest.json"
    if not args.resume and manifest.exists():
        raise SystemExit(f"work directory already contains a run: use --resume or a new directory: {work}")
    previous = exporter.read_json(manifest) if args.resume else None
    tests_root = args.solidity / coverage.TESTS_DIR
    selected = [t for t in admitted_tests(args.solidity, args.solc, args.coverage, family=family)
                if args.match in t]

    def compile_one(name: str) -> dict[str, Any]:
        entry, artifact = compile_admitted(args.solc, tests_root, name, scratch, profile=family.unoptimized)
        methods = artifact["output"]["contracts"][entry["source"]][entry["contract"]]["evm"]["methodIdentifiers"]
        block = parse_expectations((tests_root / name).read_text(), methods)
        if block.libraries:
            try:
                entry["link_addresses"] = _replay_links(artifact, block.libraries)
            except UnsupportedExpectation as error:
                entry["preparation_error"] = str(error)
        return {**entry, "calls": [c.manifest() for c in block.calls], "verify_bytecode": args.verify_bytecode}

    fingerprint = hashlib.sha256()
    hash_runner_sources(ROOT, fingerprint.update, include_primary_pin=True)
    with tempfile.TemporaryDirectory(dir=work) as temporary:
        scratch = Path(temporary)
        with ThreadPoolExecutor(max_workers=args.j) as pool:
            tests = list(pool.map(compile_one, selected))
        for test in tests:
            artifact = Path(test["artifact"])
            fingerprint.update(artifact.read_bytes())
            test["artifact"] = str(work / artifact.name)
        fingerprint.update(family.pin.encode("ascii"))
        fingerprint.update(family.unoptimized.read_bytes())
        fingerprint.update(family.optimized.read_bytes())
        inputs = dict(source_hash=fingerprint.hexdigest(), tests=tests, compiler_pin=family.pin)
        if args.resume and previous != inputs:
            raise SystemExit("cannot resume: test inputs or runner/evaluator sources changed")
        for artifact in scratch.iterdir():
            artifact.replace(work / artifact.name)
        if not args.resume:
            exporter.write_json_atomic(manifest, inputs)
    completed = completed_tests(work) if args.resume else set()
    run_batches(args.holbuild, work, [test for test in tests if test["test"] not in completed],
                family=family, jobs=args.j)
    executed: dict[str, dict[int, dict[str, Any]]] = {}
    preparations: dict[str, str] = {}
    complete = set()
    for result in (result for path in result_files(work)
                   for result in result_records(path.read_text(errors="replace"))):
        name = result.pop("test")
        if result.get("kind") == "complete":
            complete.add(name)
        elif result.get("kind") == "preparation":
            preparations[name] = result["reason"]
            complete.add(name)
        else:
            index = result.pop("index")
            executed.setdefault(name, {})[index] = result
    missing = set(selected) - complete
    if missing:
        raise SystemExit(f"HOL run failed: {len(missing)} tests missing; see {work}")
    results = []
    for test in tests:
        calls = classify([Call(**c) for c in test["calls"]], executed.get(test["test"], {}),
                         verify_bytecode=args.verify_bytecode)
        if test["test"] in preparations:
            for call in calls:
                call.update(status="not-runnable", reason="preparation: " + preparations[test["test"]])
                if args.verify_bytecode:
                    call.update(bytecode_status="not-runnable", bytecode_reason=call["reason"])
        results.append({"test": test["test"], "status": test_status(calls), "calls": calls})
    result_report = {"format": "solidity-hol-semantic-expectations-v1", "solidity_pin": family.pin,
                     "source_hash": inputs["source_hash"], "profile": family.report_id,
                     "core_revision": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
                     "untested_observations": dict(Counter(o["reason"] for t in results for c in t["calls"] for o in c["observations"])),
                     "test_counts": dict(Counter(t["status"] for t in results)),
                     "tests": results}
    legs = [("status", "call_counts")]
    if args.verify_bytecode:
        legs.append(("bytecode_status", "bytecode_call_counts"))
    counts = dict(test_counts=result_report["test_counts"])
    for verdict, key in legs:
        counts[key] = dict(Counter(c[verdict] for t in results for c in t["calls"]
                                   if not (c["implicit"] and c[verdict] == "agree")))
    result_report.update(counts)
    exporter.write_json_atomic(args.output.with_suffix(".json"), result_report)
    args.output.with_suffix(".md").write_text(markdown(result_report))
    print(json.dumps(counts))
    return 0


if __name__ == "__main__":
    sys.exit(main())
