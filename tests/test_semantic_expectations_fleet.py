from collections.abc import Iterable
from concurrent.futures import Future
from io import StringIO
from pathlib import Path
from threading import Barrier, Event, Lock
import json
import subprocess
import sys
import tempfile
from types import TracebackType
from typing import Any, Callable, TextIO
import unittest
from unittest.mock import MagicMock, patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import run_semantic_expectations as runner

CONFIGURED = {"HOLBUILD_REMOTE_CACHE_URL": "https://cache.invalid"}
DONE = f"solidity-hol:{runner.CONTEXT} " + "a" * 64 + " done\n"
# holbuild's own line (sml/commands.sml) for a run that ended but didn't fetch.
NOT_FETCHED = "holbuild: remote execution: could not fetch the outputs of 1 runs from the remote cache\n"


class Action:
    """A run-action process that a run-style fake carried out when it started."""

    def __init__(self, run: Callable[..., Any], command: list[str], **kwargs: Any) -> None:
        self.returncode = run(command, **kwargs).returncode

    def poll(self) -> int:
        return self.returncode

    def wait(self) -> int:
        return self.returncode


class ObservedStartupLock:
    def __init__(self) -> None:
        self.lock = Lock()
        self.waiting = Event()
        self.released = Event()

    def __enter__(self) -> None:
        if not self.lock.acquire(blocking=False):
            self.waiting.set()
            self.lock.acquire()

    def __exit__(self, exc_type: type[BaseException] | None, exc: BaseException | None,
                 traceback: TracebackType | None) -> None:
        self.released.set()
        self.lock.release()


def holbuild(run: Callable[..., Any]) -> Any:
    """Patches subprocess so that run fakes every holbuild call, run-action's included."""
    return patch.multiple(runner.subprocess, run=MagicMock(side_effect=run),
                          Popen=MagicMock(side_effect=lambda c, **k: Action(run, c, **k)))


def record(test: str, **fields: Any) -> str:
    return runner.PREFIX + json.dumps({"test": test, **fields}) + "\n"


class FleetExpectationTests(unittest.TestCase):
    def setUp(self) -> None:
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.work = Path(temporary.name)
        self.commands: list[list[str]] = []

    def make_tests(self, count: int) -> list[dict[str, Any]]:
        tests = []
        for i in range(count):
            artifact = self.work / f"artifact-{i}.json"
            artifact.write_text(json.dumps({"artifact": i}))
            tests.append({"test": f"t{i}.sol", "artifact": str(artifact), "source": "s",
                          "contract": "C", "calls": [], "verify_bytecode": False})
        return tests

    def fleet(self, write: Callable[[Path, dict[str, Any]], str] | None = None,
              status: int | None = None) -> Callable[..., subprocess.CompletedProcess[str]]:
        """A holbuild whose run-action completes every test of the staged batch."""
        def run(command: list[str], **kwargs: Any) -> subprocess.CompletedProcess[str]:
            self.commands.append(command)
            if "--help" in command:
                return subprocess.CompletedProcess(command, 0, stdout="build run run-action")
            if "build" in command:
                return subprocess.CompletedProcess(command, 0)
            self.assertIn("run-action", command)
            script = Path(command[command.index("--script") + 1])
            batch = json.loads((script.parent / "batch.json").read_text())
            outputs = Path(command[command.index("--outputs-dir") + 1]) / "solidity-hol" / runner.CONTEXT
            outputs.mkdir(parents=True, exist_ok=True)
            text = (write or (lambda d, b: DONE))(outputs, batch)
            kwargs["stdout"].write(text)
            if status is None:
                exits = runner.NO_COORDINATOR in text or "could not fetch the " in text
                return subprocess.CompletedProcess(command, 75 if exits else 0)
            return subprocess.CompletedProcess(command, status)
        return run

    def run_batches(self, run: Callable[..., Any], tests: list[dict[str, Any]],
                    environment: dict[str, str] | None = None, *, jobs: int = 1) -> None:
        with patch.dict(runner.os.environ, environment or {}, clear=True), \
                holbuild(run):
            runner.run_batches("holbuild", self.work, tests, jobs=jobs)

    def complete(self, outputs: Path, batch: dict[str, Any]) -> str:
        (outputs / "results.jsonl").write_text(
            "HOL noise\n" + "".join(record(t["test"], kind="complete") for t in batch["tests"]))
        return DONE

    def test_batches_are_staged_portably_and_run_against_the_differential_theory(self) -> None:
        tests = self.make_tests(2)
        self.run_batches(self.fleet(self.complete), tests)
        [action] = [c for c in self.commands if "run-action" in c]
        self.assertNotIn("run", [c[2] for c in self.commands if len(c) > 2])
        for flag in ("--remote-only", "--skip-checkpoints", "--skip-proof-steps"):
            self.assertIn(flag, action)
        self.assertEqual(action[action.index("--load") + 1], "solidityDifferentialLib")
        self.assertEqual(action[action.index("--output") + 1], "results.jsonl")
        self.assertEqual(action[-1], "solidityDifferentialTheory")
        script = Path(action[action.index("--script") + 1])
        self.assertEqual(script.read_text(), runner.HOL_SCRIPT.read_text())
        supports = {Path(action[i + 1]).relative_to(script.parent).as_posix()
                    for i, arg in enumerate(action) if arg == "--support"}
        self.assertEqual(supports, {"batch.json", "0.json", "1.json", "SOLIDITY_PIN",
                                    "profiles/e1c1dafd1e6d72a1381810a75912492fea602ea1/unoptimized.json",
                                    "profiles/e1c1dafd1e6d72a1381810a75912492fea602ea1/optimized.json"})
        staged = json.loads((script.parent / "batch.json").read_text())["tests"]
        for i, test in enumerate(staged):
            self.assertEqual(test["artifact"], f"{i}.json")
            self.assertEqual({**test, "artifact": tests[i]["artifact"]}, tests[i])
            self.assertEqual(json.loads((script.parent / test["artifact"]).read_text()), {"artifact": i})
        self.assertEqual(runner.completed_tests(self.work), {"t0.sol", "t1.sol"})

    def test_batches_are_bounded_and_run_in_order(self) -> None:
        tests = self.make_tests(2 * runner.BATCH_SIZE + 1)
        self.run_batches(self.fleet(self.complete), tests)
        batches = [json.loads((Path(c[c.index("--script") + 1]).parent / "batch.json").read_text())
                   for c in self.commands if "run-action" in c]
        self.assertEqual([len(b["tests"]) for b in batches], [16, 16, 1])
        self.assertEqual([t["test"] for b in batches for t in b["tests"]], [t["test"] for t in tests])
        self.assertEqual(runner.completed_tests(self.work), {t["test"] for t in tests})

    def test_fleet_batches_overlap_after_submission(self) -> None:
        tests = self.make_tests(runner.BATCH_SIZE + 1)
        run = self.fleet(self.complete)
        started = Event()
        submitted = Event()
        both_running = Barrier(2, timeout=5)

        def start(command: list[str], *, cwd: Path, stdin: int, stdout: TextIO,
                  stderr: int) -> Action | MagicMock:
            first_launch = not started.is_set()
            if first_launch:
                started.set()
            else:
                self.assertTrue(submitted.is_set(), "second client started before submission")
            process = Action(run, command, cwd=cwd, stdin=stdin, stdout=stdout, stderr=stderr)
            if not first_launch:
                return process

            def submit() -> None:
                stdout.write("holbuild: remote batch example\n")
                stdout.flush()
                submitted.set()

            return MagicMock(wraps=process, poll=MagicMock(side_effect=submit))

        def wait_until_both_run(process: Action, log: Path, timeout: float | None) -> int:
            both_running.wait()
            return process.wait()

        with patch.dict(runner.os.environ, CONFIGURED, clear=True), holbuild(run), \
                patch.object(runner.subprocess, "Popen", side_effect=start), \
                patch.object(runner, "wait_capped", side_effect=wait_until_both_run):
            runner.run_batches("holbuild", self.work, tests, jobs=2)
        self.assertEqual(runner.completed_tests(self.work), {test["test"] for test in tests})

    def test_fatal_batch_stops_dispatch_and_drains_active_batches(self) -> None:
        tests = self.make_tests(3 * runner.BATCH_SIZE + 1)
        run = self.fleet(self.complete)
        first_running = Event()
        second_starting = Event()
        failure_seen = Event()
        startup_lock = ObservedStartupLock()
        wait = runner.wait
        copyfile = runner.shutil.copyfile

        def stage(source: Path, destination: Path) -> Path:
            if destination == self.work / "batch-0001/0.json":
                self.assertTrue(first_running.wait(5))
            if destination == self.work / "batch-0002/0.json":
                self.assertTrue(second_starting.wait(5))
            return copyfile(source, destination)

        def start(command: list[str], *, cwd: Path, stdin: int, stdout: TextIO,
                  stderr: int) -> Action | MagicMock:
            process = Action(run, command, cwd=cwd, stdin=stdin, stdout=stdout, stderr=stderr)
            batch = Path(stdout.name).parent.name
            if batch == "batch-0002":
                return process

            def submit() -> None:
                if batch == "batch-0001":
                    second_starting.set()
                    self.assertTrue(failure_seen.wait(5))
                stdout.write("holbuild: remote batch example\n")
                stdout.flush()

            return MagicMock(wraps=process, poll=MagicMock(side_effect=submit))

        def result(process: Action, log: Path, timeout: float | None) -> int:
            if log.parent.name == "batch-0000":
                first_running.set()
                self.assertTrue(startup_lock.waiting.wait(5))
                return 1
            return process.wait()

        def observe_failure(futures: Iterable[Future[bool]], *, return_when: str
                            ) -> tuple[set[Future[bool]], set[Future[bool]]]:
            finished, active = wait(futures, return_when=return_when)
            if any(future.exception() is not None for future in finished):
                failure_seen.set()
            return finished, active

        with patch.dict(runner.os.environ, CONFIGURED, clear=True), holbuild(run), \
                patch.object(runner.subprocess, "Popen", side_effect=start), \
                patch.object(runner, "Lock", side_effect=[startup_lock, Lock()]), \
                patch.object(runner.shutil, "copyfile", side_effect=stage), \
                patch.object(runner, "wait_capped", side_effect=result), \
                patch.object(runner, "wait", side_effect=observe_failure), \
                patch.object(runner.sys, "stderr", new_callable=StringIO) as progress:
            with self.assertRaises(runner.ActionFailed):
                runner.run_batches("holbuild", self.work, tests, jobs=3)
        self.assertEqual([Path(c[c.index("--script") + 1]).parent.name
                          for c in self.commands if "run-action" in c],
                         ["batch-0000", "batch-0001"])
        self.assertIn(f"Executed {runner.BATCH_SIZE}/{len(tests)} pending tests", progress.getvalue())
        self.assertFalse((self.work / "batch-0003").exists())
        self.assertEqual(runner.completed_tests(self.work),
                         {test["test"] for test in tests[runner.BATCH_SIZE:2 * runner.BATCH_SIZE]})

    def test_pre_submission_failure_stops_the_waiting_client(self) -> None:
        tests = self.make_tests(runner.BATCH_SIZE + 1)
        run = self.fleet(lambda *_: "holbuild: upload failed\n", status=1)
        startup_lock = ObservedStartupLock()
        first_log: Path | None = None
        second_started = Event()

        def start(command: list[str], *, cwd: Path, stdin: int, stdout: TextIO,
                  stderr: int) -> Action | MagicMock:
            nonlocal first_log
            process = Action(run, command, cwd=cwd, stdin=stdin, stdout=stdout, stderr=stderr)
            if first_log is not None:
                second_started.set()
                return process
            first_log = Path(stdout.name)

            def exit_before_submission() -> int:
                self.assertTrue(startup_lock.waiting.wait(5))
                return process.poll()

            return MagicMock(wraps=process, poll=MagicMock(side_effect=exit_before_submission))

        def result(process: Action, log: Path, timeout: float | None) -> int:
            if log == first_log and startup_lock.released.is_set():
                self.assertTrue(second_started.wait(5))
            return process.wait()

        with patch.dict(runner.os.environ, CONFIGURED, clear=True), holbuild(run), \
                patch.object(runner.subprocess, "Popen", side_effect=start), \
                patch.object(runner, "Lock", side_effect=[startup_lock, Lock()]), \
                patch.object(runner, "wait_capped", side_effect=result):
            with self.assertRaisesRegex(runner.ActionFailed, "upload failed"):
                runner.run_batches("holbuild", self.work, tests, jobs=2)

        self.assertFalse(second_started.is_set())
        self.assertEqual(runner.completed_tests(self.work), set())

    def test_resume_skips_completed_tests_and_continues_numbering(self) -> None:
        # A local batch interrupted after one test, and a fleet batch that failed.
        partial = self.work / "batch-0000"
        partial.mkdir()
        (partial / "results.jsonl").write_text(
            record("t0.sol", kind="complete") + record("t1.sol", index=0, status="executed"))
        (self.work / "batch-0001").mkdir()
        self.assertEqual(runner.completed_tests(self.work), {"t0.sol"})
        tests = self.make_tests(3)
        self.run_batches(self.fleet(self.complete),
                         [t for t in tests if t["test"] not in runner.completed_tests(self.work)])
        [action] = [c for c in self.commands if "run-action" in c]
        self.assertEqual(Path(action[action.index("--script") + 1]).parent.name, "batch-0002")
        self.assertEqual(runner.completed_tests(self.work), {"t0.sol", "t1.sol", "t2.sol"})

    def test_failed_fleet_runs_never_fall_back_or_count(self) -> None:
        def failed(outputs: Path, batch: dict[str, Any]) -> str:
            (outputs / "LOG").write_text("exception")
            return DONE.replace(" done", " failed script")

        def missing(outputs: Path, batch: dict[str, Any]) -> str:
            return DONE

        def unavailable(outputs: Path, batch: dict[str, Any]) -> str:
            return "coordinator unavailable\n"

        for name, run in (("failed", self.fleet(failed)), ("missing", self.fleet(missing)),
                          ("unavailable", self.fleet(unavailable, status=75)),
                          ("status", self.fleet(self.complete, status=1)),
                          ("not fetched, status 1", self.fleet(self.not_fetched, status=1))):
            with self.subTest(name), tempfile.TemporaryDirectory() as temporary:
                self.work = Path(temporary)
                self.commands = []
                with self.assertRaisesRegex(SystemExit, "fleet action failed") as failure:
                    self.run_batches(run, self.make_tests(1))
                self.assertEqual(len([c for c in self.commands if "run-action" in c]), 1)
                if name != "unavailable":
                    self.assertEqual(failure.exception.reason,
                                     {"failed": "script", "missing": "status 0",
                                      "status": "status 1", "not fetched, status 1": "status 1"}[name])
                self.assertEqual(runner.completed_tests(self.work), set())

    def not_fetched(self, outputs: Path, batch: dict[str, Any]) -> str:
        return DONE.replace(" done", " missing") + NOT_FETCHED

    def test_a_batch_whose_outputs_did_not_fetch_runs_again(self) -> None:
        attempts = []
        fetch_error = NOT_FETCHED.replace("fetch the outputs", "fetch the results")

        def fetched_second_time(outputs: Path, batch: dict[str, Any]) -> str:
            attempts.append(batch)
            if len(attempts) == 1:
                return DONE.replace(" done", " missing") + fetch_error
            return self.complete(outputs, batch)

        self.run_batches(self.fleet(fetched_second_time), self.make_tests(1), CONFIGURED, jobs=2)
        self.assertEqual(len(attempts), 2)
        self.assertEqual(attempts[0], attempts[1])
        first, second = [c for c in self.commands if "run-action" in c]
        self.assertEqual(first, second)
        self.assertIn(fetch_error, (self.work / "batch-0000" / "hol.1.log").read_text())
        self.assertEqual(runner.completed_tests(self.work), {"t0.sol"})

    def test_a_batch_whose_outputs_never_fetch_fails_after_its_attempts(self) -> None:
        with self.assertRaisesRegex(SystemExit, "fleet action failed") as failure:
            self.run_batches(self.fleet(self.not_fetched), self.make_tests(1))
        self.assertEqual(failure.exception.reason, "status 75")
        self.assertEqual(len([c for c in self.commands if "run-action" in c]), runner.FETCH_ATTEMPTS)
        self.assertEqual(runner.completed_tests(self.work), set())

    def test_a_running_action_past_its_cap_is_stopped_but_a_queued_one_is_not(self) -> None:
        log = self.work / "hol.log"
        prefix = f"holbuild: remote solidity-hol:{runner.CONTEXT}: "
        retried = prefix + "running (unavailable: lease lost), attempts 2, tier high\n"
        for name, text, sleep, expected in (("running", prefix + "running\n", "30", None),
                                            ("retried", retried, "30", None),
                                            ("queued", prefix + "ready\n", "0.5", 0)):
            with self.subTest(name):
                log.write_text(text)
                process = subprocess.Popen(["sleep", sleep])
                self.addCleanup(process.kill)
                self.assertEqual(runner.wait_capped(process, log, 0.2, poll=0.05), expected)
                self.assertIsNotNone(process.poll())

    def test_an_action_past_its_cap_fails_as_timed_out(self) -> None:
        script = runner.BatchScript(runner.HOL_SCRIPT, "tests", "M", seconds=lambda b: 7.0)
        with patch.object(runner, "wait_capped", return_value=None) as wait, \
                self.assertRaises(runner.ActionTimedOut) as failure, holbuild(self.fleet()):
            runner.run_fleet_batch("holbuild", self.work, self.make_tests(1), script)
        self.assertEqual(wait.call_args.args[2], 7.0)
        self.assertEqual(failure.exception.reason, "timeout")

    def no_coordinator(self, outputs: Path, batch: dict[str, Any]) -> str:
        return runner.NO_COORDINATOR + "\n"

    def test_remote_configuration_without_a_coordinator_fails_closed(self) -> None:
        with self.assertRaisesRegex(SystemExit, "remote configuration exists"):
            self.run_batches(self.fleet(self.no_coordinator), self.make_tests(1), CONFIGURED)
        self.assertFalse(any(c[2:3] == ["run"] for c in self.commands))

    def test_older_holbuild_with_remote_configuration_requires_upgrade(self) -> None:
        def old(command: list[str], **kwargs: Any) -> subprocess.CompletedProcess[str]:
            self.commands.append(command)
            return subprocess.CompletedProcess(command, 0, stdout="build run")
        with self.assertRaisesRegex(SystemExit, "upgrade holbuild"):
            self.run_batches(old, self.make_tests(1), CONFIGURED)
        self.assertFalse(any(c[2:3] == ["run"] for c in self.commands))

    def test_coordinator_disappearing_after_the_first_batch_is_fatal(self) -> None:
        def first_only(outputs: Path, batch: dict[str, Any]) -> str:
            if batch["tests"][0]["test"] != "t0.sol":
                return self.no_coordinator(outputs, batch)
            return self.complete(outputs, batch)

        with self.assertRaisesRegex(SystemExit, "coordinator disappeared"):
            self.run_batches(self.fleet(first_only), self.make_tests(runner.BATCH_SIZE + 1))

    def test_only_unconfigured_setups_run_locally(self) -> None:
        def run(command: list[str], **kwargs: Any) -> subprocess.CompletedProcess[str]:
            if command[2:3] != ["run"]:
                return self.fleet(self.no_coordinator)(command, **kwargs)
            self.commands.append(command)
            manifest = Path(kwargs["env"]["SEMANTIC_EXPECTATIONS_MANIFEST"])
            batch = json.loads(manifest.read_text())["tests"]
            self.assertTrue(all(Path(t["artifact"]).is_absolute() for t in batch))
            kwargs["stdout"].write("".join(record(t["test"], kind="complete") for t in batch))
            return subprocess.CompletedProcess(command, 0)
        tests = self.make_tests(runner.BATCH_SIZE + 1)
        self.run_batches(run, tests, jobs=4)
        self.assertEqual(len([c for c in self.commands if "run-action" in c]), 1)
        self.assertEqual(len([c for c in self.commands if c[2:3] == ["run"]]), 2)
        self.assertEqual(runner.completed_tests(self.work), {t["test"] for t in tests})


if __name__ == "__main__":
    unittest.main()
