"""Fleet regression for independent bytecode replay after source stops."""

import json
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from export_solc_artifacts import ProfileFamily
from run_differential import CORPUS, ROOT
import run_semantic_expectations as replay


def main() -> None:
    pin = json.loads((ROOT / CORPUS).read_text())["compiler_pin"]
    family = ProfileFamily.select(root=ROOT, pin=pin)
    fixture = "constructor_halt"
    expected_revert = dict(reverted="0x")
    calls = [
        replay.Call(0, "constructor(2)", deploy=True, calldata=f"0x{2:064x}",
                    expected=dict(returned="0x")),
        replay.Call(1, "mark()", signature="mark()", calldata="0x", expected=expected_revert),
    ]
    with tempfile.TemporaryDirectory() as temporary:
        work = Path(temporary)
        replay.run_batches("holbuild", work, [dict(
            test=fixture, source=f"testdata/differential/{fixture}.sol", contract="ConstructorHalt",
            artifact=f"testdata/differential/expected/{fixture}.json", verify_bytecode=True,
            calls=[call.manifest() for call in calls],
        )], family=family)
        rows = [row for path in replay.result_files(work) for row in replay.result_records(path.read_text())
                if "index" in row]
        _, call = replay.classify(calls, {row["index"]: row for row in rows}, verify_bytecode=True)
        assert call["status"] == "not-runnable" and call["bytecode_status"] == "agree", call


if __name__ == "__main__":
    main()
