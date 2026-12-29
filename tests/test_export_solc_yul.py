#!/usr/bin/env python3

import json
from pathlib import Path
import sys
import tempfile
import textwrap
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import export_solc_artifacts as exporter
import export_solc_yul as yul_exporter  # noqa: E402

SOURCE = "testdata/differential/shadowed_builtins.sol"
PROFILE = exporter.ProfileFamily.select(pin="ce47f2c8e97779e7df8b844648d3c14f6e4af292")
OPTIMIZER_OFF = PROFILE.unoptimized
OPTIMIZER_ON = PROFILE.optimized


class ExportTests(unittest.TestCase):
    def fake_solc(self, directory: Path, output: dict) -> Path:
        path = directory / "solc"
        path.write_text(
            textwrap.dedent(
                f"""\
                #!{sys.executable}
                import json
                import sys
                if "--version" in sys.argv:
                    print("Version: 0.8.39+commit."
                          "{OPTIMIZER_OFF.parent.name[:8]}"
                          ".Linux.g++")
                else:
                    json.load(sys.stdin)
                    json.dump({output!r}, sys.stdout)
                """
            ),
            encoding="utf-8",
        )
        path.chmod(0o755)
        return path

    def build(self, directory: Path, profile: Path) -> dict:
        solc = self.fake_solc(directory, {"contracts": {}, "sources": {}})
        return yul_exporter.build_yul_artifact(
            solc,
            {SOURCE: (ROOT / SOURCE).read_text(encoding="utf-8")},
            profile,
        )

    def test_requests_the_ast_and_relocation_inputs(self) -> None:
        """The harness uses the ASTs for code and assembly items for relocations."""
        with tempfile.TemporaryDirectory() as temporary:
            artifact = self.build(Path(temporary), OPTIMIZER_OFF)
        settings = artifact["input"]["settings"]
        self.assertIs(settings["experimental"], True)
        self.assertEqual(
            settings["outputSelection"],
            {"*": {"*": ["irAst", "irOptimizedAst", "evm.deployedBytecode.object",
                           "evm.bytecode.object", "evm.deployedBytecode.immutableReferences",
                           "evm.legacyAssembly", "evm.bytecode.linkReferences",
                           "evm.deployedBytecode.linkReferences"]}},
        )

    def test_the_profile_is_the_only_other_setting(self) -> None:
        """The exporter adds the experimental flag and nothing else, so the
        artifact records the profile it was given."""
        with tempfile.TemporaryDirectory() as temporary:
            artifact = self.build(Path(temporary), OPTIMIZER_OFF)
        profile = json.loads(OPTIMIZER_OFF.read_text(encoding="utf-8"))
        self.assertEqual(artifact["profile"], profile)
        self.assertEqual(
            {key: value for key, value in artifact["input"]["settings"].items()
             if key != "outputSelection"},
            {**profile["settings"], "experimental": True},
        )


class ProfileTests(unittest.TestCase):
    def test_the_two_stages_differ_only_in_the_optimizer(self) -> None:
        """The harness compares ir-optimized with the production build, so the
        only difference between the compiles may be the optimizer."""
        pairs = [(OPTIMIZER_OFF, OPTIMIZER_ON), *(
            (p, p.with_name("optimized.json")) for p in (ROOT / "profiles").glob("*/unoptimized.json")
        )]
        for off_path, on_path in pairs:
            with self.subTest(profile=off_path):
                off = json.loads(off_path.read_text(encoding="utf-8"))
                on = json.loads(on_path.read_text(encoding="utf-8"))
                self.assertEqual(off["settings"]["optimizer"], {"enabled": False, "runs": 200})
                self.assertEqual(on["settings"]["optimizer"], {"enabled": True, "runs": 200})
                on["settings"]["optimizer"]["enabled"] = False
                self.assertEqual(off, on)


if __name__ == "__main__":
    unittest.main()
