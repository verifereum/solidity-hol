#!/usr/bin/env python3
"""Export deterministic solc Standard JSON Yul AST artifacts.

The Yul differential harness (tools/run_yul_differential.py) imports the Yul
the pinned compiler itself generated, as a JSON AST rather than as text: solc
emits irAst (the code generator's output) and irOptimizedAst (after the Yul
transformations) into the Standard JSON output, both of which are the tree the
compiler's own converter walks. The ASTs need settings.experimental, which
this exporter sets. Code images retain the compiler's link references.
"""

from __future__ import annotations

import argparse
from collections.abc import Sequence
import json
from pathlib import Path
import sys
from typing import Any

import export_solc_artifacts as exporter

YUL_FORMAT = "solidity-hol-solc-yul-artifact-v2"

OUTPUT_SELECTION: dict[str, dict[str, list[str]]] = {
    "*": {"*": ["irAst", "irOptimizedAst", "evm.deployedBytecode.object",
               "evm.bytecode.object", "evm.deployedBytecode.immutableReferences",
               "evm.legacyAssembly", "evm.bytecode.linkReferences",
               "evm.deployedBytecode.linkReferences"]}
}

# The AST outputs are gated behind this option, which changes no codegen.
EXPERIMENTAL = True


def build_yul_artifact(
    solc: Path, sources: dict[str, str], profile_path: Path | None,
    *, root: Path | None = None, remappings: Sequence[str] = (),
    skip_codegen_source: str | None = None,
) -> dict[str, Any]:
    """The Yul AST artifact of sources given by Standard JSON name and content."""
    family = exporter.ProfileFamily.select(profile_path, root=root)
    if family.optimized_selected:
        family.check_optimizer_pair()
    profile = exporter.read_json(family.selected)
    expected_version = profile.get("compilerVersion")
    settings = profile.get("settings")
    if not isinstance(expected_version, str) or not isinstance(settings, dict):
        raise SystemExit("profile must contain compilerVersion and settings")
    identity = exporter.compiler_identity(solc, expected_version, family.pin)
    try:
        selection = exporter.codegen_output_selection(
            sources.keys(), skip_codegen_source, output_selection=OUTPUT_SELECTION)
    except ValueError as error:
        raise SystemExit(str(error)) from error

    compiler_input = {
        "language": "Solidity",
        "sources": {name: {"content": sources[name]} for name in sorted(sources)},
        "settings": {
            **settings,
            "experimental": EXPERIMENTAL,
            "outputSelection": selection,
        },
    }
    if remappings:
        compiler_input["settings"]["remappings"] = list(remappings)
    compiler_output = exporter.compile_standard_json(solc, compiler_input)
    return {
        "format": YUL_FORMAT,
        "compiler": {"pin": family.pin, "reportedVersion": identity},
        "profile": profile,
        "input": compiler_input,
        "output": compiler_output,
    }


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sources", nargs="+", type=Path)
    parser.add_argument("--solc", required=True, type=Path)
    parser.add_argument("--profile", type=Path)
    parser.add_argument("--output", required=True, type=Path)
    return parser.parse_args()


def build_artifact(solc: Path, source_paths: list[Path], profile_path: Path | None) -> dict[str, Any]:
    sources: dict[str, str] = {}
    for path in source_paths:
        name = exporter.source_name(path)
        if name in sources:
            raise SystemExit(f"duplicate source name: {name}")
        sources[name] = path.read_text(encoding="utf-8")
    return build_yul_artifact(solc, sources, profile_path)


def main() -> None:
    args = parse_args()
    exporter.write_json_atomic(
        args.output, build_artifact(args.solc, args.sources, args.profile)
    )


if __name__ == "__main__":
    sys.exit(main())
