#!/usr/bin/env python3
"""Export deterministic solc Standard JSON artifacts for frontend study."""

from __future__ import annotations

import argparse
from collections.abc import Sequence
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_PROFILE = ROOT / "profiles" / "solc-0.8.37-via-ir-osaka.json"
OPTIMIZED_PROFILE = ROOT / "profiles" / "solc-0.8.37-via-ir-osaka-optimized.json"
PIN_FILE = ROOT / "SOLIDITY_PIN"
VERSION_RE = re.compile(r"Version:\s*(\d+\.\d+\.\d+)\+commit\.([0-9a-fA-F]+)")
PIN_RE = re.compile(r"[0-9a-f]{40}")


@dataclass(frozen=True)
class ProfileFamily:
    pin: str
    unoptimized: Path
    optimized: Path
    primary_pin_file: Path | None = None
    optimized_selected: bool = False

    @classmethod
    def select(cls, path: Path | None = None, *, root: Path | None = None) -> ProfileFamily:
        root = (root or ROOT).resolve()
        profiles = root / "profiles"
        legacy = profiles / DEFAULT_PROFILE.name
        legacy_optimized = profiles / OPTIMIZED_PROFILE.name
        path = path.resolve() if path is not None else None
        if path is None or path in (legacy, legacy_optimized):
            pin_file = root / PIN_FILE.name
            pin = pin_file.read_text(encoding="ascii").strip()
            if PIN_RE.fullmatch(pin) is None:
                raise SystemExit(f"{pin_file} must contain one lowercase 40-character SHA")
            directory = profiles / pin
            optimized_selected = path == legacy_optimized
            if not directory.is_dir():
                return cls(pin, legacy, legacy_optimized, pin_file,
                           optimized_selected=optimized_selected)
        else:
            directory = path.parent
            pin = directory.name
            if (directory.parent != profiles or PIN_RE.fullmatch(pin) is None
                    or path.name not in ("unoptimized.json", "optimized.json")):
                raise SystemExit(f"profile is not a configured compiler profile: {path}")
            pin_file = None
            optimized_selected = path.name == "optimized.json"
        return cls(pin, directory / "unoptimized.json", directory / "optimized.json",
                   pin_file, optimized_selected=optimized_selected)

    @property
    def selected(self) -> Path:
        return self.optimized if self.optimized_selected else self.unoptimized

    def check_optimizer_pair(self) -> None:
        initial = read_json(self.unoptimized)
        if initial["settings"]["optimizer"]["enabled"] is False:
            initial["settings"]["optimizer"]["enabled"] = True
            if json_text(initial) == json_text(read_json(self.optimized)):
                return
        raise SystemExit("profiles must have optimizer.enabled off/on and no other differences")

    @property
    def opt_in_pin(self) -> str | None:
        return self.pin if self.primary_pin_file is None else None

    @property
    def report_id(self) -> str:
        return (f"{self.pin}/unoptimized" if self.unoptimized.name == "unoptimized.json"
                else self.unoptimized.stem)

    def stage(self, directory: Path) -> list[Path]:
        sources = [self.unoptimized, self.optimized]
        if self.primary_pin_file is not None:
            sources.insert(0, self.primary_pin_file)
        root = self.primary_pin_file.parent if self.primary_pin_file else self.unoptimized.parents[2]
        targets = []
        for source in sources:
            target = directory / source.relative_to(root)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
            targets.append(target)
        return targets

    def check_corpus_revision(self, solidity: Path) -> None:
        revision = subprocess.check_output(
            ["git", "-C", str(solidity), "rev-parse", "HEAD"], text=True
        ).strip()
        if revision != self.pin:
            raise SystemExit(f"test corpus revision {revision} differs from pin {self.pin}")

OUTPUT_SELECTION: dict[str, dict[str, list[str]]] = {
    "*": {
        "": ["ast"],
        "*": [
            "abi",
            "storageLayout",
            "transientStorageLayout",
            "evm.bytecode.object",
            "evm.deployedBytecode.object",
            "evm.deployedBytecode.immutableReferences",
            "evm.methodIdentifiers",
        ],
    }
}


def read_json(path: Path) -> Any:
    with path.open(encoding="utf-8") as stream:
        return json.load(stream)


def compiler_identity(solc: Path, expected_version: str, pin: str) -> str:
    try:
        proc = subprocess.run(
            [str(solc), "--version"],
            check=True,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
    except (OSError, subprocess.CalledProcessError) as error:
        raise SystemExit(f"could not run {solc}: {error}") from error

    text = proc.stdout + proc.stderr
    match = VERSION_RE.search(text)
    if match is None:
        raise SystemExit(f"could not parse compiler identity from {solc} --version:\n{text}")
    version, reported_commit = match.groups()
    if version != expected_version:
        raise SystemExit(
            f"compiler version mismatch: expected {expected_version}, reported {version}"
        )
    if not pin.lower().startswith(reported_commit.lower()) or len(reported_commit) < 8:
        raise SystemExit(
            f"compiler commit mismatch: pin is {pin}, compiler reports {reported_commit}"
        )
    return text.strip()


def source_name(path: Path) -> str:
    resolved = path.resolve()
    try:
        return resolved.relative_to(ROOT).as_posix()
    except ValueError as error:
        raise SystemExit(f"source is outside the repository: {path}") from error


def stack_depth_errors(errors: Any) -> bool:
    """Whether every diagnostic is a compiler stack-depth failure."""
    return isinstance(errors, list) and bool(errors) and all(
        isinstance(error, dict)
        and error.get("severity") == "error"
        and error.get("type") in {"YulException", "CompilerError"}
        and isinstance(error.get("message"), str)
        and any(text in error["message"].lower()
                for text in ("stack too deep", "too deep in the stack"))
        for error in errors
    )


class CompilationError(SystemExit):
    """A solc diagnostic failure, retaining structured errors for the fallback."""

    def __init__(self, errors: list[dict[str, Any]]) -> None:
        self.errors = errors
        messages = "\n\n".join(
            error.get("formattedMessage", json.dumps(error, sort_keys=True))
            for error in errors
        )
        super().__init__(f"solc reported compilation errors:\n{messages}")


def compile_standard_json(solc: Path, compiler_input: dict[str, Any]) -> dict[str, Any]:
    proc = subprocess.run(
        [str(solc), "--standard-json"],
        input=json.dumps(compiler_input, sort_keys=True, separators=(",", ":")),
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    if proc.returncode != 0:
        raise SystemExit(f"solc exited with status {proc.returncode}:\n{proc.stderr}")
    try:
        output = json.loads(proc.stdout)
    except json.JSONDecodeError as error:
        raise SystemExit(f"solc did not produce JSON:\n{proc.stdout}\n{proc.stderr}") from error

    errors = [
        diagnostic
        for diagnostic in output.get("errors", [])
        if diagnostic.get("severity") == "error"
    ]
    if errors:
        raise CompilationError(errors)
    return output


def json_text(value: Any) -> str:
    return json.dumps(value, indent=2, sort_keys=True) + "\n"


def library_addresses(output: dict[str, Any]) -> dict[str, dict[str, str]]:
    """The compilation-wide AST IDs give libraries distinct, reproducible links."""
    return {
        source: {node["name"]: f"0x{0x100000 + node['id']:040x}" for node in libraries}
        for source, value in output.get("sources", {}).items()
        if (libraries := [node for node in value["ast"]["nodes"]
                          if node.get("nodeType") == "ContractDefinition"
                          and node.get("contractKind") == "library"])
    }


def needs_linking(output: dict[str, Any]) -> bool:
    return any("__$" in evm.get(kind, {}).get("object", "")
               for contracts in output.get("contracts", {}).values()
               for contract in contracts.values()
               for evm in [contract.get("evm", {})]
               for kind in ("bytecode", "deployedBytecode"))


def write_json_atomic(path: Path, value: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, temporary_name = tempfile.mkstemp(prefix=f".{path.name}.", dir=path.parent)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as stream:
            stream.write(json_text(value))
        os.replace(temporary_name, path)
    except BaseException:
        try:
            os.unlink(temporary_name)
        except FileNotFoundError:
            pass
        raise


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
        name = source_name(path)
        if name in sources:
            raise SystemExit(f"duplicate source name: {name}")
        sources[name] = path.read_text(encoding="utf-8")
    return build_artifact_from_sources(solc, sources, profile_path)


def build_artifact_from_sources(
    solc: Path, sources: dict[str, str], profile_path: Path | None,
    remappings: Sequence[str] = (),
) -> dict[str, Any]:
    """Compile named sources with optional solc import remappings."""
    family = ProfileFamily.select(profile_path)
    if family.optimized_selected:
        raise SystemExit("source artifacts must start with the pinned unoptimized profile")
    profile = read_json(family.unoptimized)
    expected_version = profile.get("compilerVersion")
    settings = profile.get("settings")
    if not isinstance(expected_version, str) or not isinstance(settings, dict):
        raise SystemExit("profile must contain compilerVersion and settings")
    identity = compiler_identity(solc, expected_version, family.pin)

    compiler_input = {
        "language": "Solidity",
        "sources": {name: {"content": sources[name]} for name in sorted(sources)},
        "settings": {**settings, "outputSelection": OUTPUT_SELECTION},
    }
    if remappings:
        compiler_input["settings"]["remappings"] = list(remappings)
    failure = None
    try:
        compiler_output = compile_standard_json(solc, compiler_input)
    except CompilationError as error:
        if not stack_depth_errors(error.errors):
            raise
        failure = {"profile": profile, "errors": error.errors}
        family.check_optimizer_pair()
        profile = read_json(family.optimized)
        compiler_input["settings"] = {
            **compiler_input["settings"], **profile["settings"],
        }
        compiler_output = compile_standard_json(solc, compiler_input)
    if needs_linking(compiler_output):
        compiler_input["settings"]["libraries"] = library_addresses(compiler_output)
        compiler_output = compile_standard_json(solc, compiler_input)
    artifact = {
        "format": "solidity-hol-solc-artifact-v1",
        "compiler": {
            "pin": family.pin,
            "reportedVersion": identity,
        },
        "profile": profile,
        "input": compiler_input,
        "output": compiler_output,
    }
    if failure is not None:
        artifact["unoptimizedFailure"] = failure
    return artifact


def main() -> None:
    args = parse_args()
    write_json_atomic(args.output, build_artifact(args.solc, args.sources, args.profile))


if __name__ == "__main__":
    main()
