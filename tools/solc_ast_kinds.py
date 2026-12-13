#!/usr/bin/env python3
"""Extract the solc AST node kinds and kind-valued attributes at SOLIDITY_PIN.

Reads the pinned compiler's own sources (the JSON AST exporter, the AST
classes, the token list, the Yul JSON converter and, for the names the AST
leaves as free strings, the type checker) from a git checkout of solc and writes testdata/solc-ast-kinds.json, which
tests/test_import_coverage.py holds docs/import-coverage.md against.

    python3 tools/solc_ast_kinds.py --solc <solidity checkout>
"""

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

from export_solc_artifacts import ProfileFamily

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "testdata" / "solc-ast-kinds.json"

EXPORTER = "libsolidity/ast/ASTJsonExporter.cpp"
AST = "libsolidity/ast/AST.h"
ENUMS = "libsolidity/ast/ASTEnums.h"
TOKENS = "liblangutil/Token.h"
YUL = "libyul/AsmJsonConverter.cpp"
YUL_OBJECT = "libyul/Object.cpp"
# The names solc admits where the AST gives a free string.
TYPE_CHECKER = "libsolidity/analysis/TypeChecker.cpp"


def body(text, header):
    """The brace-delimited body after the first match of the regex header."""
    match = re.search(header, text)
    if not match:
        raise SystemExit(f"no match for {header!r}")
    start = text.index("{", match.end() - 1)
    depth = 0
    for i in range(start, len(text)):
        depth += {"{": 1, "}": -1}.get(text[i], 0)
        if depth == 0:
            return text[start:i + 1]
    raise SystemExit(f"unbalanced body after {header!r}")


def returns(text, function):
    """The string literals a switch-to-string function returns."""
    return re.findall(r'return\s+"(\w+)"', body(text, rf"\b{function}\s*\([^)]*\)[^{{;]*\{{"))


def assigned(text, header, key):
    """The string literals assigned to the JSON field key in a function body."""
    b = body(text, header)
    return re.findall(rf'"{key}"\s*\]\s*=\s*"(\w+)"', b) + \
        re.findall(rf'\(\s*"{key}"\s*,\s*"(\w+)"\s*\)', b)


def token_list(text):
    """TOKEN_LIST in order: (name, string or None)."""
    return [(name, string)
            for name, string in re.findall(r'\b[TK]\((\w+),\s*(?:"([^"]*)"|nullptr)', text)]


def token_set(text, predicate):
    """The token strings for which TokenTraits::predicate holds, read from its
    definition: a disjunction of `Token::A <= op && op <= Token::B` ranges
    (`<` for an exclusive end) and `op == Token::C` tests."""
    match = re.search(rf"\b{predicate}\(Token (\w+)\)\s*\{{\s*return (.*?);\s*\}}", text, re.S)
    if not match:
        raise SystemExit(f"no TokenTraits::{predicate}")
    var, expr = match.groups()
    tokens = token_list(text)
    index = {name: i for i, (name, _) in enumerate(tokens)}
    chosen = set()
    for disjunct in expr.split("||"):
        low, high = 0, len(tokens)
        for conjunct in disjunct.split("&&"):
            c = conjunct.strip().strip("()").strip()
            if m := re.fullmatch(rf"Token::(\w+) (<=|<) {var}|{var} (>=|>) Token::(\w+)", c):
                name = m.group(1) or m.group(4)
                low = max(low, index[name] + (1 if (m.group(2) or m.group(3)) in "<>" else 0))
            elif m := re.fullmatch(rf"{var} (<=|<) Token::(\w+)|Token::(\w+) (>=|>) {var}", c):
                name = m.group(2) or m.group(3)
                high = min(high, index[name] + (0 if (m.group(1) or m.group(4)) in "<>" else 1))
            elif m := re.fullmatch(rf"{var} == Token::(\w+)", c):
                low, high = max(low, index[m.group(1)]), min(high, index[m.group(1)] + 1)
            else:
                raise SystemExit(f"TokenTraits::{predicate}: unreadable test {c!r}")
        chosen.update(range(low, high))
    return [tokens[i][1] for i in sorted(chosen)]


def extract(read):
    exporter, ast, enums, tokens = read(EXPORTER), read(AST), read(ENUMS), read(TOKENS)
    yul, yul_object, checker = read(YUL), read(YUL_OBJECT), read(TYPE_CHECKER)
    token_string = dict(token_list(tokens))

    node_kinds = set()
    for call in re.finditer(r"setJsonNode\(\s*_node,(.*?)(?:,\s*\{|,\s*std::move|\);)", exporter, re.S):
        node_kinds.update(re.findall(r'"(\w+)"', call.group(1)))
    yul_kinds = set(re.findall(r'createAstNode\([^;]*?"(Yul\w+)"\)', yul)) | \
        set(re.findall(r'\["nodeType"\]\s*=\s*"(Yul\w+)"', yul_object))

    function_kinds = [token_string[t] for t in re.findall(
        r"_kind == Token::(\w+)", body(ast, r"class FunctionDefinition\b[^;{]*\{"))]
    function_kinds += re.findall(r'"(freeFunction)"', body(exporter, r"visit\(FunctionDefinition const& _node\)"))

    suffixes = re.search(r"std::set<std::string>\{([^}]*)\}\)\.count\(suffix\)", checker)
    # The empty catch name, catch { ... } or catch (bytes memory ...), is written "".
    catch_names = [n or '""' for n in re.findall(r'clause\.errorName\(\) == "(\w*)"', checker)]
    visibilities = returns(ast, "visibilityToString")
    state_mutabilities = returns(enums, "stateMutabilityToString")
    attributes = {
        "Assignment.operator": token_set(tokens, "isAssignmentOp"),
        "BinaryOperation.operator": [t for t in token_set(tokens, "isBinaryOp") if t != ","]
        + token_set(tokens, "isCompareOp"),
        "ContractDefinition.contractKind": returns(exporter, "contractKind"),
        "FunctionCall.kind": returns(exporter, "functionCallKind"),
        "FunctionCallOptions.names": re.findall(r'name == "(\w+)"', body(
            checker, r"bool TypeChecker::visit\(FunctionCallOptions const& _functionCallOptions\)")),
        "FunctionDefinition.kind": function_kinds,
        "ElementaryTypeName.stateMutability": state_mutabilities,
        "FunctionDefinition.stateMutability": state_mutabilities,
        "FunctionDefinition.visibility": visibilities,
        "FunctionTypeName.visibility": visibilities,
        "InlineAssembly.externalReferences.suffix":
            re.findall(r'"(\w+)"', suffixes.group(1)) if suffixes else [],
        "Literal.kind": returns(exporter, "literalTokenKind"),
        "Literal.subdenomination": token_set(tokens, "isEtherSubdenomination")
        + token_set(tokens, "isTimeSubdenomination"),
        "ModifierInvocation.kind": assigned(exporter, r"visit\(ModifierInvocation const& _node\)", "kind"),
        "TryCatchClause.errorName": catch_names,
        "UnaryOperation.operator": token_set(tokens, "isUnaryOp"),
        "VariableDeclaration.mutability": returns(ast, "mutabilityToString"),
        "VariableDeclaration.storageLocation": returns(exporter, "location"),
        "VariableDeclaration.visibility": visibilities,
        "YulLiteral.kind": assigned(yul, r"operator\(\)\(Literal const& _node\)", "kind"),
    }
    for name, values in [("node kinds", node_kinds), ("Yul node kinds", yul_kinds), *attributes.items()]:
        if not values:
            raise SystemExit(f"{name}: nothing extracted")
    return {
        "node_kinds": sorted(node_kinds),
        "yul_node_kinds": sorted(yul_kinds),
        "attributes": {k: sorted(set(v)) for k, v in attributes.items()},
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--solc", type=Path, required=True,
                        help="a git checkout containing the selected Solidity commit")
    parser.add_argument("--profile", type=Path, help="compiler profile to extract")
    parser.add_argument("--output", type=Path, default=OUTPUT)
    args = parser.parse_args()
    family = ProfileFamily.select(args.profile)
    if family.opt_in_pin and args.output.resolve() == OUTPUT.resolve():
        parser.error("an opt-in profile needs a separate --output")
    pin = family.pin

    def read(path: str) -> str:
        return subprocess.run(["git", "-C", str(args.solc), "show", f"{pin}:{path}"],
                              check=True, capture_output=True, text=True).stdout

    data = {"solc": pin,
            "sources": [EXPORTER, AST, ENUMS, TOKENS, YUL, YUL_OBJECT, TYPE_CHECKER],
            **extract(read)}
    args.output.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    print(f"{args.output}: {len(data['node_kinds'])} node kinds, "
          f"{len(data['yul_node_kinds'])} Yul node kinds, "
          f"{sum(map(len, data['attributes'].values()))} attribute values")


if __name__ == "__main__":
    sys.exit(main())
