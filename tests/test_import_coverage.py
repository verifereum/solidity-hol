#!/usr/bin/env python3
"""docs/import-coverage.md against the pinned solc and the importer.

The table has a row for every node kind and attribute value that
testdata/solc-ast-kinds.json lists (tools/solc_ast_kinds.py extracts it from
the solc sources at SOLIDITY_PIN) and quotes every reason the importer
sources can raise, so it can claim no form the importer rejects.
"""

import json
import re
import unittest
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DOC = ROOT / "docs" / "import-coverage.md"
KINDS = ROOT / "testdata" / "solc-ast-kinds.json"
PIN = ROOT / "SOLIDITY_PIN"
# The JSON readers, whose reasons are the messages they raise.
READERS = [ROOT / "syntax" / "solidityImportLib.sml", ROOT / "syntax" / "yulImportLib.sml"]
# The source check of the imported unit, whose reasons are rejected_unless tags.
VALIDATOR = ROOT / "syntax" / "solidityImportScript.sml"

STATUSES = ("imported", "partial", "rejected")
GROUPS = ("Solidity node kinds", "Yul node kinds", "attribute values")
UNTIED = "## Reasons tied to no node kind"


def sml_strings(text: str) -> list[str]:
    """The contents of the string literals of SML source, comments skipped."""
    strings, i = [], 0
    while i < len(text):
        if text.startswith("(*", i):
            depth, i = 1, i + 2
            while depth:
                if text.startswith("(*", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("*)", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
        elif text[i] == '"':
            i, chars = i + 1, []
            while text[i] != '"':
                if text[i] == "\\" and text[i + 1].isspace():
                    i = text.index("\\", i + 1) + 1  # a gap: \ whitespace \
                elif text[i] == "\\":
                    chars.append(text[i:i + 2])
                    i += 2
                else:
                    chars.append(text[i])
                    i += 1
            strings.append("".join(chars))
            i += 1
        else:
            i += 1
    return strings


def normal(s: str) -> str:
    return s.strip(" :,")


@dataclass
class Importer:
    reasons: set[str]  # the reasons the importer raises, and their parts


def importer_sources() -> Importer:
    reasons = set()
    for path in READERS:
        text = path.read_text(encoding="utf-8")
        # A message part has a word and a space; field names, node kinds
        # and type identifiers have no space.
        reasons.update(normal(s) for s in sml_strings(text) if " " in s and re.search("[a-z]", s))
        # decode v what table s raises "unsupported <what> <s>", for a what
        # that may be one word.
        for what in re.findall(r'\bdecode \w+ "([^"]*)"', text):
            reasons.add(f"unsupported {what}")
    # The tags are the last arguments of rejected_unless in the definitions
    # that call it; its own definition and the theorems about it name none.
    definitions = re.findall(r"^Definition (\w+):\n(.*?)^End$",
                             VALIDATOR.read_text(encoding="utf-8"), re.M | re.S)
    for name, body in definitions:
        if name != "rejected_unless_def":
            reasons.update(re.findall(r'\brejected_unless\b[^"]*"([^"]*)"', body))
    return Importer(reasons)


def expected_rows(kinds: dict) -> set[str | tuple[str, str]]:
    return set(kinds["node_kinds"]) | set(kinds["yul_node_kinds"]) | {
        (attribute, value)
        for attribute, values in kinds["attributes"].items() for value in values}


@dataclass
class Row:
    key: str | tuple[str, str]  # a node kind, or an attribute and a value
    status: str
    quotes: list[str]


def cells(line: str) -> list[str]:
    parts = re.split(r"(?<!\\)\|", line.strip())[1:-1]
    return [p.strip().replace("\\|", "|") for p in parts]


def code_spans(text: str) -> list[str]:
    return re.findall(r"`([^`]+)`", text)


@dataclass
class Table:
    rows: list[Row]
    untied: list[str]  # the quoted reasons tied to no node kind
    summary: dict[str, str]  # "- <name>: <value>" lines, by name


def parse(doc: str) -> Table:
    table, section = Table([], [], {}), ""
    for line in doc.splitlines():
        if line.startswith("#"):
            section = line.strip()
        elif line.startswith("|"):
            c = cells(line)
            spans = code_spans(c[0])
            if spans:  # not a header or separator line
                key = spans[0] if len(spans) == 1 else (spans[0], spans[1])
                table.rows.append(Row(key, c[1], code_spans(c[2])))
        elif line.startswith("- ") and section == UNTIED:
            table.untied += code_spans(line)
        elif m := re.fullmatch(r"- ([^:`]+): (.+)", line):
            table.summary[m.group(1)] = m.group(2)
    return table


def split_uses(piece: str, reasons: set[str]) -> set[str]:
    """The reasons used by some split of piece into reasons, spaces between
    them optional; empty when piece has no such split."""
    def steps(i: int) -> list[tuple[int, str | None]]:
        return ([(i + 1, None)] if piece[i] == " " else []) + [
            (i + len(r), r) for r in reasons if piece.startswith(r, i)]
    n = len(piece)
    reached = {0}
    for i in range(n):
        if i in reached:
            reached.update(j for j, _ in steps(i))
    finishing = {n}
    for i in reversed(range(n)):
        if any(j in finishing for j, _ in steps(i)):
            finishing.add(i)
    if 0 not in finishing:
        return set()
    return {r for i in reached if i < n for j, r in steps(i) if r and j in finishing}


def quote_uses(quote: str, importer: Importer) -> set[str]:
    """The reasons quote is built from, each piece between …s split into
    reasons; empty when a piece can't be split or there is no piece."""
    pieces = [p for p in map(normal, quote.split("…")) if p]
    uses = [split_uses(p, importer.reasons) for p in pieces]
    return set().union(*uses) if uses and all(uses) else set()


def group(key: str | tuple[str, str], kinds: dict) -> str:
    if isinstance(key, tuple):
        return "attribute values"
    return "Yul node kinds" if key in kinds["yul_node_kinds"] else "Solidity node kinds"


def problems(doc: str, kinds: dict, pin: str, importer: Importer) -> list[str]:
    found = []
    if kinds["solc"] != pin:
        found.append(f"testdata/solc-ast-kinds.json is for solc {kinds['solc']}, SOLIDITY_PIN "
                     f"is {pin}: run tools/solc_ast_kinds.py --solc <solidity checkout>")
    table = parse(doc)
    keys = [row.key for row in table.rows]
    expected = expected_rows(kinds)
    found += [f"no row for {k}" for k in sorted(map(str, expected - set(keys)))]
    found += [f"a row names no solc node kind or attribute value: {k}"
              for k in sorted(map(str, set(keys) - expected))]
    found += [f"more than one row for {k}" for k in sorted({str(k) for k in keys if keys.count(k) > 1})]
    for row in table.rows:
        if row.status not in STATUSES:
            found.append(f"{row.key}: status {row.status!r} is not one of {', '.join(STATUSES)}")
        elif row.status == "imported" and row.quotes:
            found.append(f"{row.key}: imported, but quotes a reason")
        elif row.status != "imported" and not row.quotes:
            found.append(f"{row.key}: {row.status}, but quotes no reason")
    quotes = [q for row in table.rows for q in row.quotes] + table.untied
    uses = {q: quote_uses(q, importer) for q in set(quotes)}
    listed = set().union(*uses.values())
    found += [f"importer reason not listed: {r!r}" for r in sorted(importer.reasons - listed)]
    found += [f"quoted reason not in the importer sources: {q!r}"
              for q in sorted(uses) if not uses[q]]
    counts = {g: {status: 0 for status in STATUSES} for g in GROUPS}
    for row in table.rows:
        if row.status in STATUSES:
            counts[group(row.key, kinds)][row.status] += 1
    for g in GROUPS:
        line = ", ".join(f"{n} {status}" for status, n in counts[g].items())
        if table.summary.get(g) != line:
            found.append(f"summary: '- {g}: {line}' expected, found {table.summary.get(g)!r}")
    reasons = str(len(set(quotes)))
    if table.summary.get("importer reasons") != reasons:
        found.append(f"summary: '- importer reasons: {reasons}' expected, "
                     f"found {table.summary.get('importer reasons')!r}")
    return found


class ImportCoverageTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.doc = DOC.read_text(encoding="utf-8")
        cls.kinds = json.loads(KINDS.read_text(encoding="utf-8"))
        cls.pin = PIN.read_text(encoding="utf-8").strip()
        cls.importer = importer_sources()

    def check(self, doc: str | None = None, kinds: dict | None = None,
              importer: Importer | None = None) -> list[str]:
        return problems(doc or self.doc, kinds or self.kinds, self.pin, importer or self.importer)

    def test_table_matches_solc_and_importer(self) -> None:
        self.assertEqual(self.check(), [])

    def test_missing_row_fails(self) -> None:
        doc = "\n".join(l for l in self.doc.splitlines() if not l.startswith("| `ForStatement`"))
        self.assertIn("no row for ForStatement", self.check(doc))

    def test_row_for_no_solc_kind_fails(self) -> None:
        kinds = dict(self.kinds, node_kinds=[k for k in self.kinds["node_kinds"] if k != "Throw"])
        self.assertIn("a row names no solc node kind or attribute value: Throw",
                      self.check(kinds=kinds))

    def test_unlisted_reason_fails(self) -> None:
        reason = "loops are not supported"
        importer = Importer(self.importer.reasons | {reason})
        self.assertIn(f"importer reason not listed: {reason!r}", self.check(importer=importer))

    def test_reason_gone_from_importer_fails(self) -> None:
        reason = "array type expressions are not supported"
        importer = Importer(self.importer.reasons - {reason})
        self.assertIn(f"quoted reason not in the importer sources: {reason!r}",
                      self.check(importer=importer))

    def test_dropped_decode_reason_fails(self) -> None:
        doc = self.doc.replace("`unsupported visibility …`, ", "")
        self.assertIn("importer reason not listed: 'unsupported visibility'", self.check(doc))

    def test_reason_quoted_only_inside_a_longer_one_fails(self) -> None:
        doc = self.doc.replace("`constant`", "`constants are not supported`")
        self.assertIn("importer reason not listed: 'constant'", self.check(doc))

    def test_quote_not_made_of_importer_reasons_fails(self) -> None:
        for quote in ["ArrayTypeName", "…", "unsupported statement ForStatement"]:
            doc = self.doc.replace("| `Throw` | rejected | `", f"| `Throw` | rejected | `{quote}`, `")
            self.assertIn(f"quoted reason not in the importer sources: {quote!r}", self.check(doc))

    def test_imported_row_quoting_a_reason_fails(self) -> None:
        doc = self.doc.replace("| `IndexAccess` | partial |", "| `IndexAccess` | imported |")
        self.assertIn("IndexAccess: imported, but quotes a reason", self.check(doc))

    def test_kinds_of_another_solc_fail(self) -> None:
        kinds = dict(self.kinds, solc="0" * 40)
        self.assertTrue(any("SOLIDITY_PIN" in p for p in self.check(kinds=kinds)))

    def test_sml_strings_skip_comments_and_join_gaps(self) -> None:
        self.assertEqual(sml_strings('(* "no" (* "nested" *) *) f "a \\\n   \\b" "c\\"d"'),
                         ["a b", 'c\\"d'])


if __name__ == "__main__":
    unittest.main()
