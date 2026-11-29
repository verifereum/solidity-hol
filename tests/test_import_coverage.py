#!/usr/bin/env python3
"""docs/import-coverage.md against the pinned solc and the importer.

The table has a row for every node kind and attribute value that
testdata/solc-ast-kinds.json lists (tools/solc_ast_kinds.py extracts it from
the solc sources at SOLIDITY_PIN) and quotes, exactly, every message the
importer sources build: each chain of strings joined by ^ that holds one with
a space and a letter, a computed part written …, and each rejected_unless tag
of the source check.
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
SUMMARY = "## Summary"


KEYWORDS = {"abstype", "and", "andalso", "as", "case", "datatype", "do", "else", "end",
            "exception", "fn", "fun", "handle", "if", "in", "let", "local", "of", "op",
            "open", "orelse", "raise", "rec", "then", "type", "val", "while", "with"}


def sml_tokens(text: str) -> list[tuple[str, str]]:
    """The tokens of SML source as (kind, text), comments skipped; a string
    token's text is its contents, gaps joined."""
    tokens, i = [], 0
    while i < len(text):
        c = text[i]
        if text.startswith("(*", i):
            depth, i = 1, i + 2
            while depth:
                if text.startswith("(*", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("*)", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
        elif c.isspace():
            i += 1
        elif c == '"' or text.startswith('#"', i):
            char = c == "#"
            i, chars = i + 1 + char, []
            while text[i] != '"':
                if text[i] == "\\" and text[i + 1].isspace():
                    i = text.index("\\", i + 1) + 1  # a gap: \ whitespace \
                elif text[i] == "\\":
                    chars.append(text[i + 1] if text[i + 1] in '"\\' else text[i:i + 2])
                    i += 2
                else:
                    chars.append(text[i])
                    i += 1
            tokens.append(("word" if char else "str", "".join(chars)))
            i += 1
        elif c in "()[]{},;":
            tokens.append(("punct", c))
            i += 1
        elif m := re.match(r"[\w'.]+", text[i:]):
            tokens.append(("word", m.group()))
            i += m.end()
        else:
            m = re.match(r"[!%&$#+\-/:<=>?@\\~`^|*]+", text[i:])
            tokens.append(("sym", m.group() if m else c))
            i += m.end() if m else 1
    return tokens


def operand_end(tokens: list[tuple[str, str]], i: int, step: int) -> int:
    """The last token, going by step from i, of the operand of ^ around i."""
    opening, closing = ("(", ")") if step > 0 else (")", "(")
    depth, j = 0, i
    while 0 <= j < len(tokens):
        kind, t = tokens[j]
        if (kind, t) == ("punct", opening):
            depth += 1
        elif (kind, t) == ("punct", closing):
            if depth == 0:
                break
            depth -= 1
        elif depth == 0 and (kind in ("sym", "punct") or t in KEYWORDS):
            break
        j += step
    return j - step


def extend(tokens: list[tuple[str, str]], first: int, last: int) -> tuple[int, int]:
    """The ^ chain whose operand spans tokens first..last."""
    while first > 0 and tokens[first - 1] == ("sym", "^"):
        first = operand_end(tokens, first - 2, -1)
    while last + 1 < len(tokens) and tokens[last + 1] == ("sym", "^"):
        last = operand_end(tokens, last + 2, 1)
    return first, last


def closing(tokens: list[tuple[str, str]], i: int) -> int:
    """The index of the parenthesis that closes the one at i."""
    depth = 0
    for j in range(i, len(tokens)):
        depth += {("punct", "("): 1, ("punct", ")"): -1}.get(tokens[j], 0)
        if depth == 0:
            return j
    return len(tokens)


def render(tokens: list[tuple[str, str]], first: int, last: int) -> str:
    """The text of the ^ chain tokens first..last: strings as written, a
    parenthesized chain rendered in place, any other operand written …."""
    parts, start = [], first
    for j in range(first, last + 2):
        if j == last + 1 or (tokens[j] == ("sym", "^") and operand_end(tokens, j - 1, -1) == start):
            a, b = start, j - 1
            if a == b and tokens[a][0] == "str":
                parts.append(tokens[a][1])
            elif tokens[a] == ("punct", "(") and closing(tokens, a) == b:
                parts.append(render(tokens, a + 1, b - 1))
            else:
                parts.append("…")
            start = j + 1
    return "".join(parts)


def message(tokens: list[tuple[str, str]], i: int) -> str:
    """The message the string token i is part of: the ^ chain it is an
    operand of, through parentheses, a computed operand written …, the node
    description that starts most messages dropped."""
    if (operand_end(tokens, i, -1), operand_end(tokens, i, 1)) != (i, i):
        return tokens[i][1]  # an argument of an application
    first, last = extend(tokens, i, i)
    while (0 < first and last + 1 < len(tokens) and tokens[first - 1] == ("punct", "(")
           and tokens[last + 1] == ("punct", ")")
           and extend(tokens, first - 1, last + 1) != (first - 1, last + 1)):
        first, last = extend(tokens, first - 1, last + 1)
    return re.sub(r"^…\s*:\s*", "", " ".join(render(tokens, first, last).split()))


def templates(text: str) -> set[str]:
    """The messages SML source builds: those with a string that has a space
    and a letter (field names, node kinds and type identifiers have no
    space), and "unsupported <what> …" for each decode v "<what>"."""
    tokens = sml_tokens(text)
    whats = {i + 2 for i in range(len(tokens) - 2)
             if tokens[i] == ("word", "decode") and tokens[i + 2][0] == "str"}
    return {message(tokens, i) for i, (kind, t) in enumerate(tokens)
            if kind == "str" and " " in t and re.search(r"[^\W\d_]", t) and i not in whats} | {
        f"unsupported {tokens[i][1]} …" for i in whats}


@dataclass
class Importer:
    reasons: set[str]  # the messages the importer sources build


def importer_sources() -> Importer:
    reasons = set()
    for path in READERS:
        reasons |= templates(path.read_text(encoding="utf-8"))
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
    summary: dict[str, str]  # the Summary's "- <name>: <value>" lines, by name
    repeated: list[str]  # the names of Summary lines given more than once


def parse(doc: str) -> Table:
    table, section = Table([], [], {}, []), ""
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
        elif section == SUMMARY and (m := re.fullmatch(r"- ([^:`]+): (.+)", line)):
            if m.group(1) in table.summary:
                table.repeated.append(m.group(1))
            table.summary[m.group(1)] = m.group(2)
    return table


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
    quotes = [" ".join(q.split()) for q in [q for row in table.rows for q in row.quotes] + table.untied]
    found += [f"importer reason not listed: {r!r}" for r in sorted(importer.reasons - set(quotes))]
    found += [f"quoted reason not in the importer sources: {q!r}"
              for q in sorted(set(quotes) - importer.reasons)]
    found += [f"summary: more than one '- {name}' line" for name in table.repeated]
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
        self.assertIn("importer reason not listed: 'unsupported visibility …'", self.check(doc))

    def test_reason_quoted_only_inside_a_longer_one_fails(self) -> None:
        doc = self.doc.replace("`constant`", "`constants are not supported`")
        self.assertIn("importer reason not listed: 'constant'", self.check(doc))

    def test_quote_not_made_of_importer_reasons_fails(self) -> None:
        for quote in ["ArrayTypeName", "…", "unsupported statement ForStatement",
                      "unsupported statement … constant"]:
            doc = self.doc.replace("| `Throw` | rejected | `", f"| `Throw` | rejected | `{quote}`, `")
            self.assertIn(f"quoted reason not in the importer sources: {quote!r}", self.check(doc))

    def test_imported_row_quoting_a_reason_fails(self) -> None:
        doc = self.doc.replace("| `IndexAccess` | partial |", "| `IndexAccess` | imported |")
        self.assertIn("IndexAccess: imported, but quotes a reason", self.check(doc))

    def test_kinds_of_another_solc_fail(self) -> None:
        kinds = dict(self.kinds, solc="0" * 40)
        self.assertTrue(any("SOLIDITY_PIN" in p for p in self.check(kinds=kinds)))

    def test_templates_join_concatenations(self) -> None:
        source = """(* "no reason" (* "nested reason" *) *)
          fun f v = (require v (c = #"x") "a \\
              \\b c";
            fail (describe v ^ ": no " ^ string_field v "name" ^ " in the source");
            decode v
              "storage location" t s;
            raise Fail ("Error " ^ g "p q");
            fail ((describe v ^ "invalid ") ^ "x in this context"))"""
        self.assertEqual(templates(source), {"a b c", "no … in the source",
                                             "unsupported storage location …", "Error …", "p q",
                                             "…invalid x in this context"})

    def test_repeated_summary_line_fails(self) -> None:
        doc = self.doc.replace("## Summary\n", "## Summary\n\n- importer reasons: 0\n")
        self.assertIn("summary: more than one '- importer reasons' line", self.check(doc))


if __name__ == "__main__":
    unittest.main()
