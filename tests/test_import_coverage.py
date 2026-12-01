#!/usr/bin/env python3
"""docs/import-coverage.md against the pinned solc and the importer.

The table has a row for every node kind and attribute value that
testdata/solc-ast-kinds.json lists (tools/solc_ast_kinds.py extracts it from
the solc sources at SOLIDITY_PIN) and quotes, exactly, every message the
importer sources build: each chain of strings joined by ^ that holds one with
a space and a letter, a computed part written …, and each rejected_unless tag
of the source check.

Exclusions record evidence for every site of a reason under the checked
compiler pin and profiles. A new use of an excluded message requires review.
"""

import hashlib
import json
import re
import unittest
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DOC = ROOT / "docs" / "import-coverage.md"
KINDS = ROOT / "testdata" / "solc-ast-kinds.json"
PIN = ROOT / "SOLIDITY_PIN"
PROFILES = ROOT / "profiles"
# The JSON readers, whose reasons are the messages they raise.
READERS = [ROOT / "syntax" / "solidityImportLib.sml", ROOT / "syntax" / "yulImportLib.sml"]
# The source check of the imported unit, whose reasons are rejected_unless tags.
VALIDATOR = ROOT / "syntax" / "solidityImportScript.sml"

STATUSES = ("imported", "partial", "rejected")
GROUPS = ("Solidity node kinds", "Yul node kinds", "attribute values")
UNTIED = "## Reasons tied to no node kind"
SUMMARY = "## Summary"
EXCLUDED = "## Reasons excluded on pinned compiler output"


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


def message(tokens: list[tuple[str, str]], i: int) -> tuple[tuple[int, int], str]:
    """The span and message the string token i is part of: the ^ chain it is an
    operand of, through parentheses, a computed operand written …, the node
    description that starts most messages dropped."""
    if (operand_end(tokens, i, -1), operand_end(tokens, i, 1)) != (i, i):
        return (i, i), tokens[i][1]  # an argument of an application
    first, last = extend(tokens, i, i)
    while (0 < first and last + 1 < len(tokens) and tokens[first - 1] == ("punct", "(")
           and tokens[last + 1] == ("punct", ")")
           and extend(tokens, first - 1, last + 1) != (first - 1, last + 1)):
        first, last = extend(tokens, first - 1, last + 1)
    return (first, last), re.sub(r"^…\s*:\s*", "", " ".join(render(tokens, first, last).split()))


def decoder_labels(tokens: list[tuple[str, str]]) -> set[int]:
    labels = set()
    for i, token in enumerate(tokens):
        if token != ("word", "decode"):
            continue
        if i > 0 and tokens[i - 1] in {("word", "fun"), ("word", "and")}:
            continue
        first = i + 1
        if first < len(tokens) and tokens[first] == ("punct", "("):
            first = closing(tokens, first)
        label = last = first + 1
        if label < len(tokens) and tokens[label] == ("punct", "("):
            last = closing(tokens, label)
            while (label < last < len(tokens) and tokens[label] == ("punct", "(")
                   and tokens[last] == ("punct", ")")):
                label, last = label + 1, last - 1
        if label >= len(tokens) or label != last or tokens[label][0] != "str":
            raise ValueError("decode site needs a literal label for the coverage inventory")
        labels.add(label)
    return labels


def templates(text: str) -> Counter[str]:
    """Count the source sites that build each message. Count a concatenated
    string once, even if several operands match the message heuristic.

    The messages are those with a string that has a space
    and a letter (field names, node kinds and type identifiers have no
    space), and "unsupported <what> …" for each decode call with a literal label."""
    tokens = sml_tokens(text)
    whats = decoder_labels(tokens)
    sites = dict(message(tokens, i) for i, (kind, t) in enumerate(tokens)
                 if kind == "str" and " " in t and re.search(r"[^\W\d_]", t) and i not in whats)
    reasons = Counter(sites.values())
    reasons.update(f"unsupported {tokens[i][1]} …" for i in whats)
    return reasons


@dataclass
class Importer:
    reasons: Counter[str]  # the messages and their source-site counts


def importer_sources() -> Importer:
    reasons: Counter[str] = Counter()
    for path in READERS:
        reasons.update(templates(path.read_text(encoding="utf-8")))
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


@dataclass
class Exclusion:
    reason: str
    site_count: str
    evidence: str


def cells(line: str) -> list[str]:
    parts = re.split(r"(?<!\\)\|", line.strip())[1:-1]
    return [p.strip().replace("\\|", "|") for p in parts]


def code_spans(text: str) -> list[str]:
    return re.findall(r"`([^`]+)`", text)


def reason_spans(text: str) -> list[str]:
    return [" ".join(reason.split()) for reason in code_spans(text)]


@dataclass
class Table:
    rows: list[Row]
    untied: list[str]  # the quoted reasons tied to no node kind
    summary: dict[str, str]  # the Summary's "- <name>: <value>" lines, by name
    repeated: list[str]  # the names of Summary lines given more than once
    exclusions: list[Exclusion]
    exclusion_scope: list[list[str]]
    malformed_exclusions: list[str]


def parse(doc: str) -> Table:
    table, section = Table([], [], {}, [], [], [], []), ""
    for line in doc.splitlines():
        if line.startswith("#"):
            section = line.strip()
        elif section == EXCLUDED and line.startswith("Checked scope:"):
            table.exclusion_scope.append(code_spans(line))
        elif section == EXCLUDED and line.startswith("| `"):
            c = cells(line)
            if len(c) != 3 or not (reason := re.fullmatch(r"`([^`]+)`", c[0])):
                table.malformed_exclusions.append(line)
            else:
                table.exclusions.append(Exclusion(reason.group(1), c[1], c[2]))
        elif line.startswith("|") and section != EXCLUDED:
            c = cells(line)
            spans = code_spans(c[0])
            if spans:  # not a header or separator line
                key = spans[0] if len(spans) == 1 else (spans[0], spans[1])
                table.rows.append(Row(key, c[1], reason_spans(c[2])))
        elif line.startswith("- ") and section == UNTIED:
            table.untied += reason_spans(line)
        elif section == SUMMARY and (m := re.fullmatch(r"- ([^:`]+): (.+)", line)):
            if m.group(1) in table.summary:
                table.repeated.append(m.group(1))
            table.summary[m.group(1)] = m.group(2)
    return table


def group(key: str | tuple[str, str], kinds: dict) -> str:
    if isinstance(key, tuple):
        return "attribute values"
    return "Yul node kinds" if key in kinds["yul_node_kinds"] else "Solidity node kinds"


def problems(doc: str, kinds: dict, pin: str, profiles: set[str], importer: Importer) -> list[str]:
    found = []
    if kinds["solc"] != pin:
        found.append(f"testdata/solc-ast-kinds.json is for solc {kinds['solc']}, SOLIDITY_PIN "
                     f"is {pin}: run tools/solc_ast_kinds.py --solc <solidity checkout>")
    doc = re.sub(r"<!--.*?(?:-->|\Z)|^ {0,3}(`{3,}|~{3,})[^\n]*\n.*?(?:^ {0,3}\1[ \t]*$|\Z)",
                 "", doc, flags=re.M | re.S)
    table = parse(doc)
    if (len(table.exclusion_scope) != 1
            or table.exclusion_scope[0][:1] != [pin]
            or sorted(table.exclusion_scope[0][1:]) != sorted(profiles)):
        found.append("exclusions: checked scope must name SOLIDITY_PIN and the checked profiles")
    found += [f"exclusions: malformed row {line!r}" for line in table.malformed_exclusions]
    definitions = re.findall(r"(?m)^ {0,3}\[([\w-]+)\]:[ \t]*(.*)$", doc)
    definition_counts = Counter(label.casefold() for label, _ in definitions)
    pin_target = re.compile(rf"https://github\.com/ethereum/solidity/blob/{pin}/\S+#L\d+(?:-L\d+)?")
    compiler_refs = {label.casefold() for label, target in definitions
                     if definition_counts[label.casefold()] == 1 and pin_target.fullmatch(target)}
    excluded = set()
    for entry in table.exclusions:
        reason = entry.reason
        if reason in excluded:
            found.append(f"exclusions: duplicate reason {reason!r}")
        excluded.add(reason)
        if reason not in importer.reasons:
            found.append(f"exclusions: unknown reason {reason!r}")
        elif entry.site_count != str(importer.reasons[reason]):
            found.append(f"exclusions: {reason!r} has {importer.reasons[reason]} sites, "
                         f"evidence covers {entry.site_count}")
        references = {label.casefold() for label in re.findall(r"\]\[([\w-]+)\]", entry.evidence)}
        if not references or not references <= compiler_refs:
            found.append(f"exclusions: no valid pinned source citation for {reason!r}")
    keys = [row.key for row in table.rows]
    expected = expected_rows(kinds)
    found += [f"no row for {k}" for k in sorted(map(str, expected - set(keys)))]
    found += [f"a row names no solc node kind or attribute value: {k}"
              for k in sorted(map(str, set(keys) - expected))]
    found += [f"more than one row for {k}" for k in sorted({str(k) for k in keys if keys.count(k) > 1})]
    for row in table.rows:
        active = set(row.quotes) - excluded
        if row.status not in STATUSES:
            found.append(f"{row.key}: status {row.status!r} is not one of {', '.join(STATUSES)}")
        elif row.status == "imported" and active:
            found.append(f"{row.key}: imported, but quotes an active reason")
        elif row.status != "imported" and not active:
            found.append(f"{row.key}: {row.status}, but quotes no active reason")
    known = set(importer.reasons)
    quoted = {quote for row in table.rows for quote in row.quotes} | set(table.untied)
    found += [f"importer reason not listed: {r!r}" for r in sorted(known - quoted)]
    found += [f"quoted reason not in the importer sources: {q!r}"
              for q in sorted(quoted - known)]
    found += [f"summary: more than one '- {name}' line" for name in table.repeated]
    counts = {g: {status: 0 for status in STATUSES} for g in GROUPS}
    for row in table.rows:
        if row.status in STATUSES:
            counts[group(row.key, kinds)][row.status] += 1
    for g in GROUPS:
        line = ", ".join(f"{n} {status}" for status, n in counts[g].items())
        if table.summary.get(g) != line:
            found.append(f"summary: '- {g}: {line}' expected, found {table.summary.get(g)!r}")
    for name, count in (("importer reasons", len(quoted)),
                        ("active importer reasons", len(quoted - excluded)),
                        ("excluded importer reasons", len(quoted & excluded))):
        if table.summary.get(name) != str(count):
            found.append(f"summary: '- {name}: {count}' expected, found {table.summary.get(name)!r}")
    return found


class ImportCoverageTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.doc = DOC.read_text(encoding="utf-8")
        cls.kinds = json.loads(KINDS.read_text(encoding="utf-8"))
        cls.pin = PIN.read_text(encoding="utf-8").strip()
        cls.profiles = {f"{path.name}@{hashlib.sha256(path.read_bytes()).hexdigest()}"
                        for path in PROFILES.glob("*.json")}
        cls.importer = importer_sources()

    def check(self, doc: str | None = None, kinds: dict | None = None,
              importer: Importer | None = None) -> list[str]:
        return problems(doc or self.doc, kinds or self.kinds, self.pin, self.profiles,
                        importer or self.importer)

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
        importer = Importer(self.importer.reasons + Counter({reason: 1}))
        self.assertIn(f"importer reason not listed: {reason!r}", self.check(importer=importer))

    def test_reason_gone_from_importer_fails(self) -> None:
        reason = "array type expressions are not supported"
        importer = Importer(self.importer.reasons - Counter({reason: self.importer.reasons[reason]}))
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
            doc = self.doc.replace("| `ForStatement` | imported | |", f"| `ForStatement` | imported | `{quote}` |")
            self.assertIn(f"quoted reason not in the importer sources: {quote!r}", self.check(doc))

    def test_imported_row_quoting_a_reason_fails(self) -> None:
        doc = self.doc.replace("| `IndexAccess` | partial |", "| `IndexAccess` | imported |")
        self.assertIn("IndexAccess: imported, but quotes an active reason", self.check(doc))

    def test_imported_row_requires_its_reason_to_stay_excluded(self) -> None:
        reason = "unsupported function type visibility"
        doc = "\n".join(line for line in self.doc.splitlines()
                        if not line.startswith(f"| `{reason}` |"))
        self.assertIn("FunctionTypeName: imported, but quotes an active reason", self.check(doc))

    def test_spacing_does_not_turn_an_excluded_quote_active(self) -> None:
        doc = self.doc.replace(
            "| `FunctionTypeName` | imported | `unsupported function type visibility`",
            "| `FunctionTypeName` | partial | `unsupported  function type visibility`",
        )
        self.assertIn("FunctionTypeName: partial, but quotes no active reason", self.check(doc))

    def test_exclusion_requires_evidence_at_the_current_pin(self) -> None:
        doc = self.doc.replace("/blob/" + self.pin + "/", "/blob/" + "0" * 40 + "/")
        self.assertIn("exclusions: no valid pinned source citation for 'unsupported statement …'",
                      self.check(doc))

    def test_a_duplicate_reference_cannot_shadow_the_compiler_citation(self) -> None:
        doc = self.doc.replace("[conversion]:", "[CONVERSION]: https://example.com/x\n[conversion]:")
        self.assertIn("exclusions: no valid pinned source citation for 'a conversion takes one argument'",
                      self.check(doc))

    def test_a_hidden_reference_cannot_supply_a_compiler_citation(self) -> None:
        definition = next(line for line in self.doc.splitlines() if line.startswith("[conversion]:"))
        for start, end in [("<!--", "-->"), ("```markdown", "```")]:
            with self.subTest(start=start):
                doc = self.doc.replace(definition, f"{start}\n{definition}\n{end}")
                self.assertIn("exclusions: no valid pinned source citation for 'a conversion takes one argument'",
                              self.check(doc))

    def test_an_extra_site_invalidates_an_exclusion(self) -> None:
        reason = "unsupported statement …"
        extra_site = templates('fail ("unsupported statement " ^ node_type v)')
        importer = Importer(self.importer.reasons + extra_site)
        self.assertIn(f"exclusions: {reason!r} has 3 sites, evidence covers 2",
                      self.check(importer=importer))

    def test_an_extra_decoder_with_parentheses_invalidates_an_exclusion(self) -> None:
        reason = "unsupported visibility …"
        for source in ['decode (field v "f") "visibility" visibilities s',
                       'decode v (("visibility")) visibilities s']:
            with self.subTest(source=source):
                importer = Importer(self.importer.reasons + templates(source))
                self.assertIn(f"exclusions: {reason!r} has 2 sites, evidence covers 1",
                              self.check(importer=importer))

    def test_a_decoder_with_a_computed_label_requires_review(self) -> None:
        with self.assertRaisesRegex(ValueError, "decode site needs a literal label"):
            templates('decode v ("literal " ^ name) table s')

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
            fail ((describe v ^ "invalid ") ^ "x in this context");
            fail "a b c")"""
        self.assertEqual(templates(source), Counter({
            "a b c": 2, "no … in the source": 1, "unsupported storage location …": 1,
            "Error …": 1, "p q": 1, "…invalid x in this context": 1,
        }))

    def test_repeated_summary_line_fails(self) -> None:
        doc = self.doc.replace("## Summary\n", "## Summary\n\n- importer reasons: 0\n")
        self.assertIn("summary: more than one '- importer reasons' line", self.check(doc))


if __name__ == "__main__":
    unittest.main()
