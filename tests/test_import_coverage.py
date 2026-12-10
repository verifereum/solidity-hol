#!/usr/bin/env python3
"""docs/import-coverage.md against the pinned solc and the importer.

The table has a row for every node kind and attribute value that
testdata/solc-ast-kinds.json lists (tools/solc_ast_kinds.py extracts it from
the solc sources at SOLIDITY_PIN) and quotes, exactly, every message the
importer sources build: each chain of strings joined by ^ that holds one with
a space and a letter, a computed part written …, and each rejected_unless tag
of the source check.

Every refusal site is classified by its owner (the top-level declaration or
definition holding it) and message, with the exact number of sites: a gap, a
boundary with its section and witness test, or a guard with a producer
invariant. A row's status follows from the gap sites, in its language, of the
reasons it quotes, and no guard may fire on the compiled semanticTests.
"""

import bisect
import hashlib
import json
import re
import sys
import unittest
from collections import Counter, defaultdict
from collections.abc import Iterator
from dataclasses import dataclass, field, replace
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DOC = ROOT / "docs" / "import-coverage.md"
BOUNDARY_DOC = ROOT / "docs" / "frontend-boundary.md"
REPORT = ROOT / "docs" / "semantic-tests-coverage.json"
KINDS = ROOT / "testdata" / "solc-ast-kinds.json"
PIN = ROOT / "SOLIDITY_PIN"
PROFILES = ROOT / "profiles"
sys.path.insert(0, str(ROOT / "tools"))
import semantic_tests_coverage as coverage  # noqa: E402
# The JSON readers, whose reasons are the messages they raise.
YUL_READER = "syntax/yulImportLib.sml"
READERS = ["syntax/solidityImportLib.sml", YUL_READER]
# The source check of the imported unit, whose reasons are rejected_unless tags.
VALIDATOR = "syntax/solidityImportScript.sml"

STATUSES = ("imported", "partial", "out-of-scope", "rejected")
CLASSES = ("gap", "boundary", "boundary+guard", "guard")
GROUPS = ("Solidity node kinds", "Yul node kinds", "attribute values")
UNTIED = "## Reasons tied to no node kind"
SUMMARY = "## Summary"
SITES = "## Refusal sites"
INVARIANTS = "## Producer invariants"
SHARED = "## Shared reasons"
UNSHOWN = "reachability on solc output not shown"


KEYWORDS = {"abstype", "and", "andalso", "as", "case", "datatype", "do", "else", "end",
            "exception", "fn", "fun", "handle", "if", "in", "let", "local", "of", "op",
            "open", "orelse", "raise", "rec", "then", "type", "val", "while", "with"}


def sml_tokens(text: str) -> tuple[list[tuple[str, str]], list[int]]:
    """The tokens of SML source as (kind, text), comments skipped, and their
    offsets; a string token's text is its contents, gaps joined."""
    tokens, starts, i = [], [], 0
    while i < len(text):
        c = text[i]
        if not (text.startswith("(*", i) or c.isspace()):
            starts.append(i)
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
    return tokens, starts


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


def templates(text: str) -> Counter[tuple[str, str]]:
    """Count the source sites that build each message, by the top-level
    declaration holding them ("" before the first). Count a concatenated
    string once, even if several operands match the message heuristic.

    The messages are those with a string that has a space
    and a letter (field names, node kinds and type identifiers have no
    space), and "unsupported <what> …" for each decode call with a literal label."""
    tokens, starts = sml_tokens(text)
    declarations = [(starts[i], name.group()) for i, (kind, t) in enumerate(tokens[:-1])
                    if kind == "word" and t in ("fun", "and", "val")
                    and text.rfind("\n", 0, starts[i]) == starts[i] - 1
                    and tokens[i + 1][0] == "word" and (name := re.match(r"\w+", tokens[i + 1][1]))]
    offsets = [offset for offset, _ in declarations]

    def owner(i: int) -> str:
        j = bisect.bisect_right(offsets, starts[i])
        return declarations[j - 1][1] if j else ""

    whats = decoder_labels(tokens)
    sites = dict(message(tokens, i) for i, (kind, t) in enumerate(tokens)
                 if kind == "str" and " " in t and re.search(r"[^\W\d_]", t) and i not in whats)
    reasons = Counter((owner(first), reason) for (first, _), reason in sites.items())
    reasons.update((owner(i), f"unsupported {tokens[i][1]} …") for i in whats)
    return reasons


Site = tuple[str, str, str]  # source file, owner, message


def importer_sources() -> Counter[Site]:
    sites: Counter[Site] = Counter()
    for path in READERS:
        sites.update({(path, owner, reason): n for (owner, reason), n
                      in templates((ROOT / path).read_text(encoding="utf-8")).items()})
    sites.update({(VALIDATOR, owner, tag): n for (owner, tag), n
                  in validator_tags((ROOT / VALIDATOR).read_text(encoding="utf-8")).items()})
    return sites


def validator_tags(text: str) -> Counter[tuple[str, str]]:
    """The last arguments of rejected_unless in the definitions that call it, by
    definition; its own definition and the theorems about it name none."""
    tags: Counter[tuple[str, str]] = Counter()
    tokens, starts = sml_tokens(text)
    owner = ""
    for i, token in enumerate(tokens):
        at_line_start = starts[i] == 0 or text[starts[i] - 1] == "\n"
        if at_line_start and token == ("word", "Definition"):
            owner = tokens[i + 1][1].removesuffix("_def")
        elif at_line_start and token == ("word", "End"):
            owner = ""
        elif owner and owner != "rejected_unless" and token == ("word", "rejected_unless"):
            tag = i + 1
            for _ in range(2):  # Skip the condition and node id.
                tag = (closing(tokens, tag) if tokens[tag] == ("punct", "(") else tag) + 1
            kind, reason = tokens[tag]
            if kind != "str":
                raise ValueError(f"{owner}: rejected_unless needs a literal tag")
            tags[owner, reason] += 1
    return tags


def expected_rows(kinds: dict) -> set[str | tuple[str, str]]:
    return set(kinds["node_kinds"]) | set(kinds["yul_node_kinds"]) | {
        (attribute, value)
        for attribute, values in kinds["attributes"].items() for value in values}


@dataclass
class Row:
    key: str | tuple[str, str]  # a node kind, or an attribute and a value
    status: str
    quotes: list[str]
    guards: str


@dataclass
class SiteRow:
    site: Site
    count: str
    kind: str  # one of CLASSES
    basis: str


def cells(line: str) -> list[str]:
    parts = re.split(r"(?<!\\)\|", line.strip())[1:-1]
    return [p.strip().replace("\\|", "|") for p in parts]


def code_spans(text: str) -> list[str]:
    return re.findall(r"`([^`]+)`", text)


def reason_spans(text: str) -> list[str]:
    return [" ".join(reason.split()) for reason in code_spans(text)]


@dataclass
class Table:
    rows: list[Row] = field(default_factory=list)
    untied: list[str] = field(default_factory=list)  # the quoted reasons tied to no node kind
    summary: dict[str, str] = field(default_factory=dict)  # "- <name>: <value>" lines, by name
    repeated: list[str] = field(default_factory=list)  # Summary lines given more than once
    sites: list[SiteRow] = field(default_factory=list)
    invariants: dict[str, str] = field(default_factory=dict)  # statement by label
    shared: list[str] = field(default_factory=list)
    scope: list[list[str]] = field(default_factory=list)
    malformed: list[str] = field(default_factory=list)


def parse(doc: str) -> Table:
    table, section, source = Table(), "", ""
    for line in doc.splitlines():
        if line.startswith("## "):
            section, source = line.strip(), ""
        elif line.startswith("### ") and section == SITES:
            source = "".join(code_spans(line)[:1])
        elif section == INVARIANTS and line.startswith("Checked scope:"):
            table.scope.append(code_spans(line))
        elif section == INVARIANTS and line.startswith("| `"):
            c = cells(line)
            if len(c) != 2 or not (label := re.fullmatch(r"`([^`]+)`", c[0])):
                table.malformed.append(line)
            elif label.group(1) in table.invariants:
                table.malformed.append(f"duplicate invariant {label.group(1)!r}")
            else:
                table.invariants[label.group(1)] = c[1]
        elif section == SITES and line.startswith("| `"):
            c = cells(line)
            owner, reason = re.fullmatch(r"`(\w+)`", c[0]), re.fullmatch(r"`([^`]+)`", c[1])
            if len(c) != 5 or not (source and owner and reason):
                table.malformed.append(line)
            else:
                site = (source, owner.group(1), " ".join(reason.group(1).split()))
                table.sites.append(SiteRow(site, c[2], c[3], c[4]))
        elif line.startswith("|") and section not in (SITES, INVARIANTS):
            c = cells(line)
            spans = code_spans(c[0])
            if spans:  # not a header or separator line
                key = spans[0] if len(spans) == 1 else (spans[0], spans[1])
                table.rows.append(Row(key, c[1], reason_spans(c[2]), c[3]))
        elif line.startswith("- ") and section == UNTIED:
            table.untied += reason_spans(line)
        elif line.startswith("- ") and section == SHARED:
            table.shared += reason_spans(line)
        elif section == SUMMARY and (m := re.fullmatch(r"- ([^:`]+): (.+)", line)):
            if m.group(1) in table.summary:
                table.repeated.append(m.group(1))
            table.summary[m.group(1)] = m.group(2)
    return table


def group(key: str | tuple[str, str], kinds: dict) -> str:
    if isinstance(key, tuple):
        return "attribute values"
    return "Yul node kinds" if key in kinds["yul_node_kinds"] else "Solidity node kinds"


def anchor(heading: str) -> str:
    return re.sub(r"[^\w\- ]", "", heading.strip().lower()).replace(" ", "-")


def language(key: str | tuple[str, str]) -> str:
    """The language of a row's node kind or attribute, or of a refusal site's source."""
    name = key if isinstance(key, str) else key[0]
    return "Yul" if name.startswith("Yul") or name == YUL_READER else "Solidity"


def line_languages(line: str) -> set[str]:
    """The readers that can have built a report line: the Yul reader's name a Yul node."""
    return {"Yul"} if re.search(r"(?:^|: )Yul\w*: ", line) else {"Solidity", "Yul"}


def matcher(reason: str) -> re.Pattern[str]:
    """A message line, prefixed by the nodes it is within, that reason builds."""
    return re.compile("(?:^|: )" + ".+".join(map(re.escape, reason.split("…"))) + "$")


DIAGNOSTICS = ("blockers", "unsupported", "creation")


def report_lines(report: dict) -> Iterator[tuple[str, set[str]]]:
    for test in report["tests"]:
        blockers = {line for entry in test.get("blockers", []) for line in entry.splitlines()}
        for key in DIAGNOSTICS:
            for entry in test.get(key, []):
                for line in entry.splitlines():
                    yield line, blockers if key == "blockers" else set()


def explained_by_abstract_selection(line: str, blockers: set[str]) -> bool:
    duplicate = re.fullmatch(r"([0-9]+): duplicate node ids", line)
    return (duplicate is not None
            and f"ContractDefinition {duplicate[1]}: abstract contract has no bytecode" in blockers
            and any(re.fullmatch(r"ModifierDefinition [0-9]+: modifier without a body", blocker)
                    for blocker in blockers))


def report_problems(report: dict, pin: str, profiles: set[str]) -> list[str]:
    found = []
    if report["solidity_pin"] != pin:
        found.append(f"{REPORT.name} is for solc {report['solidity_pin']}, SOLIDITY_PIN is {pin}")
    if report["format"] != coverage.REPORT_FORMAT:
        found.append(f"{REPORT.name} has format {report['format']!r}, not {coverage.REPORT_FORMAT!r}")
    if f"{report['profile']}.json" not in {profile.split("@")[0] for profile in profiles}:
        found.append(f"{REPORT.name} is for profile {report['profile']!r}, not a checked profile")
    found += [f"{REPORT.name}: {test.get('test')!r} has no list {key!r}"
              for test in report["tests"] for key in DIAGNOSTICS
              if not isinstance(test.get(key), list)]
    categories = Counter(test.get("category") for test in report["tests"])
    found += [f"{REPORT.name}: unknown category {c!r}"
              for c in sorted(set(categories) - set(coverage.CATEGORIES), key=str)]
    counts = report["counts"]
    if not (isinstance(counts, dict) and all(
            type(n) is int and n >= 0 for n in counts.values())):
        found.append(f"{REPORT.name}: counts {counts!r} is not a count per category")
    elif categories != +Counter(counts):
        found.append(f"{REPORT.name}: counts {report['counts']} disagree with its test "
                     f"records {dict(categories)}")
    compiled = sum(n for category, n in categories.items() if category in coverage.CATEGORIES
                   and category not in (coverage.SKIPPED, coverage.COMPILE_FAILURE))
    if report["suite"] != "semanticTests" or not compiled:
        found.append(f"{REPORT.name} has no compiled semanticTests to check the guards on")
    return found


@dataclass
class Inputs:
    kinds: dict
    pin: str
    profiles: set[str]
    sites: Counter[Site]
    boundary_doc: str
    report: dict


def invariant_problems(doc: str, table: Table, pin: str) -> list[str]:
    found = []
    definitions = re.findall(r"(?m)^ {0,3}\[([\w-]+)\]:[ \t]*(.*)$", doc)
    definition_counts = Counter(label.casefold() for label, _ in definitions)
    pin_target = re.compile(rf"https://github\.com/ethereum/solidity/blob/{pin}/\S+#L\d+(?:-L\d+)?")
    compiler_refs = {label.casefold() for label, target in definitions
                     if definition_counts[label.casefold()] == 1 and pin_target.fullmatch(target)}
    for label, statement in table.invariants.items():
        references = {r.casefold() for r in re.findall(r"\]\[([\w-]+)\]", statement)}
        sources = re.findall(r"\]\(\.\./([^)#]+)(?:#L\d+(?:-L\d+)?)?\)", statement)
        if (not references and not sources) or not references <= compiler_refs:
            found.append(f"invariant {label!r}: no valid pinned compiler or importer citation")
        found += [f"invariant {label!r}: no file {path}" for path in sources
                  if not (ROOT / path).is_file()]
    return found


def site_problems(entry: SiteRow, given: Inputs, table: Table, anchors: set[str]) -> list[str]:
    found, (_, owner, reason) = [], entry.site
    cited = set(code_spans(entry.basis))
    if entry.kind == "gap" and not entry.basis:
        found.append(f"sites: {owner}: {reason!r} is a gap with no basis")
    if UNSHOWN in entry.basis:
        found.append(f"sites: {owner}: {reason!r} is not shown to be reachable: "
                     "name the form solc compiles, or classify it as a boundary or a guard")
    if entry.kind.endswith("guard") and not cited & set(table.invariants):
        found.append(f"sites: {owner}: {reason!r} cites no producer invariant")
    if entry.kind.startswith("boundary"):
        sections = re.findall(r"\]\(frontend-boundary\.md#([\w-]+)\)", entry.basis)
        if not sections or not set(sections) <= anchors:
            found.append(f"sites: {owner}: {reason!r} cites no frontend-boundary.md section")
        fragment = max(reason.split("…"), key=len).strip()
        witnesses = [path for path in cited if path.startswith("tests/")
                     and path.endswith("Script.sml") and (ROOT / path).is_file()
                     and fragment in (ROOT / path).read_text(encoding="utf-8")]
        if not witnesses:
            found.append(f"sites: {owner}: {reason!r} names no test that checks it")
    return found


Classes = dict[tuple[str, str], set[str]]  # the classes of each message's sites, by language


def guard_problems(report: dict, classes: Classes, known: set[str]) -> list[str]:
    # Prefer the matches with the most fixed text, so "expected …" does not
    # shadow "expected a constant".
    found = []
    matchers = {reason: matcher(reason) for reason in known}
    duplicate_ids = ("Solidity", "duplicate node ids")
    for line, blockers in report_lines(report):
        built_by = {(lang, r) for lang in line_languages(line) for r, m in matchers.items()
                    if (lang, r) in classes and m.search(line)}
        fixed = {key: len(key[1].replace("…", "")) for key in built_by}
        built_by = {key for key in built_by if fixed[key] == max(fixed.values())}
        if not built_by or any(classes[key] - {"guard", "boundary+guard"} for key in built_by):
            continue
        if (duplicate_ids in built_by and "boundary+guard" in classes[duplicate_ids]
                and explained_by_abstract_selection(line, blockers)):
            continue
        found.append(f"a guard fires on compiled semanticTests: {line!r}")
    return found


def row_problems(row: Row, classes: Classes, guard_sites: Counter[tuple[str, str]]) -> list[str]:
    lang = language(row.key)
    found, quoted = [], {(lang, r) for r in row.quotes}
    found += [f"{row.key}: quotes {r!r}, which no {lang} site raises"
              for _, r in sorted(quoted - set(classes))]
    gaps = {key for key, kinds_of in classes.items() if "gap" in kinds_of}
    if row.status not in STATUSES:
        found.append(f"{row.key}: status {row.status!r} is not one of {', '.join(STATUSES)}")
    elif row.status in ("partial", "rejected") and not quoted & gaps:
        found.append(f"{row.key}: {row.status}, but quotes no gap")
    elif row.status in ("imported", "out-of-scope") and quoted & gaps:
        found.append(f"{row.key}: {row.status}, but quotes a gap")
    elif row.status == "out-of-scope" and not any(
            kind.startswith("boundary") for key in quoted for kind in classes.get(key, ())):
        found.append(f"{row.key}: out-of-scope, but quotes no boundary")
    guards = sum(guard_sites[key] for key in quoted)
    if row.guards != str(guards):
        found.append(f"{row.key}: {guards} guard sites, the row says {row.guards!r}")
    return found


def problems(doc: str, given: Inputs) -> list[str]:
    found, kinds, pin = [], given.kinds, given.pin
    if kinds["solc"] != pin:
        found.append(f"testdata/solc-ast-kinds.json is for solc {kinds['solc']}, SOLIDITY_PIN "
                     f"is {pin}: run tools/solc_ast_kinds.py --solc <solidity checkout>")
    found += report_problems(given.report, pin, given.profiles)
    doc = re.sub(r"<!--.*?(?:-->|\Z)|^ {0,3}(`{3,}|~{3,})[^\n]*\n.*?(?:^ {0,3}\1[ \t]*$|\Z)",
                 "", doc, flags=re.M | re.S)
    table = parse(doc)
    if (len(table.scope) != 1 or table.scope[0][:1] != [pin]
            or sorted(table.scope[0][1:]) != sorted(given.profiles)):
        found.append("invariants: checked scope must name SOLIDITY_PIN and the checked profiles")
    found += [f"malformed line {line!r}" for line in table.malformed]
    found += invariant_problems(doc, table, pin)

    anchors = {anchor(line.lstrip("#")) for line in given.boundary_doc.splitlines()
               if line.startswith("#")}
    classes: Classes = defaultdict(set)
    guard_sites: Counter[tuple[str, str]] = Counter()
    listed: Counter[Site] = Counter()
    row_kinds: set[tuple[Site, str]] = set()
    for entry in table.sites:
        source, owner, reason = entry.site
        if (entry.site, entry.kind) in row_kinds:
            found.append(f"sites: more than one {entry.kind} row for {entry.site}")
        row_kinds.add((entry.site, entry.kind))
        if not re.fullmatch(r"[1-9][0-9]*", entry.count):
            found.append(f"sites: {owner}: {reason!r} counts {entry.count!r} sites")
            continue
        listed[entry.site] += int(entry.count)
        if entry.site not in given.sites:
            found.append(f"sites: {owner} in {source} has no site of {reason!r}")
        elif entry.kind not in CLASSES:
            found.append(f"sites: {owner}: {reason!r} is {entry.kind!r}, not one of "
                         f"{', '.join(CLASSES)}")
        else:
            classes[language(source), reason].add(entry.kind)
            if entry.kind == "guard":
                guard_sites[language(source), reason] += int(entry.count)
            found += site_problems(entry, given, table, anchors)
    for source, owner, reason in sorted(set(given.sites) - set(listed)):
        found.append(f"sites: unclassified site of {reason!r} in {owner}, {source}")
    for site in sorted(set(given.sites) & set(listed)):
        if listed[site] != given.sites[site]:
            found.append(f"sites: {site[1]}: {site[2]!r} has {given.sites[site]} sites, "
                         f"its rows say {listed[site]}")

    by_reason: dict[str, set[str]] = defaultdict(set)
    for (_, reason), kinds_of in classes.items():
        by_reason[reason] |= kinds_of
    shared = {reason for reason, kinds_of in by_reason.items()
              if "boundary+guard" in kinds_of or ("guard" in kinds_of and len(kinds_of) > 1)}
    found += [f"shared reasons: {r!r} is not listed" for r in sorted(shared - set(table.shared))]
    found += [f"shared reasons: {r!r} is listed, but its sites are not shared"
              for r in sorted(set(table.shared) - shared)]

    keys = [row.key for row in table.rows]
    expected = expected_rows(kinds)
    found += [f"no row for {k}" for k in sorted(map(str, expected - set(keys)))]
    found += [f"a row names no solc node kind or attribute value: {k}"
              for k in sorted(map(str, set(keys) - expected))]
    found += [f"more than one row for {k}" for k in sorted({str(k) for k in keys if keys.count(k) > 1})]
    for row in table.rows:
        found += row_problems(row, classes, guard_sites)
    on_rows = {(language(row.key), quote) for row in table.rows for quote in row.quotes}
    found += [f"{lang} gap reason {r!r} is quoted on no {lang} row"
              for lang, r in sorted(key for key, kinds_of in classes.items()
                                    if "gap" in kinds_of and key not in on_rows)]
    known = {reason for _, _, reason in given.sites}
    quoted = {quote for row in table.rows for quote in row.quotes} | set(table.untied)
    found += [f"importer reason not listed: {r!r}" for r in sorted(known - quoted)]
    found += [f"quoted reason not in the importer sources: {q!r}"
              for q in sorted(quoted - known)]

    found += guard_problems(given.report, classes, known)

    found += [f"summary: more than one '- {name}' line" for name in table.repeated]
    counts = {g: {status: 0 for status in STATUSES} for g in GROUPS}
    for row in table.rows:
        if row.status in STATUSES:
            counts[group(row.key, kinds)][row.status] += 1
    site_counts = Counter()
    for entry in table.sites:
        if entry.site in given.sites and entry.kind in CLASSES and entry.count.isascii() \
                and entry.count.isdigit():
            site_counts[entry.kind.split("+")[0]] += int(entry.count)
    lines = {g: ", ".join(f"{n} {status}" for status, n in counts[g].items()) for g in GROUPS}
    lines |= {"importer reasons": str(len(quoted)),
              "refusal sites": str(sum(given.sites.values())),
              "gap sites": str(site_counts["gap"]),
              "gap sites with reachability not shown": str(sum(
                  int(e.count) for e in table.sites
                  if e.site in given.sites and e.count.isascii() and e.count.isdigit()
                  and UNSHOWN in e.basis)),
              "boundary sites": str(site_counts["boundary"]),
              "guard sites": str(site_counts["guard"])}
    for name, line in lines.items():
        if summary_numbers(table.summary.get(name) or "") != summary_numbers(line):
            found.append(f"summary: '- {name}: {line}' expected, found {table.summary.get(name)!r}")
    return found


def summary_numbers(line: str) -> list[tuple[int, str]] | None:
    """The counts of a summary line, each with the word naming it; None unless
    the whole line is such counts."""
    parts = [re.fullmatch(r"([0-9]+)(?: ([\w-]+))?", part) for part in line.split(", ")]
    return None if not all(parts) else [(int(m.group(1)), m.group(2) or "") for m in parts]


def doc_inputs() -> Inputs:
    pin = PIN.read_text(encoding="utf-8").strip()
    return Inputs(
        kinds=json.loads(KINDS.read_text(encoding="utf-8")),
        pin=pin,
        profiles={f"{path.relative_to(PROFILES).as_posix()}@{hashlib.sha256(path.read_bytes()).hexdigest()}"
                  for path in (PROFILES / pin).glob("*.json")},
        sites=importer_sources(),
        boundary_doc=BOUNDARY_DOC.read_text(encoding="utf-8"),
        report=json.loads(REPORT.read_text(encoding="utf-8")))


class ImportCoverageTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.doc = DOC.read_text(encoding="utf-8")
        cls.inputs = doc_inputs()

    def check(self, doc: str | None = None, **changes) -> list[str]:
        return problems(doc or self.doc, replace(self.inputs, **changes))

    def report(self, **entry: list[str]) -> dict:
        record = dict.fromkeys(DIAGNOSTICS, []) | {"test": "t.sol", "category": "admitted"}
        return self.inputs.report | {"counts": {"admitted": 1}, "tests": [record | entry]}

    def site_line(self, owner: str, reason: str) -> str:
        return next(line for line in self.doc.splitlines()
                    if line.startswith(f"| `{owner}` | `{reason}` |"))

    def test_table_matches_solc_and_importer(self) -> None:
        self.assertEqual(self.check(), [])

    def test_missing_row_fails(self) -> None:
        doc = "\n".join(l for l in self.doc.splitlines() if not l.startswith("| `ForStatement`"))
        self.assertIn("no row for ForStatement", self.check(doc))

    def test_row_for_no_solc_kind_fails(self) -> None:
        kinds = dict(self.inputs.kinds,
                     node_kinds=[k for k in self.inputs.kinds["node_kinds"] if k != "Throw"])
        self.assertIn("a row names no solc node kind or attribute value: Throw",
                      self.check(kinds=kinds))

    def test_unclassified_site_fails(self) -> None:
        site = ("syntax/solidityImportLib.sml", "stmt", "loops are not supported")
        problems = self.check(sites=self.inputs.sites + Counter({site: 1}))
        self.assertIn("sites: unclassified site of 'loops are not supported' in stmt, "
                      "syntax/solidityImportLib.sml", problems)
        self.assertIn("importer reason not listed: 'loops are not supported'", problems)

    def test_site_of_another_owner_is_unclassified(self) -> None:
        site = ("syntax/solidityImportLib.sml", "stmt", "array type expressions are not supported")
        self.assertIn("sites: unclassified site of 'array type expressions are not supported' "
                      "in stmt, syntax/solidityImportLib.sml",
                      self.check(sites=self.inputs.sites + Counter({site: 1})))

    def test_an_extra_site_changes_the_count(self) -> None:
        extra = templates('fun stmt v = fail ("unsupported statement " ^ node_type v)')
        sites = self.inputs.sites + Counter(
            {("syntax/solidityImportLib.sml", owner, reason): n for (owner, reason), n in extra.items()})
        self.assertIn("sites: stmt: 'unsupported statement …' has 2 sites, its rows say 1",
                      self.check(sites=sites))

    def test_a_site_split_by_class_counts_each_row(self) -> None:
        guard = "| `normalize_type_id` | `malformed type identifier …` | 3 | guard |"
        one_gap = guard.replace("| 3 | guard |", "| 1 | gap |")
        doc = self.doc.replace(guard, guard.replace("| 3 |", "| 2 |"))
        self.assertIn("sites: normalize_type_id: 'malformed type identifier …' has 3 sites, "
                      "its rows say 2", self.check(doc))
        doc = self.doc.replace(guard, guard.replace("| 3 |", "| 03 |"))
        self.assertIn("sites: normalize_type_id: 'malformed type identifier …' counts '03' sites",
                      self.check(doc))
        split = guard.replace("| 3 |", "| 1 |")
        doc = self.doc.replace(guard, split + " `type identifier parentheses` |\n"
                               + one_gap + " a nominal type |\n" + one_gap)
        self.assertIn("sites: more than one gap row for ('syntax/solidityImportLib.sml', "
                      "'normalize_type_id', 'malformed type identifier …')", self.check(doc))

    def test_reason_gone_from_importer_fails(self) -> None:
        reason = "array type expressions are not supported"
        sites = Counter({s: n for s, n in self.inputs.sites.items() if s[2] != reason})
        problems = self.check(sites=sites)
        self.assertIn(f"sites: expr in syntax/solidityImportLib.sml has no site of {reason!r}", problems)
        self.assertIn(f"quoted reason not in the importer sources: {reason!r}", problems)

    def test_dropped_decode_reason_fails(self) -> None:
        doc = self.doc.replace("`unsupported visibility …`, ", "")
        self.assertIn("importer reason not listed: 'unsupported visibility …'", self.check(doc))

    def test_reason_quoted_only_inside_a_longer_one_fails(self) -> None:
        doc = self.doc.replace("`constant`", "`constants are not supported`")
        self.assertIn("importer reason not listed: 'constant'", self.check(doc))

    def test_quote_not_made_of_importer_reasons_fails(self) -> None:
        for quote in ["ArrayTypeName", "…", "unsupported statement ForStatement",
                      "unsupported statement … constant"]:
            doc = self.doc.replace("| `ForStatement` | imported | |",
                                   f"| `ForStatement` | imported | `{quote}` |")
            self.assertIn(f"quoted reason not in the importer sources: {quote!r}", self.check(doc))

    def test_status_follows_the_gap_sites(self) -> None:
        line = self.site_line("expr", "array type expressions are not supported")
        doc = self.doc.replace(line, line.replace("| guard |", "| gap |"))
        self.assertIn("IndexAccess: imported, but quotes a gap", self.check(doc))
        doc = self.doc.replace("| `IndexAccess` | imported |", "| `IndexAccess` | partial |")
        self.assertIn("IndexAccess: partial, but quotes no gap", self.check(doc))

    def test_a_row_counts_only_the_sites_of_its_language(self) -> None:
        # unsupported statement … has a Yul gap site and a Solidity guard site.
        doc = self.doc.replace("| `Throw` | imported |", "| `Throw` | partial |")
        self.assertIn("Throw: partial, but quotes no gap", self.check(doc))
        doc = self.doc.replace("| `ForStatement` | imported | |",
                               "| `ForStatement` | imported | `not a hex digit: …` |")
        self.assertIn("ForStatement: quotes 'not a hex digit: …', which no Solidity site raises",
                      self.check(doc))

    def test_fixed_point_shifts_are_out_of_scope(self) -> None:
        statuses = {row.key: row.status for row in parse(self.doc).rows}
        self.assertEqual([statuses[("BinaryOperation.operator", ">>>")],
                          statuses[("Assignment.operator", ">>>=")]],
                         ["out-of-scope", "out-of-scope"])

    def test_out_of_scope_needs_a_boundary(self) -> None:
        doc = self.doc.replace("| `ForStatement` | imported |", "| `ForStatement` | out-of-scope |")
        self.assertIn("ForStatement: out-of-scope, but quotes no boundary", self.check(doc))

    def test_guard_count_is_checked(self) -> None:
        doc = self.doc.replace("| `ArrayTypeName` | imported | `array length is not a positive "
                               "integer constant`, `nonpositive array length` | 2 |",
                               "| `ArrayTypeName` | imported | `array length is not a positive "
                               "integer constant`, `nonpositive array length` | 0 |")
        self.assertIn("ArrayTypeName: 2 guard sites, the row says '0'", self.check(doc))

    def test_guard_needs_an_invariant(self) -> None:
        line = self.site_line("expr", "a conversion takes one argument")
        doc = self.doc.replace(line, line.rsplit("|", 2)[0] + "| |")
        self.assertIn("sites: expr: 'a conversion takes one argument' cites no "
                      "producer invariant", self.check(doc))

    def test_boundary_needs_a_section_and_a_witness(self) -> None:
        line = self.site_line("import_unit", "abstract contract has no bytecode")
        doc = self.doc.replace(line, line.rsplit("|", 2)[0] + "| the compiler emits no code |")
        problems = self.check(doc)
        self.assertIn("sites: import_unit: 'abstract contract has no bytecode' cites no "
                      "frontend-boundary.md section", problems)
        self.assertIn("sites: import_unit: 'abstract contract has no bytecode' names no test "
                      "that checks it", problems)
        # This file quotes the message too, but checks no refusal.
        doc = self.doc.replace(line, line.replace("tests/solidityImportTestScript.sml",
                                                  "tests/test_import_coverage.py"))
        self.assertIn("sites: import_unit: 'abstract contract has no bytecode' names no test "
                      "that checks it", self.check(doc))

    def test_invariant_needs_a_citation_at_the_current_pin(self) -> None:
        doc = self.doc.replace("/blob/" + self.inputs.pin + "/", "/blob/" + "0" * 40 + "/")
        self.assertIn("invariant 'a conversion takes one argument': no valid pinned compiler "
                      "or importer citation", self.check(doc))

    def test_a_duplicate_reference_cannot_shadow_the_compiler_citation(self) -> None:
        doc = self.doc.replace("[conversion]:", "[CONVERSION]: https://example.com/x\n[conversion]:")
        self.assertIn("invariant 'a conversion takes one argument': no valid pinned compiler "
                      "or importer citation", self.check(doc))

    def test_a_hidden_reference_cannot_supply_a_compiler_citation(self) -> None:
        definition = next(line for line in self.doc.splitlines() if line.startswith("[conversion]:"))
        for start, end in [("<!--", "-->"), ("```markdown", "```")]:
            with self.subTest(start=start):
                doc = self.doc.replace(definition, f"{start}\n{definition}\n{end}")
                self.assertIn("invariant 'a conversion takes one argument': no valid pinned "
                              "compiler or importer citation", self.check(doc))

    def test_a_guard_firing_on_compiled_tests_fails(self) -> None:
        # "unsupported expression YulIdentifier" also matches Solidity's
        # "unsupported expression …" pattern.
        # "expected a constant" also matches the broader "expected …" pattern.
        for line in ["FunctionCall 7: a conversion takes one argument",
                     "BinaryOperation 3: unsupported binary operator >>>",
                     "InlineAssembly 3: YulIdentifier: unsupported expression YulIdentifier",
                     "Identifier 4: expected a constant",
                     "Identifier 5: built-in keccak256 is not supported",
                     "InlineAssembly 3: no identifier at 4:1:0",
                     "InlineAssembly 3: unsupported reference x.unknown",
                     "InlineAssembly 3: x names two declarations"]:
            with self.subTest(line=line):
                self.assertIn(f"a guard fires on compiled semanticTests: {line!r}",
                              self.check(report=self.report(unsupported=[line])))

    def test_a_line_a_gap_can_build_is_no_evidence(self) -> None:
        reason = "… names two declarations"
        report = self.report(blockers=["InlineAssembly 3: x names two declarations"])
        self.assertEqual(guard_problems(report, {("Solidity", reason): {"gap"}}, {reason}), [])

    def test_duplicate_node_ids_on_a_selected_abstract_contract(self) -> None:
        duplicate = "9: duplicate node ids"
        abstract = "ContractDefinition 9: abstract contract has no bytecode"
        bodyless = "ModifierDefinition 4: modifier without a body"
        report = self.report(blockers=[abstract, bodyless, duplicate])
        self.assertEqual(self.check(report=report), [])
        for blockers in ([abstract, duplicate], [bodyless, duplicate],
                         ["ContractDefinition 10: abstract contract has no bytecode",
                          bodyless, duplicate]):
            with self.subTest(blockers=blockers):
                self.assertIn(f"a guard fires on compiled semanticTests: {duplicate!r}",
                              self.check(report=self.report(blockers=blockers)))

    def test_a_report_with_no_compiled_tests_fails(self) -> None:
        skipped = {"counts": {"skipped": 3},
                   "tests": [dict.fromkeys(DIAGNOSTICS, []) | {"category": "skipped"}] * 3}
        for change in [{"counts": {}, "tests": []}, skipped, {"suite": "syntaxTests"}]:
            with self.subTest(change=change):
                self.assertIn(f"{REPORT.name} has no compiled semanticTests to check the guards on",
                              self.check(report=self.inputs.report | change))

    def test_report_counts_must_match_its_records(self) -> None:
        counts = self.inputs.report["counts"] | {"skipped": 0}
        self.assertTrue(any(p.startswith(f"{REPORT.name}: counts ")
                            for p in self.check(report=self.inputs.report | {"counts": counts})))

    def test_a_report_must_be_a_census_of_the_checked_profile(self) -> None:
        typo = self.report() | {"counts": {"admited": 1}}
        typo["tests"] = [typo["tests"][0] | {"category": "admited"}]
        for change, problem in [({"format": "other-v1"}, "has format 'other-v1'"),
                                ({"profile": "solc-0.8.37-legacy"}, "not a checked profile"),
                                (typo, "unknown category 'admited'"),
                                (typo, "has no compiled semanticTests")]:
            with self.subTest(problem=problem):
                self.assertTrue(any(problem in p for p in
                                    self.check(report=self.inputs.report | change)))

    def test_report_counts_must_be_counts(self) -> None:
        counts = self.inputs.report["counts"]
        for bad in [list(counts), counts | {"skipped": -1}, counts | {"skipped": "100"}]:
            with self.subTest(counts=bad):
                self.assertIn(f"{REPORT.name}: counts {bad!r} is not a count per category",
                              self.check(report=self.inputs.report | {"counts": bad}))

    def test_a_site_must_be_shown_reachable(self) -> None:
        line = self.site_line("expr", "a conversion takes one argument")
        doc = self.doc.replace(line, line.rsplit("|", 3)[0] + f"| gap | {UNSHOWN} |")
        self.assertIn("sites: expr: 'a conversion takes one argument' is not shown to be "
                      "reachable: name the form solc compiles, or classify it as a boundary or "
                      "a guard", self.check(doc))

    def test_a_report_record_without_diagnostics_fails(self) -> None:
        report = self.report()
        del report["tests"][0]["unsupported"]
        self.assertIn(f"{REPORT.name}: 't.sol' has no list 'unsupported'", self.check(report=report))

    def test_a_gap_reason_must_be_on_a_row_of_its_language(self) -> None:
        reason = "call to …, which is neither a builtin nor a function in scope"
        line = self.site_line("import_call", reason)
        doc = self.doc.replace(line, line.replace("| guard |", "| gap |"))
        doc = doc.replace(f", `{reason}`", "")
        self.assertIn(f"Yul gap reason {reason!r} is quoted on no Yul row", self.check(doc))

    def test_shared_reasons_are_listed(self) -> None:
        doc = self.doc.replace("- `unsupported binary operator …`\n", "")
        self.assertIn("shared reasons: 'unsupported binary operator …' is not listed",
                      self.check(doc))

    def test_an_extra_decoder_with_parentheses_is_a_site(self) -> None:
        for source in ['fun g v = decode (field v "f") "visibility" visibilities s',
                       'fun g v = decode v (("visibility")) visibilities s']:
            with self.subTest(source=source):
                self.assertEqual(templates(source), Counter({("g", "unsupported visibility …"): 1}))

    def test_a_decoder_with_a_computed_label_requires_review(self) -> None:
        with self.assertRaisesRegex(ValueError, "decode site needs a literal label"):
            templates('decode v ("literal " ^ name) table s')

    def test_kinds_of_another_solc_fail(self) -> None:
        kinds = dict(self.inputs.kinds, solc="0" * 40)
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
            ("", "a b c"): 2, ("", "no … in the source"): 1,
            ("", "unsupported storage location …"): 1,
            ("", "Error …"): 1, ("", "p q"): 1, ("", "…invalid x in this context"): 1,
        }))

    def test_sites_belong_to_their_top_level_declaration(self) -> None:
        source = 'fun f v =\n  let fun g () = fail "a b" in g () end\nand h v = fail "a b"\n'
        self.assertEqual(templates(source), Counter({("f", "a b"): 1, ("h", "a b"): 1}))

    def test_a_commented_out_declaration_owns_no_site(self) -> None:
        source = 'fun f v =\n(*\nfun g v = 0\n*)\n  fail "a b"\n'
        self.assertEqual(templates(source), Counter({("f", "a b"): 1}))

    def test_validator_sites_include_definitions_without_def(self) -> None:
        source = ('Definition a_def:\n  rejected_unless (x = "value") n "tag a"\nEnd\n'
                  'Definition b[simp]:\n  rejected_unless y n "tag b"\nEnd\n'
                  'Definition rejected_unless_def:\n  rejected_unless c n "none" = c\nEnd\n'
                  'Definition c:\n  rejected_unless z n "tag c" (* ++ rejected_unless w n "gone" *)\nEnd\n'
                  '(* Definition d:\n  rejected_unless y n "(* gone *)"\nEnd\n *)\n'
                  'Definition e:\n  rejected_unless(* why *)v n "tag e" ++ f "a\\\n  \\" (*)*)\nEnd (* e *)\n'
                  'Definition f:\n  rejected_unless u n "tag f"\nEnd\n'
                  'Definition g:\n  rejected_unless t n "tag \\\n  \\g \\"q\\""\nEnd\n')
        self.assertEqual(validator_tags(source), Counter({("a", "tag a"): 1, ("b", "tag b"): 1,
                                                          ("c", "tag c"): 1, ("e", "tag e"): 1,
                                                          ("f", "tag f"): 1, ("g", 'tag g "q"'): 1}))

    def test_validator_tag_with_a_string_gap_before_the_closing_quote(self) -> None:
        source = 'Definition a_def:\n  rejected_unless x n "tag a\\\n  \\"\nEnd\n'
        self.assertEqual(validator_tags(source), Counter({("a", "tag a"): 1}))

    def test_a_summary_count_must_be_the_whole_value(self) -> None:
        line = re.search(r"^- guard sites: [0-9]+$", self.doc, re.M).group(0)
        count = sum(int(entry.count) for entry in parse(self.doc).sites if entry.kind == "guard")
        self.assertEqual(self.check(self.doc.replace(line, f"- guard sites: 0{count}")), [])
        for value in (f"-{count}", f"about {count}", f"{count} guards"):
            doc = self.doc.replace(line, f"- guard sites: {value}")
            self.assertIn(f"summary: '- guard sites: {count}' expected, found '{value}'", self.check(doc))

    def test_repeated_summary_line_fails(self) -> None:
        doc = self.doc.replace("## Summary\n", "## Summary\n\n- importer reasons: 0\n")
        self.assertIn("summary: more than one '- importer reasons' line", self.check(doc))


if __name__ == "__main__":
    unittest.main()
