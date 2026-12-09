# solc 0.9.0 opt-in qualification

Both profiles use via-IR on Osaka, with an optimized retry only after an
unoptimized stack-depth error. The default and its artifacts remain at
[`0.8.37`](https://github.com/argotorg/solidity/releases/tag/v0.8.37).
The opt-in pair uses
[`0.9.0`](https://github.com/argotorg/solidity/releases/tag/v0.9.0).

## What changed

The pinned compiler sources give the same syntactic inventories: 58 Solidity
node kinds, 19 Yul node kinds and 107 kind-valued field entries. All five
producer-guard tests pass with each binary at both optimizer settings. The
importer uses declaration IDs for constants and admits a missing
`baseModifiers`. It does not read the removed expression `isConstant` field.

The dispatch witness changes from `iszero(lt(calldatasize(), 4))` to
`gt(calldatasize(), 3)`; both reject the three-byte call. Both compilers emit
a 128-byte `memoryguard` base for these witnesses. The candidate's
constant/modifier case and optimized stack-depth fallback also agree with
bytecode. This does not establish a general memory layout across versions.

Compiling the original inputs of all 214 maintained artifacts with 0.9.0
gave 203 version-pragma refusals, one internal-function-pointer equality
refusal, and 10 successes. The refused inputs remain old-profile cases and
their artifacts have not been regenerated.

## Paired upstream check

| Upstream suite | Admitted | Skipped | Compilation or preparation failures |
| --- | ---: | ---: | ---: |
| 0.8.37, `f401782df49be312ea4ef52a2d467cf5183b5906` | 1,570 | 100 | 0 |
| 0.9.0, `e1c1dafd1e6d72a1381810a75912492fea602ea1` | 1,636 | 66 | 0 |

Of the 1,620 shared names, 1,506 have identical parsed sources and settings.
In that cohort, 1,460 are admitted at both pins and 46 are skipped at both.
There are no transitions into diagnostics or admission gaps. The remaining
114 shared names changed inputs: 94 are admitted at both pins, 19 are skipped
at both, and one goes from skipped to admitted. Of the 50 old-only names,
16 are admitted. Of the 82 new-only names, 81 are admitted.

All 1,506 same-input pairs also have the same non-gas expectation block.
1,284 blocks are identical as read, and 222 differ only in `// gas ` lines.
This is the comparison cohort, not a coverage claim. The three-test
source/bytecode/expectation smoke agrees on all 13 calls at each pin.
The separate 0.9.0 source-only replay checkpoint covers 592 admitted tests
(568 agreements, 24 not runnable, no mismatches or preparation failures).
556 have a corresponding result with the same inputs and expectations in
the 0.8.37 source replay. 534 agree at both pins and 22 are not runnable at
both. The remaining pairs have no source execution comparison at this
checkpoint. Full bytecode execution is **not** qualified by these results:
the initial unbounded replay reached 32 of 1,570 old-pin tests and 16 of 1,636
candidate tests before progress stopped in long-running batches. A running batch is not evidence
of agreement or disagreement. A default switch needs the missing replay
evidence and separate checks of compiler-version-dependent behavior.

## Reproduce

Use two upstream checkouts at the full commits above (`old` and `new`) and
their matching binaries (`solc_old` and `solc_new`). Run from this repository
with an empty absolute scratch directory in `out`.

```sh
candidate=profiles/e1c1dafd1e6d72a1381810a75912492fea602ea1/unoptimized.json
python3 tools/solc_ast_kinds.py --solc "$old" --output "$out/old-kinds.json"
python3 tools/solc_ast_kinds.py --solc "$new" --profile "$candidate" --output "$out/new-kinds.json"
diff -u <(jq -S 'del(.solc)' "$out/old-kinds.json") <(jq -S 'del(.solc)' "$out/new-kinds.json")
SOLC="$solc_old" python3 -m unittest discover -s tests -p test_solc_frontend_guards.py
SOLC="$solc_new" SOLC_PROFILE="$candidate" python3 -m unittest discover -s tests -p test_solc_frontend_guards.py
python3 tools/semantic_tests_coverage.py "$old" --solc "$solc_old" --output "$out/old-census"
python3 tools/semantic_tests_coverage.py "$new" --solc "$solc_new" --profile "$candidate" --output "$out/new-census"
python3 tools/run_semantic_expectations.py "$old" --solc "$solc_old" \
  --coverage "$out/old-census.json" --work-dir "$out/old-work" --output "$out/old-replay"
python3 tools/run_semantic_expectations.py "$new" --solc "$solc_new" --profile "$candidate" \
  --coverage "$out/new-census.json" --work-dir "$out/new-work" --output "$out/new-replay"
```

For the independent bytecode check, add `--verify-bytecode` and use separate
work and output paths. Count bytecode outcomes from `bytecode_status`, not the
source `status`.

The following compares the emitted JSON reports. Tests without a replay row
are marked `unreplayed`, not counted as agreeing.

```sh
PYTHONPATH=tools python3 - "$old" "$new" "$out" <<'PY'
from collections import Counter
import json
from pathlib import Path
import sys
from semantic_tests_coverage import TESTS_DIR, read_test

old, new, out = map(Path, sys.argv[1:])

def rows(label, report, key):
    return {r["test"]: r[key] for r in
            json.loads((out / f"{label}-{report}.json").read_text())["tests"]}

a, b = (rows(pin, "census", "category") for pin in ("old", "new"))
src_a, src_b = (rows(pin, "replay", "status") for pin in ("old", "new"))
same, different, same_expectations = set(), set(), set()
identical_blocks = 0
for name in a.keys() & b.keys():
    left, right = (read_test(root / TESTS_DIR, root / TESTS_DIR / name) for root in (old, new))
    if (left.sources, left.settings, left.main_source) != (right.sources, right.settings, right.main_source):
        different.add(name)
        continue
    same.add(name)
    identical_blocks += left.expectations == right.expectations
    if ([s for s in left.expectations if not s.startswith("// gas ")] ==
            [s for s in right.expectations if not s.startswith("// gas ")]):
        same_expectations.add(name)

print("old only / new only", Counter(a[n] for n in a.keys()-b.keys()),
      Counter(b[n] for n in b.keys()-a.keys()))
for label, cohort in (("same inputs", same), ("different inputs", different)):
    print(label, Counter((a[n], b[n]) for n in cohort))
print("identical / non-gas-identical expectation blocks", identical_blocks, len(same_expectations))
print("source transitions", Counter((src_a.get(n, "unreplayed"), src_b.get(n, "unreplayed"))
      for n in same_expectations if a[n] == b[n] == "admitted"))
PY
```
