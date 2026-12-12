# solc 0.9.0 qualification

## Primary switch

The shared guarded-copy core at
[`742f6af5`](https://github.com/verifereum/solidity-hol/tree/742f6af512dfb179d17e90f2e39d95305042127a)
resolved 27 of the 29 earlier source disagreements. Qualification used solc
0.9.0 at `e1c1dafd1e6d72a1381810a75912492fea602ea1`, with via-IR on Osaka.

| Stock source replay | Selected tests | Agree | Not runnable | Disagree | Action timeout |
| --- | ---: | ---: | ---: | ---: | ---: |
| Full source-only | 1,636 | 1,516 | 107 | 2 | 11 |
| Targeted source, bytecode and upstream | 58 | 44 | 2 | 2 | 10 |

Both runs had zero preparation failures, terminal memory failures or pending
tests. The full source-only run recorded 4,954 agreeing explicit calls, 407
not runnable and four disagreeing. In the targeted run the bytecode leg
agreed with upstream on all 59 completed explicit calls. The source leg
recorded 53 agreements, four disagreements and two fuel-exhausted calls.

### Operand-stack limit

Paths are relative to the 0.9.0 upstream `test/libsolidity/semanticTests` tree.
Call indices are zero-based, excluding implicit deployment.

| Test | Calls with verified `StackOverflow` |
| --- | --- |
| `structs/copy_recursive_struct_deep_tree_stack_limit_via_ir.sol` | 2 (`f(127)`), 3 (`f(128)`) |
| `structs/copy_recursive_struct_deep_tree_stack_limit_ssa_cfg.sol` | 2 (`f(169)`), 3 (`f(170)`) |

Both active compilers produce identical bytecode for these inputs. The verified
EVM stepper records `StackOverflow` on these four calls under both pins.
They remain in the stock disagreement counts and are outside the source/EVM
parity gate. Calls 0 and 1 (`f(98)` and `f(99)`) in each test stay in the gate.

### Action timeouts

Each listed 0.9.0 action contains one test with an implicit deployment and
one explicit call, index 0 (`f()`). The timeout is at the action level and
supplies no call verdict. The singleton wall caps were 360 seconds for
source-only and 960 seconds for the targeted run.

| Upstream test | Source-only timeout | Targeted timeout |
| --- | --- | --- |
| `structs/copy_recursive_struct_overlap_push_self_parent.sol` | Yes | Yes |
| `structs/copy_recursive_struct_overlap_source_contains_target_array_to_array_via_storage_pointer.sol` | Yes | Yes |
| `structs/copy_recursive_struct_overlap_source_contains_target_cycle_through_fixed_array.sol` | Yes | |
| `structs/copy_recursive_struct_overlap_source_contains_target_deep.sol` | Yes | Yes |
| `structs/copy_recursive_struct_overlap_source_contains_target_in_tuple.sol` | Yes | Yes |
| `structs/copy_recursive_struct_overlap_source_contains_target_mutual_recursion.sol` | Yes | |
| `structs/copy_recursive_struct_overlap_source_contains_target_via_arithmetic_index.sol` | Yes | Yes |
| `structs/copy_recursive_struct_overlap_source_contains_target_via_conditional_index.sol` | Yes | Yes |
| `structs/copy_recursive_struct_overlap_source_contains_target_via_function_call_index.sol` | Yes | Yes |
| `structs/copy_recursive_struct_overlap_source_contains_target_via_literal_index_mismatch.sol` | Yes | Yes |
| `structs/copy_recursive_struct_overlap_source_contains_target_via_storage_pointer.sol` | Yes | Yes |
| `structs/copy_recursive_struct_source_contains_target_at_storage_end.sol` | | Yes |

All ten targeted timeouts reproduced at 0.8.39 with identical inputs and
bytecode. Nine also timed out in the 360-second source-only action at both
pins. The at-storage-end case timed out in the 360-second 0.8.39 source
action and reached evaluator fuel in a 1,260-second 0.9.0 source batch.

### Source evaluator fuel

The following 0.9.0 calls exhausted source evaluator fuel. The first four
match retained 0.8.39 results with identical inputs, call sequences and
evaluator limits.

| Upstream test | Replay | Call |
| --- | --- | --- |
| `freeFunctions/free_namesake_contract_function.sol` | Source-only | 0 (`f()`) |
| `operators/userDefined/recursive_operator.sol` | Source-only | 2 (`testUnary(99999999999)`) |
| `structs/copy_recursive_struct_overlap_source_contains_target_cycle_through_fixed_array.sol` | Targeted | 0 (`f()`) |
| `structs/copy_recursive_struct_overlap_source_contains_target_mutual_recursion.sol` | Targeted | 0 (`f()`) |
| `structs/copy_recursive_struct_source_contains_target_at_storage_end.sol` | Source-only | 0 (`f()`) |

The stock source-only totals include all three source-only fuel diagnostics
and calls 3–7 of `recursive_operator.sol`, which were blocked by call 2.
For the two targeted fuel diagnostics, bytecode independently produced the
empty revert expected by upstream.

The named timeouts, fuel diagnostics and blocked calls are inconclusive and
contribute zero source agreements. The switch qualification covers these
recorded cases. Any new mismatch or incomplete case outside this set needs
investigation before it can pass the parity gate.

## Opt-in checkpoint

At the opt-in qualification revision, both profiles used via-IR on Osaka, with an optimized retry only after an
unoptimized stack-depth error. The default and its artifacts were at
[`0.8.37`](https://github.com/argotorg/solidity/releases/tag/v0.8.37).
The opt-in pair used
[`0.9.0`](https://github.com/argotorg/solidity/releases/tag/v0.9.0).

### What changed

The pinned compiler sources give the same syntactic inventories: 58 Solidity
node kinds, 19 Yul node kinds and 107 kind-valued field entries. The five
producer-guard tests pass with each binary at both optimizer settings. The
importer uses declaration IDs for constants and admits a missing
`baseModifiers`. It does not read the removed expression `isConstant` field.

The unoptimized IR test checks the dispatch predicate changes from
`iszero(lt(calldatasize(), 4))` to `gt(calldatasize(), 3)`. The separate
end-to-end witness checks that both reject the three-byte call. Both compilers emit
a 128-byte `memoryguard` base for these witnesses. The candidate's
constant/modifier case and optimized stack-depth fallback also agree with
bytecode. This does not establish a general memory layout across versions.

Compiling the original inputs of all 214 maintained artifacts with 0.9.0
gave 203 version-pragma refusals, one internal-function-pointer equality
refusal, and 10 successes. The refused inputs remain old-profile cases and
their artifacts have not been regenerated.

### Intermediate releases

- [0.8.38](https://github.com/argotorg/solidity/releases/tag/v0.8.38)
  introduced the via-IR dispatch predicate seen in the witness and corrected
  Yul optimizer behavior. The short-calldata observation agrees under both
  pins. The optimized candidate fixture checks the retry path, not every
  optimizer change. Removed experimental CFG/debug interfaces and Amsterdam
  instruction-name warnings do not change the Standard JSON outputs requested
  by this Osaka profile.
- [0.8.39](https://github.com/argotorg/solidity/releases/tag/v0.8.39)
  changed recursive storage-copy code generation and corrected a nested tuple
  assignment conversion. The revised storage-copy helper family includes
  `copyToStorageWithOverlapGuardFunction` and `targetContainsSourceFunction`
  in the [0.9.0 code generator](https://github.com/argotorg/solidity/blob/v0.9.0/libsolidity/codegen/YulUtilFunctions.cpp).
  These are changes to account for when comparing execution, not new AST
  kinds. A default switch needs the storage-copy model to match the corrected
  behavior and the paired execution checks to pass at the active profiles
  for copy and tuple operations. Experimental Ethdebug and SMTChecker output
  and Amsterdam code-size limits are outside the profile checked here.

### Paired upstream check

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
The separate 0.9.0 source-only checkpoint covers the first 1,248 admitted tests
in manifest order. Of those, 1,161 agreed, 81 were not runnable, and six new
upstream recursive storage-copy cases disagreed. There were no preparation
failures. 1,154 tests have identical inputs and non-gas expectations and a
result in the checked-in 0.8.37 source replay. Of those, 1,091 agree and 63
are not runnable at both pins. None changes category.

Full bytecode execution is **not** qualified by these results. The initial
unbounded sweep at core revision `689fba80ad525b605e293f242b63405d2104eb7d`
completed the first 32 of 1,570 old-pin tests and 16 of 1,636 candidate
tests before progress stopped in long-running batches. Among the 1,460
admitted same-input, same-expectation pairs, the recorded bytecode
transitions are:

| 0.8.37 | 0.9.0 | Tests |
| --- | --- | ---: |
| Agree | Agree | 15 |
| Agree | Pending | 8 |
| Pending | Pending | 1,437 |

No pair at this checkpoint has a bytecode disagreement or a not-runnable
bytecode verdict. The historical runner did not continue bytecode replay
after a source-only stop. The current runner does, but that does not
change the status of the unexecuted cases. This checkpoint predates the shared guarded-copy core and the primary switch.

### Reproduce

Use two upstream checkouts at the full commits above (`old` and `new`) and
their matching binaries (`solc_old` and `solc_new`). Run from this repository
with an empty absolute scratch directory in `out`, at the opt-in
revision [`aca2906c`](https://github.com/verifereum/solidity-hol/tree/aca2906cb8dfc904c84b45cd7d2008e7c6bdbce6).

```sh
candidate=profiles/e1c1dafd1e6d72a1381810a75912492fea602ea1/unoptimized.json
python3 tools/solc_ast_kinds.py --solc "$old" --output "$out/old-kinds.json"
python3 tools/solc_ast_kinds.py --solc "$new" --profile "$candidate" --output "$out/new-kinds.json"
diff -u <(jq -S 'del(.solc)' "$out/old-kinds.json") <(jq -S 'del(.solc)' "$out/new-kinds.json")
SOLC="$solc_old" python3 -m unittest discover -s tests -p test_solc_frontend_guards.py
SOLC="$solc_new" SOLC_PROFILE="$candidate" python3 -m unittest discover -s tests -p test_solc_frontend_guards.py
python3 tests/check_semantic_replay.py
python3 tools/semantic_tests_coverage.py "$old" --solc "$solc_old" --output "$out/old-census"
python3 tools/semantic_tests_coverage.py "$new" --solc "$solc_new" --profile "$candidate" --output "$out/new-census"
python3 tools/run_semantic_expectations.py "$old" --solc "$solc_old" \
  --coverage "$out/old-census.json" --work-dir "$out/old-work" --output "$out/old-replay"
python3 tools/run_semantic_expectations.py "$new" --solc "$solc_new" --profile "$candidate" \
  --coverage "$out/new-census.json" --work-dir "$out/new-work" --output "$out/new-replay"
```

The smoke uses `smoke/basic.sol`, `modifiers/function_modifier.sol`, and
`events/event_emit.sol`. To select them from the full censuses rather than
a three-file checkout, run each once at each pin:

```sh
for test in smoke/basic.sol modifiers/function_modifier.sol events/event_emit.sol; do
  name=${test##*/}
  python3 tools/run_semantic_expectations.py "$old" --solc "$solc_old" \
    --coverage "$out/old-census.json" --work-dir "$out/old-$name-work" \
    --output "$out/old-${name%.sol}-smoke" --match "$test" --verify-bytecode
  python3 tools/run_semantic_expectations.py "$new" --solc "$solc_new" --profile "$candidate" \
    --coverage "$out/new-census.json" --work-dir "$out/new-$name-work" \
    --output "$out/new-${name%.sol}-smoke" --match "$test" --verify-bytecode
done
```

For the independent bytecode sweep, add `--verify-bytecode` to the full commands
and use `$out/old-evm-work` and `$out/new-evm-work` as separate work directories.
Keep the source and bytecode classifications separate. The following
comparison reads completed batches from either a finished or interrupted
run. It uses the checked-in 0.8.37 source report and limits each sweep
to the reported checkpoint in manifest order: 1,248 candidate source tests
and 32 and 16 bytecode tests at the two respective pins. Remove the limits
to include later entries. A new sweep may make progress at a different rate.

```sh
PYTHONPATH=tools python3 - "$old" "$new" "$out" <<'PY'
from collections import Counter
import json
from pathlib import Path
import sys
from semantic_tests_coverage import TESTS_DIR, read_test
from run_semantic_expectations import Call, classify, result_files, result_records, test_status

old, new, out = map(Path, sys.argv[1:])

def rows(label, report, key):
    return {r["test"]: r[key] for r in
            json.loads((out / f"{label}-{report}.json").read_text())["tests"]}

a, b = (rows(pin, "census", "category") for pin in ("old", "new"))
def replay(work, *, bytecode=False, limit=None):
    if not (work / "manifest.json").is_file():
        return {}
    entries = json.loads((work / "manifest.json").read_text())["tests"][:limit]
    complete, observations = set(), {}
    for batch in result_files(work):
        for row in result_records(batch.read_text()):
            name = row.pop("test")
            if row.get("kind") in ("complete", "preparation"):
                complete.add(name)
            else:
                observations.setdefault(name, {})[row.pop("index")] = row
    statuses = {}
    for entry in entries:
        name = entry["test"]
        if name not in complete:
            continue
        calls = classify([Call(**c) for c in entry["calls"]], observations.get(name, {}),
                         verify_bytecode=bytecode)
        if bytecode:
            verdicts = {c["bytecode_status"] for c in calls}
            statuses[name] = ("disagree" if "disagree" in verdicts else
                              "agree" if verdicts == {"agree"} else "not-runnable")
        else:
            statuses[name] = test_status(calls)
    return statuses

old_snapshot = json.loads(Path("docs/semantic-expectations.json").read_text())
src_a = {r["test"]: r["status"] for r in old_snapshot["tests"]}
src_b = replay(out / "new-work", limit=1248)
evm_a, evm_b = (replay(out / f"{pin}-evm-work", bytecode=True, limit=limit)
                for pin, limit in (("old", 32), ("new", 16)))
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
shared = {n for n in same_expectations if a[n] == b[n] == "admitted"}
print("source checkpoint", Counter(src_b.values()))
for label, left, right in (("source", src_a, src_b), ("bytecode", evm_a, evm_b)):
    print(label, "transitions",
          Counter((left.get(n, "pending"), right.get(n, "pending")) for n in shared))
PY
```
