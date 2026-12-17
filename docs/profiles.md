# Compiler and execution profiles

Solidity-HOL separates its canonical source semantics from concrete compiler
compatibility profiles. A compatibility profile fixes all compiler and EVM
choices needed to reproduce compiled executions. The source artifact exporter uses an unoptimized default profile and a
restricted optimized fallback. Each artifact records the profile that produced
its output, so optimization never silently changes existing fixtures.

## Default profile

The default profile is the unoptimized profile selected by [`SOLIDITY_PIN`](../SOLIDITY_PIN).

| Component | Selection |
| --- | --- |
| Solidity | `e1c1dafd1e6d72a1381810a75912492fea602ea1` (`v0.9.0`) |
| pipeline | via IR |
| optimizer | disabled, with `runs = 200` recorded explicitly |
| EVM revision | Osaka |
| revert strings | compiler default |
| bytecode metadata | CBOR trailer disabled and bytecode hash absent |
| Verifereum | [Revision pinned in `holproject.toml`](../holproject.toml) |

The machine-readable settings are in
[`profiles/e1c1dafd1e6d72a1381810a75912492fea602ea1/unoptimized.json`](../profiles/e1c1dafd1e6d72a1381810a75912492fea602ea1/unoptimized.json).
The Solidity commit is independently pinned in [`SOLIDITY_PIN`](../SOLIDITY_PIN).
Disabling the optimizer does not disable mandatory lowering or all compiler
transformations.

Via IR is the forward-looking primary pipeline. The legacy code generator is
outside the supported profile and may be added later as a separate
compatibility profile. It does not define the canonical Solidity-HOL semantics.

## Explicit 0.8.39 compatibility profile

The [0.8.39 profile pair](../profiles/ce47f2c8e97779e7df8b844648d3c14f6e4af292/) uses
the same via-IR pipeline, Osaka revision and stack-depth retry policy as
the primary profile. Public preparation uses the same source semantics for
both pins. The maintained source and Yul regression corpus names its 0.8.39
compiler pin in [corpus.json](../testdata/differential/corpus.json).
Its checked-in artifacts and original sources keep their producing profile.

Pass the unoptimized profile explicitly to export a source artifact or run the
upstream acceptance census. Run the census against the matching upstream
checkout, then pass its report to expectation replay. Keep both reports
separate from the primary snapshots.

```sh
profile=profiles/ce47f2c8e97779e7df8b844648d3c14f6e4af292/unoptimized.json
python3 tools/semantic_tests_coverage.py "$solidity_checkout" \
  --solc "$solc" --profile "$profile" --output "$scratch/coverage"
python3 tools/run_semantic_expectations.py "$solidity_checkout" \
  --solc "$solc" --profile "$profile" --coverage "$scratch/coverage.json" \
  --output "$scratch/replay" --work-dir "$scratch/work" --verify-bytecode
```

Replay reports bytecode return or revert data and log comparisons separately
from source agreement. Gas remains untested. The normal HOL preparation API
reads the pair under `profiles/<SOLIDITY_PIN>/`. Call
`solidityPrepareLib.prepare_contract_artifact_for_pin` with the selected commit
to prepare a compatibility artifact. The artifact cannot select its own profile.

## Primary-profile witnesses

The [profile-specific tests](../testdata/differential/profile-specific/solc09.json)
exercise a library constant reference, an inherited modifier, the short
calldata dispatch boundary, and a real unoptimized stack-depth failure followed
by successful optimized execution. The importer follows declaration IDs and
does not depend on the expression `isConstant` field removed in 0.9.0.

Reproduce the primary-profile compiler artifacts in a scratch directory:

```sh
python3 tools/run_differential.py --no-hol \
  --corpus testdata/differential/profile-specific/solc09.json \
  --solc /path/to/solc-0.9.0 --report-dir /path/to/candidate-report
```

Check the execution witnesses with `holbuild -j4 build solidityDifferentialTestTheory`.

See the [paired upstream qualification](solc-0.9.0-qualification.md) for
both pins' census, producer checks and the remaining execution gaps.


## Archived 0.8.37 inputs

Use the [archived core revision](https://github.com/verifereum/solidity-hol/tree/7d45d07f1eb90bac8e21a2c946b6add1065bd23b)
and solc `0.8.37+commit.f401782d` to reproduce the maintained fixture inputs
from the 0.8.37 period. Run its `tools/run_differential.py --no-hol --solc`
check with a scratch report directory. The earlier saved upstream expectation
report names its own core revision and compiler pin.

## Stack-depth fallback

Some contracts cannot generate bytecode with the unoptimized via-IR pipeline:
solc reports `YulException` or `CompilerError` with `stack too deep` or
`too deep in the stack`. The source artifact exporter retries those inputs with
`profiles/<selected-pin>/optimized.json`.
This profile differs only in `optimizer.enabled = true`; it keeps `runs = 200`.
The retry uses the same source names, contents, output selection and import
remappings. Every error must be a stack-depth error; other failures are returned
without retrying. A failed optimized retry is also a compilation failure.

A fallback artifact records the successful optimized settings in `profile` and
`input`, the optimized compiler output in `output`, and an `unoptimizedFailure`
object with the original unoptimized `profile` and its error diagnostics.
`solidityPrepareLib.read_artifact` and the differential runner require this
record before accepting an optimized source artifact. Unoptimized artifacts
must not carry it. The source exporter rejects explicit optimized-profile
requests: it always tries the unoptimized profile first. Metadata checks do not
prove that solc produced the recorded output; reproduction with the pinned
compiler checks that provenance.

The source importer uses the analyzed AST and storage layouts, which the
optimizer setting does not change. The optimized bytecode remains the concrete
execution oracle. This fallback does not broaden the supported source language
or admit AST-only artifacts. The separate Yul exporter continues to accept
explicit profiles for comparisons of optimizer stages.

## Evaluation order

Solidity 0.8.39 does not specify a general expression evaluation order. Its IR
pipeline tries to preserve left-to-right source order but does not guarantee it.
The canonical semantics may choose a deterministic order, while profile-specific
elaboration must encode the actual schedule of each construct rather than assume
a global compiler guarantee.

## Profile discipline

Every generated fixture must record:

- the full Solidity commit and reported compiler version;
- the exact profile settings;
- the source names and contents supplied through Standard JSON;
- compiler diagnostics and requested output kinds; and
- enough output to reproduce the claimed source/EVM observation.

Changing the compiler revision, pipeline, optimizer configuration, EVM revision,
or other observation-relevant settings creates a new profile. Unknown settings
or output forms must fail closed rather than being attributed to this profile.

The compiler input may additionally specify `settings.remappings` to resolve
import prefixes to source names without editing the source contents. This field
must occur at most once and contain an array of strings, each containing `=`;
it is retained in the artifact.

External library calls need linked addresses in the compiler's bytecode. When
unlinked placeholders occur, the exporter compiles again with `settings.libraries`:
each library's address is `0x100000` plus its compilation-wide AST declaration ID.
Source calls and `address(L)` use that same assignment. Artifact preparation
accepts a library table only when it exactly matches the libraries in the
recorded AST, including their source filenames. The differential harness installs
their deployed bytecode at those addresses. Arbitrary link assignments are
outside this profile. All remaining settings match the pinned profile and output
selection exactly.

An unoptimized artifact can name one input source in `skippedCodegenSource`.
The source must have an analyzed AST in `output.sources` and no entry in
`output.contracts`. The `outputSelection` must list the stock outputs by name
for every remaining input source. Checked preparation rejects the marked source
as a target.
