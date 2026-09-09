# Single-statement consolidation audit

**PASS FOR SEMANTIC FREEZE.** The unified statement preserves all 18 public contracts from verified split baseline C3 `141d1262bbe417f2701285aaa772e9196a08a478`. This evidence is an independent semantic/type/body audit; it does not replace actual unified Comparator, NanoDa, or Lean replay.

The audited [Challenge](../../PermutohedronChallenge.lean) has SHA256 `ceb37083880b1fb8f5c9aaae6a6535db7881d3a39ea85436994944e5385622b4` (261 lines, 13252 bytes). The sole [configuration](../../comparator.json) has SHA256 `946361e97608750983bb2947059981aa3db51f23879d061c42ffa91857bb79e4`. [STATEMENT_AUDIT.md](../../STATEMENT_AUDIT.md) explains the source meaning, scope, and archival policy.

## Reproduce

Run from a checkout with the committed pinned Mathlib dependencies restored:

```sh
python3 verification/single-statement-audit/compare-statements.py
```

The script checks the recorded archive and current statement/configuration hashes, then creates a new temporary output directory. It copies and independently compiles each of the three legacy Challenges and the unified Challenge with only the pinned Mathlib closure on `LEAN_PATH`. A separate local dump helper imports just that isolated statement environment. All compiled artifacts stay in the temporary directory; no project or WPT proof environment is imported. `--output /absolute/new/directory` chooses an explicit new output directory.

The checked reproduction script is [compare-statements.py](compare-statements.py), and its exact Lean extraction/normalization template is [Dump.lean.template](Dump.lean.template). [baseline.json](baseline.json) records the C3 identity and ten archived file hashes, independently checked against `git show` at C3. The reproduction script checks those recorded hashes so a shallow checkout can use the preserved archive.

## Actual result

[result.json](result.json) records the successful run. All 39 explicit declarations (18 theorem contracts and 21 fixed objects) match their baseline text after removing only comments and insignificant whitespace. The sole configuration selects exactly the 18 unique theorems. All 21 fixed public declarations are reached from the selected theorem types through the actual recorded constant dependency graph.

All four isolated compilations passed. Their only warnings are the deliberate theorem holes: eight legacy-main, two legacy-monodromy, eight legacy-consequence, and eighteen unified. The [main](legacy-main-compile.log), [monodromy](legacy-monodromy-compile.log), [consequence](legacy-consequences-compile.log), and [unified](unified-compile.log) logs preserve those actual outputs. All four dump commands also exited zero; their empty `*-dump.log` files record the absence of diagnostic output.

Every one of the 18 selected raw elaborated theorem types matches exactly. The extended comparison records declaration kind, type, available body, universe parameters, and safety, excluding only the values of selected statement holes. Main has 42/42 raw-equal entries and monodromy 17/17, including its seven generated proof auxiliaries. Consequences has 32/37 raw-equal entries; the five exceptions differ only in hygienically generated bound-variable names containing the old module name. These differences already existed between the legacy main and consequence copies. Changing only lambda/forall/let binder names yields 37/37 equality while preserving constants, all available proof bodies, metadata, binder information, and universes.

The complete textual environment records, including raw and binder-normalized expressions plus constant references, are preserved in [main](legacy-main-declarations.json.gz), [monodromy](legacy-monodromy-declarations.json.gz), [consequences](legacy-consequences-declarations.json.gz), and [unified](unified-declarations.json.gz). Their decompressed SHA256 values are in `result.json`. These are compressed JSON audit records, not compiled Lean or native exporter artifacts.

The statement keeps the geometric/consequence `open Classical` scope separate from monodromy, and keeps `positiveCircleLoop` before `circleLoop`. No analogue of C1's topology-instance or proof-helper mismatch remains in this audit. The actual one-configuration Comparator remains the decisive comparison against the independently supplied solution.

The current Challenge docstrings, [README](../../README.md), and [reader guide](../../READER_GUIDE.md) also passed a separate mathematical review of all 18 explanations, the order-three and order-four examples, signed branch parameters, genuine root lifts, the compatible symmetric-group argument, and the F2 multiplicity proof. R1–R5 and the limitations on explanatory counterexamples and general geometric Bézout/curve-degree claims remain explicit.
