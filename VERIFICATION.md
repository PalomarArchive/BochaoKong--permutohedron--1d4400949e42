# Verifying the single submission

The repository presents **one Palomar submission containing eighteen results**. Its only configuration is [`comparator.json`](comparator.json), its independent statement module is [`PermutohedronChallenge.lean`](PermutohedronChallenge.lean), and its proof entry point is [`PermutohedronSolution.lean`](PermutohedronSolution.lean).

The mathematical completion label is **COMPLETE_WITH_DOCUMENTED_SOURCE_REPAIRS**. The results include every numbered result, both sharp covering constructions, the generic and four-element consequences, and the geometric and dimension-one bridges. The precise scope is in [PAPER_THEOREM_MAP.md](PAPER_THEOREM_MAP.md). [SOURCE_REPAIRS.md](SOURCE_REPAIRS.md) explains the repaired loop hypotheses and the symmetric-norm proof replacing the paper's general Bézout step. The development does not claim to prove the overbroad printed loop statements literally unchanged.

## What a complete check establishes

From a committed, clean Linux checkout, run:

```sh
./scripts/verify-all.sh
```

The command must finish with `PASS: all configured candidate checks` and process exit code zero. A complete result consists of all of the following:

| Check | What it establishes |
| --- | --- |
| Single-submission audit | Exactly one active configuration, all eighteen original names selected once, fixed definitions, standard permitted axioms, and one small Mathlib-only Challenge |
| Public dependency audit and full build | Exact pinned dependency sources, no sibling WPT import, and compiled project proofs |
| Source audit | No substantive proof holes, custom axioms, or prohibited proof shortcuts; the eighteen deliberate Challenge holes are separately identified |
| Actual axiom audit | Every selected theorem's transitive axiom closure uses only `propext`, `Classical.choice`, and `Quot.sound` |
| Frozen statement and isolated compilation | The recorded Challenge hash matches, and a copied Challenge compiles using Mathlib/core without the submitted proof library |
| Metadata validation | Upstream template and v0.4 schema checks, plus the submission's attribution and YAML structure checks |
| One Comparator invocation | All eighteen theorem statements and fixed definitions agree with the independent Challenge |
| NanoDa and Lean replay | Both checkers accept the exported proof environment for the complete selection |
| Documentation and final source checks | API pages build, source links are checked, and the committed source remains unchanged |

All these checks are necessary. A Lean build alone does not establish statement agreement, and prior certificates do not automatically certify a changed Challenge or configuration. The single-submission guard supplements Comparator; its declaration-name checks are not a replacement for comparison of elaborated Lean expressions.

## Attribution is a separate check

Palomar reserves `project.authors` and `project.responsible_maintainers` for humans and requires both lists to be nonempty. AI contributions belong under `automation`. These requirements are stronger than the general v0.4 schema and the upstream template's placeholder validator. See [Palomar's metadata policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/e9c8c238f5695b10f75db7175648a1d0195352c1/CONTRIBUTING.md#31-fields-checked-mechanically).

[`scripts/validate-submission-metadata.rb`](scripts/validate-submission-metadata.rb) supplements those unchanged upstream checks. It rejects empty attribution lists, blank/nontext entries, explicit AI/system labels, duplicate or merge YAML keys, and multiple YAML documents. Recognizing an explicit system label is a limited check; passing does not verify a person's identity, consent, mathematical review, or endorsement. Human attribution must be confirmed separately.

CI runs regression tests for this check and for the single-submission guard. It also runs the full build, frozen-statement/axiom/isolation audits, one eighteen-target replay, and documentation generation. Inspect the run for the exact commit in [GitHub Actions](https://github.com/BochaoKong/permutohedron/actions/workflows/ci.yml); a configured workflow is not itself evidence that its jobs passed.

## Fresh reproduction and cache boundaries

Use [`scripts/clean-checkout.sh`](scripts/clean-checkout.sh) with a full commit SHA and a new destination, or the equivalent recorded Git-bundle procedure. The detailed steps are in [verification/FINAL_RUN_PLAN.md](verification/FINAL_RUN_PLAN.md). The final receipt records the actual source SHA, commands, process statuses, complete logs, dependency and verifier identities, and documentation evidence. Receipts are written after execution under ignored `verification/runs/` or an external directory; no later tracked commit silently inherits an earlier certificate.

The protected Linux reproduction uses the pinned Landrun wrapper and an outer `systemd RestrictAddressFamilies=~AF_UNIX` restriction. Project Lean and the exporter use `leanprover/lean4:v4.32.0`; Mathlib is `81a5d257c8e410db227a6665ed08f64fea08e997`; ClassicalComplexWPT is `b4a7273fe5c9752753c52e10494097569089642d`. Exact verification tools and policy revisions are in [verification/tool-pins.json](verification/tool-pins.json).

Dependency source trees and their Git metadata are restored afresh from public full-commit pins. WPT and project proof artifacts are built afresh. Pinned Mathlib and doc-tool build artifacts may use read-only OverlayFS lower layers with new private upper/work directories; the source checkouts are never reused. The original sibling projects and original cache lowers receive no writes.

The consolidated candidate uses a new documentation output directory and database. Public CI selects `DOCGEN_SRC=github`: the pinned doc-gen4 derives source permalinks from each package's `origin` and actual `HEAD`, rather than a moving branch. Local receipts must identify their source-link mode and verify the generated links. Reusing old generated HTML after a source, commit-link, or path change is not a valid documentation check.

## Historical evidence

The original task prompt was removed from Git history at the maintainer's request on 9 September 2026. This changed repository commit IDs; the old C3 release and tag were withdrawn. Historical receipts below retain their original identifiers and hashes rather than being relabeled as checks of rewritten commits. The preserved Lean statements, proofs, configuration bodies, and dependency pins are unchanged by the history cleanup. A new published candidate requires a new exact-commit receipt.

Before consolidation, C2 (`ae3d13659e04d886bf702e3dfa5249d750300f5c`) passed all eighteen targets across three configurations, a fresh WPT/project build, isolated frozen Challenges, both then-existing metadata validators, and fresh documentation generation. Its complete protected run exited zero. The durable [C2 evidence](verification/candidate-c2-complete/README.md) includes all axiom closures, raw replay logs, source/tool hashes, and the machine-readable result. The raw verification log SHA256 is `83792e5f441df5b1d77200bee38a720ed02d5ca5090b74e8838da6e9817e978f`.

C3 (`141d1262bbe417f2701285aaa772e9196a08a478`) separately repeated the fresh proof build and all three protected replays successfully. Its local receipt is `verification/runs/final-c3/README.md`. Its documentation check reused the completed C2 output only after checking identical inputs, fresh analyzed proof artifacts, source paths, package pins, and page hashes. The historical metadata passes did **not** establish Palomar's human-attribution requirements; the new supplement closes that enforcement gap.

C1's monodromy structural mismatch and the exact correction remain in [the preserved failure record](verification/candidate-c1-failure/README.md) and [STATEMENT_AUDIT_MONODROMY.md](STATEMENT_AUDIT_MONODROMY.md). Legacy split configurations and statements are archived as non-active snapshots. They document provenance and do not create additional submissions or replace the new one-config replay.

Public repository pushes and Palomar submission are separate actions. This workflow does not register a submission or assert Palomar acceptance. See [PALOMAR_SUBMISSION.md](PALOMAR_SUBMISSION.md) for the handoff.
