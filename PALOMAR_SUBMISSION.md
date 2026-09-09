# Submit the whole formalization as one Palomar entry

The single [`comparator.json`](comparator.json) selects **all eighteen results** from
[`PermutohedronChallenge.lean`](PermutohedronChallenge.lean), with proofs supplied by
[`PermutohedronSolution.lean`](PermutohedronSolution.lean). The former split configurations
are historical snapshots, not additional submissions.

Start with the [reader guide](READER_GUIDE.md), then inspect the annotated Challenge.
The mathematical status is **COMPLETE_WITH_DOCUMENTED_SOURCE_REPAIRS**: all five numbered
results, the sharp constructions, generic and four-element consequences, and geometric and
dimension-one bridges are included. [SOURCE_REPAIRS.md](SOURCE_REPAIRS.md) identifies the
precise source corrections and the symmetric-norm proof replacing the general Bézout step.

## Form values

Open [Palomar's submission form](https://submit.palomar-registry.org/) and use:

| Field | Value |
| --- | --- |
| Repository | `BochaoKong/permutohedron` |
| Commit | Full 40-character SHA from the successful **single-submission** verification receipt/release |
| Comparator configuration | `comparator.json` |
| Project directory | Leave blank: the Lean project is at the repository root |
| Formalization metadata | `formalization.yaml` |
| Existing Palomar ID | Leave blank for the initial entry |
| Relationship to the formalization | Select the relationship that accurately describes your responsibility or approval |

The [public repository](https://github.com/BochaoKong/permutohedron) must contain the selected
commit. Find its exact verification evidence in [GitHub releases](https://github.com/BochaoKong/permutohedron/releases)
and the corresponding [Actions run](https://github.com/BochaoKong/permutohedron/actions/workflows/ci.yml).
The local exact-commit receipt is `verification/runs/single-submission/README.md`; it is written
after the successful run and published as release evidence. Historical C2/C3 receipts certify the
former split layout and are not substitutes for the consolidated run. Do not submit a branch
name, tag name, or a new metadata commit using an older commit's verification claim.

## Attribution and review

The committed `formalization.yaml` must name the responsible human authors and maintainers.
AI contributions remain disclosed under `automation`; source-paper authorship is separate.
Record human mathematical review or source-author endorsement only when it actually occurred.
The supplementary metadata validator checks list structure and explicit AI/system labels;
it cannot establish identity, consent, or mathematical responsibility.

The current upstream policy is explained in [Palomar's instructions](https://palomar-registry.org/how-to-submit).
Authenticate through GitHub to establish repository write access, save the status-page link,
and read the mechanical and editorial reports. Registration is a separate final decision after
review. This repository's build and publication do not register or endorse the result.

## Optional submission note

> This entry selects all eighteen declarations in comparator.json from one independent
> Mathlib-only Challenge. It formalizes Kong–Zeng, arXiv:2509.13877v3 (9 April 2026), with
> documented source repairs. Claims 4 and 5 use precise transported-meridian and once-traversed
> circle hypotheses; the intersection proof uses a symmetric polynomial norm. READER_GUIDE.md
> explains the results, examples, and proof structure, and SOURCE_REPAIRS.md records the exact
> differences from the source. The matching release contains the complete exact-commit
> Comparator, NanoDa, Lean, metadata, isolation, documentation, and clean-checkout evidence.

## Reproducible environment

Lean is `leanprover/lean4:v4.32.0`; Mathlib is pinned to
`81a5d257c8e410db227a6665ed08f64fea08e997`. The public ClassicalComplexWPT dependency is
`https://github.com/BochaoKong/classical-complex-wpt.git` at
`b4a7273fe5c9752753c52e10494097569089642d`. All compared theorems have the standard-three
axiom closure: `propext`, `Classical.choice`, and `Quot.sound`. Tool pins and complete commands
are in [VERIFICATION.md](VERIFICATION.md) and [verification/tool-pins.json](verification/tool-pins.json).
