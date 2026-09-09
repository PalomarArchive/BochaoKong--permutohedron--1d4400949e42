# Exact source acquisition and fidelity audit

Audit date: 9 September 2026. Main source: Bochao Kong and Ji Zeng, [*To cover a permutohedron*, arXiv:2509.13877v3](https://arxiv.org/abs/2509.13877v3), revision timestamp **9 April 2026, 13:13:34 UTC**. This is the requested version, rather than v1 or v2. The PDF is five pages. The source TeX's theorem counter confirms the principal results are **Theorem 1, Corollary 2, Theorem 3, Claim 4, Claim 5**.

**Mathematical completion classification: COMPLETE_WITH_DOCUMENTED_SOURCE_REPAIRS.** The consolidated submission has one statement module, `PermutohedronChallenge.lean`, one configuration, `comparator.json`, and one proof entry point, `PermutohedronSolution.lean`, covering the same 18 contracts. Its semantic freeze has passed, and consolidation preserves the mathematical corrections below. Verification of the unified submission requires a successful receipt for its exact source commit and configuration, linked through [VERIFICATION.md](VERIFICATION.md) and the checked releases. The semantic audit and prior split-submission verification do not themselves certify that run.

**Historical verified split submission:** candidate C2, `ae3d13659e04d886bf702e3dfa5249d750300f5c`, achieved **COMPLETE_WITH_DOCUMENTED_SOURCE_REPAIRS**. Its complete protected clean-checkout run exited 0. All three configurations and 18 declarations passed actual Comparator, NanoDa, and Lean replay; every selected axiom closure is exactly `propext`, `Classical.choice`, and `Quot.sound`. All three isolated Challenges, metadata, dependency/source checks, and stable Linux documentation passed. The later verified split baseline is C3, `141d1262bbe417f2701285aaa772e9196a08a478`. See [VERIFICATION.md](VERIFICATION.md), the [C2 evidence](verification/candidate-c2-complete/README.md), and the [historical split statement archive](verification/legacy-split-statements/README.md). These are exact-commit historical claims.

## Acquisition evidence

All four versioned endpoints returned HTTP 200 and retained the requested version in their resolved URLs. Files are preserved under `sources/2509.13877v3/`; their raw retrieval metadata is adjacent to each file.

| Artifact | SHA-256 | Bytes |
| --- | --- | ---: |
| `abs.html` | `23f83eddb406dc03230fd411034927ecad401459ea289d815cd7601df1c0c1e5` | 39373 |
| `paper.html` | `e996b4d630a7266b6011bd17298b2fcbcb77b59517d5e6005393252490ae1ffa` | 160509 |
| `paper.pdf` | `1b4b87e243480d5c002926ffa017e5027fbf6c395b722347a56466fa6db3c093` | 319836 |
| `source.gz` | `d015a962bd4720f5cfe1250cce5eee195ed321730e14db6fb7e233c96b09397c` | 21025 |
| extracted `tex/main.tex` | `c0b0021f5df05df2725d7504e5b9e8bd6189b70c7b3b3f4b47773098e7520673` | see manifest |
| original Figure 1 `tex/loops.pdf` | `7e7a23c8ff2d07ec3dcc5dcb24d1df613ef58e1a1a37ce204d4bcddde081fe98` | see manifest |

The gzip tar archive contains exactly `00README.json`, `loops.pdf`, `main.bib`, and `main.tex`. It was extracted without altering member bytes. The archive declares `main.tex` as the top-level source, `pdflatex` as compiler, and TeX Live 2025. `main.bib` preserves the source's eight references. The abstract and HTML both identify the main source license as [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original paper and figure retain Kong–Zeng attribution; the Lean repository's code license does not supersede the paper license.

`sources/SHA256SUMS` and `sources/manifest.json` cover all retrieved primary/secondary source artifacts, original extracted source files, and derived text. These identify preserved bytes, not a guarantee that a remote arXiv HTML wrapper will never change. A failed initial tar extraction of the secondary source was diagnosed: its source response is gzip-compressed single TeX, not a tar archive. It was correctly decompressed and no source was lost.

## Reading and cross-checks performed

The complete main TeX, including proofs and bibliography, was read. The PDF was extracted with `pdftotext -layout` to resolve page locations. PDF pages 3 and 4 and the original Figure 1 were rendered and visually inspected; numbered statements, WPT formula, derivative sign, loop construction, and figure placement agree with TeX and HTML. Figure 1 is on PDF p. 4; its source label is `fig`. The diagram supports a compatible common-basepoint access-arc arrangement; it does not remove the need to specify traversal/orientation in a formal statement.

No automated paper summary was used as an authority. `PAPER_THEOREM_MAP.md` records all five results, proof locations, inherited hypotheses, actual compiled Lean declarations, their Comparator configuration, additional consequences, and the supporting proof inventory. The current Mathlib-only `PermutohedronChallenge.lean` contains all 18 contracts: 8 main, 2 repaired monodromy, and 8 consequences/bridges. The sole current `comparator.json` selects all 18 and uses `PermutohedronSolution` as the proof entry point. The unique module names avoid the WPT dependency's generic `Challenge`/`Solution` module collision.

The completed [consolidation statement audit](STATEMENT_AUDIT.md) confirms that all 18 theorem texts and all 21 unique explicitly fixed declaration texts match the verified split C3 baseline after removing comments and whitespace. All 18 raw elaborated theorem types match exactly, including implicit arguments and typeclass terms. Shared definitions and generated helpers agree; the only legacy-consequence differences are preexisting hygienic bound-variable names, documented explicitly in the audit. The unified Challenge passes independent Mathlib-only compilation with exactly 18 deliberate statement theorem holes. The semantic freeze is accepted; fresh complete unified Comparator and independent replay remain required. The three former statement files and configurations, their freeze records, and historical audit are preserved in the [split statement archive](verification/legacy-split-statements/README.md). Archived configurations retain their bytes with a `.json.snapshot` suffix and describe the former repository layout; they are not current submission configurations. Actual Comparator traversal accepted all three historical configurations in the verified C2 run.

## Source correction findings

| Issue | Exact source location | Finding |
| --- | --- | --- |
| Claim 4 universal winding wording | p. 3, TeX 82–84; proof p. 4, 123–132 | **False as printed.** Degree-four injective real-root polynomial and explicit loop word give winding `(1,0,0)` but a four-cycle. Transported local meridian formulation matches the actual proof. |
| Claim 5 traversal | p. 3, TeX 86–88 | **Insufficient literal hypothesis.** A multiply-traversed circle has the same trajectory but need not yield an `n`-cycle; an explicit quadratic double traversal gives identity. |
| Inversion orientation | p. 5, TeX 137 | `y↦1/y` reverses the circle orientation; resulting cycle is inverted, preserving cycle type. |
| Odd extrema index | p. 2, TeX 63–67 | Printed `j<n` incorrectly includes `j=n-1`. Use `j<n-1` so `v_(j+1)` exists. |
| Product of meridians | p. 3, TeX 90–91; fig. p. 4 | Requires compatible access paths and an explicit product convention. The source says to choose them; arbitrary independently transported meridians do not suffice. |
| Even-reduction facet hull | Hegedüs–Károlyi v3 p. 4, TeX 396 | The hull of the facet `x_j=n` is mistyped with `x_j=1`; replace by `x_j=n`. |

Full mathematical explanations, exact counterexamples, and corrected contracts are in `SOURCE_REPAIRS.md`. The explanatory counterexamples are source-audit arguments and have not themselves been formalized. The corrected monodromy contracts and the other implementation resolutions listed there are now compiled Lean theorems.

## Cited even-dimensional reduction

The exact [Hegedüs–Károlyi arXiv:2305.06202v3](https://arxiv.org/abs/2305.06202v3), revised 31 May 2024, was acquired through abstract, HTML, PDF, and source endpoints. Its PDF has ten pages; the required reduction is PDF p. 4 immediately after **Conjecture 6**, TeX lines **383–399**. The publication cited by Kong–Zeng is *Acta Mathematica Hungarica* 174 (2024), 453–461.

| Artifact | SHA-256 |
| --- | --- |
| `sources/2305.06202v3/abs.html` | `63aba5c2484ff6fbebfd551286a014fda53ba0eba9f7e6e3ad8ffccd69349728` |
| `sources/2305.06202v3/paper.html` | `e651381b2175f1d582620cfe34b5046f29e1f419e2c5e75cd5e30968766bdcd1` |
| `sources/2305.06202v3/paper.pdf` | `f959adaacc379c75a49655894b324df317dd056774f8579f70cff3418d045c3a` |
| `sources/2305.06202v3/source.gz` | `51a596b0483975e903715823f1dccc5bdeaccf256b23f116da9e4c3c40c132eb` |

The reduction assumes a small cover, partitions vertices by the coordinate containing `n`, chooses a facet contained in none of the covering hyperplanes, applies the odd-order bound on the facet, and counts. `PermutohedronCover/EvenReduction.lean` implements this argument with the corrected facet equation. Its compiled proofs handle degenerate restricted equations and establish that a nonambient hyperplane cannot contain two complete facets. The public even cover bound composes this reduction with the odd theorem; the cited paragraph is not an unproved mathematical dependency.

The secondary source links an arXiv non-exclusive distribution license, rather than CC BY. Its third-party license status is recorded in `sources/README.md`; no public republication was performed.

## Fidelity boundary and verification status

Source acquisition, version confirmation, page/label mapping, original figure preservation, the cited reduction reading, mathematical diagnosis of the requested four issues, and the historical source-to-declaration mapping and three statement audits are complete. The unified statement audit also passes; complete unified verification is a separate exact-commit requirement recorded through `VERIFICATION.md`, not an outcome asserted by this source audit. An additional cited-source typo was documented and its corrected reduction implemented. There is no external source-access blocker.

All five numbered results, with documented repairs to Claims 4–5, are implemented. The sharp constructions, generic and four-element consequences, dimension-one boundary, convex-vertex/affine-span identifications, and arbitrary-hyperplane bridges are also compiled. The proof retains analytic monodromy and uses the completed F2 symmetric norm argument for the sharp intersection bound; it does not claim a general Bézout or curve-degree formalization.

The earlier local build passed 8724 jobs; its 18-declaration axiom evidence remains in `verification/integration-check/`. Earlier independent replay of three foundation theorems remains historical subset evidence. The subsequent complete C2 run passed all three configurations and all 18 actual Comparator/NanoDa/Lean replays, all statement isolation and metadata/dependency/source checks, and stable Linux documentation (26,350 jobs and 45 project pages). All 175 tracked-file hashes remained unchanged and the verified checkout was clean. [VERIFICATION.md](VERIFICATION.md) and the [C2 evidence](verification/candidate-c2-complete/README.md) identify the exact source commit and retain the earlier verification history. The later verified split baseline C3, `141d1262bbe417f2701285aaa772e9196a08a478`, supplies the preserved statements used by the consolidation audit. Neither historical run verifies the one-configuration submission. A successful unified receipt must identify its own exact source commit and configuration; this source audit was completed before that run was certified and does not predict its outcome.

WPT provenance, its exact immutable revision, and the checked import/adapter evidence are recorded separately in `WPT_DEPENDENCY_AUDIT.md`. This source audit does not substitute a paper citation for that dependency verification.
