# Integration log

**Mathematical status: COMPLETE_WITH_DOCUMENTED_SOURCE_REPAIRS.** The latest change consolidates the eighteen contracts into one submission. The entries below are chronological records, including C1's failed verification and the successful historical split runs. A verification certificate applies only to its recorded commit and configuration; current evidence is reached through [VERIFICATION.md](VERIFICATION.md).

## Initial setup — 2026-09-09

- Read the user's task instructions; native collaboration tools inspected (17 total concurrent slots). The original prompt was subsequently removed from the repository and its published history at the maintainer's request.
- Empty repository initialized. Sibling `wpt` is read-only, clean at b4a7273fe5c9752753c52e10494097569089642d. Public remote advertises that exact main SHA.
- Pinned Lean 4.32.0, Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997, WPT b4a7273fe5c9752753c52e10494097569089642d; manifest records full revisions.
- Development dependency caches are independent copy-on-write copies. No sibling source edits; final reproduction must fetch only public committed pins.
- `lake env lean -o .lake/build/lib/lean/PermutohedronCover/Basic.olean PermutohedronCover/Basic.lean` passed after adding classical decidability for finite filtering.
- Exact v3 source acquired by independent team. Source audit found required formulation repairs; they remain distinct from formal proofs.
- Current Palomar template uses compatible Lean 4.32.0; existing Linux Lima VM available for protected verification.

## Independent main Challenge freeze

- Independent verification agent audited the eight main/count/construction/algebra contracts against exact v3 and Basic definitions. Isolated Mathlib-only compilation passed.
- Frozen SHA-256: ce77896efb1b112ca8128326072176ad5a70278de01d979b11fe107774ca7760 (110 lines, 4452 bytes).
- Eight deliberate statement holes are confined to Challenge. No Solution proof uses holes.
- `definition_names` is empty intentionally: at the pinned Comparator revision that field exempts definition bodies as holes. Fixed bodies and the AffineHyperplane inductive declaration must instead be compared through theorem dependency traversal. `fiberPolynomial_at_product` ensures the otherwise unused fixed fiber polynomial is reached.
- Main solution declarations are not yet all implemented, and the main Comparator configuration has not passed. Separate faithful monodromy Challenges remain to be frozen.

## Proof integration milestones

- Local `lake exe cache get` passed: all 8639 cached files available, no download needed.
- Both exact upper-bound constructions and the polynomial basepoint identity passed protected Linux Comparator, NanoDa, and Lean replay in a hashed development snapshot. The actual theorem axiom closures are the standard three. Evidence is in `verification/development-foundations/`; this is not a main-theorem certificate or final clean-checkout run.
- Initial full development build exposed one `Fintype.card_perm` simplifier mismatch in CurveGeometry. Its owner corrected it; final full-build status is tracked separately.
- WPT quadratic model, real critical-point simplicity, odd critical-value separation, actual root and ordered-root covers/analytic charts, and the complete F2 norm inequality conditional on genuine full monodromy now compile.
- Claim 5's actual large-circle n-cycle theorem compiles, with exact order n, all-root control, and inverse orientation in reciprocal coordinates. Public path-lifting wrapper and independent statement audit are underway.
- Initial source/foundation commit: 3057e22 (development checkpoint; not the final verified candidate).


## Final mathematical integration and three statement freezes

- The local Euclidean meridian theorem, complete infinity cycle, compatible finite meridian system, correct reversed chronological group product, and full root-monodromy criterion now compile. Independent integration review found no mathematical defect in the final full-monodromy theorem.
- F2 is the selected sharp-intersection proof: weighted norm degree, actual analytic nonvanishing, and vanishing-order multiplicity are composed in Main with the proved monodromy criterion. All principal counting statements and both parity cover bounds are implemented with exactly their public source hypotheses.
- Consequences implements the actual generic cover bound and four-element three-cover obstruction. Convex-vertex, affine-span, arbitrary-hyperplane, and dimension-one contracts are explicit. Supporting GeometricConsequences derives connectedness and irreducibility from the source assumptions; no general geometric Bézout or curve-degree estimate is asserted.
- Main statement bytes remain frozen at `ce77896efb1b112ca8128326072176ad5a70278de01d979b11fe107774ca7760`. Monodromy statement hash: `d7c3dae7ebad212485a743b47cf122eedecc866b776052d6531bcb320774df32` (73 lines). Consequences statement hash: `c829ca01172ff7230346392351d1785aca6b750d96a7cd367935a8d4c244594e` (100 lines). Both additional files independently compiled with Mathlib-only LEAN_PATH.
- The first consequences freeze contained six unused copied definitions. Root authorized removing exactly those definitions after verification identified them as unreachable from the selected types. No theorem type or retained body changed; the reduced file was re-audited, isolated-compiled, and re-frozen.
- An actual normal-environment axiom audit exposed a module-name collision: dependency-first LEAN_PATH selected WPT's generic Solution module. Main entry points were renamed to `PermutohedronChallenge.lean` and `PermutohedronSolution.lean`; all three configurations use the unique proof module, and generic shims were removed. Main statement bytes and hash are unchanged.
- The complete local build passed 8724 jobs; cache restoration passed for 8639 entries. The final canonical axiom audit passed all 18 selected declarations with exactly the three standard axioms. All three frozen-hash checks and the unique-module resolution check passed. These results do not certify independent replay.
- All three final configurations select 18 declarations (8 main, 2 monodromy, 8 consequences). Candidate C1 was committed clean as `7ca7f7a21da74b1f5ae9199cbff2441077ee4b27`; the verification agent then began the complete fresh Linux run. Overall status is INCOMPLETE with mathematical implementation complete and final verification pending. Final comparisons, independent replay, documentation, and clean committed reproduction will be recorded against exact candidates.


## C1 rejection and corrected monodromy elaboration

- C1's main and consequence configurations each passed their eight declarations separately, including Comparator and independent replay, but C1 failed overall when monodromy comparison rejected the Claim 4 type. Two stored topology-instance paths differed at circleLoop application coercions, despite an independently checked definitional equality by `rfl`.
- The first implementation adjustment aligned Meridians' imports to full Mathlib. The theorem types then matched, but generated proof-helper names still differed. Because the actual Comparator also compares these auxiliaries, the owner additionally moved positiveCircleLoop verbatim into Meridians before circleLoop to align declaration-order-dependent proof sharing. No public name/formula/hypothesis or frozen Challenge changed.
- The final local re-audit found exact byte equality for both public type dumps and all eight fixed definition dumps plus seven proof auxiliaries (173823 bytes, SHA-256 `85bb36e716b02497b8c4946774fec170dcd6ff384dc25d885dfd98020d917663`). The dependent build passed 8717 jobs; all 18 newly checked public axiom closures are standard-three only. This is an implementation elaboration repair, not a source-statement repair or a relaxed checker.
- At this checkpoint, the corrected candidate still required all three actual configurations and a fresh complete committed run. C1 remains an overall failed candidate; its 16 accepted targets do not establish final completion. Details and source hashes are preserved in AUDIT_FINDINGS V1 and STATEMENT_AUDIT_MONODROMY.

## C2 complete verification and report finalization

- Candidate C2 `ae3d13659e04d886bf702e3dfa5249d750300f5c` passed the entire protected Linux verification run, with process exit zero and systemd exit zero. All three configurations passed actual Comparator, NanoDa, and Lean replay for all 18 selected declarations. Every selected declaration's actual axiom closure is exactly `propext`, `Classical.choice`, and `Quot.sound`.
- The same run passed the 8724-job build, all three frozen-hash and Mathlib-only Challenge isolation checks, both metadata validators, dependency/source checks, and the stable Linux documentation build (26350 jobs; 45 project pages). Rehashing all 175 tracked files found no changes, and the candidate checkout was clean.
- Durable evidence is [verification/candidate-c2-complete/README.md](verification/candidate-c2-complete/README.md) and [result.json](verification/candidate-c2-complete/result.json). This complete result supersedes C1's pending implementation-alignment gate without changing C1's failed verdict or erasing its diagnostics.
- After explicit verified-green authorization, the current-status reports were updated to **COMPLETE_WITH_DOCUMENTED_SOURCE_REPAIRS**. These edits preserve the original sources, frozen statements, mathematical proof code, source repairs, and F2 scope. The subsequent report commit has no replay claim from C2's result; its own reproduction is to be recorded separately in `VERIFICATION.md`.

## Single-submission refactor (after published C3)

User requested one Palomar entry with readable explanations of all results. The root consolidated
the three independently audited public statements into `PermutohedronChallenge.lean`, retained
all eighteen theorem names and fixed public definitions, and selected them together in the sole
`comparator.json`. The Classical section is closed before the path-lifting declarations to preserve
their original elaboration context. Legacy statements/configuration bytes and hashes are archived
under `verification/legacy-split-statements/`; archived JSON configs use `.snapshot` suffixes.

Lake now exposes one Challenge and the existing Solution, with the complete proof-library glob
unchanged. Focused local compilation passed 8,719 jobs. The independent source audit confirmed
all eighteen elaborated theorem types are unchanged, checked the fixed definitions, and accepted
the new freeze. The revised README and reader guide explain every selected result, and their
mathematical review passed. Verification and CI now require one complete replay and supplemental
human-attribution checks. Original source papers, mathematical proof modules, WPT, Mathlib, Lean,
and independent verifier pins remain unchanged. The original sibling projects remain read-only.

The captured development snapshot passed one actual eighteen-result Comparator, NanoDa, and
Lean-kernel replay, with protected process exit zero. It also passed a fresh Linux build,
all eighteen standard-three axiom audits, and Mathlib-only Challenge isolation. The local receipt
is `verification/runs/single-submission-development/README.md`; its complete raw log has SHA256
`d69243a29c1a131996bfd0bae39fd551fe0e817492816bb4b4c4e070660e3736`.
This proof/configuration check did not include metadata, documentation, or a final committed
candidate. Human attribution was still awaiting confirmation at this development checkpoint.

Bochao Kong subsequently confirmed that he is the human formalization author and responsible
maintainer. The metadata now records both roles and retains the separate Codex production
disclosure, without claiming human mathematical review or source-author endorsement. The user
requested that this refactor be pushed before the final committed verification and submission
handoff; that publication order does not itself establish a final verification result.

Final candidate identities and successful raw checks belong to exact-commit receipts rather than
to a self-referential SHA in that same commit. No Palomar authentication or registration occurs
as part of this refactor.
