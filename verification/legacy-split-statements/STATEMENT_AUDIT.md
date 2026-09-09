# Independent statement audit

**Verdict: PASS FOR THE MAIN CONTRACTS AND C2 MECHANICAL AGREEMENT; overall COMPLETE_WITH_DOCUMENTED_SOURCE_REPAIRS.** All eight main declarations passed actual Comparator, NanoDa, and Lean replay in the complete C2 run. [C2 evidence](verification/candidate-c2-complete/README.md) and [VERIFICATION.md](VERIFICATION.md) identify the verified candidate and complete checks.

The verification agent initially audited `Challenge.lean` independently of its author on 9 September 2026. The unchanged statement bytes are now frozen as `PermutohedronChallenge.lean`, with SHA256 `ce77896efb1b112ca8128326072176ad5a70278de01d979b11fe107774ca7760`, 110 lines, and 4452 bytes. Any statement edit requires a fresh semantic review and recorded hash. The initial audit and development-check sections below preserve their historical findings and then-pending obligations; the final integration and C2 sections supersede those statuses.

## Public objects and assumptions

| Surface | Audited evidence | Verdict |
| --- | --- | --- |
| Standard tuple | Line 19: `(i.val : ℝ) + 1` | Exactly `1,…,n`, with no shift |
| Distinct vertices | Lines 14–17: range / finite image of permutation action | Counts points, not permutation labels with multiplicity |
| Hyperplanes | Lines 24–30: arbitrary real normal, arbitrary real constant, normal nonzero | Genuine equations with no rationality, centrality, coordinate, or genericity restriction |
| Excluded ambient plane | Lines 35–36: actual set inequality | Disjoint parallel hyperplanes are permitted; no nonconstant-normal restriction is imposed |
| Covers | Lines 38–39: every member admissible; every vertex lies in a member | Finite indexed family, allowing harmless repeated members |
| Intersection | Lines 41–42: cardinality of the finite vertex set filtered by carrier | Counts vertices lying on the hyperplane, not all polytope points |
| Source polynomial | Lines 44–51: product `G`, `F=G-C(G(0))`, fiber `F+C((-1)^n*y)` | Correct source sign and removed constant term |
| Branch values | Lines 53–55: `F'(p)=0` and `F(p)+(-1)^n*v=0` | Correct signed critical-value convention |
| Branch finiteness | Lines 58–59: an actual `Finset` whose coercion equals the branch set and whose card is `n−1` | Infinite-set cardinality cannot silently collapse to zero |
| Distinct real tuple | Lines 82 and 89: explicit `Function.Injective a` | Visible in both Theorem 3 targets |

The normal-vector representation must still be connected by checked theorems to arbitrary geometric affine hyperplanes. `PermutohedronCover/Hyperplanes.lean` contains the proposed bridges `exists_affineHyperplane_of_isCoatom` and `AffineHyperplane.exists_isCoatom`; their integration build remains authoritative. Likewise the finite permutation orbit must be linked to convex-hull vertices by the checked convex-vertex bridge. These supporting obligations are not assumptions in the final main theorem types.

## Theorem contracts

- `odd_hyperplane_vertex_bound`: `n≥3`, odd `n`, an arbitrary admissible real hyperplane, bound `(n−1)!`. No genericity assumption is added to the standard odd case.
- `odd_vertex_cover_lower_bound`: `n≥3`, odd `n`, an actual admissible cover, conclusion `n≤m`.
- `even_vertex_cover_lower_bound`: `n≥4`, even `n`, an actual admissible cover, conclusion `n−1≤m`. The even case is present independently and is not obtained by specializing oddness incorrectly.
- `distinct_critical_values_hyperplane_bound`: `n≥2`, injective real tuple, finite signed branch set of cardinality `n−1`, arbitrary admissible hyperplane, conclusion `(n−1)!`. Irreducibility, Bézout, root monodromy, and covering-space facts are not added as hypotheses.
- `distinct_critical_values_cover_lower_bound`: the same substantive source assumptions and an actual cover, conclusion `n≤m`.
- `coordinate_vertex_cover_exists`: an injective real tuple in dimension at least 2 has a cover with `n` members. The public existential statement is appropriate, but the proof must implement and verify the coordinate construction specified in the source task.
- `even_standard_vertex_cover_exists`: even dimension at least 4 has a cover with `n−1` members. The proof must verify the complementary-coordinate construction, including nonzero normals and admissibility.

There is no hidden natural-subtraction boundary in these ranges. The source's dimension-one convention remains an explicit coverage question: the present Theorem 3 contracts cover `n≥2`, as requested for the substantive argument; any claimed literal positive-dimensional source coverage must separately handle `n=1`.

## Independent compilation and equality

`python3 scripts/isolate-challenge.py` successfully compiled a copied Challenge in a temporary directory. Its `LEAN_PATH` contained only the pinned Mathlib closure (`Cli`, `LeanSearchClient`, `Qq`, `aesop`, `batteries`, `importGraph`, `mathlib`, `plausible`, `proofwidgets`), with project and WPT paths excluded. The eight warnings are deliberate Challenge theorem holes. There are no public definition holes. The Challenge directly imports only `Mathlib`.

The fixed declaration block from `abbrev Point` through `HasDistinctCriticalValues` is byte-for-byte textually identical to the corresponding block in `Basic.lean`, ignoring surrounding whitespace. This is useful audit evidence but **not** the final mechanical definition-agreement check. Solution comparison has not run.

At the pinned Comparator revision `68a064109f01c08f47c8edc9f51d6a2bbffaa188`, `definition_names` identifies *definition holes*: `definitionHoleMatches` compares only the declaration's name, type, universe levels, and safety, permitting a different body. Moreover that path requires `.defnInfo`; the structure `AffineHyperplane` is `.inductInfo` and would be rejected with “Challenge constant is not a definition.” Therefore fixed definitions and structures should not be placed in `definition_names`. Their exact values are compared by the ordinary dependency traversal from the selected theorem types, which compares complete constants.

The first audited version (`eb41d90786d4f132965efa826d420f9fb885e32fd35102aa2b594f83f5e61010`, 105 lines) did not mention `fiberPolynomial` in a selected theorem type. After this audit finding, the root added `fiberPolynomial_at_product` with the same statement as the existing proof in `SymmetricPolynomials.lean`. The added contract is the actual identity `p_{a,∏a}=G_a` and introduces no hypothesis. The seven main contracts and all fixed objects are unchanged. The new eighth theorem's type reaches `fiberPolynomial`; together the eight compared types reach every shared fixed public object. The revised Challenge compiled independently with eight deliberate proof-hole warnings and the new hash recorded above. Keep `definition_names` empty; actual Comparator traversal must still run.

## Initial scope and freeze blockers (historical)

Claims 4 and 5 are not present in this main Challenge. Their actual roots/path-lifting formulations and configuration coverage remain mandatory. Generic-tuples and four-element consequences also require the separate coverage ledger; this main file does not advertise them as proved. Public claims must distinguish a transported small meridian from winding-number-only data and a once-traversed large circle from arbitrary repeated traversal.

No main Solution proof, actual Comparator pass, NanoDa replay, or final axiom audit is established by this statement audit. Freeze only after the final supporting bridge checks, fixed-definition dependency coverage, complete configuration inventory, source-dimension decisions, and independent semantic review of any later edits.

## Subsequent development proof check (historical)

The three targets `coordinate_vertex_cover_exists`, `even_standard_vertex_cover_exists`, and `fiberPolynomial_at_product` subsequently passed genuine Comparator, NanoDa replay, Lean replay, and actual standard-three-axiom auditing in the hash-identified development snapshot documented in `verification/development-foundations/`. This checks their referenced fixed-definition closure. The five main counting targets and monodromy claims remain unverified; the full eight-target agreement check remains pending.


## Final module identity and integration update

The main statement file is now `PermutohedronChallenge.lean`; its exact bytes, 110-line length, and SHA-256 `ce77896efb1b112ca8128326072176ad5a70278de01d979b11fe107774ca7760` are unchanged from the audited statement. The final proof entry point is `PermutohedronSolution.lean`. This necessary module-identity change resolves an observed dependency-first LEAN_PATH collision with WPT's own generic Challenge/Solution modules; no generic compatibility shim remains. The main configuration now selects `PermutohedronChallenge` and `PermutohedronSolution`, with the same eight theorem names and fixed definitions. Its SHA-256 is `91617dc26c4b41d874b0c40602627984c2642c2acc91abbb42752b79a944022f`.

All eight main declarations are implemented, and the complete local build plus all 18 final public axiom closures passed. The separate monodromy and consequence statements have independent freeze audits, including the dimension-one boundary. The main semantic freeze remains accepted because no statement bytes changed. All three frozen-hash checks and the unique-module source-resolution check passed before C1. The complete C2 verification below supersedes the earlier pending mathematics and verification statuses; the separate C1 monodromy rejection remains recorded in `AUDIT_FINDINGS.md` and `STATEMENT_AUDIT_MONODROMY.md`.

## Complete C2 verification

Candidate C2 `ae3d13659e04d886bf702e3dfa5249d750300f5c` passed all eight main declarations through actual Comparator dependency agreement, NanoDa, and Lean replay, together with all ten declarations in the other two configurations. All 18 actual axiom closures contain exactly `propext`, `Classical.choice`, and `Quot.sound`. The complete protected Linux run also passed all three frozen-hash and Mathlib-only isolation checks, metadata validation, dependency/source checks, the 8724-job build, and the 26350-job documentation build with 45 project pages. The run exited zero, with 175 tracked-file hashes unchanged and a clean candidate checkout. Durable evidence is in [candidate-c2-complete](verification/candidate-c2-complete/README.md). This records C2; reproduction of the subsequent report commit is tracked separately in `VERIFICATION.md`.
