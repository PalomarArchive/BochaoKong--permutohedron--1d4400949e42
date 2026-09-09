# Independent monodromy-statement audit

> **Historical split-statement audit.** This report records the monodromy statement file and verification before consolidation at C3 `141d1262bbe417f2701285aaa772e9196a08a478`. Its statement/configuration hashes and run results are historical. The current single submission contains all eighteen contracts in [PermutohedronChallenge.lean](PermutohedronChallenge.lean), selected by [comparator.json](comparator.json); see the current [STATEMENT_AUDIT.md](STATEMENT_AUDIT.md) and [legacy archive](verification/legacy-split-statements/README.md). The original audit below, including any failed-candidate history, is preserved.

**Verdict: PASS FOR STATEMENT FREEZE AND C2 MECHANICAL AGREEMENT at the hashes below; overall COMPLETE_WITH_DOCUMENTED_SOURCE_REPAIRS.** This audit accepts the two corrected genuine-path contracts with source repairs R1 and R2. Both passed actual Comparator, NanoDa, and Lean replay in the complete C2 run. The false literal winding-number-only statement printed as Claim 4 and arbitrary repeated traversal under Claim 5 remain outside the accepted claims. See [C2 evidence](verification/candidate-c2-complete/README.md) and [VERIFICATION.md](VERIFICATION.md).

| Audited file | SHA-256 | Size |
| --- | --- | --- |
| `ChallengeMonodromy.lean` | `d7c3dae7ebad212485a743b47cf122eedecc866b776052d6531bcb320774df32` | 73 lines, 3410 bytes |
| `comparator-monodromy.json` | `a5feb76acb5ea2a2f752ba1b02083f60605ca28e8b405c0281874d80bdc46c7a` | Two selected theorem declarations |

The audited source is Kong–Zeng, [arXiv:2509.13877v3](https://arxiv.org/abs/2509.13877v3), Claims 4 and 5 on PDF page 3 / `sources/2509.13877v3/tex/main.tex:82–88`, their proofs at lines 102–137, and the root/ordered-fiber distinction at lines 76–80. The exact source corrections and explicit counterexamples are documented separately in `SOURCE_REPAIRS.md`. Overall completion must retain the label `COMPLETE_WITH_DOCUMENTED_SOURCE_REPAIRS` rather than claiming literal unchanged source statements.

## Fixed objects and the genuine-lifting predicate

All eight fixed definitions in the Challenge match their implementation definitions textually: `Point`, `generatingPolynomial`, `familyPolynomial`, `fiberPolynomial`, and `criticalValueSet` match `Basic.lean`; `IsPolynomialLoopMonodromy` matches `MonodromyContracts.lean`; `positiveCircleLoop` and `circleLoop` match `Meridians.lean`. The two selected theorem types also match their implementations textually. No proof-module object, covering-map package, WPT chart, analytic coordinate, supplied monodromy permutation, or assumed branch enumeration appears in the public types.

`IsPolynomialLoopMonodromy F y loop perm` quantifies over **every actual root** of `(F y)`. For each root it requires both an actual continuous `Path` from that root to its proposed image, satisfying the polynomial equation at every loop time, and uniqueness of the endpoint of every continuous root lift with that initial root. The existence conjunct prevents the endpoint condition from becoming vacuous. The permutation is a bijection of the complete subtype `{z : ℂ // (F y).eval z = 0}`, not a selected subset or an arbitrary labeled finite model.

The predicate contains no reference to the desired cycle or swap properties. Its implementation has a separately proved uniqueness lemma, and `rootMonodromy_isPolynomialLoopMonodromy` constructs its witnesses from the actual covering lift and covering-lift endpoint uniqueness. Thus it is a faithful elementary interface to root monodromy. The wrappers state branch avoidance separately for their whole loops; endpoint avoidance is not substituted for avoidance at intermediate times.

The Comparator configuration correctly leaves `definition_names` empty: these are fixed bodies, not definition holes. Both selected theorem types reach every fixed definition in this Challenge, so actual dependency traversal must compare their full bodies. The text checks in this report are supplementary evidence and do not replace the final mechanical comparison.

## Corrected Claim 4: transported Euclidean meridians

`meridian_root_path_lifting_is_transposition` uses the explicit signed fiber polynomial and hypotheses at a critical pair `(p,v)`:

1. `hzero` places `p` on the fiber above `v`.
2. `hcrit` says `F'(p)=0`, so `v` is an actual signed critical value.
3. `hsimple` says `F''(p)≠0`, making this critical point simple and the corresponding fiber root exactly double.
4. `hregular` says every other root of that same fiber is simple. Equivalently, no distinct critical point lies over `v`.

These are the needed local hypotheses, not the conclusion. They are implied by the source's distinct-critical-values setup. The existing `critical_point_simple_of_distinct_criticalValues` and `critical_point_unique_of_distinct_criticalValues` explicitly supply them; the source's injective real tuple additionally supplies its real-rooted context. The public local theorem is valid for every real tuple satisfying the displayed local hypotheses, so omission of a global tuple-injectivity or global critical-value-distinctness hypothesis is a **generalization**, not an attempt to infer the conclusion from insufficient data. Collisions among critical values different from `v` are harmless to this local statement.

The conclusion provides one strictly positive radius. For every nonzero displacement `z` inside that radius, the actual circle

`circleLoop v z t = v + z * exp(2*pi*i*t)`

has radius smaller than its distance to every other branch value and avoids the entire branch set at every time. The theorem then quantifies over **every** admissible basepoint `y`, proves that a branch-avoiding connector to `v+z` exists, and proves the transposition assertion for **every** such connector. The loop is explicitly the connector, followed by the once-positive Euclidean circle, followed by the reversed connector. This uses chronological `Path.trans` and avoids an ambiguous multiplication convention.

The resulting permutation satisfies the genuine-lifting predicate and `perm.IsSwap`. This means it swaps two distinct roots and fixes every other root, not merely that one pair has exchanged or that its parity is odd. Existence of an actual swap also excludes an empty or singleton root-fiber loophole.

This is precisely source repair R1. Winding numbers alone describe only abelianized loop information. The quartic example in `SOURCE_REPAIRS.md` has a loop with winding vector `(1,0,0)` whose root permutation is a four-cycle. Such a loop need not be a transported small meridian and is intentionally outside the corrected contract. Arbitrary branch-avoiding connectors remain allowed because they conjugate the actual local transposition; no compatibility of several independently chosen connectors is asserted here.

## Corrected Claim 5: the explicit once-positive outer circle

`large_circle_root_path_lifting_is_nCycle` applies to every real tuple of length `n ≥ 2`. It returns a strictly positive radius containing **every** signed critical value strictly inside it. For every complex initial point with modulus larger than that radius, the explicit loop

`positiveCircleLoop y t = y * exp(2*pi*i*t)`

avoids the branch set and has genuine root-lifting monodromy with all of the following properties: `IsCycle`, order exactly `n`, no fixed root, and actual root-fiber cardinality exactly `n`. The cardinality and full-support assertions prevent a shorter cycle on a selected root subset from satisfying the public contract. The radius quantifier is uniform in the initial angle and in all sufficiently large moduli. Positivity of the radius also excludes a constant circle at the origin.

Tuple injectivity and distinct critical values are unnecessary for this infinity theorem: every polynomial family supplied by a length-`n` tuple has the same nonzero leading coefficient and degree, while sufficiently large fibers are regular. Its broader scope is valid and includes the source setup.

This is source repair R2. A trajectory that is a circle does not specify the number of traversals; repeated traversal raises the cycle to a power and can give the identity. The frozen formula specifies exactly one positive traversal. Inversion used inside the infinity proof reverses orientation; `rotationPath_inv` in the implementation records that sign change. The statement does not demand a false equality between the two orientations' endpoint permutations. The reverse once-circle yields the inverse cycle and therefore the same cycle type, but an additional arbitrary-traversal theorem is not claimed.

The explicit range `n ≥ 2` is appropriate for Mathlib's nontrivial `IsCycle` predicate and for a genuine transposition. For `n = 1`, the polynomial fibers are singletons and every loop acts by the identity, so asserting `IsCycle` together with no fixed root would be false. The separate dimension-one intersection/no-cover contracts document the source's positive-dimensional boundary. These two monodromy contracts deliberately cover the substantive `n ≥ 2` range and make no empty-tuple convention.

## Root action, ordered action, and scope of this freeze

The permutations in the public contracts act on the `n` individual polynomial roots, as required by the source's phrase “a transposition/cycle in the permutation group of `R_y`.” They are not claimed to be a transposition or an `n`-cycle on the `n!` ordered tuples. The implementation's `orderedCover_monodromy_eq_induced` identifies the actual ordered-cover action with coordinatewise root transport; this bridge was independently reviewed in the second pass of `AUDIT_FINDINGS.md`. That distinction prevents the false conclusion that a root swap moves only two ordered tuples.

Neither public contract asserts that arbitrary separately transported meridians multiply to a particular outer boundary. The compatible-access-path/product obligation from source repair R4, including Mathlib's multiplication-order convention, is discharged by the separate `FiniteMeridianSystem` construction and its use in `FullMonodromy`. Acceptance of these two statements does not discharge that obligation by assumption.

## Independent compilation and freeze recommendation

`python3 scripts/isolate-challenge.py ChallengeMonodromy.lean` succeeded after copying the file to a temporary directory. The only direct import is `Mathlib`; `LEAN_PATH` contained only the pinned Mathlib closure, with project and WPT paths excluded. Its two warnings are exactly the two deliberate theorem proof holes. Every fixed definition compiled without a hole, and no solution implementation was imported into the isolated Challenge.

The audited type/body matches and isolated compilation justify freezing this Challenge and its two-target configuration at the hashes above. Its implementation is integrated into the unique `PermutohedronSolution` module; the complete build and all 18 selected standard-three-axiom closures passed. The configuration hash includes the necessary proof-module rename after detecting WPT's conflicting generic `Solution` module; theorem selections, types, and fixed bodies did not change. The complete C2 verification below supplies actual Comparator dependency agreement and independent replay for both selected declarations. This statement audit does not independently review every analytic/topological proof in their implementation closure. Changes to any fixed definition or theorem type require a new statement audit.

## C1 rejection and implementation-only import/declaration-order alignment

The actual C1 monodromy Comparator rejected `PermutohedronCover.meridian_root_path_lifting_is_transposition` with “Challenge and solution theorem statement do not match.” C1's main and consequence configurations each passed their eight targets separately, including independent replay, but C1 **failed overall** because the monodromy configuration was rejected. The semantic source interpretation and the frozen statement remain accepted; mechanical agreement was not established by the earlier textual checks.

Independent `pp.all` dumps identify exactly two type-expression differences, both at the `circleLoop v z t` coercions in Claim 4's branch-avoidance clause. The Challenge's full Mathlib environment selected the complex normed-ring/topology instance through `CommCStarAlgebra.toNormedCommRing`; the implementation's narrow-import declaration of `circleLoop` selected `NormedField.toNormedCommRing`. The resulting `SeminormedCommRing` structures are definitionally equal, verified independently by an explicit equality proof using `rfl`. Their differing stored instance paths nevertheless caused the structural comparison failure. Claim 5's original full type dumps were already identical. This diagnosis does not alter the source's hypotheses, circle formula, orientation, root fiber, or lifting contract.

The first adjustment aligned `Meridians.lean`'s import header with the Challenge's full Mathlib environment, adding an explanatory comment. The file changed from SHA-256 `ffeb5056118e0cf9e8a61abff53f4b78b1f52b3e21735b141c008cb5371cc9c8` to `53c329c3bed38281b39df405df3a838fc81819c58e2aed4a3878f2b47d620d5b`. No theorem text, definition body text, public predicate, or frozen statement was edited; this Challenge still has hash `d7c3dae7ebad212485a743b47cf122eedecc866b776052d6531bcb320774df32`.

After this first dependent rebuild, independently compared full theorem-type dumps matched the frozen Challenge byte-for-byte for both targets. All 18 selected axiom closures remain exactly the standard three. All eight fixed definition types and computational data agree; their raw proof-inclusive dumps differ only in `circleLoop`'s generated proof-helper names, caused by declaration-order-dependent sharing of a numeral-two instance proof and shifted continuity/endpoint proof indices. Accordingly this audit does **not** claim raw byte equality of every proof-inclusive definition body. Actual Comparator handling of those proof components and independent replay remain authoritative.

Review of the actual pinned Comparator confirmed that those proof auxiliaries also participate in comparison. The owner therefore made a second implementation-only adjustment: moving `positiveCircleLoop` verbatim from `MonodromyContracts.lean` into `Meridians.lean`, before `circleLoop`. This matches the frozen declaration order and generated proof sharing. Every public name, formula, hypothesis, and frozen statement remains unchanged. Final source hashes are `356a045d3528ba0ca340c702c7352dcdb2aa4e13841e74e080897b7a9ab1a042` for Meridians and `86ed0dabe422dd27b12b952f5f1fba6f47d6ac1ebbdefd83249b317b695c59a2` for MonodromyContracts.

The final local re-audit compared both complete theorem-type dumps and the proof-inclusive dumps of all eight fixed declarations **plus all seven generated proof auxiliaries**. Independent `cmp` checks now pass exactly. Both full declaration dumps have 173823 bytes and SHA-256 `85bb36e716b02497b8c4946774fec170dcd6ff384dc25d885dfd98020d917663`. No proof erasure or proof-irrelevance shortcut is used in this equality check. The dependent build passed 8717 jobs, and all 18 newly checked public axiom closures remain exactly the standard three.

This closed the local type/body/auxiliary mismatch without changing the frozen contract or reducing checker requirements. At that stage, all three actual configurations and a complete fresh committed verification still had to pass. V1 in `AUDIT_FINDINGS.md` retains the exact failed-candidate diagnostic and both implementation adjustments; the C2 result below resolves that remaining verification obligation.

## Complete C2 verification

Candidate C2 `ae3d13659e04d886bf702e3dfa5249d750300f5c` passed both monodromy declarations through the actual pinned Comparator, NanoDa, and Lean replay. All three configurations passed all 18 selected declarations; their actual axiom closures contain exactly `propext`, `Classical.choice`, and `Quot.sound`. The complete protected Linux run also passed all three frozen-hash and Mathlib-only isolation checks, metadata validation, dependency/source checks, the 8724-job build, and the 26350-job documentation build with 45 project pages. It exited zero, with all 175 tracked-file hashes unchanged and a clean candidate checkout. See [candidate-c2-complete](verification/candidate-c2-complete/README.md).

C1 remains an overall failed candidate, including its intermediate failed alignment. C2 passed without any frozen statement change, proof-body exemption, or relaxed checker. This result certifies C2; reproduction of the subsequent report commit is recorded separately in `VERIFICATION.md`.
