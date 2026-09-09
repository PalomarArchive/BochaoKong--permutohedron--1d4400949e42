# Independent adversarial audit of the developing proof interfaces

**Historical audit snapshots.** These sections preserve resolved proof obligations, C1's failed verification, and complete verification at split candidate C2 `ae3d13659e04d886bf702e3dfa5249d750300f5c`. The mathematical classification is **COMPLETE_WITH_DOCUMENTED_SOURCE_REPAIRS**. The later consolidation is audited in [STATEMENT_AUDIT.md](STATEMENT_AUDIT.md); its exact-commit verification is separate from the [C2 evidence](verification/candidate-c2-complete/README.md), as explained in [VERIFICATION.md](VERIFICATION.md).

Scope: `RootCover`, `OrderedRootCover`, `WPTBridge`, `RealCriticalPoints`, `OddCriticalValues`, `SymmetricMonodromy`, `NormPolynomial`, and `Hyperplanes`, checked against the statement-fidelity requirements summarized in [AUDIT_REPORT.md](AUDIT_REPORT.md) and the preserved arXiv:2509.13877v3 source. This audit did not edit any mathematical module. The mathematical conclusions below concern the named interfaces and the source snapshots listed at the end, not later changes elsewhere in the repository.

**Result:** No false mathematical statement, hidden theorem-sized package, or nonstandard axiom was found in the inspected compiled declarations. The weighted norm bound, real critical-point argument, WPT adapter, and actual root-lifting action pass their local contracts. Three precise integration gates are recorded below with counterexamples to the invalid implications they guard against; the genuine ordered-path portion was closed during the audit. These are not assertions that the current auxiliary lemmas themselves are false.

## A1. A degree bound plus admissibility does not prove the norm is nonzero

**Relevant declarations:** `NormPolynomial.lean`, `specializedAffineNorm_natDegree_le` (lines 185–195), `specializedAffineNorm_eval_eq_product` (210–227), `hyperplaneNorm` (235–237), and `hyperplaneNorm_natDegree_le` (239–241); `Hyperplanes.lean`, `exists_vertex_not_mem_of_admissible` (71–75).

**Rejected implication:** An injective generating tuple and an admissible hyperplane do not by themselves imply `hyperplaneNorm a H ≠ 0`. Consequently the norm degree theorem cannot yet be substituted into a polynomial root-count theorem without an independently proved nonzero hypothesis. The zero polynomial has `natDegree = 0` in Lean; its finite degree bound is not a finiteness statement about its zero set.

**Explicit counterexample:** Take `a=(-3,-1,1,3)` and `H : x₁+x₂=0`. The ambient hyperplane is `x₁+x₂+x₃+x₄=0`, so `H` is genuine and admissible. The vertex `(-3,-1,1,3)` is outside `H`. Nevertheless

\[
G_a(z)=(z^2-9)(z^2-1)=z^4-10z^2+9,
\quad F_a(z)=z^4-10z^2,
\quad p_{a,y}(z)=z^4-10z^2+y.
\]

Every root multiset is a union of opposite pairs, with multiplicities included. Therefore among all coordinate permutations at least one factor `x_(σ1)+x_(σ2)` is zero for every parameter. The norm polynomial is identically zero. Here the two critical points `±√5` have the same signed critical value `25`, while the third critical value is `0`; thus the example fails precisely the distinct-critical-values hypothesis that the final theorem must use.

**Required resolution:** Derive nonvanishing using distinct critical values and actual full symmetric monodromy, together with analytic continuation of a locally zero factor. `AnalyticNorm.lean`'s auxiliary `eq_zero_of_preconnected_analytic_charts` explicitly requires analytic charts and a preconnected total space; those hypotheses must be proved for the chosen space, or replaced by a direct pathwise continuation argument. The existence of one vertex outside `H` is the contradiction at the end of this proof, not its replacement.

**Status:** Open integration obligation. No erroneous invocation of the implication above was observed in the audited files. The new `frozenElementaryCoordinates`/`hyperplaneNorm` wrapper correctly freezes elementary symmetric coordinates, rather than the original tuple entries.

### A1b. The norm counts vertex multiplicities above one parameter

**Rejected implication:** A bound on the number of distinct roots of the univariate norm polynomial does not by itself bound the number of vertices on `H`.

For the standard tuple `(1,2,3)` and `H:x₁=1`, two vertices lie on `H`: `(1,2,3)` and `(1,3,2)`. Both have the same parameter `S₃(a)=6`. The norm is `(6-y)²`; it has one distinct zero but multiplicity two. The desired sharp bound is two vertices. This example satisfies the odd standard critical-value condition.

**Required resolution:** At the generating parameter, use complete distinct analytic root branches and the exact product identity to show that each distinct vertex on `H` contributes at least one to the vanishing order. The indexing over permutations becomes indexing over distinct vertices only after the injective-tuple orbit bijection is used. No claim of this multiplicity step is made by `specializedAffineNorm_eval_eq_product` alone.

**Status:** Open integration obligation; the existing algebraic norm identity is correct.

## A2. Chronological path concatenation reverses permutation products

**Relevant declarations:** `RootCover.lean`, `rootTransport_trans` (161–165), `rootMonodromy` (177–185), `rootTransport_conjugate` (209–213); `SymmetricMonodromy.lean`, `transpositions_generate_symmetric_of_product_cycle` (129–136). At the pinned Mathlib revision, `AlgebraicTopology/FundamentalGroupoid/FundamentalGroup.lean:45` proves

```lean
FundamentalGroup.mul_def : p * q = q.trans p
```

Mathlib's `Topology/Homotopy/Lifting.lean:418–422` proves that first traversing `γ`, then `δ`, acts by `ρ(δ)(ρ(γ)(r))`.

**Rejected implication:** `ρ(γ.trans δ)=ρ(γ)*ρ(δ)` is generally wrong when `*` is Lean's permutation multiplication. For noncommuting swaps `(12)` and `(23)`, its sides are opposite 3-cycles. The correct chronological formula is `ρ(γ.trans δ)=ρ(δ)*ρ(γ)`.

The current implementation handles this correctly: `rootTransport_trans` uses `Equiv.trans`, while `rootMonodromy` is a monoid homomorphism for Mathlib's reversed fundamental-group multiplication. `rootTransport_conjugate` also uses chronological `.trans`, so its transport direction is correct. The finite-group theorem uses `List.prod`, hence ordinary group multiplication, not chronological path concatenation.

**Required resolution at the meridian handoff:** State the outer-boundary relation directly in Mathlib fundamental-group multiplication, or reverse the chronological list before applying the permutation product theorem. An alternative is to prove directly that the actual infinity cycle belongs to the subgroup generated by the meridians. For transpositions, reversing the list inverts its product and therefore preserves full-cycle type, but this does not make an incorrectly ordered equality true.

**Status:** Existing interfaces pass. Convention must remain explicit in the forthcoming compatible-meridian construction; no incorrect product relation exists in the inspected files.

## A3. The induced ordered action needs its analytic/topological continuation bridge

**Relevant declarations:** `OrderedRootCover.lean`, `orderedRootAction` (131–162), `orderedRootProjection` (307–309), and `orderedRootProjection_card_fiber` (335–339); `RootCover.lean`, `orderedRootMonodromy` (228–237), `exists_analytic_root_enumeration` (285–321), and `exists_analytic_root_tuple_through` (340–365).

The root action is genuine: `rootMonodromy` invokes Mathlib's covering lift, and the induced action applies that permutation to every entry of a complete root enumeration. It is not an arbitrary permutation satisfying a desired conclusion. The source's two actions are correctly distinguished: `orderedRootAction_not_isSwap` (OrderedRootCover lines 349–366) proves that for at least three roots a nonidentity root permutation cannot act as a transposition of only two ordered tuples.

However, the reviewed `orderedRootProjection_card_fiber` is a set-theoretic fiber statement. The type equivalences to complete orderings are not, by themselves, analytic charts or a proof that `orderedRootProjection` is a covering map. Likewise, `orderedRootMonodromy` is currently defined as the induced root action; the captured 378-line RootCover snapshot did not yet identify it with actual ordered paths. A follow-up below records the added path construction, so this earlier observation must not be read as a rejection of those later declarations.

**Rejected implication:** Connectedness of the `n`-root cover, or transitivity on `n` individual roots, does not imply connectedness of the `n!`-ordering cover. In the symmetric quartic from A1, the root-cover total space is a complex plane with finitely many points removed and is connected. Along an ordered root lift, the index pairing into opposite roots is preserved. Different pairings give different ordered monodromy orbits. The full symmetric root action, not mere root transitivity, is what joins all orderings.

**Required resolution:** Either prove analytic local charts and actual ordered projection lifting, then deduce connectedness from full symmetric root monodromy, or prove identity propagation directly along simultaneous individual root lifts. The already-proved simultaneous analytic enumeration and tuple-through-root lemmas supply appropriate local inputs. Do not install an unproved `PreconnectedSpace (OrderedRootSpace a)` instance or discharge an analytic chart hypothesis by the finite fiber count.

**Status:** The original snapshot had this open integration obligation. Subsequent `orderedRootPathLift`, `orderedRootPathLift_projects`, `orderedRootMonodromyPath`, and `orderedRootPath_of_monodromy` provide the direct genuine-path bridge. The analytical continuation/connectedness input for the nonvanishing proof still must be discharged, as in A1. A covering-map abstraction for the ordered projection is not required if the direct path route closes those inputs.

## Verified local contracts and edge cases

| Concern | Inspected declaration/evidence | Audit result |
| --- | --- | --- |
| Sharp norm degree | `weight_le_totalDegree_esymmAlgHom`, `last_mul_exponent_le_weight`, `specialize_last_natDegree_le`, and `specializedAffineNorm_natDegree_le` | In `Fin (k+1)` variables the bound is `k!`, hence `(n-1)!` in ambient order `n`. The proof uses homogeneous decomposition and injectivity of elementary-symmetric substitution; it does not merely assert the weighted-degree step. |
| All roots in every regular fiber | `fiberRootEnumeration`, OrderedRootCover 25–44; `rootProjection_finite_fiber/card_fiber`, RootCover 217–226 | A separable degree-`n` polynomial and algebraic closedness provide a bijective enumeration of all roots. Finiteness is established from the equivalence before cardinality is used. |
| Every nearby root covered by local labels | `exists_analytic_root_enumeration`, RootCover 287–321 | Finite intersections give simultaneous analytic branches; pairwise distinctness persists; the monic degree theorem proves exhaustion of every nearby fiber. No global continuous labels on the punctured plane are assumed. |
| Actual path lifting | `rootTransport`, `rootPathTransport_apply_eq_of_lift`, RootCover 145–153 and 239–260 | Uses `IsCoveringMap.monodromy` and its uniqueness/endpoint theorem for paths in the actual parameter-root graph. |
| Root/order action distinction | `orderedRootAction_no_fixed_points`, `orderedRootAction_moved_card`, and `orderedRootAction_not_isSwap` | Nonidentity root permutations move every ordering. The induced representation is faithful and is a homomorphism. |
| WPT dependency used analytically | `exists_quadratic_preparation`, WPTBridge 67–106 | Imports the existing classical WPT; correctly shifts parameter/base coordinates and returns analytic coefficient functions, analytic unit, and a neighborhood factorization. |
| Completed-square derivative and unit | `exists_signed_quadratic_ramification_model`, WPTBridge 171–184 | `β(v)=0`, `β'(v)=-(-1)^n/g(p,v)≠0`; a genuine open neighborhood has nonvanishing unit. Source sign is preserved. The model is a local input, not a claim that the root-swap path calculation is already complete. |
| Preservation of other local roots | `exists_simple_root_branch`, WPTBridge 207–251 | Gives an actual local analytic branch with uniqueness on an open neighborhood. The later small-loop proof still needs simultaneous neighborhood shrinking and lift agreement for every other root. |
| Arbitrary injective real tuple | `realGeneratingPolynomial_derivative_roots_card/nodup/splits`, `critical_point_is_real`, `critical_point_simple` | Distinctness is visible where needed; the general argument does not assume the tuple was supplied sorted. Ordered interval statements explicitly take `StrictMono`; they are used with the proved monotonicity of the standard tuple. |
| Distinct critical points versus values | `hasDistinctCriticalValues_of_real_critical_eval_inj`, RealCriticalPoints 215–257; final odd theorem 285–291 | The bridge requires and proves injectivity of critical *heights*, then constructs the finite signed branch-value set with exact cardinality. No replacement by mere distinct critical points. |
| Odd extrema endpoint | `standardProduct_critical_abs_step`, OddCriticalValues 209–221 | Zero-based hypothesis `j+1<2*k` ensures the next critical interval exists. The proof uses a unit-shift product identity instead of copying the printed ratio; this is an elementary proof adaptation consistent with the corrected source range. |
| Positive dimension and `n=0` | `real_critical_point_simple`, `critical_point_is_real`, and `critical_point_simple` all require `1≤n`; symmetric-coordinate fiber equivalence likewise | At `n=0`, `F=0` and its derivative vanishes at every complex point, even though the multiset `Polynomial.roots 0` is empty. The guard on the actual critical-point theorems prevents this from being mistaken for a finite critical set. The unguarded derivative-*root-multiset* card lemmas are still true. |
| Zero-dimensional regular root fibers | `fiberRootEnumeration` does not require `n≥1` | Correct: for `n=0`, the branch set is `{0}`; each regular fiber is a nonzero constant polynomial and has zero roots. The ordered symmetric-coordinate identification is separately restricted to `n≥1`, avoiding the `S₀=1` mismatch. |
| Standard `n=1` boundary | `standardTuple_hasDistinctCriticalValues_of_odd` | Correctly includes `n=1`: the derivative has no roots, so the critical-value set is empty. This does not by itself prove the separate main-theorem cover/intersection boundary statement. |
| Symmetric-group generation | SymmetricMonodromy 119–136 | Requires **all** generators to be transpositions, and a cycle with full support. It does not use the false implication “transitive subgroup plus one transposition gives `S_n`.” |
| Full support | `hsupport : c.support = Finset.univ` or `∀x,c x≠x` in group lemmas | A smaller cycle fixing other roots is excluded. `IsCycle` alone is never treated as an `n`-cycle. |
| Genuine arbitrary real hyperplanes | Hyperplanes 175–209 and 264–272 | Both directions relate the nonzero real normal representation to nonempty maximal proper affine subspaces. The affine span bridge proves the orbit spans the sum hyperplane. |
| Parallel disjoint hyperplanes | Basic `IsAdmissible` used by Hyperplanes 50–75 | Admissibility is actual carrier inequality. Constant nonzero normals with disjoint carriers are permitted; no overstrong “normal nonconstant” definition is substituted. |

## Verification and snapshot discipline

The independent command below succeeded:

```sh
lake build PermutohedronCover.RootCover PermutohedronCover.OrderedRootCover \
  PermutohedronCover.WPTBridge PermutohedronCover.RealCriticalPoints \
  PermutohedronCover.OddCriticalValues PermutohedronCover.SymmetricMonodromy \
  PermutohedronCover.NormPolynomial PermutohedronCover.Hyperplanes
```

The files were being extended during this audit. A later focused RootCover build and the declaration-by-declaration axiom audit are recorded below. An initial declaration-discovery script mistakenly read the phrase “theorem degree-sensitive” in a doc comment as a declaration; the script was corrected to strip comments. A subsequent audit ran before three appended RootCover declarations were compiled and reported their names as unknown. Neither event is a mathematical module failure; the final result must refer to the successful follow-up, not those incomplete intermediate attempts.

The following source hashes delimit the reviewed snapshots. Append-only developments after them require their own review. The report is not a frozen Challenge audit, a Comparator run, NanoDa replay, or a clean-checkout verification.

| Module | SHA-256 of reviewed snapshot |
| --- | --- |
| RootCover (378 lines) | `e8dcee3f0f359bc90c3b09ce7ab7be5542ddffb40b40271553242612de3c1144` |
| OrderedRootCover (388 lines) | `434d4da9835450e8367b761d0c282b6ba63578d5121e314441594256493de772` |
| WPTBridge (267 lines) | `b044ac0f8f3fb7ed2d849006691570891b1e71cfe730aa5dcad39bf9bad03c92` |
| RealCriticalPoints (343 lines) | `a379ba650713fe533edfdbc7d247f5b4ce3539b7f121e35d00fa305c74b75fee` |
| OddCriticalValues (294 lines) | `4235be147194baf3e66967d31dc1f851de522fa579504665f72b237b00112fba` |
| SymmetricMonodromy (173 lines) | `343e2f4a62717a29dab278f4dbf282ebefe643856fd005b842fad6a5588c9c91` |
| NormPolynomial (263 lines) | `c22249b3698aa4199f1e3d3209ca0f5d682b9726474b9f9c6272a2067ed35e54` |
| Hyperplanes (275 lines) | `1f4b8975730d03eecc7980aa5b4cf1a4b8423993d5a3989dc33107bd14dd0f40` |

Lean is pinned to `leanprover/lean4:v4.32.0`, Mathlib to `81a5d257c8e410db227a6665ed08f64fea08e997`, and the public classical WPT dependency to `b4a7273fe5c9752753c52e10494097569089642d` in the inspected Lake configuration. The original sibling WPT project was not modified by this audit.


The successful follow-up axiom audit checked **159 theorem/lemma declarations** in the captured snapshots. Every declaration reported exactly `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`, `Lean.ofReduceBool`, or custom mathematical axiom. This was a Lean axiom-closure check, not independent NanoDa replay.

## Follow-up: genuine ordered paths added during the audit

The appended RootCover construction begins at line 378. `rootLift` uses the existing covering map's actual lift. `rootLift_injective` proves that distinct starting roots stay distinct at every path time by uniqueness of covering lifts. `orderedRootPathLift` assembles those coordinates into a continuous path in the symmetric-coordinate ordered-root space; its exact polynomial factorization follows from the monic degree and the complete distinct root tuple. `orderedRootPathLift_projects` proves the path projects to the supplied parameter path. Its endpoint is the induced action by `orderedRootMonodromy`, as expressed by `orderedRootMonodromyPath` and `orderedRootPath_of_monodromy`.

This addresses the specific root-action-to-ordered-path handoff raised in A3. It avoids assuming an arbitrary ordered monodromy package and avoids deriving the path from fiber cardinality alone. The statement about propagation of analytic germs over these paths remains a separate obligation in the norm nonvanishing argument.

The RootCover follow-up build also succeeded. Its **16 appended theorem/definition declarations** all passed `#print axioms` with exactly the same three standard axioms. The checked 522-line RootCover file had SHA-256 `ec88518e759dab0efd3b05ef2d72ab3d68f6dd90847161116c546e79de102eec`. No mathematical rejection remains against that ordered-path construction.

## Second independent pass: completed norm, counting, and consequences

This pass inspected the complete current `AnalyticNorm`, `IntersectionBound`, `HyperplaneBound`, `GenericCriticalValues`, and `FourElement` modules, together with their new `OrderedCoverTopology`, `GenericWitness`, `GenericDensity`, and `QuarticAlgebra` dependencies. It found **no false declaration, hidden conclusion hypothesis, or substituted root action in these snapshots**. The following results supersede the earlier open statuses where explicitly stated. They do not assert that the still separate full-monodromy construction or final public theorem composition is complete.

### A1 resolved: the norm is proved nonzero from actual full root monodromy

`hyperplaneNorm_ne_zero_of_full_rootMonodromy` (AnalyticNorm 274) has the expected explicit hypotheses: an injective real generating tuple, an admissible genuine affine hyperplane, and surjectivity of `rootMonodromy` at `originalRootParameter`. It does **not** assume the norm is nonzero, irreducibility of an auxiliary variety, preconnectedness of the ordered-root space, or an unproved continuation package.

The proof constructs all of the intermediate geometry. `originalRootOrdering` enumerates the actual original polynomial roots. Surjectivity and `orderedRootPath_of_monodromy` produce paths from the identity ordering to every permutation vertex (258). A locally zero affine germ propagates along these genuine paths because its zero-germ locus is clopen in analytic charts (43, 85, 95). If the norm were zero, the exact finite product identity and the analytic germ product argument (17, 156) would select a single affine factor that vanishes locally. Reindexing the target permutations is performed explicitly, so the selected factor then vanishes at **every** permutation vertex. The previously proved affine-span theorem contradicts admissibility.

This closes the actual nonvanishing obligation from A1. The symmetric-quartic counterexample in A1 remains a valid warning against dropping the full-monodromy input; the current theorem does not make that mistake.

### A3 resolved: ordered charts and monodromy are topological and analytic

`CoveringConfiguration` includes an injective **complete** enumeration of the fiber. `configurationChart` (OrderedCoverTopology 93) is a constructed homeomorphism, with both inverse laws and continuity, and `configurationProjection_isCoveringMap` (136) uses finite labelings of an evenly covered root chart. `orderedRootSpaceHomeomorphConfiguration` (205) identifies this space homeomorphically with the paper's exact symmetric-coordinate ordered-root space. Hence `orderedRootProjection_isCoveringMap` (241) and `orderedRootCoordinate_isLocalHomeomorph` (249) are actual topological conclusions, rather than consequences incorrectly inferred from fiber cardinality.

Each inverse-chart coordinate is proved analytic by the analytic inverse theorem for the parameter polynomial, its nonzero derivative at a regular root, and local inverse uniqueness (266). `exists_orderedRoot_analytic_chart` (311) therefore discharges the chart input used by the final norm proof. Finally, `orderedCover_monodromy_point` and `orderedCover_monodromy_eq_induced` (326, 348) identify the actual ordered-cover lift with the previously constructed coordinatewise root transport. This resolves the remaining analytic/ordered-action handoff in A3 without asserting that mere root-cover transitivity joins all orderings.

### A1b resolved: all vertices at one parameter are counted with multiplicity

`vanishing_factors_card_le_analyticOrderAt` (IntersectionBound 45) shows that every vanishing analytic factor contributes at least one to the order of the product, including the possibility of infinite order. `polynomial_analyticOrderAt_eq_rootMultiplicity` and `polynomial_analyticOrderAt_le_natDegree` (11, 23) supply the finite upper bound only after the polynomial has been proved nonzero. Thus the proof counts the many vertices sharing the original parameter rather than just the number of distinct parameter roots.

The injectivity hypothesis is used precisely in `intersectionCount_eq_permutation_filter_card` (72), where the permutation indexing is identified with distinct vertices. `intersectionCount_le_of_nonzero_norm` (119) supplies its own complete analytic root branches through the actual original real roots, using regularity of the product parameter and `exists_analytic_root_tuple_through`. Its explicit norm-nonzero hypothesis is discharged by the preceding nonvanishing theorem in `hyperplane_vertex_bound_of_full_rootMonodromy` (HyperplaneBound 9). The composition proves the sharp `(n-1)!` bound for `1 ≤ n` under full root monodromy; it does not yet remove that topological hypothesis by naming the desired critical-value hypothesis.

### The generic locus is an actual nonempty dense principal open of real injective tuples

`genericCriticalValuesPolynomial` (GenericCriticalValues 228) is an explicit polynomial in real tuple coordinates. It multiplies the coordinate-difference product by the second fixed-size resultant of the critical-height eliminant. The fixed matrix sizes make specialization commute with both resultants (37, 55). The eliminant factorization, its degree, its roots with multiplicities, and the nonzero/separable equivalence are proved (61–174). The real critical-point theorem then converts the resultant criterion into the source's exact **signed** branch-value set condition (178).

The nonzero specialization uses a complete injective **complex** root tuple of `X^n-X`. GenericWitness proves its simple roots, simple critical points, and injectivity of its critical heights, using the identity `n*f(z)=(1-n)*z` at a critical point. GenericCriticalValues uses this complex tuple only to prove that the universal polynomial over `ℝ` is not the zero polynomial (275). It then uses polynomial function extensionality over the infinite real field to obtain a **real** point in its principal open (262, 294). No claim is made that the witness polynomial itself is real-rooted.

The product with coordinate differences is nonzero as a polynomial, and its evaluation is nonzero exactly when the tuple is injective (205, 214). Consequently nonemptiness cannot be witnessed by a repeated real tuple. For `2 ≤ n`, the locus is Zariski open, nonempty, Euclidean open and dense, and Zariski dense (256, 294, 299, 315, 326). The stated affine Zariski topology is generated by the usual polynomial principal opens. GenericDensity proves Euclidean density by finding a nonzero specialization in every open box; the transfer to the coarser Zariski topology has the correct order direction. The locus is invariant under permutation of the generating tuple (337). These are substantive genericity results independently of the covering theorem; the final generic **cover number** consequence still requires composing the main theorem.

### The four-element algebraic implication is complete within its stated scope

`eq_add_sq_of_distinct_equal_critical_values` (QuarticAlgebra 18) proves that a monic quartic with two distinct real critical points of equal height is exactly the common height plus `((X-p)*(X-q))^2`. It proves both double-root divisibilities, coprimality, and the degree comparison, so reflection symmetry is derived rather than assumed. `quartic_eval_reflection_of_distinct_equal_critical_values` (59) gives the resulting evaluation symmetry.

For a strictly increasing real four-tuple, FourElement uses reflection of the generating roots to match their extrema and then the inner pair. Thus `four_pair_sums_of_not_distinct_criticalValues` (52) proves `a 0 + a 3 = a 1 + a 2` from failure of the exact critical-value hypothesis. Its contrapositive (67) is also present. The module does not yet state the source's final implication from a three-hyperplane cover to this equality. That final composition needs the four-vertex-cover lower bound under distinct critical values; the algebraic ingredient itself has no unresolved mathematical assumption.

### Second-pass verification

The following focused build completed successfully (8672 jobs):

```sh
lake build PermutohedronCover.AnalyticNorm PermutohedronCover.IntersectionBound \
  PermutohedronCover.HyperplaneBound PermutohedronCover.GenericCriticalValues \
  PermutohedronCover.FourElement PermutohedronCover.OrderedCoverTopology
```

An independent Lean `#print axioms` check covered **125 public theorem, lemma, definition, and abbreviation declarations** in the nine snapshots below. Every declaration used either no axioms or a subset of `propext`, `Classical.choice`, and `Quot.sound`. There were no unknown declarations, `sorryAx`, `Lean.ofReduceBool`, or custom axioms. Private helpers are covered transitively by the public declarations that invoke them. This remains a Lean axiom-closure check, not a claim of NanoDa replay or frozen-Challenge comparison.

| Module | Lines | Checked public declarations | SHA-256 |
| --- | ---: | ---: | --- |
| AnalyticNorm | 292 | 19 | `ceda311d10b01c6fadf13387ed8b624710e829709d5b86bb52ce05e4803b67de` |
| IntersectionBound | 135 | 8 | `e864e69b6211459109e4bf1faa165e3125cf86e0c72162a072d8947c58709f8a` |
| HyperplaneBound | 21 | 1 | `c65f79e2b099e6c499dde248ea4ebc4368a9b2c166b4ce50da619336c77564e2` |
| GenericCriticalValues | 354 | 38 | `a57280b2c8ead740f47be3b9beaee8d4ccd6927d155bd0bb9857c931f3f3e787` |
| FourElement | 73 | 3 | `c84ab9549a52213fa096d7aade781fd1c610d30883978e140baeb15e657d2fae` |
| OrderedCoverTopology | 359 | 26 | `fca4b632bfda663d35ede590b359896a9576e2ae1bf2d30eebc9030a8bf95e06` |
| GenericWitness | 221 | 23 | `91bee59ec3348db6373fc4db8f9e27467ad653b0291cfa3d903a6b8320ccbb53` |
| GenericDensity | 56 | 4 | `5449ebf09bcd88df2755273bb8d478076b001c8a453fea65bf4277bbff7f8fe0` |
| QuarticAlgebra | 69 | 3 | `9a8d9347489748462310d154daa5342d71290be6e4c76a91c9e1951979e969a5` |


## Final integration: all mathematical audit gates closed

The final `rootMonodromy_surjective_of_distinct_values` in `FullMonodromy.lean` now derives actual full root monodromy from only `n ≥ 2`, an injective real tuple, distinct signed critical values, and an arbitrary regular basepoint. The independently reviewed integration uses finite nonempty real branch values; genuine small Euclidean swaps below all analytic thresholds; the explicitly constructed compatible system in `FiniteMeridianSystem`; and the actual once-positive infinity cycle on the whole root fiber. An explicit reversal of the chronological list in `finiteLoopProduct_fundamentalGroup` implements Mathlib's multiplication convention. This closes A2's remaining meridian handoff. No arbitrary-connector product or winding-only substitute is used. The reviewed final FullMonodromy snapshot has SHA-256 `783ad8c5f6651bc70d43828b6ecc5311cb59cc1ecffb3eda24af044b1eec3cd0` (133 lines); its final theorem and four integration helpers passed independent standard-three-axiom checks.

`Main.lean` discharges the full-monodromy input in the sharp intersection theorem, proves the odd standard theorem and both parity covering bounds, and leaves no additional analytic or geometric public premise. `Consequences.lean` supplies the actual generic cover theorem and actual four-element three-cover implication. `GeometricConsequences.lean` also derives ordered path connectedness, prime vanishing ideal, radical primality, and prime-spectrum irreducibility under the source assumptions. F2 remains the sharp-intersection route; no general geometric Bézout or curve-degree theorem is claimed. The previously open composition comments in this historical report are superseded by these final declarations.

The complete local repository build passed 8724 jobs, and the final canonical axiom audit passed all 18 selected public declarations with exactly `propext`, `Classical.choice`, and `Quot.sound`. Independent statement freeze audits cover all three configurations. A post-freeze consequences cleanup removed six unreachable copied definitions without changing theorem types. An actual dependency-first import collision with WPT's generic modules required the unique entry points `PermutohedronChallenge` and `PermutohedronSolution`; main statement bytes remain unchanged, and the misleading generic shims were removed. All three final frozen-hash checks and unique-module source-resolution checks passed before candidate C1.

Candidate C1 is `7ca7f7a21da74b1f5ae9199cbff2441077ee4b27`. Overall status remains **INCOMPLETE: mathematical implementation complete, final verification pending**. These development and semantic checks do not assert a full-candidate Comparator pass, NanoDa replay, documentation build, or clean-checkout reproduction. Those must be recorded separately in `VERIFICATION.md` for the actual candidate.

## V1. C1 Comparator rejection: an inherited complex-topology expression

**Actual rejection:** On candidate C1, the monodromy Comparator rejected `PermutohedronCover.meridian_root_path_lifting_is_transposition` with “Challenge and solution theorem statement do not match.” The separate consequence configuration (eight declarations) passed actual Comparator, NanoDa, and Lean replay; the main configuration (eight declarations) subsequently passed separately. C1 therefore has 16 accepted selected declarations but **fails overall verification**. Neither those passes nor the earlier local build/axiom checks certify the two monodromy targets.

The independent `pp.all` comparison located exactly two differences in the stored Claim 4 type, both in the coercion that applies `circleLoop v z` to a time in the branch-avoidance clause. The frozen Mathlib-only Challenge inherited its complex topology through

```lean
@CommCStarAlgebra.toNormedCommRing ℂ instCommCStarAlgebraComplex
```

whereas `circleLoop`, originally declared under narrow imports in `Meridians.lean`, inherited it through

```lean
@NormedField.toNormedCommRing ℂ Complex.instNormedField
```

After projection to `SeminormedCommRing`, the two structures are definitionally equal: an explicit equality theorem with proof `rfl` compiled independently. Thus the mathematical topology, circle, and predicate agree, but the stored type expressions had different instance paths for the structural comparison. The old Claim 5 type dumps were already identical. This is a verification-encoding issue, not another source-statement repair. The earlier textual checks did not detect implicit-instance elaboration and were correctly not treated as a substitute for Comparator.

**First implementation adjustment:** The owner replaced the three narrow imports at the top of `Meridians.lean` with `import Mathlib` and an explanatory comment. No mathematical definition, theorem text, public predicate, or frozen Challenge changed. The C1 Meridians file had SHA-256 `ffeb5056118e0cf9e8a61abff53f4b78b1f52b3e21735b141c008cb5371cc9c8`; the intermediate import-aligned file had `53c329c3bed38281b39df405df3a838fc81819c58e2aed4a3878f2b47d620d5b`. The frozen monodromy statement remains `d7c3dae7ebad212485a743b47cf122eedecc866b776052d6531bcb320774df32`, and all three recorded statement hashes still pass.

**Re-audit after the first adjustment:** The dependent build passed. Independent diffs of the regenerated full theorem-type dumps now show byte-for-byte equality for both monodromy theorem types. All 18 actual post-alignment axiom closures again contain exactly `propext`, `Classical.choice`, and `Quot.sound`. All eight fixed definition types and their computational data agree. Their raw proof-inclusive dumps are **not** byte-identical: `circleLoop` has different generated proof-helper names because the Challenge declares `positiveCircleLoop` first and reuses its proof of the numeral-two instance, while the implementation declares `circleLoop` first. The remaining continuity and endpoint proof-helper indices consequently shift. The raw diff contains only these proof-name differences; no raw full-body-byte-equality claim is made.

**Final implementation adjustment and exact re-audit:** Inspection of the actual pinned Comparator confirmed that it compares these proof auxiliaries too, so the intermediate raw proof-name mismatch could not be dismissed by proof irrelevance. The owner therefore moved the existing `positiveCircleLoop` definition verbatim from `MonodromyContracts.lean` into `Meridians.lean`, before `circleLoop`, matching the frozen Challenge's declaration order and proof-sharing behavior. No public name, formula, hypothesis, or frozen statement changed. The final Meridians SHA-256 is `356a045d3528ba0ca340c702c7352dcdb2aa4e13841e74e080897b7a9ab1a042`; the final MonodromyContracts SHA-256 is `86ed0dabe422dd27b12b952f5f1fba6f47d6ac1ebbdefd83249b317b695c59a2`.

After this second adjustment, independent `cmp` checks passed for both full public theorem-type dumps and the complete proof-inclusive dumps of all eight fixed declarations plus all seven generated proof auxiliaries. Each full declaration dump is 173823 bytes with SHA-256 `85bb36e716b02497b8c4946774fec170dcd6ff384dc25d885dfd98020d917663`. This is actual raw equality including the previously differing proof helpers, not proof-erased comparison. The dependent build passed (8717 jobs), and the newly regenerated 18 public axiom closures are again exactly the standard three.

At this local checkpoint, the corrected candidate still had to pass all three actual Comparator/replay configurations and a complete fresh committed run. No checker restriction was removed, no statement was weakened or re-frozen, and no successful final replay was inferred from the corrected dump comparisons. Overall status at this checkpoint remained **INCOMPLETE** until that run succeeded.

## V2. C2 complete protected verification

Candidate C2 `ae3d13659e04d886bf702e3dfa5249d750300f5c` passed the complete protected Linux verification run. All three actual Comparator configurations passed all **18 selected declarations**: eight main, two repaired monodromy, and eight consequences/bridges. NanoDa and Lean independently replayed every selected target. All 18 actual axiom closures contain exactly `propext`, `Classical.choice`, and `Quot.sound`.

The same run passed the 8724-job project build, all three frozen-hash and Mathlib-only isolation checks, both metadata validators, dependency and source audits, and the stable Linux documentation build (26350 jobs and 45 project pages). The protected process and its systemd unit exited zero. All 175 tracked-file hashes were unchanged after verification, and the candidate checkout was clean. The durable [C2 evidence](verification/candidate-c2-complete/README.md) includes [result.json](verification/candidate-c2-complete/result.json); `VERIFICATION.md` provides the commit-specific verification record.

This resolves the verification gate left open in V1. C1 remains an overall failed candidate, and its 16 separately accepted targets are preserved only as historical evidence. The C2 pass required no statement change, definition-hole exemption, or checker relaxation. The mathematical status is **COMPLETE_WITH_DOCUMENTED_SOURCE_REPAIRS**: R1/R2 are explicit source repairs, F2 is the documented sharp-intersection adaptation, and neither the explanatory counterexamples nor general geometric Bézout/curve-degree/exact-dimension results are claimed as additional formalized theorems. These results certify C2; the subsequent report commit requires its own separately recorded reproduction.
