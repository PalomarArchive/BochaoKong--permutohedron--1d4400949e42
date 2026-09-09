# Exact-version theorem and proof coverage ledger

Source: Bochao Kong and Ji Zeng, [*To cover a permutohedron*, arXiv:2509.13877v3](https://arxiv.org/abs/2509.13877v3), 9 April 2026. Page numbers are PDF pages 1–5; TeX anchors refer to the unmodified sources/2509.13877v3/tex/main.tex.

**One submission, 18 unchanged contracts.** All selected statements now live in [PermutohedronChallenge.lean](PermutohedronChallenge.lean), with one [comparator.json](comparator.json) and the proof entry point [PermutohedronSolution.lean](PermutohedronSolution.lean). The [consolidated statement audit](STATEMENT_AUDIT.md) accepts their semantic freeze against verified split baseline C3 `141d1262bbe417f2701285aaa772e9196a08a478`. The mathematical completion classification remains **COMPLETE_WITH_DOCUMENTED_SOURCE_REPAIRS**. Verification of the unified submission requires a successful receipt for its exact source commit and configuration, linked through [VERIFICATION.md](VERIFICATION.md) and the checked releases; the semantic audit alone does not certify that run. Historical C2/C3 certificates do not substitute for unified verification. The [legacy archive](verification/legacy-split-statements/README.md) preserves their statement baseline.

## Public mathematical conventions

For positive n, the source uses n distinct real numbers. The formal tuple a : Fin n → ℝ is explicitly injective in Theorem 3. Its permutation orbit consists of actual distinct points; the standard tuple has entries i+1. The sum hyperplane is {x | Σx_i=Σa_i}. Genuine hyperplanes have arbitrary real nonzero normal and real constant, and admissibility is carrier inequality with that sum hyperplane. Parallel disjoint carriers are retained.

Write G_a=∏(X−a_i), F_a=G_a−G_a(0), and p_a,y=F_a+(-1)^n y. The branch values satisfy F_a(p)+(-1)^n v=0 and F'_a(p)=0. HasDistinctCriticalValues includes an actual finite-set witness of cardinality n−1, so an infinite branch set cannot disappear through natural-cardinality conventions.

The substantive criterion is n≥2. At n=1, the orbit and ambient hyperplane are the same singleton: every other genuine hyperplane misses it, so no finite admissible cover exists. These boundary statements are selected public results. The coordinate upper cover requires n≥2, and the even upper cover requires n≥4. No empty-tuple convention is asserted.

## Numbered results

All names below have namespace PermutohedronCover. The final proof entry point is PermutohedronSolution.

| Source item and exact anchor | Final declaration | Source assumptions and conclusion | Implementation and final configuration |
| --- | --- | --- | --- |
| Theorem 1; p.1, lines 33–35; proof p.2, 59–68 | odd_hyperplane_vertex_bound | Odd n≥3; arbitrary real H unequal to H_n; at most (n−1)! permutation vertices. | Main, via proved odd critical-value separation and Theorem 3; comparator.json. R3 repairs only a proof index. |
| Corollary 2, odd; p.1, 37–43 | odd_vertex_cover_lower_bound | Odd n≥3; every admissible cover has at least n members. | Main and finite counting; comparator.json. |
| Corollary 2, even; p.1, 37–43 | even_vertex_cover_lower_bound | Even n≥4; every admissible cover has at least n−1 members. | Main and EvenReduction; comparator.json. Cited facet typo R5 corrected. |
| Theorem 3, intersection; p.2, 53–55; proof pp.3–5, 72–138 | distinct_critical_values_hyperplane_bound | n≥2, injective real tuple, distinct signed critical values, arbitrary admissible H; bound (n−1)!. | Main composes actual full monodromy with the F2 norm proof; comparator.json. No extra analytic or geometric premise. |
| Theorem 3, covering conclusion; p.2, 54 | distinct_critical_values_cover_lower_bound | Same tuple/critical assumptions; every admissible cover has at least n members. | Main and finite counting; comparator.json. |
| Corrected Claim 4; p.3, 82–84; proof p.4, 102–132 | meridian_root_path_lifting_is_transposition | A simple critical pair with every other root over its value simple; sufficiently small once-positive Euclidean circles; every branch-avoiding transport to every regular basepoint gives a root transposition. Connector existence is included. | MonodromyContracts; comparator.json. Explicit genuine root-lift existence and endpoint uniqueness. Strict source repair R1 replaces false winding-only wording. The local hypotheses generalize and are implied by the source setup. |
| Corrected Claim 5; p.3, 86–88; proof pp.4–5, 134–137 | large_circle_root_path_lifting_is_nCycle | n≥2; every sufficiently large once-positive circle avoids all branch values and has genuine root monodromy with cycle/order n, no fixed root, and actual fiber cardinality n. | MonodromyContracts; comparator.json. Strict repair R2 specifies traversal; reciprocal inversion reverses orientation. The theorem validly generalizes to all real tuples. |

All eighteen contracts, including the two corrected root-action statements, are frozen together in PermutohedronChallenge.lean. The unique module name avoids the WPT dependency’s generic Challenge module. The source’s induced action on n! ordered tuples is identified with actual ordered-cover transport by orderedCover_monodromy_eq_induced; a root swap is not confused with a transposition on that larger fiber.

## Additional selected consequences and interpretations

| Source assertion | Final declaration | Actual mathematical content | Configuration |
| --- | --- | --- | --- |
| Coordinate upper cover; p.1, line31 | coordinate_vertex_cover_exists | For n≥2, the genuine admissible coordinate equations cover every injective tuple’s orbit with n members. | comparator.json |
| Even standard upper cover; p.1, line31 | even_standard_vertex_cover_exists | For even n≥4, complementary-coordinate equations give n−1 genuine admissible covering hyperplanes. | comparator.json |
| Original product fiber; p.3, line76 | fiberPolynomial_at_product | Exact p_a,∏a=G_a identity, with the source sign. | comparator.json |
| Generic generating sets; p.2, line57 | generic_vertex_cover_lower_bound | For each n≥2, a nonzero real polynomial gives a nonempty Euclidean/Zariski open dense locus of injective tuples; every cover there has at least n members. | comparator.json |
| Four-element obstruction; p.2, line57 | four_element_three_cover_pair_sums | For a_0<a_1<a_2<a_3, an actual three-hyperplane cover implies a_0+a_3=a_1+a_2. | comparator.json |
| Convex position; p.1, line29 | extremePoints_convexHull_vertexSet | Exact equality of the convex hull’s extreme points with the permutation orbit. | comparator.json |
| Affine span; p.1, line29 | coe_affineSpan_vertexSet | Positive-dimensional injective tuples span exactly the sum hyperplane. | comparator.json |
| Arbitrary hyperplanes; p.1, line31 | exists_affineHyperplane_of_isCoatom; AffineHyperplane.exists_isCoatom | Both directions between nonzero real normal equations and nonempty maximal proper affine subspaces. | comparator.json |
| Positive-dimensional n=1 convention | dimension_one_intersectionCount_eq_zero; dimension_one_vertex_cover_impossible | Zero intersections and no finite admissible cover of the sole vertex. | comparator.json |

There is **one current configuration selecting all 18 declarations**: 8 main, 2 monodromy, and 8 consequences. These are mathematical groupings within one submission. All 21 explicitly fixed public declarations are reached through the selected theorem types and their dependency traversal. definition_names is empty because these are fixed bodies, not definition holes. Consolidation preserves every theorem type and fixed declaration body; only shared copies, section layout, and explanatory comments changed. The separate monodromy section retains its original scope and circle-definition order. The earlier generic Solution/Challenge module-name collision and C1 elaboration rejection remain documented historical findings.

## Supporting proof inventory

| Source proof obligation | Implemented declarations/modules and precise scope |
| --- | --- |
| Symmetric coordinates and unordered roots | SymmetricPolynomials; OrderedRootCover; CurveGeometry identify exact polynomial coefficients, complete ordered roots, and multiplicity-preserving tuple permutations. |
| n! distinct vertices | Vertices.card_vertices uses injectivity of the permutation-to-point map. |
| Convex and affine interpretation | ConvexVertices and Hyperplanes prove both exact bridges, including arbitrary real affine hyperplanes. |
| Finite signed branch set and regular fibers | CriticalValues proves finiteness, multiple-root characterization, complete separable regular fibers, and uniqueness/simplicity under critical-value separation. |
| Real interlaced critical points | RealCriticalPoints exhausts all complex critical roots by n−1 real simple roots without assuming the input tuple is sorted. |
| Odd critical heights | OddCriticalValues uses centered symmetry, alternating signs, and a correct adjacent interval comparison. No genericity premise. |
| Simple-root neighborhoods | RootCover and WPTBridge construct actual local analytic branches and complete simultaneous enumerations. |
| n-sheet root and n!-sheet ordered covers | RootCover, OrderedRootCover, OrderedCoverTopology construct genuine covering maps, charts, path lifting, uniqueness, homotopy invariance, and complete fibers. |
| WPT quadratic preparation | WPTBridge imports the immutable classical WPT; analytic coefficients and unit satisfy the translated equation. |
| Simple discriminant and local swap | LocalBranchLifting, LocalMonodromy, EuclideanRamification, EuclideanLocalMonodromy prove a Euclidean square chart, swap of the two branches, and fixation of every other root. |
| Transported transposition | rootMonodromy_transported_isSwap and the public path-lifting wrapper use actual covering transport and conjugation. |
| Complete infinity model | InfinityMonodromy proves uniform escape of all roots, an analytic root of the unit, a local inverse coordinate, complete root equivalence, and the once-circle endpoint action. PowerCycle proves full cycle support/order. |
| Compatible boundary product | BranchSeparators, MeridianRadii, RealPuncturedPlane, FiniteMeridianSystem construct branch-free real cells and common-prefix connectors; actual homotopies prove the outer circle product. The list is reversed for Mathlib multiplication. |
| Full symmetric group | SymmetricMonodromy proves generation by a connected transposition graph; FullMonodromy supplies all swaps and a full-support product cycle and transfers the result to every regular basepoint. |
| Connected ordered roots | CurveConnectedness constructs actual paths; GeometricConsequences derives path connectedness using only the source tuple/critical assumptions. |
| F1 finite fibers and components | CurveGeometry proves all fibers finite/nonempty, minimal-prime height bounds, nonmaximal minimal primes, and infinite component zero loci. It does not infer an unexplained exact dimension theorem. |
| F1 finite-removal density/irreducibility | CurveGeometry proves equality of vanishing ideals after removal of ramification, then analytic-chart identity continuation gives primality. GeometricConsequences derives prime vanishing ideal, radical primality, and irreducible prime-spectrum zero locus under source assumptions. |
| F1 geometric Bézout and curve degree | **Not claimed.** Expansion into general geometric degree/intersection theory is suspended; the final bound uses F2. |
| F2 symmetric norm | NormPolynomial proves ordinary symmetry, elementary-invariant representation, the weighted-degree estimate, and specialized degree ≤(n−1)!. |
| F2 nonzero norm | AnalyticNorm propagates a germ along genuine ordered-root paths and uses admissibility/affine span to rule out zero norm. |
| F2 multiplicity and sharp count | IntersectionBound counts all vanishing vertex factors at the same parameter via analytic orders, then bounds by nonzero polynomial degree. HyperplaneBound and Main discharge all auxiliary hypotheses. |
| Even facet partition/restriction | EvenReduction uses facets x_j=n, insertion/deletion equivalence, no two complete facets in a nonambient carrier, and explicit zero/nonzero restricted-normal cases. |
| Finite cover counting | CoveringNumbers proves finite-union bounds and positive factorial cancellation, and checks both upper constructions. |
| Real genericity | GenericCriticalValues builds fixed-size resultants and coordinate differences; GenericWitness uses complex roots of X^n−X only to show nonzero polynomial; GenericDensity supplies real specialization and density. |
| Quartic consequence | QuarticAlgebra proves equal critical heights force reflection; FourElement gives pair sums; Consequences derives the collision from the actual three-cover. |

The selected F2 argument is a documented replacement of the paper’s geometric Bézout step, not a formalization of a general Bézout theorem. F1’s supporting exports remain independently useful but are not used to manufacture an unproved curve-degree bound.

## Exact source and external references

SOURCE_AUDIT.md records immutable artifact hashes, page/label correspondence, original Figure 1, and the cited Hegedüs–Károlyi v3 reduction (PDF p.4, TeX 383–399). SOURCE_REPAIRS.md documents all corrections and distinguishes explanatory counterexamples from Lean theorems. The [reader guide](READER_GUIDE.md) explains the geometry and all eighteen results. The [historical archive](verification/legacy-split-statements/README.md) preserves the three C3 statement files, old configurations as `.json.snapshot` files, their freeze records, and the earlier main audit byte-for-byte; these are not additional active submissions.

The source bibliography retains Forster, Godsil–Royle, Griffiths–Harris, Harris–Martin, Hegedüs–Károlyi, Huang–McKinnon–Satriano, Pawlowski, and Ziegler. Citing them is not treated as importing a verified theorem. Required facts used in the selected proof have checked replacements above; general geometric Bézout is explicitly outside the chosen route.
