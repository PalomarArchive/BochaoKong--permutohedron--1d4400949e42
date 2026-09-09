# Lemma and integration ledger

**Mathematical status: COMPLETE_WITH_DOCUMENTED_SOURCE_REPAIRS.** All 18 public results are selected
in the single `comparator.json` and stated in `PermutohedronChallenge.lean`. Consolidation preserves
the previously verified mathematics; the current semantic comparison is in [STATEMENT_AUDIT.md](STATEMENT_AUDIT.md).
[VERIFICATION.md](VERIFICATION.md) separates historical C2/C3 certificates from exact-commit evidence
for the consolidated submission.

## Selected public exports

All names are in namespace PermutohedronCover. This table is the complete 18-declaration final selection.

| Source result | Final declaration | Module | Configuration |
| --- | --- | --- | --- |
| Theorem 1 | odd_hyperplane_vertex_bound | Main | comparator.json |
| Corollary 2, odd | odd_vertex_cover_lower_bound | Main | comparator.json |
| Corollary 2, even | even_vertex_cover_lower_bound | Main | comparator.json |
| Theorem 3, intersection | distinct_critical_values_hyperplane_bound | Main | comparator.json |
| Theorem 3, cover | distinct_critical_values_cover_lower_bound | Main | comparator.json |
| Coordinate upper cover | coordinate_vertex_cover_exists | CoveringNumbers | comparator.json |
| Even standard upper cover | even_standard_vertex_cover_exists | CoveringNumbers | comparator.json |
| Original product fiber | fiberPolynomial_at_product | SymmetricPolynomials | comparator.json |
| Corrected Claim 4 | meridian_root_path_lifting_is_transposition | MonodromyContracts | comparator.json |
| Corrected Claim 5 | large_circle_root_path_lifting_is_nCycle | MonodromyContracts | comparator.json |
| Generic generating sets | generic_vertex_cover_lower_bound | Consequences | comparator.json |
| Four-element obstruction | four_element_three_cover_pair_sums | Consequences | comparator.json |
| Exact convex vertices | extremePoints_convexHull_vertexSet | ConvexVertices | comparator.json |
| Exact affine span | coe_affineSpan_vertexSet | Hyperplanes | comparator.json |
| Every arbitrary hyperplane represented | exists_affineHyperplane_of_isCoatom | Hyperplanes | comparator.json |
| Every public equation is a hyperplane | AffineHyperplane.exists_isCoatom | Hyperplanes | comparator.json |
| n=1 intersection | dimension_one_intersectionCount_eq_zero | DimensionOne | comparator.json |
| n=1 no-cover boundary | dimension_one_vertex_cover_impossible | DimensionOne | comparator.json |

PermutohedronSolution is the unique final proof entry point. The earlier three-theorem development replay predates this full selection and does not certify the other targets.

## Implemented dependency chain

| Layer | Concrete exports/evidence | Integration meaning |
| --- | --- | --- |
| Ordinary vertices | card_vertices; standardTuple_injective; extremePoints_convexHull_vertexSet | Counts distinct points and identifies genuine convex vertices. |
| Hyperplane geometry | affineSpan_vertexSet; hyperplane_eq_ambient_of_vertexSet_subset; both IsCoatom bridges | Arbitrary admissible real carriers; containing all vertices forces the ambient carrier. |
| Polynomial/critical values | fiberPolynomial_at_product; critical_point_simple; critical_point_unique_of_distinct_criticalValues; finite/separable regular fibers | Exact signs, all roots, and simple isolated critical pairs are proved. |
| Odd standard criterion | standardTuple_hasDistinctCriticalValues_of_odd | Centered symmetry, alternating signs, and strict adjacent heights in the corrected index range. |
| WPT | exists_quadratic_preparation; exists_signed_quadratic_ramification_model | Reused analytic theorem, nonzero unit, simple discriminant. |
| Actual covers | rootProjection_isCoveringMap; orderedRootProjection_isCoveringMap; exists_orderedRoot_analytic_chart; orderedCover_monodromy_eq_induced | Actual lifts and analytic charts connect the root and ordered actions. |
| Local monodromy | exists_euclidean_meridian_root_monodromy_isSwap; rootMonodromy_transported_isSwap | Exactly two roots swapped and all others fixed on genuine meridians. |
| Infinity | fiber_roots_escape; InfinityChartData.rootEquiv; large_circle_root_monodromy_is_nCycle | Every root included; correct reciprocal orientation; full cycle and order n. |
| Compatible topology | exists_finite_meridian_system; finiteLoopProduct_fundamentalGroup | Small radii and common-prefix connectors; actual outer product with reversed chronological list. |
| Full monodromy | rootMonodromy_surjective_of_distinct_values | Only n≥2, tuple injectivity, source critical values, and a regular basepoint. |
| Sharp norm degree | specializedAffineNorm_natDegree_le | Weighted degree gives (n−1)!, rather than n!. |
| Norm nonvanishing | hyperplaneNorm_ne_zero_of_full_rootMonodromy | Genuine ordered paths and analytic continuation contradict whole-orbit containment. |
| Multiplicity count | intersectionCount_le_of_nonzero_norm | All vanishing factors at the shared original parameter count through analytic order. |
| Final intersection | hyperplane_vertex_bound_of_full_rootMonodromy; Main | Full monodromy is discharged; no extra analytic or geometric public premise. |
| Even reduction | vertex_cover_restrict_dimension; even_cover_lower_bound_of_odd_lower_bound | Correct facets, no two complete facets in a nonambient carrier, degenerate restrictions handled. |
| Genericity | genericCriticalValuesPolynomial_ne_zero; genericCriticalValuesLocus_nonempty; openness/density | Complex witness proves a real polynomial nonzero; real specialization supplies injective real tuples. |
| Quartic | quartic_eval_reflection_of_distinct_equal_critical_values; four_pair_sums_of_not_distinct_criticalValues | Collision implies reflection and pair sums; Consequences derives collision from the actual three-cover. |

## Additional geometry

GeometricConsequences derives the following from only n≥2, tuple injectivity, and HasDistinctCriticalValues:

- orderedRootSpace_pathConnected_of_distinct_values;
- symmetricCurveUnramified_isPathConnected_of_distinct_values;
- symmetricCurve_vanishingIdeal_prime_of_distinct_values;
- symmetricCurveIdeal_radical_prime_of_distinct_values;
- symmetricCurveIdeal_irreducible_zeroLocus_of_distinct_values.

Their focused build and five axiom audits passed with exactly the standard three axioms. They are supporting exports, not additional Comparator theorem holes. They do not establish general geometric Bézout or a curve-degree estimate; the final sharp count uses F2.

AUDIT_FINDINGS.md resolves the earlier nonzero-norm, multiplicity, ordered-chart, and product-order issues against exact declarations. The consolidated statement audit covers all eighteen contracts; the earlier split audits remain historical evidence. SOURCE_REPAIRS.md retains source corrections separately from proof adaptations. WPT_DEPENDENCY_AUDIT.md records the immutable reused theorem.

No full-candidate replay result is inferred from development compilation, a generated configuration, or its enable_nanoda flag. The complete C2 run independently established all 18 selected axiom closures, all three actual comparisons and NanoDa/Lean replay runs, metadata/docs, and clean committed reproduction. The authoritative verification report ties these results to the exact candidate.
