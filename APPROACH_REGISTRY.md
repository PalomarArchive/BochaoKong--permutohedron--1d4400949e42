# Approach registry

**Status: COMPLETE_WITH_DOCUMENTED_SOURCE_REPAIRS.** The final proof retains genuine WPT-based analytic monodromy and selects route F2 for the sharp intersection bound. The active public surface is one Challenge and one Comparator configuration. Historical C2/C3 results and exact-commit evidence for consolidation are distinguished in [VERIFICATION.md](VERIFICATION.md).

| Workstream | Implemented mechanism | Main modules |
| --- | --- | --- |
| Public geometry | Actual orbit, convex vertices, affine span, arbitrary real hyperplanes | Basic, Vertices, ConvexVertices, Hyperplanes |
| Polynomial/real analysis | Signed fibers, finite regular roots, simple real critical points, odd critical-height separation | SymmetricPolynomials, CriticalValues, RealCriticalPoints, OddCriticalValues |
| WPT/local monodromy | Analytic quadratic preparation, simple discriminant, Euclidean square coordinate, swap with all other roots fixed | WPTBridge, LocalBranchLifting, LocalMonodromy, EuclideanRamification, EuclideanLocalMonodromy |
| Actual covers | Complete fibers, covering lifts, ordered analytic charts, equality of actual/induced ordered actions | RootCover, OrderedRootCover, OrderedCoverTopology |
| Infinity | Uniform all-root escape, reciprocal analytic coordinate, complete power-root equivalence, negative reciprocal rotation | PowerCycle, InfinityMonodromy |
| Compatible topology | Real separators, small radii, upper/lower routes, explicit homotopies, correct reversed chronological product | BranchSeparators, MeridianRadii, RealPuncturedPlane, FiniteMeridianSystem |
| Full symmetric image | All generators are swaps; their product has full cycle support; actual basepoint transport | SymmetricMonodromy, MonodromyBasepoint, FullMonodromy |
| F2 — selected | Weighted norm degree, analytic nonvanishing, vanishing-order multiplicity, sharp count | NormPolynomial, AnalyticNorm, IntersectionBound, HyperplaneBound |
| F1 — supporting branch | Finite fibers, component/density proofs, prime vanishing ideal and irreducibility | CurveGeometry, CurveConnectedness, GeometricConsequences |
| Cover bounds | Finite counting, exact upper constructions, facet restriction handling degeneracy | CoveringNumbers, EvenReduction, Main |
| Additional consequences | Nonzero generic real polynomial locus, quartic symmetry, final cover implications, n=1 boundary | GenericWitness, GenericDensity, GenericCriticalValues, QuarticAlgebra, FourElement, DimensionOne, Consequences |
| Verification surface | One Mathlib-only statement file, all 18 declarations in comparator.json | PermutohedronChallenge, PermutohedronSolution |

## Selected F2 route

The product of the affine equation over every permutation is an ordinary symmetric polynomial. Its weighted expression in elementary symmetric functions bounds the degree in the last coordinate by (n−1)! after the first n−1 coordinates are specialized.

Full genuine root monodromy supplies actual paths joining all original ordered vertices. If one affine factor had zero analytic germ, continuation in actual charts would make the hyperplane contain every vertex, contradicting its admissibility and the affine-span theorem. The norm therefore is nonzero. Each vanishing permutation factor contributes to its order at the original parameter, and that order is bounded by the polynomial degree. Main discharges full monodromy using the source critical-value condition; no theorem-sized analytic premise survives.

## Retained F1 route and precise limit

The independent F1 development proves complete finite/nonempty fibers, minimal-prime height bounds, maximal-ideal ambient height, nonmaximal minimal primes, infinite component zero loci, and equality of vanishing ideals after removing the finite ramified locus. Analytic identity continuation on actual ordered-root charts proves primality and irreducibility; GeometricConsequences supplies connectedness from the source assumptions.

No general geometric Bézout theorem, affine/projective curve-degree comparison, or exact Krull-dimension-one theorem is claimed. Expanding that infrastructure is suspended because F2 proves the requested sharp inequality. The detailed independent report is verification/bezout-route.md.

SOURCE_REPAIRS.md separates literal source corrections from this proof adaptation. Neither prohibited mathematical workflow skill was invoked. No missing theorem is reclassified as a definition, an assumed package, or a completed route.
