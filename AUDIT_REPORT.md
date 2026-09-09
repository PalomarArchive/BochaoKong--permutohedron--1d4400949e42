# Adversarial source and implementation audit

**Status: COMPLETE_WITH_DOCUMENTED_SOURCE_REPAIRS.** No unresolved mathematical rejection remains in the selected F2 architecture. Candidate C2 `ae3d13659e04d886bf702e3dfa5249d750300f5c` passed the complete protected Linux run, including actual Comparator, NanoDa, and Lean replay for all 18 selected declarations. Each selected declaration uses exactly propext, Classical.choice, and Quot.sound. [C2 evidence](verification/candidate-c2-complete/README.md) and [VERIFICATION.md](VERIFICATION.md) record build, documentation, isolation, metadata, dependency, source, and clean committed reproduction results.

The detailed historical findings and snapshot hashes are in AUDIT_FINDINGS.md. SOURCE_REPAIRS.md records source defects. The current consolidated semantic review is STATEMENT_AUDIT.md. STATEMENT_AUDIT_MONODROMY.md and STATEMENT_AUDIT_CONSEQUENCES.md preserve the earlier split-statement reviews. The table below records the statement-fidelity failure modes covered by this audit.

## Statement checks

| Potential failure | Evidence and disposition |
| --- | --- |
| Standard tuple shifted | The fixed definition is i.val+1, exactly 1,…,n. |
| Duplicate permutations counted | vertices is a finite image; card_vertices uses tuple injectivity to prove label-to-point injectivity. |
| All polytope points counted | intersectionCount filters the finite orbit; extremePoints_convexHull_vertexSet identifies actual convex vertices. |
| Ambient covering member allowed | Every member must have carrier unequal to the ambient sum hyperplane. |
| Parallel hyperplanes excluded | No nonconstant-normal requirement is imposed; disjoint parallel carriers remain allowed. |
| Arbitrary real hyperplanes weakened | Arbitrary real nonzero normal and real constant; both nonempty maximal-proper-affine-subspace bridges are selected targets. |
| Even case omitted | even_vertex_cover_lower_bound uses the checked facet reduction; the matching upper cover is also selected. |
| Genericity assumed for odd standard tuple | standardTuple_hasDistinctCriticalValues_of_odd is proved and used internally in Main. |
| Monodromy/irreducibility added to Theorem 3 | Final type has only n≥2, injective real tuple, distinct signed critical values, and admissible hyperplane. |
| Dimension-one boundary hidden | Selected statements prove zero intersections and no finite admissible cover; coordinate upper cover requires n≥2. |
| Generic/four-element consequences weakened | Generic target supplies a nonzero real polynomial, nonempty Euclidean/Zariski open dense injective locus, and cover bound. Quartic target starts from an actual three-cover. |

## Analytic and topological checks

| Potential failure | Evidence and disposition |
| --- | --- |
| WPT merely formal | WPTBridge imports the actual analytic WPT and returns analytic functions, nonzero unit, and neighborhood factorization. |
| Discriminant not simple | exists_signed_quadratic_ramification_model proves its value zero and derivative −(−1)^n/unit(p,v) nonzero. |
| Remaining roots not fixed | local_square_chart_meridian_monodromy_isSwap combines the two-root chart with analytic sections through every other simple fiber root. |
| Global continuous labels assumed | Local inverse branches give local enumerations; actual covering lifts and uniqueness give global path transport. |
| Root and ordered actions confused | orderedCover_monodromy_eq_induced identifies actual ordered transport with coordinatewise root transport; a root swap is not a swap on n! orderings. |
| Winding numbers used as a meridian class | Corrected Claim 4 uses an explicit once-positive Euclidean circle and actual branch-avoiding connectors; their existence is included. |
| Incompatible product asserted | exists_finite_meridian_system constructs common-prefix connectors; explicit relative-endpoint homotopies and telescoping prove the outer product. |
| Wrong chronological order | finiteLoopProduct_fundamentalGroup proves the reversed list formula for Mathlib’s p*q=q.trans p; the list actually uses reverse. |
| Inversion sign lost | rotationPath_inv and negative_rotation_pow account for negative reciprocal rotation; the public outer loop is once-positive. |
| Only some infinity roots treated | Uniform all-root escape and the complete InfinityChartData.rootEquiv cover every large-fiber root. Public contract includes cardinality n, order n, and no fixed root. |
| Connectedness assumed in a cover | Both covers are constructed without connectedness. FullMonodromy proves surjectivity; CurveConnectedness and GeometricConsequences derive connectedness and irreducibility. |
| Arbitrary monodromy package | IsPolynomialLoopMonodromy requires actual root paths for every root and unique endpoints for every continuous lift. Existence prevents vacuity. |

An independent integration review of rootMonodromy_surjective_of_distinct_values confirmed finite nonempty real branch values, chosen radii below all local analytic thresholds, the actual compatible outer product, full-cycle support on the entire root fiber, transposition-graph generation, and genuine basepoint transport. Its actual axiom closure is standard-three only.

## Algebraic checks

| Potential failure | Evidence and disposition |
| --- | --- |
| Irreducibility from singular connectedness | Supporting geometry uses analytic charts on the smooth unramified locus and proved finite-removal equality of vanishing ideals. |
| Finite fibers treated as an unexplained dimension theorem | Fiber finiteness is direct. F1 separately proves height/component results and does not assert exact Krull dimension one. F2 avoids that inference. |
| No isolated components assumed | CurveGeometry proves minimal primes nonmaximal and their complex zero loci infinite, then finite-removal equality of vanishing ideals. |
| Unproved geometric Bézout invoked | F2 is the final route. No general geometric Bézout theorem or curve-degree estimate is claimed or used. |
| Only a loose n! bound | specializedAffineNorm_natDegree_le gives exactly (n−1)!. |
| Weighted-degree argument omitted | weight_le_totalDegree_esymmAlgHom, last_mul_exponent_le_weight, and specialization prove the required sharp bound. |
| Norm may be identically zero | Actual analytic continuation to every original vertex contradicts admissibility; the weaker admissibility-only implication was explicitly rejected by a quartic counterexample. |
| Distinct parameters counted | All relevant vertex factors are counted through their orders at the same original product parameter. |
| Multiplicity omitted | Each vanishing analytic factor contributes at least one; nonzero polynomial analytic order equals root multiplicity and is bounded by degree. |
| Complex generic witness called real | X^n−X only proves a universal real polynomial nonzero. Infinite-field real specialization and open-box density supply real injective tuples. |

## Finite-combinatorial checks

| Potential failure | Evidence and disposition |
| --- | --- |
| Division by a zero factorial | Cover counting uses natural factorial positivity in the stated positive dimension ranges. |
| Restricted equations assumed nondegenerate | exists_admissible_facet_restriction splits zero/nonzero restricted normal; the zero case has empty restricted intersection after whole-facet containment is excluded. |
| Two facets assumed to span | Explicit facet insertion and vertex equations prove a nonambient carrier cannot contain two different complete facets. |
| Transitive plus one swap mistaken for full symmetric group | Every generator is a swap; their subgroup contains a full-support cycle. A checked connected-transposition-graph argument proves the full group. |
| Sharpness without construction | Both coordinate and even complementary-coordinate constructions prove nonzero normals, admissibility, and actual coverage in their valid ranges. |

## Resolved findings and remaining trust boundary

A1 (norm nonzero), A1b (multiplicity over one parameter), and A3 (actual ordered analytic charts/paths) were resolved in the second independent pass. A2 (multiplication order) is resolved by the explicit reversed-list compatible-meridian theorem and its final use in FullMonodromy. These issues were closed by proofs, not additional public assumptions.

Before consolidation, all three statement files were independently compiled with only Mathlib. The consequences file was shrunk after an authorized post-freeze review removed six unreachable copied definitions; theorem types and retained bodies did not change, and it was recompiled and re-frozen. The generic main module names collided with WPT’s own Solution/Challenge modules under dependency-first LEAN_PATH. The unique names PermutohedronSolution and PermutohedronChallenge resolve that actual import collision, without retaining misleading generic shims or changing mathematical statement bytes.

Local compilation and axiom auditing alone do not imply a Comparator or NanoDa run. The separate complete C2 run passed the 8724-job build, all three actual comparison/replay configurations, all 18 standard-three-axiom checks, all three frozen and isolated Challenges, metadata and dependency/source checks, and the 26350-job documentation build with 45 project pages. The protected run exited zero; all 175 tracked-file hashes were unchanged and the candidate checkout was clean. These results are tied to C2 in the verification evidence; they do not retroactively turn C1 into a passed candidate or assert verification of a later report commit.

The descriptive quartic and doubled-circle counterexamples are source-audit mathematical explanations, not separately formalized Lean counterexample theorems. Human source interpretation, responsible authorship, and publication remain distinct from kernel checking.

## Consolidation into one Palomar entry

The active `PermutohedronChallenge.lean` contains all eighteen previously selected contracts,
with ordinary explanations beside every definition and theorem. The sole active `comparator.json`
selects that full inventory. Old configuration bytes are preserved as `.json.snapshot` files so
repository discovery does not present them as additional submissions. `STATEMENT_AUDIT.md` records
the independent comparison with the split C3 statements, including elaboration and scope checks.

`scripts/audit-single-submission.py` checks that there is exactly one actual configuration, that
all eighteen original targets remain selected, that definitions remain fixed, and that the
statement stays within Palomar's size limits. It complements, and does not replace, actual
Comparator and kernel replay. `READER_GUIDE.md` explains the source results, their hypotheses,
examples, and the implemented proof for mathematical readers.

The earlier upstream template and schema validators accepted an empty maintainer list and an
AI system in the authors field. Palomar's own policy requires human authors and maintainers;
`scripts/validate-submission-metadata.rb` adds the missing nonempty-list and explicit-system-label
checks, without claiming that a program can establish identity, consent, or human review.
Exact-current verification is reported separately in `VERIFICATION.md` and the release receipt.
