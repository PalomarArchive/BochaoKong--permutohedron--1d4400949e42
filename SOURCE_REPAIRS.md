# Source corrections and proof clarifications

Audited source: Kong–Zeng, [arXiv:2509.13877v3](https://arxiv.org/abs/2509.13877v3), 9 April 2026. Original PDF, HTML, TeX, bibliography, and figure are preserved under `sources/2509.13877v3/`. Source files remain unmodified. TeX line references below use `tex/main.tex`.

The explanatory counterexamples below remain mathematical source-audit arguments; they have not themselves been formalized. The corrected monodromy theorems and the implementation resolutions at the end of this document are compiled. The consolidated submission has one `PermutohedronChallenge.lean`, one `comparator.json`, and one `PermutohedronSolution.lean` covering the same 18 contracts, and its semantic freeze has passed. Its mathematical completion classification is **COMPLETE_WITH_DOCUMENTED_SOURCE_REPAIRS**, because R1 and R2 change literal statement hypotheses. Consolidation does not remove or change the repairs. Unified verification requires a successful receipt for its exact source commit and configuration, linked through [VERIFICATION.md](VERIFICATION.md) and the checked releases; the semantic audit does not certify that run.

Historical verification remains separate. Following the initial 8724-job local build, candidate C2 `ae3d13659e04d886bf702e3dfa5249d750300f5c` passed the complete protected clean-checkout run with exit 0: all three configurations and 18 declarations passed actual Comparator, NanoDa, and Lean replay, and all 18 axiom closures are the standard three. C2 achieved **COMPLETE_WITH_DOCUMENTED_SOURCE_REPAIRS**. The later verified split baseline is C3, `141d1262bbe417f2701285aaa772e9196a08a478`. See [VERIFICATION.md](VERIFICATION.md), the [C2 evidence](verification/candidate-c2-complete/README.md), and the [historical split statement archive](verification/legacy-split-statements/README.md). These exact-commit results do not certify the current unified submission.

## R1. Claim 4 needs a transported meridian, not winding numbers alone

**Location:** Claim 4, PDF p. 3, TeX lines 82–84; proof p. 4, lines 102–132. The printed hypothesis describes the winding vector as the unit vector at one critical value. The proof ends by choosing a path `γ_j` from the global basepoint to a local basepoint and defining `ℓ_j=γ_j c_j γ_j⁻¹`, where `c_j` is a sufficiently small local loop. These are different hypotheses. Winding numbers record abelianization; a based conjugate of a meridian carries more information.

**Corrected contract:** For a simple critical point with a critical value distinct from every other critical value, choose a small disk isolating that value and supporting the quadratic analytic model and all other simple root branches. Traverse its boundary once, then transport this local meridian to any admissible basepoint along a path avoiding the branch set. Monodromy defined by actual root path lifting swaps exactly the two local roots and fixes the others; conjugation by fiber transport preserves the transposition property. Either once-traversed orientation gives the same transposition.

### Explicit counterexample to the printed universal wording

Take the monic real polynomial

```math
G(z)=z^4-\frac43z^3-4z^2+1,
\qquad F(z)=G(z)-G(0)=z^4-\frac43z^3-4z^2.
```

Exact evaluations give

```math
G(-2)=35/3,\quad G(-1)=-2/3,\quad G(0)=1,
\quad G(2)=-29/3,\quad G(3)=10.
```

The intermediate value theorem yields distinct roots in `(-2,-1)`, `(-1,0)`, `(0,2)`, and `(2,3)`. A degree-four polynomial has no further roots counted with multiplicity. Label these four real roots increasingly as `a₁,a₂,a₃,a₄`. Monicity gives `G=∏ᵢ(z-aᵢ)`, so this is an actual injective real generating tuple and its paper polynomial is precisely `F_A=F`.

The derivative is `F'(z)=4z(z+1)(z-2)`. Its critical points are `-1,0,2`, with second derivatives `12,-8,24`. With the paper's even-degree sign convention, their branch values are

```math
v_1=-F(-1)=5/3,\qquad v_2=-F(0)=0,\qquad v_3=-F(2)=32/3.
```

All are distinct. Set the admissible basepoint to `y_*=1`; its root fiber is the four roots of `G`. Choose positive based meridians `m₁,m₂,m₃` with the following access paths:

1. From `1` toward `5/3` on the real axis for `m₁`. The two negative roots collide at `z=-1`; their labels are `1,2`.
2. From `1` toward `0` on the real axis for `m₂`. The two roots next to zero collide at `z=0`; their labels are `2,3`.
3. From `1` toward `32/3` for `m₃`, with a sufficiently small semicircular detour around `5/3`. The two positive roots are simple and continue analytically through a whole neighborhood of `5/3`, so the detour does not change their labels. For real `0<y<32/3`, these are the unique roots in `(0,2)` and `(2,∞)`; they collide at `z=2`. Their labels are `3,4`.

Each small local loop has the stated transposition without appealing to the false universal claim. At a simple critical point `p`, factor

```math
F(z)-F(p)=(z-p)^2 H_p(z),\qquad H_p(p)=F''(p)/2\ne0.
```

An analytic square root of the nonvanishing factor gives the locally invertible coordinate `w=(z-p)√H_p(z)`. The equation becomes `w²=-(y-v)`. One positive circuit swaps its two branches; every remaining root is simple and has one analytic branch on the disk. Transport therefore gives

```math
\rho(m_1)=(12),\qquad\rho(m_2)=(23),\qquad\rho(m_3)=(34).
```

Now form the actual concatenated loop word

```math
L=m_1m_2m_3m_2^{-1}m_3^{-1}=m_1[m_2,m_3].
```

Additivity of winding number and its sign change under reversal give winding vector `(1,0,0)` about `(v₁,v₂,v₃)`. With permutation multiplication composed right to left, its monodromy is

```math
(12)(23)(34)(23)(34)=(1243).
```

The convention reversing path-action order produces the inverse cycle; either is a four-cycle, not a transposition. The action on all ordered root tuples is faithful, so this action cannot secretly equal that of a root transposition on the paper's ordered fiber.

The polynomial evaluations, derivatives, and permutation multiplication were checked independently with exact rational arithmetic. The analytic path argument above is a mathematical proof supplied by the source-audit team; a Lean version is not claimed. Degree four also explains why low-degree spot checks can miss the error: discriminant/Vandermonde parity forces odd monodromy for a unit winding vector, and every odd permutation in `S₂` or `S₃` is a transposition.

## R2. Claim 5 must specify traversal, and inversion reverses orientation

**Location:** Claim 5, PDF p. 3, TeX lines 86–88; proof pp. 4–5, lines 134–137.

The printed statement specifies only that the loop trajectory is a circle. The same trajectory can be traversed any nonzero number of times. If a single positive circuit has root permutation `c`, a `k`-fold circuit has `c^k`; for `k=n` this is the identity. The once-traversed condition is substantive.

A fully explicit example is `n=2`, `A={-1,1}`, `F_A(z)=z²`, with branch set `{0}`. For any `R>0`, let `y(t)=R exp(4πit)`, `0≤t≤1`. Its trajectory is the full circle of radius `R`, and it can be arbitrarily large. Both root lifts `z_±(t)=±i√R exp(2πit)` return to their starting points. Its monodromy is the identity, not a 2-cycle.

**Corrected contract:** Choose a size bound `R₀` which places all critical values strictly inside and ensures the complete infinity coordinate chart is valid for every root. For `|y_*|=R>R₀`, use `y(t)=y_* exp(2πit)` or explicitly its reverse, traversed exactly once. The positive loop gives an `n`-cycle; reversal gives its inverse, also an `n`-cycle.

Under the source's coordinates `h=1/y` and `s=1/z`, a positive `y`-circle becomes `h(t)=y_*⁻¹ exp(-2πit)`, a **negative** small circle. Thus positive continuation in `h` corresponds to negative continuation in `y`. The source's assertion that these loops are homotopic requires this orientation qualification. The cycle-type conclusion survives because an inverse of an `n`-cycle is an `n`-cycle. The compiled infinity argument establishes uniform escape and a complete chart for every root, including the negative orientation after inversion.

## R3. Odd-case adjacent extrema need `j≤n-2`

**Location:** proof of Theorem 1, PDF p. 2, TeX lines 63–67.

The extrema `v_j` are defined for `1≤j≤n-1`. The printed adjacent comparison uses integers `n/2<j<n`, which includes `j=n-1` and therefore calls for the undefined `v_n`.

**Corrected range:** `n/2<j<n-1`, equivalently for odd `n`, `(n+1)/2≤j≤n-2`. Write the critical point in `(j,j+1)` as `j+1-δ`, with `0<δ<1`. Then `j+1+δ` lies in the existing adjacent interval `(j+1,j+2)`. Every factor `k±δ` in the uncancelled product has the required nonzero sign, and in the final ratio all `k` satisfy `n-j≤k≤j` and `k≥1`, so each `(k-δ)/(k+δ)` belongs to `(0,1)`. The corrected range proves strict absolute growth along the right half. Centered odd symmetry and alternating signs then separate every pair of critical values. For `n=3`, the right-half comparison range is empty and the two extrema have opposite nonzero signs.

This changes the proof's index bound, not Theorem 1's statement.

## R4. Outer boundary factorization needs a compatible access-path system

**Location:** PDF p. 3, TeX lines 90–91; Figure 1 on p. 4, lines 95–100. The original `loops.pdf` is preserved and has been visually inspected against its placement in the PDF.

The source says to choose the loops so their product is the outer boundary; this is a choice of a compatible system, not a theorem about arbitrary independent choices of transported meridians. Figure 1 depicts access arcs meeting a common basepoint and a deformation of their product to an outer boundary. It supplies useful geometry, but no formal convention for traversal or path multiplication.

**Implemented construction:** Decreasing real branch values and separating corridors determine upper/lower detours and compatible connecting paths from common lower-route prefixes. A based homotopy identifies their product with the once-positive outer circle. The actual fundamental-group multiplication convention reverses chronological concatenation, so the compiled list of meridians is explicitly reversed before taking its group product.

Why compatibility cannot be omitted: in the twice-punctured plane write one free basis as `a,b`, with chosen outer boundary word `ab`. Replacing the first meridian by its conjugate `bab⁻¹` but leaving the second as `b` changes the product to `ba`, which is a different reduced word from `ab`. Both new individual loops are valid meridians with the same respective winding vectors. The product relation therefore cannot be an axiom for arbitrary transports.

This checked construction is consistent with the source's choice wording, rather than an additional change to a printed numbered theorem.

## R5. The cited even reduction has a facet-equation typo

**Location:** Hegedüs–Károlyi, [arXiv:2305.06202v3](https://arxiv.org/abs/2305.06202v3), PDF p. 4, paragraph after Conjecture 6; preserved TeX `sources/2305.06202v3/tex/source.tex`, lines 383–399.

The facets are introduced by `x_j=n` (line 387), but the later displayed description of their affine hull uses `H(x_j-1)∩H₀` (line 396). The correct affine hull is **`H(x_j-n)∩H₀`**. Keeping the former expression would switch to a different facet.

The reduction itself remains valid. The `n` vertex facets `F_j={x∈V_n : x_j=n}` partition `V_n`, and each identifies with `V_(n-1)` by deleting coordinate `j`. A nonambient hyperplane cannot contain two whole facets. If there are at most `n-1` covering hyperplanes, some `F_j` is not contained in any of them. Restrict the equations to that facet. Each restriction is empty or a proper affine hyperplane in its affine hull. Apply the odd result in order `n-1` to bound each intersection by `(n-2)!`, then count `(n-1)!≤m(n-2)!`.

The compiled restriction proof handles each case: constant equations may restrict to the empty set; a restriction containing the whole facet is excluded by the choice of `j`; the remaining equation gives a genuine admissible hyperplane in the lower-dimensional coordinate space. No automatic nondegeneracy is assumed.

## Other scope clarifications

- Theorem 3 and Claims 4–5 inherit that `A` has distinct real elements. Cardinality of the branch set is additional and must not replace tuple injectivity.
- Theorem 3's substantive geometric proof uses `n≥2`; `n=1` is a separate trivial intersection/vacuous cover case. The `n=0` convention is not supplied by the source.
- The coordinate upper cover is admissible for `n≥2`; for `n=1` it would equal the excluded ambient hyperplane. The even sum-coordinate upper cover needs `n≥4`; at `n=2` its sole equation is the excluded ambient hyperplane.
- Connectedness alone does not imply irreducibility for a singular variety. The selected F2 proof does not use this invalid implication or assume irreducibility as a replacement hypothesis.
- The source's Bézout step is replaced by the completed symmetric norm method. Its weighted-degree, nonvanishing, and multiplicity arguments are proved; no general Bézout theorem or general curve-degree theorem is claimed.

## Compiled implementation resolutions

| Item | Implementation and checked resolution |
| --- | --- |
| R1: transported local meridian | `MonodromyContracts.meridian_root_path_lifting_is_transposition` (in namespace `PermutohedronCover`) states actual continuous root-lift existence and unique endpoints for sufficiently small once-positive circles transported along every admissible connector. The WPT quadratic model swaps two roots and fixes all remaining roots; connector existence is part of the conclusion. |
| R2: infinity traversal and orientation | `MonodromyContracts.large_circle_root_path_lifting_is_nCycle` uses an explicit once-positive circle, genuine root lifts, all-root cardinality `n`, cycle order `n`, and no fixed root. `InfinityMonodromy` and `PowerCycle` prove complete chart coverage and the inverse power rotation caused by reciprocal coordinates. |
| R3: valid adjacent intervals | `OddCriticalValues.standardProduct_critical_abs_step` requires `j + 1 < 2 * k`; the compiled separation proof never introduces a nonexistent final interval or extremum. It supplies `standardTuple_hasDistinctCriticalValues_of_odd`. |
| R4: compatible loop product | `FiniteMeridianSystem.exists_finite_meridian_system` constructs arbitrarily small meridians and their connectors together and proves their actual group product equals the once-positive outer circle. `RealPuncturedPlane.basedLoopProduct_fundamentalGroup` makes the reversed-list convention explicit; `FullMonodromy` uses this product. |
| R5: corrected facet reduction | `EvenReduction` uses the facets with maximal coordinate `x_j=n`, proves facet-containment uniqueness, and handles zero/nonzero restricted normals before applying the odd-order cover bound. |
| F2: intersection proof adaptation | `NormPolynomial` proves the weighted-degree estimate and specialized degree bound. `AnalyticNorm` proves nonvanishing using genuine ordered-root paths and admissibility. `IntersectionBound` counts every vanishing factor at the shared original parameter through multiplicities. `Main` composes this bound with full monodromy without an additional public geometric hypothesis. |

Table entries use module-qualified descriptions for navigation; the declarations are in the `PermutohedronCover` namespace. The current public proof entry point is `PermutohedronSolution`, with all 18 statements in `PermutohedronChallenge`; these unique module names avoid a collision with the reused WPT project's generic modules. The sole current `comparator.json` selects 8 main, 2 repaired monodromy, and 8 consequences/bridges. All 18 theorem texts and all 21 unique explicitly fixed declaration texts match the verified split C3 baseline after removing comments and whitespace, and the unified Challenge passes independent Mathlib-only compilation with exactly 18 deliberate statement theorem holes. The [consolidated statement audit](STATEMENT_AUDIT.md) also confirms exact equality of all 18 raw elaborated theorem types and unchanged shared definitions, with only the documented preexisting hygienic bound-variable names differing between legacy copies. Its semantic freeze is accepted; fresh full unified Comparator and independent replay remain required. The [historical split statement archive](verification/legacy-split-statements/README.md) preserves the previous files and configuration bytes, with archived configurations named `.json.snapshot` and excluded from the current submission.

Historical local evidence remains in `verification/integration-check/`. The [verified C2 evidence](verification/candidate-c2-complete/README.md) records all actual comparisons and independent replays, all three isolated Challenges, metadata/dependency/source checks, stable Linux documentation (26,350 jobs and 45 project pages), and 175 unchanged tracked source hashes with a clean checkout. [VERIFICATION.md](VERIFICATION.md) ties these results to `ae3d13659e04d886bf702e3dfa5249d750300f5c` and records the later verified split baseline C3, `141d1262bbe417f2701285aaa772e9196a08a478`. Their source mapping and three statement audits are historical evidence. A successful exact-commit receipt is required for the one-configuration submission. This source-repair audit was completed before unified replay was certified and does not predict its outcome; consult `VERIFICATION.md` for the applicable verification record.
