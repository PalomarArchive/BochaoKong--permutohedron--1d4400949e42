# Route F1: algebraic curve and geometric intersection

Status: independent checked algebraic and analytic foundation; geometric Bézout expansion
suspended by the integration decision to use route F2. No geometric intersection bound or
curve-degree theorem is claimed.

The checked scope is the algebraic-curve foundation described below. Pins: Lean 4.32.0; Mathlib
`81a5d257c8e410db227a6665ed08f64fea08e997`; ClassicalComplexWPT
`b4a7273fe5c9752753c52e10494097569089642d`. Original sibling projects were not modified.
Neither prohibited workflow was invoked. Owned artifacts are
`PermutohedronCover/CurveGeometry.lean` and this report.

## Checked curve and fiber statements

The module defines the actual set of complex tuples satisfying elementary symmetric
equations of degrees `1` through `n - 1`, its last symmetric coordinate, and its fibers.
All natural-number cardinality statements are preceded by genuine finiteness proofs.

- `tupleRootPolynomial_eq_fiber` identifies the complete tuple root polynomial with the
  signed family polynomial at the last symmetric coordinate.
- `symmetricCurve_coordinate_isRoot` proves every coordinate is a root of that polynomial.
- `symmetricCurveFiber_finite`, `symmetricCurve_finite_over_finite`, and
  `symmetricCurve_ramified_finite` include critical fibers, with their multiplicities retained.
- `exists_tupleRootPolynomial_eq` uses the complex fundamental theorem of algebra and a
  multiset enumeration to produce all roots with repetitions.
- `tupleRootPolynomial_eq_iff_permutation` matches multiplicity fibers to show that tuples
  with the same root polynomial differ by a coordinate permutation; no injectivity is assumed.
- `symmetricCurveFiber_eq_permutation_orbit`, `symmetricCurveFiber_ncard_le`,
  `symmetricCurveFiber_nonempty`, and `symmetricCurveParameter_surjective` prove every complex
  parameter occurs and every fiber has at most `n!` points.
- `symmetricCurve_injective_of_not_critical` and
  `symmetricCurveFiber_ncard_of_not_critical` show unramified fibers have exactly `n!` points.
- `permutation_mem_symmetricCurve` places the original complex permutation vertices on the curve.
- `symmetricCurve_isClosed` establishes closedness in the ordinary complex topology, using
  `continuous_elementarySymmetric` from `OrderedRootCover`.

The fiber bound is `n!`, not the required hyperplane-intersection bound `(n-1)!`. These count
different sets and are not interchanged.

## Checked algebraic component and density statements

The module defines the multivariate polynomial equations and their generated ideal.

- `symmetricCurve_eq_zero_set` and `symmetricCurve_eq_zeroLocus` identify the point-set curve
  with the genuine algebraic zero locus of that ideal.
- `symmetricCurve_vanishingIdeal` applies Hilbert's checked Nullstellensatz to identify the
  curve's vanishing ideal with the radical of its defining ideal.
- `symmetricCurveIdeal_minimalPrime_height_le` bounds every minimal prime's height by `n - 1`,
  using the checked Krull height theorem.
- `complex_mvPolynomial_maximal_height` proves that every maximal ideal of complex affine
  `n`-space has height `n`. The proof uses induction through `MvPolynomial.finSuccEquiv`,
  Jacobson maximal-ideal contraction, and checked one-variable height growth.
- `symmetricCurveIdeal_minimalPrime_not_maximal` therefore excludes maximal minimal primes
  for `n ≥ 1`.
- `complex_prime_isMaximal_of_finite_zeroLocus` uses Nullstellensatz and a finite intersection
  of point ideals. Hence `symmetricCurveIdeal_minimalPrime_zeroLocus_infinite` proves each
  minimal-prime component has infinitely many complex points.
- `complex_vanishingIdeal_zeroLocus_sdiff_finite` proves that removing finitely many points
  from the zero locus of a nonmaximal prime preserves its vanishing ideal.
- `symmetricCurveUnramified_vanishingIdeal` applies that result to every minimal prime: the
  actual unramified ordered-root locus and the full curve have identical vanishing ideals.
- `symmetricCurve_polynomial_vanishes_of_unramified` extends any polynomial identity from
  all unramified ordered roots to the entire curve.
- `symmetricCurveEquation_totalDegree_le` gives the bound `totalDegree ≤ k` for the degree-`k`
  equation. It does not infer a geometric degree bound from the product of those numbers.

This closes the algebraic no-isolated-component and finite-removal density inputs in the
precise form of equality of vanishing ideals. It does not assert an unproved Euclidean-density
statement.

## Checked connectedness-to-irreducibility bridge

The module imports the actual analytic charts from `OrderedCoverTopology` and the charted
identity theorem from `AnalyticNorm`.

- `orderedRootSpace_nonempty_of_pos` proves the actual unramified ordered-root space is nonempty.
- `orderedRootSpace_polynomial_analytic_charts` proves every polynomial restriction is analytic
  in those actual one-dimensional charts.
- `symmetricCurve_vanishingIdeal_prime_of_preconnected` proves that preconnectedness of the
  actual `OrderedRootSpace a` implies primality of the full curve's vanishing ideal. A product
  vanishing on the curve gives a zero analytic germ of one factor; charted identity continuation
  propagates it over the preconnected space, and the checked density theorem extends it to the curve.
- `symmetricCurveIdeal_irreducible_zeroLocus_of_preconnected` concludes `IsIrreducible` for the
  Zariski closed subset of affine prime spectrum cut out by the defining ideal.

These two final declarations explicitly require `PreconnectedSpace (OrderedRootSpace a)`.
They prove the bridge from genuine connected smooth ordered roots, rather than inferring
irreducibility merely from connectedness of a possibly singular curve. The completed `CurveConnectedness` and `GeometricConsequences` modules now derive that
preconnectedness and the resulting prime/irreducibility statements from the actual full
monodromy theorem, using only the source's injective real tuple and distinct critical values.
No such assumption survives in the final version of Theorem 3.

## Remaining geometric Bézout gap and route selection

Mathlib's `RingTheory/Bezout.lean` is about rings whose finitely generated ideals are principal.
It supplies no geometric intersection-cardinality estimate. `RingTheory/Polynomial/HilbertPoly.lean`
defines a polynomial from coefficients of `p/(1-X)^d`; its TODO explicitly includes Hilbert
polynomials of finitely generated graded modules. It is not a degree theory of algebraic curves.

The scheme quasi-finite API is available, but finite complex point fibers do not themselves
instantiate its finite-type/quasi-compact hypotheses. No declaration in this module proves
Krull dimension exactly one, constructs a finite scheme morphism for this curve, or identifies
affine and projective curve degrees.

The missing F1 implication remains a genuine geometric intersection theorem: for a complex
affine linear form not vanishing identically on this irreducible curve, the finite intersection
has at most `∏ k=1..n-1 k = (n-1)!` points. Establishing it through degree or quotient length
requires additional checked infrastructure. It is not introduced as an axiom, an assumed
project theorem, or a premise of a claimed unconditional counting result.

The selected integration route is F2, which replaces this geometric Bézout step by the checked
symmetric norm degree and analytic multiplicity argument. This is a proof adaptation, not a
formalization of a general geometric Bézout theorem. F1 is retained as an independent compiled
foundation, and its broader intersection-theory expansion is suspended.

## Focused verification

`lake env lean PermutohedronCover/CurveGeometry.lean` succeeds. The final additions were first
checked outside the library glob and then copied into the owned module. A focused `#print axioms`
audit covers the fiber bound, component infinitude, density theorem, prime-ideal bridge, and
prime-spectrum irreducibility bridge. The exact audit output is recorded below.

```text
'PermutohedronCover.symmetricCurveFiber_ncard_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
'PermutohedronCover.symmetricCurveUnramified_vanishingIdeal' depends on axioms:
  [propext, Classical.choice, Quot.sound]
'PermutohedronCover.symmetricCurveIdeal_minimalPrime_zeroLocus_infinite' depends on axioms:
  [propext, Classical.choice, Quot.sound]
'PermutohedronCover.symmetricCurve_vanishingIdeal_prime_of_preconnected' depends on axioms:
  [propext, Classical.choice, Quot.sound]
'PermutohedronCover.symmetricCurveIdeal_irreducible_zeroLocus_of_preconnected' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```

No `sorryAx`, `Lean.ofReduceBool`, or custom mathematical axiom occurs in these dependency closures.
