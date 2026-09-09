import Mathlib

/-!
# To cover a permutohedron: all public statements

The vertices are the permutations of an injective real tuple. A cover uses genuine
real affine hyperplanes other than the common sum hyperplane. For `(1,…,n)`, the
minimum number is `n` when `n ≥ 3` is odd and `n - 1` when `n ≥ 4` is even.
A distinct-critical-value criterion gives the general intersection bound. The two
monodromy results state actual continuous root lifts, with precise loop hypotheses.

All 18 contracts in `comparator.json` are stated here using only Mathlib. Their
proofs are supplied independently by `PermutohedronSolution`; the deliberate holes
in this statement file are not solution proofs. See `READER_GUIDE.md` for ordinary
mathematical explanations and `SOURCE_REPAIRS.md` for the corrected source wording.
-/
namespace PermutohedronCover

noncomputable section
open scoped BigOperators
open Classical

/-- A real coordinate tuple indexed by `0,…,n-1`. -/
abbrev Point (n : ℕ) := Fin n → ℝ

/-- Reorder the coordinates by a permutation of their indices. -/
def permute {n : ℕ} (a : Point n) (σ : Equiv.Perm (Fin n)) : Point n := a ∘ σ

/-- The set of all distinct coordinate permutations of `a`. -/
def vertexSet {n : ℕ} (a : Point n) : Set (Point n) := Set.range (permute a)

/-- The same permutation orbit as a finite set, removing any duplicates. -/
def vertices {n : ℕ} (a : Point n) : Finset (Point n) :=
  Finset.univ.image (permute a)

/-- The standard generating tuple `(1,…,n)`, with Lean indices starting at zero. -/
def standardTuple (n : ℕ) : Point n := fun i => (i.val : ℝ) + 1

/-- The common hyperplane `∑ xᵢ = ∑ aᵢ` containing every permutation vertex. -/
def ambientHyperplane {n : ℕ} (a : Point n) : Set (Point n) :=
  {x | ∑ i, x i = ∑ i, a i}

/-- The real affine equation `∑ bᵢ xᵢ = c`. -/
def hyperplaneCarrier {n : ℕ} (b : Point n) (c : ℝ) : Set (Point n) :=
  {x | ∑ i, b i * x i = c}

/-- A genuine affine hyperplane: its real normal vector is required to be nonzero. -/
structure AffineHyperplane (n : ℕ) where
  normal : Point n
  constant : ℝ
  normal_ne_zero : normal ≠ 0

/-- The set of points satisfying the hyperplane equation. -/
def AffineHyperplane.carrier {n : ℕ} (H : AffineHyperplane n) : Set (Point n) :=
  hyperplaneCarrier H.normal H.constant

/-- Exclude exactly the ambient sum hyperplane; disjoint parallel hyperplanes remain allowed. -/
def IsAdmissible {n : ℕ} (a : Point n) (H : AffineHyperplane n) : Prop :=
  H.carrier ≠ ambientHyperplane a

/-- All `m` hyperplanes are admissible, and together contain every permutation vertex. -/
def IsVertexCover {n m : ℕ} (a : Point n) (H : Fin m → AffineHyperplane n) : Prop :=
  (∀ j, IsAdmissible a (H j)) ∧ ∀ x ∈ vertexSet a, ∃ j, x ∈ (H j).carrier

/-- Count vertices on the hyperplane, rather than all points of the convex polytope. -/
def intersectionCount {n : ℕ} (a : Point n) (H : AffineHyperplane n) : ℕ :=
  (vertices a |>.filter (· ∈ H.carrier)).card

/-- `Gₐ(z) = ∏ (z-aᵢ)`, the monic polynomial with the generating coordinates as roots. -/
def generatingPolynomial {n : ℕ} (a : Point n) : Polynomial ℂ :=
  ∏ i, (Polynomial.X - Polynomial.C (a i : ℂ))

/-- The paper’s polynomial `Fₐ(z) = Gₐ(z) - Gₐ(0)`. -/
def familyPolynomial {n : ℕ} (a : Point n) : Polynomial ℂ :=
  generatingPolynomial a - Polynomial.C ((generatingPolynomial a).eval 0)

/-- The parameterized polynomial `pₐ,ᵧ(z) = Fₐ(z) + (-1)ⁿ y`, with the paper’s sign. -/
def fiberPolynomial {n : ℕ} (a : Point n) (y : ℂ) : Polynomial ℂ :=
  familyPolynomial a + Polynomial.C ((-1 : ℂ)^n * y)

/-- Branch parameters `v` for which `pₐ,ᵥ` has a root where `Fₐ′` vanishes. -/
def criticalValueSet {n : ℕ} (a : Point n) : Set ℂ :=
  {v | ∃ p : ℂ, (familyPolynomial a).derivative.eval p = 0 ∧
    (familyPolynomial a).eval p + (-1 : ℂ)^n * v = 0}

/-- Finiteness is part of this hypothesis, so cardinality cannot hide an infinite set. -/
def HasDistinctCriticalValues {n : ℕ} (a : Point n) : Prop :=
  ∃ B : Finset ℂ, (B : Set ℂ) = criticalValueSet a ∧ B.card = n - 1


/-- Theorem 1: for odd `n ≥ 3`, any admissible real hyperplane contains at most `(n-1)!` vertices. -/
theorem odd_hyperplane_vertex_bound {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (H : AffineHyperplane n) (hH : IsAdmissible (standardTuple n) H) :
    intersectionCount (standardTuple n) H ≤ (n - 1).factorial := by
  sorry

/-- Corollary 2, odd case: at least `n` admissible hyperplanes are needed to cover the vertices. -/
theorem odd_vertex_cover_lower_bound {n m : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (H : Fin m → AffineHyperplane n) (hcover : IsVertexCover (standardTuple n) H) :
    n ≤ m := by
  sorry

/-- Corollary 2, even case: at least `n-1` admissible hyperplanes are needed when even `n ≥ 4`. -/
theorem even_vertex_cover_lower_bound {n m : ℕ} (hn : 4 ≤ n) (heven : Even n)
    (H : Fin m → AffineHyperplane n) (hcover : IsVertexCover (standardTuple n) H) :
    n - 1 ≤ m := by
  sorry

/-- Theorem 3: distinct real coordinates and `n-1` distinct branch parameters give the sharp bound. -/
theorem distinct_critical_values_hyperplane_bound {n : ℕ} (hn : 2 ≤ n)
    (a : Point n) (ha : Function.Injective a) (hcrit : HasDistinctCriticalValues a)
    (H : AffineHyperplane n) (hH : IsAdmissible a H) :
    intersectionCount a H ≤ (n - 1).factorial := by
  sorry

/-- Theorem 3’s covering consequence: under the same critical-value condition, every cover has at least `n` members. -/
theorem distinct_critical_values_cover_lower_bound {n m : ℕ} (hn : 2 ≤ n)
    (a : Point n) (ha : Function.Injective a) (hcrit : HasDistinctCriticalValues a)
    (H : Fin m → AffineHyperplane n) (hcover : IsVertexCover a H) : n ≤ m := by
  sorry

/-- The equations `x₀ = aᵢ` give an admissible cover with `n` members, proving the matching upper bound. -/
theorem coordinate_vertex_cover_exists {n : ℕ} (hn : 2 ≤ n)
    (a : Point n) (ha : Function.Injective a) :
    ∃ H : Fin n → AffineHyperplane n, IsVertexCover a H := by
  sorry

/-- For even `n ≥ 4`, the `n-1` equations `x₀ + xⱼ = n+1` (`j ≠ 0`) give a matching cover. -/
theorem even_standard_vertex_cover_exists {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    ∃ H : Fin (n - 1) → AffineHyperplane n, IsVertexCover (standardTuple n) H := by
  sorry

/-- At `y = ∏ aᵢ`, the fiber polynomial is `Gₐ`, so its root orderings recover the permutation vertices. -/
theorem fiberPolynomial_at_product {n : ℕ} (a : Point n) :
    fiberPolynomial a (∏ i, (a i : ℂ)) = generatingPolynomial a := by
  sorry

/-! Additional consequences and the geometric interpretation of the public objects. -/

/-- The usual affine Zariski topology, generated by principal polynomial opens. -/
@[reducible] def tupleZariskiTopology (n : ℕ) : TopologicalSpace (Point n) :=
  TopologicalSpace.generateFrom (Set.range (fun p : MvPolynomial (Fin n) ℝ =>
    {a : Point n | MvPolynomial.eval a p ≠ 0}))

/-- Generic tuples: an explicitly polynomial-defined nonempty open dense locus consists of
injective tuples for which every cover needs at least `n` hyperplanes. Both Euclidean and Zariski topologies are specified. -/
theorem generic_vertex_cover_lower_bound {n : ℕ} (hn : 2 ≤ n) :
    ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧
      {a : Point n | MvPolynomial.eval a p ≠ 0}.Nonempty ∧
      IsOpen {a : Point n | MvPolynomial.eval a p ≠ 0} ∧
      Dense {a : Point n | MvPolynomial.eval a p ≠ 0} ∧
      @IsOpen (Point n) (tupleZariskiTopology n) {a | MvPolynomial.eval a p ≠ 0} ∧
      @Dense (Point n) (tupleZariskiTopology n) {a | MvPolynomial.eval a p ≠ 0} ∧
      ∀ a : Point n, MvPolynomial.eval a p ≠ 0 → Function.Injective a ∧
        ∀ {m : ℕ} (H : Fin m → AffineHyperplane n), IsVertexCover a H → n ≤ m := by
  sorry

/-- Four-element consequence: a three-hyperplane cover forces equal sums of the outer and inner pairs. -/
theorem four_element_three_cover_pair_sums (a : Point 4) (ha : StrictMono a)
    (H : Fin 3 → AffineHyperplane 4) (hcover : IsVertexCover a H) :
    a 0 + a 3 = a 1 + a 2 := by
  sorry

/-- Exact convex-vertex interpretation of the finite orbit. -/
theorem extremePoints_convexHull_vertexSet {n : ℕ} (a : Point n) :
    (convexHull ℝ (vertexSet a)).extremePoints ℝ = vertexSet a := by
  sorry

/-- Exact affine-span interpretation in every positive dimension. -/
theorem coe_affineSpan_vertexSet {n : ℕ} (hn : 0 < n) {a : Point n}
    (ha : Function.Injective a) :
    (affineSpan ℝ (vertexSet a) : Set (Point n)) = ambientHyperplane a := by
  sorry

/-- Every nonempty arbitrary affine hyperplane has the public equation form. -/
theorem exists_affineHyperplane_of_isCoatom {n : ℕ}
    (S : AffineSubspace ℝ (Point n)) (hS : IsCoatom S)
    (hne : (S : Set (Point n)).Nonempty) :
    ∃ H : AffineHyperplane n, H.carrier = (S : Set (Point n)) := by
  sorry

/-- Every public genuine equation is an arbitrary affine hyperplane. -/
theorem AffineHyperplane.exists_isCoatom {n : ℕ} (H : AffineHyperplane n) :
    ∃ S : AffineSubspace ℝ (Point n), IsCoatom S ∧
      (S : Set (Point n)).Nonempty ∧ (S : Set (Point n)) = H.carrier := by
  sorry

/-- The n=1 source boundary has no vertex on any admissible hyperplane. -/
theorem dimension_one_intersectionCount_eq_zero (a : Point 1) (H : AffineHyperplane 1)
    (hH : IsAdmissible a H) : intersectionCount a H = 0 := by
  sorry

/-- The n=1 source boundary admits no finite vertex cover. -/
theorem dimension_one_vertex_cover_impossible {m : ℕ} (a : Point 1)
    (H : Fin m → AffineHyperplane 1) : ¬ IsVertexCover a H := by
  sorry

end

noncomputable section
open unitInterval

/-- A permutation is root monodromy if each root has a continuous root lift to its image
and every continuous root lift with the same starting root has that endpoint. -/
def IsPolynomialLoopMonodromy (F : ℂ → Polynomial ℂ) (y : ℂ) (loop : Path y y)
    (perm : Equiv.Perm {z : ℂ // (F y).eval z = 0}) : Prop :=
  ∀ z : {z : ℂ // (F y).eval z = 0},
    (∃ lift : Path z.1 (perm z).1, ∀ t : I, (F (loop t)).eval (lift t) = 0) ∧
      ∀ lift : I → ℂ, Continuous lift → lift 0 = z.1 →
        (∀ t : I, (F (loop t)).eval (lift t) = 0) → lift 1 = (perm z).1

/-- The circle about the origin with initial point `y`, traversed once positively. -/
def positiveCircleLoop (y : ℂ) : Path y y where
  toFun t := y * Complex.exp ((2 * Real.pi * (t : ℝ)) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Complex.exp_two_pi_mul_I]

/-- The circle centered at `c`, starting at `c+z`, traversed exactly once positively. -/
def circleLoop (c z : ℂ) : Path (c + z) (c + z) where
  toFun t := c + z * Complex.exp ((2 * Real.pi * (t : ℝ)) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Complex.exp_two_pi_mul_I]

/-- Corrected Claim 5: every sufficiently large once-positive circle avoids all branch values
and its actual root lifting permutes all `n` roots in one cycle. No distinctness assumption on `a` is needed. -/
theorem large_circle_root_path_lifting_is_nCycle {n : ℕ} (a : Point n) (hn : 2 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ (∀ b ∈ criticalValueSet a, ‖b‖ < R) ∧
      ∀ y : ℂ, R < ‖y‖ →
        (∀ t : I, positiveCircleLoop y t ∉ criticalValueSet a) ∧
        ∃ perm : Equiv.Perm {z : ℂ // (fiberPolynomial a y).eval z = 0},
          IsPolynomialLoopMonodromy (fiberPolynomial a) y (positiveCircleLoop y) perm ∧
          perm.IsCycle ∧ orderOf perm = n ∧ (∀ z, perm z ≠ z) ∧
          Nat.card {z : ℂ // (fiberPolynomial a y).eval z = 0} = n := by
  sorry

/-- Corrected Claim 4: at a simple critical point whose other fiber roots are regular,
a sufficiently small once-positive circle swaps exactly two roots. Every branch-avoiding
connector transports it to any regular basepoint; such connectors are proved to exist. -/
theorem meridian_root_path_lifting_is_transposition {n : ℕ} (a : Point n)
    (hn : 2 ≤ n) (p v : ℂ)
    (hzero : (fiberPolynomial a v).eval p = 0)
    (hcrit : (familyPolynomial a).derivative.eval p = 0)
    (hsimple : (familyPolynomial a).derivative.derivative.eval p ≠ 0)
    (hregular : ∀ q, (fiberPolynomial a v).eval q = 0 → q ≠ p →
      (familyPolynomial a).derivative.eval q ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ < R →
      (∀ b ∈ criticalValueSet a, b ≠ v → ‖z‖ < dist b v) ∧
      (∀ t : I, circleLoop v z t ∉ criticalValueSet a) ∧
      ∀ y : ℂ, y ∉ criticalValueSet a →
        (∃ connector : Path y (v + z), ∀ t : I, connector t ∉ criticalValueSet a) ∧
        ∀ connector : Path y (v + z),
          (∀ t : I, connector t ∉ criticalValueSet a) →
          ∃ perm : Equiv.Perm {w : ℂ // (fiberPolynomial a y).eval w = 0},
            IsPolynomialLoopMonodromy (fiberPolynomial a) y
              ((connector.trans (circleLoop v z)).trans connector.symm) perm ∧ perm.IsSwap := by
  sorry

end
end PermutohedronCover
