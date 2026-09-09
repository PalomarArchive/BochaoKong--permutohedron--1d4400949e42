import Mathlib

/-! Independent public contracts. The deliberate theorem holes below belong only to the statement challenge; they are not solution proofs. -/
namespace PermutohedronCover

noncomputable section
open scoped BigOperators
open Classical

abbrev Point (n : ℕ) := Fin n → ℝ

def permute {n : ℕ} (a : Point n) (σ : Equiv.Perm (Fin n)) : Point n := a ∘ σ

def vertexSet {n : ℕ} (a : Point n) : Set (Point n) := Set.range (permute a)

def vertices {n : ℕ} (a : Point n) : Finset (Point n) :=
  Finset.univ.image (permute a)

def standardTuple (n : ℕ) : Point n := fun i => (i.val : ℝ) + 1

def ambientHyperplane {n : ℕ} (a : Point n) : Set (Point n) :=
  {x | ∑ i, x i = ∑ i, a i}

def hyperplaneCarrier {n : ℕ} (b : Point n) (c : ℝ) : Set (Point n) :=
  {x | ∑ i, b i * x i = c}

structure AffineHyperplane (n : ℕ) where
  normal : Point n
  constant : ℝ
  normal_ne_zero : normal ≠ 0

def AffineHyperplane.carrier {n : ℕ} (H : AffineHyperplane n) : Set (Point n) :=
  hyperplaneCarrier H.normal H.constant

def IsAdmissible {n : ℕ} (a : Point n) (H : AffineHyperplane n) : Prop :=
  H.carrier ≠ ambientHyperplane a

def IsVertexCover {n m : ℕ} (a : Point n) (H : Fin m → AffineHyperplane n) : Prop :=
  (∀ j, IsAdmissible a (H j)) ∧ ∀ x ∈ vertexSet a, ∃ j, x ∈ (H j).carrier

def intersectionCount {n : ℕ} (a : Point n) (H : AffineHyperplane n) : ℕ :=
  (vertices a |>.filter (· ∈ H.carrier)).card

def generatingPolynomial {n : ℕ} (a : Point n) : Polynomial ℂ :=
  ∏ i, (Polynomial.X - Polynomial.C (a i : ℂ))

def familyPolynomial {n : ℕ} (a : Point n) : Polynomial ℂ :=
  generatingPolynomial a - Polynomial.C ((generatingPolynomial a).eval 0)

def fiberPolynomial {n : ℕ} (a : Point n) (y : ℂ) : Polynomial ℂ :=
  familyPolynomial a + Polynomial.C ((-1 : ℂ)^n * y)

def criticalValueSet {n : ℕ} (a : Point n) : Set ℂ :=
  {v | ∃ p : ℂ, (familyPolynomial a).derivative.eval p = 0 ∧
    (familyPolynomial a).eval p + (-1 : ℂ)^n * v = 0}

/-- Finiteness is part of this hypothesis, so cardinality cannot hide an infinite set. -/
def HasDistinctCriticalValues {n : ℕ} (a : Point n) : Prop :=
  ∃ B : Finset ℂ, (B : Set ℂ) = criticalValueSet a ∧ B.card = n - 1


/-- Source Theorem 1, for arbitrary real hyperplanes. -/
theorem odd_hyperplane_vertex_bound {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (H : AffineHyperplane n) (hH : IsAdmissible (standardTuple n) H) :
    intersectionCount (standardTuple n) H ≤ (n - 1).factorial := by
  sorry

/-- Source Corollary 2, odd case. -/
theorem odd_vertex_cover_lower_bound {n m : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (H : Fin m → AffineHyperplane n) (hcover : IsVertexCover (standardTuple n) H) :
    n ≤ m := by
  sorry

/-- Source Corollary 2, even case. -/
theorem even_vertex_cover_lower_bound {n m : ℕ} (hn : 4 ≤ n) (heven : Even n)
    (H : Fin m → AffineHyperplane n) (hcover : IsVertexCover (standardTuple n) H) :
    n - 1 ≤ m := by
  sorry

/-- Source Theorem 3, substantive positive-dimensional range. -/
theorem distinct_critical_values_hyperplane_bound {n : ℕ} (hn : 2 ≤ n)
    (a : Point n) (ha : Function.Injective a) (hcrit : HasDistinctCriticalValues a)
    (H : AffineHyperplane n) (hH : IsAdmissible a H) :
    intersectionCount a H ≤ (n - 1).factorial := by
  sorry

/-- The covering consequence in source Theorem 3. -/
theorem distinct_critical_values_cover_lower_bound {n m : ℕ} (hn : 2 ≤ n)
    (a : Point n) (ha : Function.Injective a) (hcrit : HasDistinctCriticalValues a)
    (H : Fin m → AffineHyperplane n) (hcover : IsVertexCover a H) : n ≤ m := by
  sorry

/-- The coordinate construction is an upper bound for every injective real tuple. -/
theorem coordinate_vertex_cover_exists {n : ℕ} (hn : 2 ≤ n)
    (a : Point n) (ha : Function.Injective a) :
    ∃ H : Fin n → AffineHyperplane n, IsVertexCover a H := by
  sorry

/-- The even standard construction certifies the matching upper bound. -/
theorem even_standard_vertex_cover_exists {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    ∃ H : Fin (n - 1) → AffineHyperplane n, IsVertexCover (standardTuple n) H := by
  sorry

/-- The source family's parameter at the original permutation fiber. -/
theorem fiberPolynomial_at_product {n : ℕ} (a : Point n) :
    fiberPolynomial a (∏ i, (a i : ℂ)) = generatingPolynomial a := by
  sorry

end
end PermutohedronCover
