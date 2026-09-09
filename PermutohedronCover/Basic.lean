import Mathlib

/-! Ordinary public objects used in the source-based formalization. -/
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

end
end PermutohedronCover
