import Mathlib
namespace PermutohedronCover
noncomputable section
open scoped BigOperators
abbrev Point (n : ℕ) := Fin n → ℝ

def generatingPolynomial {n : ℕ} (a : Point n) : Polynomial ℂ :=
  ∏ i, (Polynomial.X - Polynomial.C (a i : ℂ))

def familyPolynomial {n : ℕ} (a : Point n) : Polynomial ℂ :=
  generatingPolynomial a - Polynomial.C ((generatingPolynomial a).eval 0)

def fiberPolynomial {n : ℕ} (a : Point n) (y : ℂ) : Polynomial ℂ :=
  familyPolynomial a + Polynomial.C ((-1 : ℂ)^n * y)

def criticalValueSet {n : ℕ} (a : Point n) : Set ℂ :=
  {v | ∃ p : ℂ, (familyPolynomial a).derivative.eval p = 0 ∧
    (familyPolynomial a).eval p + (-1 : ℂ)^n * v = 0}


open unitInterval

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

def circleLoop (c z : ℂ) : Path (c + z) (c + z) where
  toFun t := c + z * Complex.exp ((2 * Real.pi * (t : ℝ)) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Complex.exp_two_pi_mul_I]

theorem large_circle_root_path_lifting_is_nCycle {n : ℕ} (a : Point n) (hn : 2 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ (∀ b ∈ criticalValueSet a, ‖b‖ < R) ∧
      ∀ y : ℂ, R < ‖y‖ →
        (∀ t : I, positiveCircleLoop y t ∉ criticalValueSet a) ∧
        ∃ perm : Equiv.Perm {z : ℂ // (fiberPolynomial a y).eval z = 0},
          IsPolynomialLoopMonodromy (fiberPolynomial a) y (positiveCircleLoop y) perm ∧
          perm.IsCycle ∧ orderOf perm = n ∧ (∀ z, perm z ≠ z) ∧
          Nat.card {z : ℂ // (fiberPolynomial a y).eval z = 0} = n := by
  sorry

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
