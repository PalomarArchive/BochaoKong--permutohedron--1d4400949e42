import Mathlib

/-! A collision of two critical values of a monic quartic forces reflection symmetry. -/
namespace PermutohedronCover

noncomputable section
open Polynomial

private theorem real_sq_X_sub_C_dvd_iff {f : Polynomial ℝ} {z : ℝ} :
    (X - C z)^2 ∣ f ↔ f.eval z = 0 ∧ f.derivative.eval z = 0 := by
  by_cases hf : f = 0
  · simp [hf]
  rw [← le_rootMultiplicity_iff hf]
  exact one_lt_rootMultiplicity_iff_isRoot hf

/-- Equal values at two distinct critical points account for all four roots, with
multiplicity, after subtracting that common value. -/
theorem eq_add_sq_of_distinct_equal_critical_values {f : Polynomial ℝ}
    (hf : f.Monic) (hdeg : f.natDegree = 4) {p q : ℝ} (hpq : p ≠ q)
    (hp : f.derivative.eval p = 0) (hq : f.derivative.eval q = 0)
    (heval : f.eval p = f.eval q) :
    f = C (f.eval p) + ((X - C p) * (X - C q))^2 := by
  let g := f - C (f.eval p)
  have hgm : g.Monic := by
    apply hf.sub_of_left
    apply degree_C_lt.trans_le
    rw [degree_eq_natDegree hf.ne_zero, hdeg]
    norm_num
  have hgp : (X - C p)^2 ∣ g := by
    apply real_sq_X_sub_C_dvd_iff.mpr
    simp [g, hp]
  have hgq : (X - C q)^2 ∣ g := by
    apply real_sq_X_sub_C_dvd_iff.mpr
    simp [g, hq, heval]
  have hcop : IsCoprime (X - C p : Polynomial ℝ) (X - C q) :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hpq).isUnit
  have hdvd : ((X - C p) * (X - C q))^2 ∣ g := by
    rw [mul_pow]
    exact hcop.pow.mul_dvd hgp hgq
  have heq : g = ((X - C p) * (X - C q))^2 := by
    apply eq_of_monic_of_dvd_of_natDegree_le
      (((monic_X_sub_C p).mul (monic_X_sub_C q)).pow 2) hgm hdvd
    rw [natDegree_pow, (monic_X_sub_C p).natDegree_mul (monic_X_sub_C q)]
    simp [g, hdeg]
  dsimp [g] at heq
  linear_combination heq

theorem quartic_comp_reflection_of_distinct_equal_critical_values {f : Polynomial ℝ}
    (hf : f.Monic) (hdeg : f.natDegree = 4) {p q : ℝ} (hpq : p ≠ q)
    (hp : f.derivative.eval p = 0) (hq : f.derivative.eval q = 0)
    (heval : f.eval p = f.eval q) :
    f.comp (C (p + q) - X) = f := by
  conv_lhs => rw [eq_add_sq_of_distinct_equal_critical_values hf hdeg hpq hp hq heval]
  simp only [add_comp, C_comp, pow_comp, mul_comp, sub_comp, X_comp]
  conv_rhs => rw [eq_add_sq_of_distinct_equal_critical_values hf hdeg hpq hp hq heval]
  simp only [map_add]
  ring

theorem quartic_eval_reflection_of_distinct_equal_critical_values {f : Polynomial ℝ}
    (hf : f.Monic) (hdeg : f.natDegree = 4) {p q : ℝ} (hpq : p ≠ q)
    (hp : f.derivative.eval p = 0) (hq : f.derivative.eval q = 0)
    (heval : f.eval p = f.eval q) (x : ℝ) :
    f.eval (p + q - x) = f.eval x := by
  have h := congrArg (Polynomial.eval x)
    (quartic_comp_reflection_of_distinct_equal_critical_values hf hdeg hpq hp hq heval)
  simpa only [eval_comp, eval_sub, eval_C, eval_X] using h

end
end PermutohedronCover
