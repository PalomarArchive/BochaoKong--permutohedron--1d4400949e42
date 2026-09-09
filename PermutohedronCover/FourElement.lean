import PermutohedronCover.CriticalValues
import PermutohedronCover.RealCriticalPoints
import PermutohedronCover.QuarticAlgebra
/-! The quartic obstruction appearing in the paper's four-generator consequence. -/
namespace PermutohedronCover
noncomputable section
open scoped BigOperators
open Polynomial

theorem four_pair_sums_of_reflected_roots {a : Point 4} (ha : StrictMono a) {s : ℝ}
    (hr : ∀ i : Fin 4, (realGeneratingPolynomial a).eval (s - a i) = 0) :
    a 0 + a 3 = a 1 + a 2 := by
  have hmem (i : Fin 4) : ∃ j : Fin 4, s - a i = a j := by
    have hroot : s - a i ∈ (realGeneratingPolynomial a).roots :=
      (Polynomial.mem_roots (realGeneratingPolynomial_ne_zero a)).mpr (hr i)
    rw [realGeneratingPolynomial_roots] at hroot
    obtain ⟨j, hj, heq⟩ := Multiset.mem_map.mp hroot
    exact ⟨j, heq.symm⟩
  have hmin (i : Fin 4) : a 0 ≤ a i := ha.monotone (Fin.zero_le i)
  have hmax (i : Fin 4) : a i ≤ a 3 := ha.monotone (Fin.le_last i)
  obtain ⟨i₀, hi₀⟩ := hmem 0
  obtain ⟨i₃, hi₃⟩ := hmem 3
  have hs : s = a 0 + a 3 := by linarith [hmax i₀, hmin i₃]
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  obtain ⟨i₁, hi₁⟩ := hmem 1
  obtain ⟨i₂, hi₂⟩ := hmem 2
  have hle : s ≤ a 1 + a 2 := by
    fin_cases i₁
    · change s - a 1 = a 0 at hi₁
      linarith
    · change s - a 1 = a 1 at hi₁
      linarith
    · change s - a 1 = a 2 at hi₁
      linarith
    · change s - a 1 = a 3 at hi₁
      linarith
  have hge : a 1 + a 2 ≤ s := by
    fin_cases i₂
    · change s - a 2 = a 0 at hi₂
      linarith
    · change s - a 2 = a 1 at hi₂
      linarith
    · change s - a 2 = a 2 at hi₂
      linarith
    · change s - a 2 = a 3 at hi₂
      linarith
  linarith
/-- For four increasing real generators, a collision of critical values forces
central pairing of the generating roots. -/
theorem four_pair_sums_of_not_distinct_criticalValues {a : Point 4} (ha : StrictMono a)
    (hB : ¬ HasDistinctCriticalValues a) : a 0 + a 3 = a 1 + a 2 := by
  have hinj : ¬ Set.InjOn (fun x : ℝ => (realGeneratingPolynomial a).eval x)
      {x : ℝ | (realGeneratingPolynomial a).derivative.eval x = 0} := by
    intro hi
    exact hB (hasDistinctCriticalValues_of_real_critical_eval_inj ha.injective (by decide) hi)
  simp only [Set.InjOn, Set.mem_setOf_eq] at hinj
  push Not at hinj
  obtain ⟨p, hp, q, hq, heval, hpq⟩ := hinj
  apply four_pair_sums_of_reflected_roots ha (s := p + q)
  intro i
  rw [quartic_eval_reflection_of_distinct_equal_critical_values
    (realGeneratingPolynomial_monic a) (realGeneratingPolynomial_natDegree a) hpq hp hq heval]
  exact realGeneratingPolynomial_eval_tuple a i

theorem four_hasDistinctCriticalValues_of_pair_sums_ne {a : Point 4}
    (ha : StrictMono a) (hs : a 0 + a 3 ≠ a 1 + a 2) : HasDistinctCriticalValues a := by
  by_contra hB
  exact hs (four_pair_sums_of_not_distinct_criticalValues ha hB)

end
end PermutohedronCover
