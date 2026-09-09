import PermutohedronCover.EuclideanRamification

noncomputable section
open Set Filter unitInterval
namespace PermutohedronCover

/-- A finite branch set has a strictly positive separation radius at every center. -/
theorem exists_branch_separation_radius {B : Set ℂ} (hB : B.Finite) (v : ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ B, b ≠ v → δ ≤ dist b v := by
  have hclosed : IsClosed (B \ {v}) := (hB.sdiff (t := {v})).isClosed
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hclosed.isOpen_compl.mem_nhds (show v ∉ B \ {v} by simp))
  refine ⟨δ, hδ, ?_⟩
  intro b hb hbv
  by_contra hlt
  exact hball (show b ∈ Metric.ball v δ from lt_of_not_ge hlt) ⟨hb, hbv⟩

/-- A simple isolated critical fiber has transposition monodromy along every
sufficiently small, once-positive Euclidean circle. The polynomial's remaining
roots are fixed by the actual covering lift. -/
theorem exists_euclidean_meridian_root_monodromy_isSwap {n : ℕ} (a : Point n)
    (hn : 1 ≤ n) (p v : ℂ)
    (hzero : (fiberPolynomial a v).eval p = 0)
    (hcrit : (familyPolynomial a).derivative.eval p = 0)
    (hsimple : (familyPolynomial a).derivative.derivative.eval p ≠ 0)
    (hregular : ∀ q, (fiberPolynomial a v).eval q = 0 → q ≠ p →
      (familyPolynomial a).derivative.eval q ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ (z : ℂ) (hz : z ≠ 0), ‖z‖ < R →
      ∃ hsmall : ∀ b ∈ criticalValueSet a, b ≠ v → ‖z‖ < dist b v,
        (rootMonodromy a
          ⟨v + z, by simpa using circleLoop_avoids v hz hsmall 0⟩
          (.mk (smallMeridianLoop (criticalValueSet a) v z hz hsmall))).IsSwap := by
  classical
  obtain ⟨ψ, A, T, hψ, hψ0, hA, hpA, hT, h0T, hchart⟩ :=
    exists_euclidean_square_chart (familyPolynomial a) p v ((-1 : ℂ) ^ n)
      (pow_ne_zero _ (by norm_num)) (by simpa [fiberPolynomial] using hzero) hcrit hsimple
  have hη : AnalyticAt ℂ (fun u : ℂ ↦ v + u) 0 := analyticAt_const.add analyticAt_id
  have hηne : deriv (fun u : ℂ ↦ v + u) 0 ≠ 0 := by simp
  obtain ⟨ε, hε, hmono⟩ := local_square_chart_meridian_monodromy_isSwap a hn p v
    hregular (fun u ↦ v + u) ψ A T hη hψ (by simp) hηne hA hpA hT h0T hchart
  obtain ⟨δ, hδ, hδsep⟩ := exists_branch_separation_radius (criticalValueSet_finite a hn) v
  refine ⟨min (ε ^ 2) δ, lt_min (sq_pos_of_pos hε) hδ, ?_⟩
  intro z hz0 hzR
  obtain ⟨q, rfl⟩ : ∃ q : ℂ, q ^ 2 = z := IsAlgClosed.exists_pow_nat_eq z (by decide)
  have hq0 : q ≠ 0 := by
    intro hq
    exact hz0 (by simp [hq])
  have hqε : ‖q‖ < ε := by
    have hh : ‖q‖ ^ 2 < ε ^ 2 := by
      simpa only [norm_pow] using lt_of_lt_of_le hzR (min_le_left _ _)
    nlinarith [norm_nonneg q]
  obtain ⟨hηc, havoid, hswap⟩ := hmono q hq0 hqε
  have hsmall : ∀ b ∈ criticalValueSet a, b ≠ v → ‖q ^ 2‖ < dist b v := by
    intro b hb hbv
    exact lt_of_lt_of_le (lt_of_lt_of_le hzR (min_le_right _ _)) (hδsep b hb hbv)
  refine ⟨hsmall, ?_⟩
  rw [conformalMeridianLoop_translation (criticalValueSet a) v (q ^ 2)
    hηc havoid hz0 hsmall] at hswap
  exact hswap

end PermutohedronCover
