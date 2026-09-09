import PermutohedronCover.LocalMonodromy
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Quadratic ramification over Euclidean parameter circles

A simple analytic discriminant is the parameter displacement times the square
of an analytic unit. This keeps the parameter circle Euclidean and places the
unit factor in the two root branches.
-/

open Filter Set
open scoped Topology

namespace PermutohedronCover
noncomputable section

/-- A nonzero analytic scalar function has a local analytic square root. -/
theorem exists_analytic_unit_square_root {g : ℂ → ℂ} {v : ℂ}
    (hg : AnalyticAt ℂ g v) (hgv : g v ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u v ∧ u v ≠ 0 ∧
      ∀ᶠ y in 𝓝 v, u y ^ 2 = g y := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (g v) (by norm_num : 0 < 2)
  have hc0 : c ≠ 0 := by
    intro h
    apply hgv
    simpa [h] using hc.symm
  let u : ℂ → ℂ := fun y ↦ c * Complex.exp (Complex.log (g y / g v) / 2)
  have hnorm : AnalyticAt ℂ (fun y ↦ g y / g v) v := hg.div_const
  have hlog : AnalyticAt ℂ (fun y ↦ Complex.log (g y / g v)) v :=
    hnorm.clog (by rw [div_self hgv]; exact Complex.one_mem_slitPlane)
  have hu : AnalyticAt ℂ u v := analyticAt_const.mul hlog.div_const.cexp
  have huv : u v = c := by simp [u, hgv]
  refine ⟨u, hu, huv ▸ hc0, ?_⟩
  filter_upwards [hg.continuousAt.eventually_ne hgv] with y hy
  dsimp [u]
  rw [mul_pow, hc, ← Complex.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0),
    Complex.exp_log (div_ne_zero hy hgv)]
  field_simp

/-- A simple zero factors as parameter displacement times an analytic unit
square, on an actual open neighborhood. -/
theorem exists_simple_zero_unit_square {β : ℂ → ℂ} {v : ℂ}
    (hβ : AnalyticAt ℂ β v) (hβv : β v = 0) (hderiv : deriv β v ≠ 0) :
    ∃ (u : ℂ → ℂ) (U : Set ℂ),
      IsOpen U ∧ v ∈ U ∧ AnalyticOnNhd ℂ u U ∧ u v ≠ 0 ∧
      (∀ y ∈ U, u y ≠ 0) ∧ ∀ y ∈ U, β y = (y - v) * u y ^ 2 := by
  have horder : analyticOrderAt β v = (1 : ℕ) :=
    hβ.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hβv hderiv
  obtain ⟨g, hg, hgv, hβg⟩ := hβ.analyticOrderAt_eq_natCast.mp horder
  obtain ⟨u, hu, huv, hu2⟩ := exists_analytic_unit_square_root hg hgv
  have hfactor : ∀ᶠ y in 𝓝 v, β y = (y - v) * u y ^ 2 := by
    filter_upwards [hβg, hu2] with y hy hyu
    simpa [hyu, smul_eq_mul] using hy
  obtain ⟨U, hU, hUOpen, hvU⟩ := mem_nhds_iff.mp
    (hu.eventually_analyticAt.and ((hu.continuousAt.eventually_ne huv).and hfactor))
  exact ⟨u, U, hUOpen, hvU, fun y hy ↦ (hU hy).1, huv,
    fun y hy ↦ (hU hy).2.1, fun y hy ↦ (hU hy).2.2⟩

/-- A simple polynomial critical point has two square-root branches over the
unchanged Euclidean parameter coordinate `y = v + q²`. Every root in one
fixed neighborhood is one of these branches. -/
theorem exists_euclidean_square_chart (F : Polynomial ℂ) (p v c : ℂ)
    (hc : c ≠ 0) (hzero : F.eval p + c * v = 0)
    (hcrit : F.derivative.eval p = 0)
    (hsimple : F.derivative.derivative.eval p ≠ 0) :
    ∃ (ψ : ℂ → ℂ) (A T : Set ℂ),
      AnalyticAt ℂ ψ 0 ∧ ψ 0 = p ∧ IsOpen A ∧ p ∈ A ∧ IsOpen T ∧ 0 ∈ T ∧
      ∀ q ∈ T, ψ q ∈ A ∧ ψ (-q) ∈ A ∧
        (q ≠ 0 → ψ q ≠ ψ (-q)) ∧
        (∀ z ∈ A, F.eval z + c * (v + q ^ 2) = 0 ↔ z = ψ q ∨ z = ψ (-q)) := by
  obtain ⟨b, β, g, s, hb, hβ, hg, hb0, hβ0, hg0, hβderiv, hβne,
    hsOpen, hspv, hgunit, hfac⟩ :=
    exists_quadratic_ramification_model F p v c hc hzero hcrit hsimple
  obtain ⟨u, U, hUOpen, hvU, hu, huv, huunit, hβunit⟩ :=
    exists_simple_zero_unit_square hβ hβ0 hβne
  let ψ : ℂ → ℂ := fun q ↦ p - b (v + q ^ 2) / 2 + u (v + q ^ 2) * q
  have hparameter : AnalyticAt ℂ (fun q : ℂ ↦ v + q ^ 2) 0 :=
    analyticAt_const.add (analyticAt_id.pow 2)
  have hbparameter : AnalyticAt ℂ (fun q : ℂ ↦ b (v + q ^ 2)) 0 :=
    hb.comp_of_eq hparameter (by simp)
  have huparameter : AnalyticAt ℂ (fun q : ℂ ↦ u (v + q ^ 2)) 0 :=
    (hu v hvU).comp_of_eq hparameter (by simp)
  have hψ : AnalyticAt ℂ ψ 0 :=
    (analyticAt_const.sub hbparameter.div_const).add (huparameter.mul analyticAt_id)
  have hψ0 : ψ 0 = p := by simp [ψ, hb0]
  obtain ⟨A, hA, V, hV, hAV⟩ := mem_nhds_prod_iff.mp (hsOpen.mem_nhds hspv)
  obtain ⟨A', hA'A, hA'open, hpA'⟩ := mem_nhds_iff.mp hA
  obtain ⟨V', hV'V, hV'open, hvV'⟩ := mem_nhds_iff.mp hV
  have hpair : ∀ z ∈ A', ∀ y ∈ V', (z, y) ∈ s := by
    intro z hz y hy
    exact hAV ⟨hA'A hz, hV'V hy⟩
  have hψin : ∀ᶠ q in 𝓝 0, ψ q ∈ A' :=
    hψ.continuousAt.eventually (hψ0 ▸ hA'open.mem_nhds hpA')
  have hψnegin : ∀ᶠ q : ℂ in 𝓝 0, ψ (-q) ∈ A' := by
    have hcont : ContinuousAt (fun q : ℂ ↦ ψ (-q)) 0 :=
      hψ.continuousAt.comp_of_eq continuous_neg.continuousAt (by simp)
    apply hcont.eventually
    simpa [hψ0] using hA'open.mem_nhds hpA'
  have hparameterV : ∀ᶠ q in 𝓝 0, v + q ^ 2 ∈ V' :=
    hparameter.continuousAt.eventually (by simpa using hV'open.mem_nhds hvV')
  have hparameterU : ∀ᶠ q in 𝓝 0, v + q ^ 2 ∈ U :=
    hparameter.continuousAt.eventually (by simpa using hUOpen.mem_nhds hvU)
  obtain ⟨T, hT, hTopen, h0T⟩ := mem_nhds_iff.mp
    (hψin.and (hψnegin.and (hparameterV.and hparameterU)))
  refine ⟨ψ, A', T, hψ, hψ0, hA'open, hpA', hTopen, h0T, ?_⟩
  intro q hq
  obtain ⟨hqp, hqm, hqyV, hqyU⟩ := hT hq
  refine ⟨hqp, hqm, ?_, ?_⟩
  · intro hq0 heq
    have huq : u (v + q ^ 2) ≠ 0 := huunit _ hqyU
    have heq0 : u (v + q ^ 2) * q = 0 := by
      dsimp [ψ] at heq
      rw [neg_sq] at heq
      linear_combination (1 / 2 : ℂ) * heq
    exact hq0 ((mul_eq_zero.mp heq0).resolve_left huq)
  · intro z hz
    have hzpair := hpair z hz (v + q ^ 2) hqyV
    have hβeq : β (v + q ^ 2) = (u (v + q ^ 2) * q) ^ 2 := by
      rw [hβunit _ hqyU]
      ring
    have heq := hfac (z, v + q ^ 2) hzpair
    rw [hβeq] at heq
    simpa [ψ, neg_sq, sub_eq_add_neg] using
      quadratic_unit_root_iff F p c (v + q ^ 2) z (b (v + q ^ 2))
        (u (v + q ^ 2) * q) (g (z, v + q ^ 2)) (hgunit _ hzpair) heq

end
end PermutohedronCover
