import ClassicalComplexWPT.Main
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# Quadratic preparation at a simple polynomial critical point

This module adapts the existing classical complex WPT to the parameterized
polynomial used in the local ramification argument.
-/

open Filter
open scoped Topology

namespace PermutohedronCover

noncomputable section
set_option maxHeartbeats 1000000

/-- The centered family, with the critical value as the WPT parameter. -/
def centeredPolynomialFamily (F : Polynomial ℂ) (p v c : ℂ) :
    ClassicalComplexWPT.Ambient 1 → ℂ :=
  fun x ↦ F.eval (p + x.2) + c * (v + x.1 0)

theorem analyticAt_centeredPolynomialFamily (F : Polynomial ℂ) (p v c : ℂ) :
    AnalyticAt ℂ (centeredPolynomialFamily F p v c) 0 := by
  have hp : AnalyticAt ℂ (fun x : ClassicalComplexWPT.Ambient 1 ↦ p + x.2) 0 :=
    analyticAt_const.add analyticAt_snd
  have ht : AnalyticAt ℂ (fun x : ClassicalComplexWPT.Ambient 1 ↦ x.1 0) 0 :=
    AnalyticAt.comp
      (g := fun z : Fin 1 → ℂ ↦ z 0)
      (f := fun x : ClassicalComplexWPT.Ambient 1 ↦ x.1)
      ((ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℂ) →L[ℂ] ℂ).analyticAt 0)
      analyticAt_fst
  exact (hp.aeval_polynomial F).add (analyticAt_const.mul (analyticAt_const.add ht))

/-- A simple critical point gives distinguished-variable order exactly two. -/
theorem exactOrder_centeredPolynomialFamily (F : Polynomial ℂ) (p v c : ℂ)
    (hzero : F.eval p + c * v = 0)
    (hcrit : F.derivative.eval p = 0)
    (hsimple : F.derivative.derivative.eval p ≠ 0) :
    ClassicalComplexWPT.ExactOrderInLastVariable
      (centeredPolynomialFamily F p v c) 2 := by
  have hslice : ClassicalComplexWPT.lastSlice (centeredPolynomialFamily F p v c) =
      fun w ↦ c * v + F.eval (p + w) := by
    funext w
    simp [ClassicalComplexWPT.lastSlice, centeredPolynomialFamily, add_comm]
  have hderiv : deriv (fun z ↦ F.eval z) = fun z ↦ F.derivative.eval z :=
    funext (fun _ ↦ F.deriv)
  have hderiv₂ : deriv (fun z ↦ F.derivative.eval z) =
      fun z ↦ F.derivative.derivative.eval z := funext (fun _ ↦ F.derivative.deriv)
  constructor
  · intro k hk
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · simpa [hslice, add_comm] using hzero
    · rw [hslice, iteratedDeriv_const_add (by norm_num)]
      rw [iteratedDeriv_comp_const_add 1 (fun z ↦ F.eval z) p]
      simpa [iteratedDeriv_one, hderiv] using hcrit
  · rw [hslice, iteratedDeriv_const_add (by norm_num)]
    rw [iteratedDeriv_comp_const_add 2 (fun z ↦ F.eval z) p]
    simpa [iteratedDeriv_succ,
      iteratedDeriv_zero, hderiv, hderiv₂] using hsimple

/-- Quadratic Weierstrass preparation in the original `(z,y)` coordinates. -/
theorem exists_quadratic_preparation (F : Polynomial ℂ) (p v c : ℂ)
    (hzero : F.eval p + c * v = 0)
    (hcrit : F.derivative.eval p = 0)
    (hsimple : F.derivative.derivative.eval p ≠ 0) :
    ∃ (b₁ b₂ : ℂ → ℂ) (g : ℂ × ℂ → ℂ),
      AnalyticAt ℂ b₁ v ∧ AnalyticAt ℂ b₂ v ∧
      b₁ v = 0 ∧ b₂ v = 0 ∧ AnalyticAt ℂ g (p, v) ∧ g (p, v) ≠ 0 ∧
      (fun x : ℂ × ℂ ↦ F.eval x.1 + c * x.2) =ᶠ[𝓝 (p, v)]
        (fun x ↦ g x * ((x.1 - p) ^ 2 + b₁ x.2 * (x.1 - p) + b₂ x.2)) := by
  obtain ⟨a, u, hprep⟩ := ClassicalComplexWPT.exists_isWeierstrassPreparation
    (analyticAt_centeredPolynomialFamily F p v c)
    (exactOrder_centeredPolynomialFamily F p v c hzero hcrit hsimple)
  let shift : ℂ → ClassicalComplexWPT.Base 1 := fun y _ ↦ y - v
  let coord : ℂ × ℂ → ClassicalComplexWPT.Ambient 1 :=
    fun x ↦ (shift x.2, x.1 - p)
  have hshift : AnalyticAt ℂ shift v :=
    AnalyticAt.pi (fun _ ↦ analyticAt_id.sub analyticAt_const)
  have hcoord : AnalyticAt ℂ coord (p, v) := by
    exact (AnalyticAt.pi (fun _ ↦ analyticAt_snd.sub analyticAt_const)).prod
      (analyticAt_fst.sub analyticAt_const)
  have hs0 : shift v = 0 := by ext; simp [shift]
  have hc0 : coord (p, v) = 0 := by simp [coord, hs0]
  refine ⟨a 1 ∘ shift, a 0 ∘ shift, u ∘ coord, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hs0 ▸ hprep.1 1).comp hshift
  · exact (hs0 ▸ hprep.1 0).comp hshift
  · simpa [Function.comp_def, hs0] using hprep.2.1 1
  · simpa [Function.comp_def, hs0] using hprep.2.1 0
  · exact (hc0 ▸ hprep.2.2.1).comp hcoord
  · simpa [Function.comp_def, hc0] using hprep.2.2.2.1
  · have heq := hcoord.continuousAt.eventually (hc0 ▸ hprep.2.2.2.2)
    filter_upwards [heq] with x hx
    simpa [centeredPolynomialFamily, ClassicalComplexWPT.preparedPolynomial,
      coord, shift, Function.comp_def, Fin.sum_univ_two, add_assoc, add_comm,
      add_left_comm] using hx

/-- Differentiating the factorization on the critical-point axis proves that
the completed-square discriminant has a simple zero. -/
theorem discriminant_hasDerivAt_of_factorization
    {b₁ b₂ g : ℂ → ℂ} {c v : ℂ}
    (hb₁ : AnalyticAt ℂ b₁ v) (hb₂ : AnalyticAt ℂ b₂ v)
    (hg : AnalyticAt ℂ g v) (hb₁0 : b₁ v = 0) (hb₂0 : b₂ v = 0)
    (hg0 : g v ≠ 0)
    (hfac : (fun t : ℂ ↦ c * (t - v)) =ᶠ[𝓝 v] (fun t ↦ g t * b₂ t)) :
    HasDerivAt (fun t ↦ b₁ t ^ 2 / 4 - b₂ t) (-c / g v) v := by
  have h₁ := hb₁.differentiableAt.hasDerivAt
  have h₂ := hb₂.differentiableAt.hasDerivAt
  have hunit := hg.differentiableAt.hasDerivAt
  have hprod := (hunit.mul h₂).congr_of_eventuallyEq hfac
  have hlin : HasDerivAt (fun t : ℂ ↦ c * (t - v)) c v := by
    simpa using ((hasDerivAt_id v).sub_const v).const_mul c
  have hb₂deriv : deriv b₂ v = c / g v := by
    have heq := hprod.unique hlin
    simp only [hb₂0, mul_zero, zero_add] at heq
    apply (eq_div_iff hg0).2
    simpa [mul_comm] using heq
  have hdisc := ((h₁.pow 2).div_const 4).sub h₂
  convert hdisc using 1 <;> first | rfl | simp [hb₁0, hb₂deriv, neg_div]

/-- The analytic quadratic ramification model obtained from classical WPT.
The parameter discriminant vanishes simply, with the derivative and its sign
fixed by the original polynomial family. -/
theorem exists_quadratic_ramification_model (F : Polynomial ℂ) (p v c : ℂ)
    (hc : c ≠ 0)
    (hzero : F.eval p + c * v = 0)
    (hcrit : F.derivative.eval p = 0)
    (hsimple : F.derivative.derivative.eval p ≠ 0) :
    ∃ (b β : ℂ → ℂ) (g : ℂ × ℂ → ℂ) (s : Set (ℂ × ℂ)),
      AnalyticAt ℂ b v ∧ AnalyticAt ℂ β v ∧ AnalyticAt ℂ g (p, v) ∧
      b v = 0 ∧ β v = 0 ∧ g (p, v) ≠ 0 ∧
      HasDerivAt β (-c / g (p, v)) v ∧ deriv β v ≠ 0 ∧
      IsOpen s ∧ (p, v) ∈ s ∧ (∀ x ∈ s, g x ≠ 0) ∧
      ∀ x ∈ s, F.eval x.1 + c * x.2 =
        ((x.1 - p + b x.2 / 2) ^ 2 - β x.2) * g x := by
  obtain ⟨b₁, b₂, g, hb₁, hb₂, hb₁0, hb₂0, hg, hg0, hfactor⟩ :=
    exists_quadratic_preparation F p v c hzero hcrit hsimple
  let β : ℂ → ℂ := fun y ↦ b₁ y ^ 2 / 4 - b₂ y
  have hβ : AnalyticAt ℂ β v := (hb₁.pow 2).div_const.sub hb₂
  have hβ0 : β v = 0 := by simp [β, hb₁0, hb₂0]
  have haxis : AnalyticAt ℂ (fun y : ℂ ↦ (p, y)) v :=
    analyticAt_const.prod analyticAt_id
  have hgaxis : AnalyticAt ℂ (fun y ↦ g (p, y)) v := hg.comp haxis
  have haxisfactor : (fun y ↦ c * (y - v)) =ᶠ[𝓝 v]
      (fun y ↦ g (p, y) * b₂ y) := by
    have hf := haxis.continuousAt.eventually hfactor
    filter_upwards [hf] with y hy
    have hy' : F.eval p + c * y = g (p, y) * b₂ y := by simpa using hy
    calc
      c * (y - v) = F.eval p + c * y := by linear_combination -hzero
      _ = _ := hy'
  have hβderiv : HasDerivAt β (-c / g (p, v)) v :=
    discriminant_hasDerivAt_of_factorization hb₁ hb₂ hgaxis hb₁0 hb₂0 hg0 haxisfactor
  have hβne : deriv β v ≠ 0 := by
    rw [hβderiv.deriv]
    exact div_ne_zero (neg_ne_zero.mpr hc) hg0
  have hunit : ∀ᶠ x in 𝓝 (p, v), g x ≠ 0 := hg.continuousAt.eventually_ne hg0
  obtain ⟨s, hs, hsOpen, hspv⟩ := mem_nhds_iff.mp (hunit.and hfactor)
  refine ⟨b₁, β, g, s, hb₁, hβ, hg, hb₁0, hβ0, hg0, hβderiv, hβne,
    hsOpen, hspv, fun x hx ↦ (hs hx).1, ?_⟩
  intro x hx
  exact (hs hx).2.trans (by dsimp [β]; ring)

/-- Sign-specialized local preparation for the paper's family
`F(z) + (-1)^n y`. -/
theorem exists_signed_quadratic_ramification_model (F : Polynomial ℂ)
    (n : ℕ) (p v : ℂ)
    (hzero : F.eval p + (-1 : ℂ) ^ n * v = 0)
    (hcrit : F.derivative.eval p = 0)
    (hsimple : F.derivative.derivative.eval p ≠ 0) :
    ∃ (b β : ℂ → ℂ) (g : ℂ × ℂ → ℂ) (s : Set (ℂ × ℂ)),
      AnalyticAt ℂ b v ∧ AnalyticAt ℂ β v ∧ AnalyticAt ℂ g (p, v) ∧
      b v = 0 ∧ β v = 0 ∧ g (p, v) ≠ 0 ∧
      HasDerivAt β (-(-1 : ℂ) ^ n / g (p, v)) v ∧ deriv β v ≠ 0 ∧
      IsOpen s ∧ (p, v) ∈ s ∧ (∀ x ∈ s, g x ≠ 0) ∧
      ∀ x ∈ s, F.eval x.1 + (-1 : ℂ) ^ n * x.2 =
        ((x.1 - p + b x.2 / 2) ^ 2 - β x.2) * g x := by
  exact exists_quadratic_ramification_model F p v ((-1 : ℂ) ^ n)
    (pow_ne_zero _ (by norm_num)) hzero hcrit hsimple

/-- A noncritical root gives distinguished-variable order exactly one. -/
theorem exactOrder_one_centeredPolynomialFamily (F : Polynomial ℂ) (p v c : ℂ)
    (hzero : F.eval p + c * v = 0) (hregular : F.derivative.eval p ≠ 0) :
    ClassicalComplexWPT.ExactOrderInLastVariable
      (centeredPolynomialFamily F p v c) 1 := by
  have hslice : ClassicalComplexWPT.lastSlice (centeredPolynomialFamily F p v c) =
      fun w ↦ c * v + F.eval (p + w) := by
    funext w
    simp [ClassicalComplexWPT.lastSlice, centeredPolynomialFamily, add_comm]
  constructor
  · intro k hk
    have : k = 0 := by omega
    subst k
    simpa [hslice, add_comm] using hzero
  · rw [hslice, iteratedDeriv_const_add (by norm_num),
      iteratedDeriv_comp_const_add 1 (fun z ↦ F.eval z) p]
    simpa [iteratedDeriv_one, F.deriv] using hregular

/-- Degree-one WPT supplies the unique nearby analytic root branch. The
equivalence on an actual open neighborhood will exclude movement of any
other simple root around a sufficiently small critical-value meridian. -/
theorem exists_simple_root_branch (F : Polynomial ℂ) (p v c : ℂ)
    (hzero : F.eval p + c * v = 0) (hregular : F.derivative.eval p ≠ 0) :
    ∃ (r : ℂ → ℂ) (s : Set (ℂ × ℂ)),
      AnalyticAt ℂ r v ∧ r v = p ∧ IsOpen s ∧ (p, v) ∈ s ∧
      (∀ᶠ y in 𝓝 v, F.eval (r y) + c * y = 0) ∧
      ∀ x ∈ s, F.eval x.1 + c * x.2 = 0 ↔ x.1 = r x.2 := by
  obtain ⟨a, u, hprep⟩ := ClassicalComplexWPT.exists_isWeierstrassPreparation
    (analyticAt_centeredPolynomialFamily F p v c)
    (exactOrder_one_centeredPolynomialFamily F p v c hzero hregular)
  let shift : ℂ → ClassicalComplexWPT.Base 1 := fun y _ ↦ y - v
  let coord : ℂ × ℂ → ClassicalComplexWPT.Ambient 1 :=
    fun x ↦ (shift x.2, x.1 - p)
  have hshift : AnalyticAt ℂ shift v :=
    AnalyticAt.pi (fun _ ↦ analyticAt_id.sub analyticAt_const)
  have hcoord : AnalyticAt ℂ coord (p, v) := by
    exact (AnalyticAt.pi (fun _ ↦ analyticAt_snd.sub analyticAt_const)).prod
      (analyticAt_fst.sub analyticAt_const)
  have hs0 : shift v = 0 := by ext; simp [shift]
  have hc0 : coord (p, v) = 0 := by simp [coord, hs0]
  let r : ℂ → ℂ := fun y ↦ p - a 0 (shift y)
  have hr : AnalyticAt ℂ r v := analyticAt_const.sub ((hs0 ▸ hprep.1 0).comp hshift)
  have hrv : r v = p := by simp [r, hs0, hprep.2.1 0]
  have hu : AnalyticAt ℂ (u ∘ coord) (p, v) := (hc0 ▸ hprep.2.2.1).comp hcoord
  have hu0 : u (coord (p, v)) ≠ 0 := by simpa [hc0] using hprep.2.2.2.1
  have heq : (fun x : ℂ × ℂ ↦ F.eval x.1 + c * x.2) =ᶠ[𝓝 (p, v)]
      (fun x ↦ u (coord x) * (x.1 - r x.2)) := by
    have hf := hcoord.continuousAt.eventually (hc0 ▸ hprep.2.2.2.2)
    filter_upwards [hf] with x hx
    simpa [centeredPolynomialFamily, ClassicalComplexWPT.preparedPolynomial,
      coord, shift, r, Fin.sum_univ_one, sub_eq_add_neg,
      add_assoc, add_comm, add_left_comm] using hx
  have hunit : ∀ᶠ x in 𝓝 (p, v), u (coord x) ≠ 0 := hu.continuousAt.eventually_ne hu0
  obtain ⟨s, hs, hsOpen, hspv⟩ := mem_nhds_iff.mp (hunit.and heq)
  refine ⟨r, s, hr, hrv, hsOpen, hspv, ?_, ?_⟩
  · have hbranch : ContinuousAt (fun y ↦ (r y, y)) v :=
      hr.continuousAt.prodMk continuousAt_id
    have hbranchv : (r v, v) = (p, v) := by rw [hrv]
    have hf := hbranch.eventually (hbranchv ▸ heq)
    filter_upwards [hf] with y hy
    simpa using hy
  · intro x hx
    have hfx : F.eval x.1 + c * x.2 = u (coord x) * (x.1 - r x.2) := (hs hx).2
    rw [hfx]
    simp [(hs hx).1, sub_eq_zero]

/-- A nonzero derivative gives a genuine analytic coordinate inverse, with
both inverse identities valid on neighborhoods. -/
theorem exists_analytic_local_inverse {f : ℂ → ℂ} {v : ℂ}
    (hf : AnalyticAt ℂ f v) (hd : deriv f v ≠ 0) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q (f v) ∧ q (f v) = v ∧
      (∀ᶠ y in 𝓝 (f v), f (q y) = y) ∧
      (∀ᶠ x in 𝓝 v, q (f x) = x) := by
  refine ⟨hf.hasStrictDerivAt.localInverse f _ v hd,
    hf.analyticAt_localInverse hd, ?_,
    hf.hasStrictDerivAt.eventually_right_inverse hd,
    hf.hasStrictDerivAt.eventually_left_inverse hd⟩
  exact HasStrictFDerivAt.localInverse_apply_image ..

end

end PermutohedronCover
