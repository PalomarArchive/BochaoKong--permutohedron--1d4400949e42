import Mathlib

-- Keep the full import to match the independent Challenge's complex topology
-- instance in public path types, as required by Comparator's structural comparison.

noncomputable section
open unitInterval Complex
namespace PermutohedronCover

/-- The circle about the origin with initial point `y`, traversed once positively. -/
def positiveCircleLoop (y : ℂ) : Path y y where
  toFun t := y * Complex.exp ((2 * Real.pi * (t : ℝ)) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Complex.exp_two_pi_mul_I]

/-- Rotation through the specified real angle, starting at `z`. -/
def rotationPath (z : ℂ) (θ : ℝ) : Path z (z * Complex.exp (θ * Complex.I)) where
  toFun t := z * Complex.exp ((θ * (t : ℝ)) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

@[simp] theorem rotationPath_apply (z : ℂ) (θ : ℝ) (t : unitInterval) :
    rotationPath z θ t = z * Complex.exp ((θ * (t : ℝ)) * Complex.I) := rfl

@[simp] theorem rotationPath_norm (z : ℂ) (θ : ℝ) (t : unitInterval) :
    ‖rotationPath z θ t‖ = ‖z‖ := by
  simp only [rotationPath_apply, norm_mul]
  rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- A positively oriented, once-traversed circle with center `c` and initial displacement `z`. -/
def circleLoop (c z : ℂ) : Path (c + z) (c + z) where
  toFun t := c + z * Complex.exp ((2 * Real.pi * (t : ℝ)) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Complex.exp_two_pi_mul_I]

@[simp] theorem circleLoop_apply (c z : ℂ) (t : unitInterval) :
    circleLoop c z t = c + z * Complex.exp ((2 * Real.pi * (t : ℝ)) * Complex.I) := rfl

@[simp] theorem circleLoop_dist_center (c z : ℂ) (t : unitInterval) :
    dist (circleLoop c z t) c = ‖z‖ := by
  simp only [dist_eq_norm, circleLoop_apply, add_sub_cancel_left, norm_mul]
  rw [show (2 * (Real.pi : ℂ) * ((t : ℝ) : ℂ)) = ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.norm_exp_ofReal_mul_I, mul_one]

 theorem circleLoop_ne_center (c : ℂ) {z : ℂ} (hz : z ≠ 0) (t : unitInterval) :
    circleLoop c z t ≠ c := by
  simp [circleLoop, hz, Complex.exp_ne_zero]

/-- Rotation commutes with natural powers, multiplying the angle by `n`. -/
theorem rotationPath_pow (n : ℕ) (z : ℂ) (θ : ℝ) (t : unitInterval) :
    rotationPath z θ t ^ n = rotationPath (z ^ n) (n * θ) t := by
  simp only [rotationPath_apply, mul_pow, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- Inversion reverses the orientation of a rotation. -/
theorem rotationPath_inv (z : ℂ) (θ : ℝ) (t : unitInterval) :
    (rotationPath z θ t)⁻¹ = rotationPath z⁻¹ (-θ) t := by
  simp only [rotationPath_apply, mul_inv_rev, neg_mul, Complex.ofReal_neg,
    Complex.exp_neg]
  exact mul_comm _ _

/-- A small circle avoids a branch set if its radius is below every other branch distance. -/
theorem circleLoop_avoids {B : Set ℂ} (v : ℂ) {z : ℂ} (hz : z ≠ 0)
    (hsmall : ∀ b ∈ B, b ≠ v → ‖z‖ < dist b v) (t : unitInterval) :
    circleLoop v z t ∉ B := by
  intro hmem
  have hne := circleLoop_ne_center v hz t
  have hlt := hsmall (circleLoop v z t) hmem hne
  rw [circleLoop_dist_center] at hlt
  exact lt_irrefl _ hlt

/-- The same explicit small circle, as a path in the complement of the branch set. -/
def smallMeridianLoop (B : Set ℂ) (v z : ℂ) (hz : z ≠ 0)
    (hsmall : ∀ b ∈ B, b ≠ v → ‖z‖ < dist b v) :
    Path (⟨v + z, by simpa using circleLoop_avoids v hz hsmall 0⟩ : {w : ℂ // w ∉ B})
      ⟨v + z, by simpa using circleLoop_avoids v hz hsmall 0⟩ where
  toFun t := ⟨circleLoop v z t, circleLoop_avoids v hz hsmall t⟩
  continuous_toFun := (circleLoop v z).continuous.subtype_mk _
  source' := Subtype.ext (Path.source _)
  target' := Subtype.ext (Path.target _)

/-- A coordinate meridian: the image of an explicitly once-positive circle in an
analytic coordinate. Continuity and branch avoidance are stated on the entire circle. -/
def conformalMeridianLoop (B : Set ℂ) (η : ℂ → ℂ) (q : ℂ)
    (hη : ContinuousOn η (Metric.sphere 0 ‖q‖))
    (havoid : ∀ u ∈ Metric.sphere 0 ‖q‖, η u ∉ B) :
    Path (⟨η q, havoid q (by simp)⟩ : {w : ℂ // w ∉ B})
      ⟨η q, havoid q (by simp)⟩ where
  toFun t := ⟨η (circleLoop 0 q t), havoid _ (circleLoop_dist_center 0 q t)⟩
  continuous_toFun := (hη.comp_continuous (circleLoop 0 q).continuous
    (fun t ↦ circleLoop_dist_center 0 q t)).subtype_mk _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

/-- Translation coordinates give exactly the ordinary Euclidean small meridian. -/
theorem conformalMeridianLoop_translation (B : Set ℂ) (v q : ℂ)
    (hη : ContinuousOn (fun u : ℂ ↦ v + u) (Metric.sphere 0 ‖q‖))
    (havoid : ∀ u ∈ Metric.sphere 0 ‖q‖, v + u ∉ B)
    (hq : q ≠ 0) (hsmall : ∀ b ∈ B, b ≠ v → ‖q‖ < dist b v) :
    conformalMeridianLoop B (fun u ↦ v + u) q hη havoid =
      smallMeridianLoop B v q hq hsmall := by
  apply Path.ext
  funext t
  apply Subtype.ext
  simp [conformalMeridianLoop, smallMeridianLoop, circleLoop]

/-- The explicit lift of one positive circle under the map `w ↦ w ^ n`. -/
def powerCircleLift (n : ℕ) (z : ℂ) :
    Path z (z * Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I)) :=
  rotationPath z (2 * Real.pi / n)

 theorem powerCircleLift_pow (n : ℕ) (hn : n ≠ 0) (z : ℂ) (t : unitInterval) :
    powerCircleLift n z t ^ n = circleLoop 0 (z ^ n) t := by
  simp only [powerCircleLift, rotationPath_apply, circleLoop_apply, zero_add, mul_pow,
    ← Complex.exp_nat_mul]
  congr 2
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  push_cast
  field_simp

@[simp] theorem powerCircleLift_two_target (z : ℂ) :
    powerCircleLift 2 z 1 = -z := by
  simp [powerCircleLift, rotationPath, Complex.exp_pi_mul_I]

 theorem powerCircleLift_ne_zero (n : ℕ) {z : ℂ} (hz : z ≠ 0) (t : unitInterval) :
    powerCircleLift n z t ≠ 0 := by
  exact mul_ne_zero hz (Complex.exp_ne_zero _)

/-- Transport a based loop along a specified connecting path. Concatenation is read left to right. -/
def transportedLoop {X : Type*} [TopologicalSpace X] {x y : X}
    (connector : Path x y) (localLoop : Path y y) : Path x x :=
  (connector.trans localLoop).trans connector.symm


section Covering
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
variable {p : E → X} (cov : IsCoveringMap p) {x y : X}

/-- Fiber transport is an equivalence, with inverse induced by the reversed path. -/
def coverTransportEquiv (γ : Path.Homotopic.Quotient x y) :
    (p ⁻¹' {x}) ≃ (p ⁻¹' {y}) where
  toFun := cov.monodromy γ
  invFun := cov.monodromy γ.symm
  left_inv e := by
    rw [← cov.monodromy_trans_apply, Path.Homotopic.Quotient.trans_symm,
      cov.monodromy_refl]
    rfl
  right_inv e := by
    rw [← cov.monodromy_trans_apply, Path.Homotopic.Quotient.symm_trans,
      cov.monodromy_refl]
    rfl

/-- Monodromy of a transported loop is conjugated by actual path transport. -/
theorem monodromy_transportedLoop (connector : Path x y) (localLoop : Path y y) :
    cov.monodromyPerm x (.mk (transportedLoop connector localLoop)) =
      ((coverTransportEquiv cov (.mk connector)).trans
        (cov.monodromyPerm y (.mk localLoop))).trans
          (coverTransportEquiv cov (.mk connector)).symm := by
  ext e
  simp only [IsCoveringMap.coe_monodromyPerm, transportedLoop,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    IsCoveringMap.monodromy_trans_apply, Equiv.trans_apply]
  rfl

/-- Transport preserves the assertion that the actual root permutation is a transposition. -/
theorem monodromy_transportedLoop_isSwap [DecidableEq (p ⁻¹' {x})]
    [DecidableEq (p ⁻¹' {y})] (connector : Path x y) (localLoop : Path y y)
    (hswap : (cov.monodromyPerm y (.mk localLoop)).IsSwap) :
    (cov.monodromyPerm x (.mk (transportedLoop connector localLoop))).IsSwap := by
  obtain ⟨a, b, hab, hswap⟩ := hswap
  let e := coverTransportEquiv cov (.mk connector)
  refine ⟨e.symm a, e.symm b, e.symm.injective.ne hab, ?_⟩
  rw [monodromy_transportedLoop, hswap, Equiv.trans_swap_trans_symm]

end Covering

end PermutohedronCover
