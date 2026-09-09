import PermutohedronCover.RootCover
import PermutohedronCover.CriticalValues
import PermutohedronCover.Meridians
import PermutohedronCover.PowerCycle

/-!
# Monodromy at infinity (Claim 5)

The reciprocal polynomial extends across zero, admits an analytic root unit, and gives a
locally invertible coordinate. Uniform root escape and a complete fiber equivalence allow
explicit power-map lifts to compute the actual polynomial-root monodromy. A positive parameter
circle becomes a negative circle after inversion, yielding the inverse primitive `n`-cycle.
-/
namespace PermutohedronCover

noncomputable section
open scoped BigOperators Topology
open Filter

/-- The polynomial `s^n F(1/s)`, extended across `s = 0` by its polynomial formula. -/
def infinityDenominator {n : ℕ} (a : Point n) : Polynomial ℂ :=
  (∏ i, (1 - Polynomial.C (a i : ℂ) * Polynomial.X)) -
    Polynomial.C ((generatingPolynomial a).eval 0) * Polynomial.X ^ n

@[simp] theorem infinityDenominator_eval_zero {n : ℕ} (a : Point n) (hn : 0 < n) :
    (infinityDenominator a).eval 0 = 1 := by
  simp [infinityDenominator, hn.ne', Polynomial.eval_prod]

/-- Away from zero the extended denominator agrees with reciprocal substitution. -/
theorem infinityDenominator_eval {n : ℕ} (a : Point n) {s : ℂ} (hs : s ≠ 0) :
    (infinityDenominator a).eval s = s ^ n * (familyPolynomial a).eval s⁻¹ := by
  have hprod : (∏ i : Fin n, (1 - (a i : ℂ) * s)) =
      s ^ n * ∏ i : Fin n, (s⁻¹ - (a i : ℂ)) := by
    calc
      _ = ∏ i : Fin n, s * (s⁻¹ - (a i : ℂ)) := by
        apply Finset.prod_congr rfl
        intro i _
        field_simp
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  simp only [infinityDenominator, Polynomial.eval_sub, Polynomial.eval_prod,
    Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow, familyPolynomial, generatingPolynomial] at *
  rw [hprod]
  ring

/-- The analytic unit in the reciprocal-coordinate power map. -/
def infinityEpsilon {n : ℕ} (a : Point n) (s : ℂ) : ℂ :=
  (-1 : ℂ) ^ (n - 1) / (infinityDenominator a).eval s

@[simp] theorem infinityEpsilon_zero {n : ℕ} (a : Point n) (hn : 0 < n) :
    infinityEpsilon a 0 = (-1 : ℂ) ^ (n - 1) := by
  simp [infinityEpsilon, infinityDenominator_eval_zero a hn]

theorem infinityDenominator_analyticAt {n : ℕ} (a : Point n) :
    AnalyticAt ℂ (fun s => (infinityDenominator a).eval s) 0 := by
  exact (AnalyticOnNhd.eval_polynomial (infinityDenominator a)) 0 (Set.mem_univ _)

theorem infinityEpsilon_analyticAt {n : ℕ} (a : Point n) (hn : 0 < n) :
    AnalyticAt ℂ (infinityEpsilon a) 0 := by
  exact analyticAt_const.div (infinityDenominator_analyticAt a)
    (by simp [infinityDenominator_eval_zero a hn])

/-- Every root escapes every fixed disk as the parameter tends to infinity.
The bound is uniform over all roots, including their multiplicities. -/
theorem fiber_roots_escape {n : ℕ} (a : Point n) (R : ℝ) :
    ∃ M : ℝ, ∀ y z : ℂ, M < ‖y‖ → (fiberPolynomial a y).eval z = 0 → R < ‖z‖ := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image
    (show ContinuousOn (fun z : ℂ => ‖(familyPolynomial a).eval z‖)
      (Metric.closedBall 0 R) by fun_prop)
  refine ⟨M, fun y z hy hz => lt_of_not_ge fun hR => ?_⟩
  have hzM := hM (Set.mem_image_of_mem _
    (show z ∈ Metric.closedBall (0 : ℂ) R from by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR))
  have hnorm : ‖(familyPolynomial a).eval z‖ = ‖y‖ := by
    have heq : (familyPolynomial a).eval z = -((-1 : ℂ) ^ n * y) := by
      simpa [fiberPolynomial, eq_neg_iff_add_eq_zero] using hz
    rw [heq, norm_neg, norm_mul, norm_pow]
    simp
  rw [hnorm] at hzM
  exact (not_lt_of_ge hzM) hy

/-- An explicit local analytic root; the logarithm is taken only near `D(0)=1`. -/
def infinityUnitRoot {n : ℕ} (a : Point n) (c : ℂ) (s : ℂ) : ℂ :=
  c * Complex.exp (-Complex.log ((infinityDenominator a).eval s) / n)

@[simp] theorem infinityUnitRoot_zero {n : ℕ} (a : Point n) (c : ℂ) (hn : 0 < n) :
    infinityUnitRoot a c 0 = c := by
  simp [infinityUnitRoot, infinityDenominator_eval_zero a hn]

theorem infinityUnitRoot_analyticAt {n : ℕ} (a : Point n) (c : ℂ) (hn : 0 < n) :
    AnalyticAt ℂ (infinityUnitRoot a c) 0 := by
  apply analyticAt_const.mul
  apply AnalyticAt.cexp
  apply AnalyticAt.div_const
  apply AnalyticAt.neg
  exact (infinityDenominator_analyticAt a).clog (by
    rw [infinityDenominator_eval_zero a hn]
    exact Complex.one_mem_slitPlane)

theorem infinityUnitRoot_pow {n : ℕ} (a : Point n) {c s : ℂ} (hn : 0 < n)
    (hc : c ^ n = (-1 : ℂ) ^ (n - 1))
    (hs : (infinityDenominator a).eval s ≠ 0) :
    infinityUnitRoot a c s ^ n = infinityEpsilon a s := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [infinityUnitRoot, mul_pow, hc, ← Complex.exp_nat_mul]
  rw [mul_div_cancel₀ _ hnC, Complex.exp_neg, Complex.exp_log hs]
  rfl

/-- A choice of the constant root suffices; its nonvanishing follows from its defining power. -/
theorem exists_infinityUnitRoot {n : ℕ} (a : Point n) (hn : 0 < n) :
    ∃ ζ : ℂ → ℂ, AnalyticAt ℂ ζ 0 ∧ ζ 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 0, ζ s ^ n = infinityEpsilon a s := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((-1 : ℂ) ^ (n - 1)) hn
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at hc
    exact (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) hc.symm
  refine ⟨infinityUnitRoot a c, infinityUnitRoot_analyticAt a c hn, ?_, ?_⟩
  · simpa only [infinityUnitRoot_zero a c hn] using hc0
  filter_upwards [(infinityDenominator_analyticAt a).continuousAt.eventually_ne
    (show (infinityDenominator a).eval 0 ≠ 0 by
      rw [infinityDenominator_eval_zero a hn]; exact one_ne_zero)] with s hs
  exact infinityUnitRoot_pow a hn hc hs

/-- Multiplying an analytic nonvanishing unit by the coordinate gives a local coordinate. -/
theorem analytic_coordinate_of_unit {ζ : ℂ → ℂ}
    (hζ : AnalyticAt ℂ ζ 0) (hζ0 : ζ 0 ≠ 0) :
    ∃ η : OpenPartialHomeomorph ℂ ℂ, 0 ∈ η.source ∧
      (∀ s : ℂ, η s = s * ζ s) ∧ η 0 = 0 := by
  have hd : HasStrictDerivAt (fun s : ℂ => s * ζ s) (ζ 0) 0 := by
    convert (hasStrictDerivAt_id (0 : ℂ)).mul hζ.hasStrictDerivAt using 1 <;> first | rfl | simp
  let η := (hd.hasStrictFDerivAt_equiv hζ0).toOpenPartialHomeomorph (fun s => s * ζ s)
  exact ⟨η, (hd.hasStrictFDerivAt_equiv hζ0).mem_toOpenPartialHomeomorph_source,
    fun _ => rfl, by simp [η]⟩

/-- The local degree-`n` normal form at infinity has a genuine invertible coordinate. -/
theorem exists_infinityCoordinate {n : ℕ} (a : Point n) (hn : 0 < n) :
    ∃ η : OpenPartialHomeomorph ℂ ℂ, 0 ∈ η.source ∧ η 0 = 0 ∧
      ∀ᶠ s in 𝓝 0, η s ^ n = s ^ n * infinityEpsilon a s := by
  obtain ⟨ζ, hζ, hζ0, hp⟩ := exists_infinityUnitRoot a hn
  obtain ⟨η, hs, he, h0⟩ := analytic_coordinate_of_unit hζ hζ0
  refine ⟨η, hs, h0, ?_⟩
  filter_upwards [hp] with s hp
  rw [he, mul_pow, hp]

/-- The sign at infinity is the negative of the coefficient of the parameter. -/
theorem infinity_sign {n : ℕ} (hn : 0 < n) :
    (-1 : ℂ) ^ n = -((-1 : ℂ) ^ (n - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [pow_succ]

/-- The reciprocal power-map equation is exactly the original polynomial equation. -/
theorem infinity_root_equation_iff {n : ℕ} (a : Point n) (hn : 0 < n)
    {s y : ℂ} (hs : s ≠ 0) (hy : y ≠ 0)
    (hD : (infinityDenominator a).eval s ≠ 0) :
    (fiberPolynomial a y).eval s⁻¹ = 0 ↔
      s ^ n * infinityEpsilon a s = y⁻¹ := by
  have heq := infinityDenominator_eval a hs
  simp only [fiberPolynomial, Polynomial.eval_add, Polynomial.eval_C]
  rw [infinity_sign hn]
  unfold infinityEpsilon
  field_simp
  simp only [one_div] at *
  constructor
  · intro h
    linear_combination -(s ^ n) * h - heq
  · intro h
    have hx : s ^ n * ((familyPolynomial a).eval s⁻¹ +
        -((-1) ^ (n - 1) * y)) = 0 := by
      linear_combination -heq - h
    exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ hs)

/-- An open disk on which the infinity coordinate is valid, with no zero denominators. -/
theorem exists_infinityChart {n : ℕ} (a : Point n) (hn : 0 < n) :
    ∃ η : OpenPartialHomeomorph ℂ ℂ, ∃ r : ℝ, 0 < r ∧ η 0 = 0 ∧
      Metric.ball 0 r ⊆ η.source ∧
      ∀ s ∈ Metric.ball 0 r, (infinityDenominator a).eval s ≠ 0 ∧
        η s ^ n = s ^ n * infinityEpsilon a s := by
  obtain ⟨η, hsource, h0, hp⟩ := exists_infinityCoordinate a hn
  have hnz : ∀ᶠ s in 𝓝 0, (infinityDenominator a).eval s ≠ 0 :=
    (infinityDenominator_analyticAt a).continuousAt.eventually_ne (by
      rw [infinityDenominator_eval_zero a hn]; exact one_ne_zero)
  have hsource' : ∀ᶠ s in 𝓝 0, s ∈ η.source := η.open_source.mem_nhds hsource
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (hsource'.and (hnz.and hp))
  exact ⟨η, r, hr, h0, fun s hs => (hball hs).1,
    fun s hs => (hball hs).2⟩

/-- Uniformly for every root in every sufficiently distant fiber, reciprocal substitution
lands in any prescribed neighborhood of zero. -/
theorem inverse_fiber_roots_small {n : ℕ} (a : Point n) {r : ℝ} (hr : 0 < r) :
    ∃ M : ℝ, 0 < M ∧ ∀ y z : ℂ, M < ‖y‖ → (fiberPolynomial a y).eval z = 0 →
      z ≠ 0 ∧ z⁻¹ ∈ Metric.ball (0 : ℂ) r := by
  obtain ⟨M, hM⟩ := fiber_roots_escape a r⁻¹
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro y z hy hz
  have hnorm : r⁻¹ < ‖z‖ := hM y z (lt_of_le_of_lt (le_max_left _ _) hy) hz
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hnorm
    exact (not_lt_of_ge (inv_nonneg.mpr hr.le)) hnorm
  refine ⟨hz0, ?_⟩
  simpa only [Metric.mem_ball, dist_zero_right, norm_inv, inv_inv] using
    (inv_lt_inv₀ (norm_pos_iff.mpr hz0) (inv_pos.mpr hr)).mpr hnorm

/-- Small reciprocal parameters have all their `n`th roots in a prescribed disk. -/
theorem reciprocal_power_roots_small (n : ℕ) {r : ℝ} (hr : 0 < r)
    {y w : ℂ} (hy : (r ^ n)⁻¹ < ‖y‖) (hw : w ^ n = y⁻¹) :
    w ∈ Metric.ball (0 : ℂ) r := by
  have hynorm : 0 < ‖y‖ := lt_trans (inv_pos.mpr (pow_pos hr _)) hy
  have hp : ‖w‖ ^ n < r ^ n := by
    rw [← norm_pow, hw, norm_inv]
    have hi := (inv_lt_inv₀ hynorm (inv_pos.mpr (pow_pos hr n))).mpr hy
    simpa only [inv_inv] using hi
  simpa only [Metric.mem_ball, dist_zero_right] using lt_of_pow_lt_pow_left₀ n hr.le hp

/-- Verified local-coordinate data used to compare genuine polynomial lifts with power-map
lifts. Every field is constructed below; this record contains no monodromy assumption. -/
structure InfinityChart {n : ℕ} (a : Point n) where
  coordinate : OpenPartialHomeomorph ℂ ℂ
  radius : ℝ
  radius_pos : 0 < radius
  zero_mem_source : 0 ∈ coordinate.source
  map_zero : coordinate 0 = 0
  root_equation : ∀ {s y : ℂ}, s ∈ coordinate.source → s ≠ 0 → y ≠ 0 →
    ((fiberPolynomial a y).eval s⁻¹ = 0 ↔ coordinate s ^ n = y⁻¹)
  large_roots : ∀ {y z : ℂ}, radius < ‖y‖ → (fiberPolynomial a y).eval z = 0 →
    z ≠ 0 ∧ z⁻¹ ∈ coordinate.source
  large_power_roots : ∀ {y w : ℂ}, radius < ‖y‖ → w ^ n = y⁻¹ →
    w ∈ coordinate.target

/-- The infinity chart covers *all* roots of every sufficiently large fiber. -/
theorem exists_infinityChartData {n : ℕ} (a : Point n) (hn : 0 < n) :
    Nonempty (InfinityChart a) := by
  obtain ⟨η, r, hr, hη0, hsource, hη⟩ := exists_infinityChart a hn
  let e := η.restrOpen (Metric.ball 0 r) Metric.isOpen_ball
  have he0 : (0 : ℂ) ∈ e.source := ⟨hsource (Metric.mem_ball_self hr), Metric.mem_ball_self hr⟩
  have hetarget : (0 : ℂ) ∈ e.target := by
    simpa only [e, OpenPartialHomeomorph.coe_restrOpen, hη0] using e.map_source he0
  obtain ⟨d, hd, htarget⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds hetarget)
  obtain ⟨M, hM, hroots⟩ := inverse_fiber_roots_small a hr
  refine ⟨{
    coordinate := e
    radius := max M ((d ^ n)⁻¹)
    radius_pos := lt_of_lt_of_le hM (le_max_left _ _)
    zero_mem_source := he0
    map_zero := hη0
    root_equation := ?_
    large_roots := ?_
    large_power_roots := ?_
  }⟩
  · intro s y hs hs0 hy0
    rw [infinity_root_equation_iff a hn hs0 hy0 (hη s hs.2).1]
    change s ^ n * infinityEpsilon a s = y⁻¹ ↔ η s ^ n = y⁻¹
    rw [(hη s hs.2).2]
  · intro y z hy hz
    obtain ⟨hz0, hzball⟩ := hroots y z (lt_of_le_of_lt (le_max_left _ _) hy) hz
    exact ⟨hz0, hsource hzball, hzball⟩
  · intro y w hy hw
    exact htarget (reciprocal_power_roots_small n hd
      (lt_of_le_of_lt (le_max_right _ _) hy) hw)

namespace InfinityChart

variable {n : ℕ} {a : Point n} (C : InfinityChart a)

lemma parameter_ne_zero {y : ℂ} (hy : C.radius < ‖y‖) : y ≠ 0 :=
  norm_pos_iff.mp (lt_trans C.radius_pos hy)

lemma inverse_coordinate_ne_zero {w : ℂ} (hw : w ∈ C.coordinate.target)
    (hw0 : w ≠ 0) : C.coordinate.symm w ≠ 0 := by
  intro h
  have hh := C.coordinate.right_inv hw
  rw [h, C.map_zero] at hh
  exact hw0 hh.symm

lemma power_root_ne_zero (hn : 0 < n) {y w : ℂ} (hy : C.radius < ‖y‖)
    (hw : w ^ n = y⁻¹) : w ≠ 0 := by
  intro h
  rw [h, zero_pow hn.ne'] at hw
  exact (inv_ne_zero (C.parameter_ne_zero hy)) hw.symm

/-- The analytic coordinate identifies the entire polynomial fiber with the entire power fiber. -/
def rootEquiv (hn : 0 < n) {y : ℂ} (hy : C.radius < ‖y‖) :
    {z : ℂ // (fiberPolynomial a y).eval z = 0} ≃ {w : ℂ // w ^ n = y⁻¹} where
  toFun z := ⟨C.coordinate z.1⁻¹, by
    obtain ⟨hz0, hzsource⟩ := C.large_roots hy z.2
    apply (C.root_equation hzsource (inv_ne_zero hz0) (C.parameter_ne_zero hy)).mp
    simpa only [inv_inv] using z.2⟩
  invFun w := ⟨(C.coordinate.symm w.1)⁻¹, by
    have hwtarget := C.large_power_roots hy w.2
    apply (C.root_equation (C.coordinate.map_target hwtarget)
      (C.inverse_coordinate_ne_zero hwtarget (C.power_root_ne_zero hn hy w.2))
      (C.parameter_ne_zero hy)).mpr
    simpa only [C.coordinate.right_inv hwtarget] using w.2⟩
  left_inv z := by
    apply Subtype.ext
    dsimp only
    rw [C.coordinate.left_inv (C.large_roots hy z.2).2, inv_inv]
  right_inv w := by
    apply Subtype.ext
    dsimp only
    rw [inv_inv, C.coordinate.right_inv (C.large_power_roots hy w.2)]

@[simp] theorem rootEquiv_apply (hn : 0 < n) {y : ℂ} (hy : C.radius < ‖y‖)
    (z : {z : ℂ // (fiberPolynomial a y).eval z = 0}) :
    (C.rootEquiv hn hy z).1 = C.coordinate z.1⁻¹ := rfl

end InfinityChart

/-- A positively oriented once-traversed circle in the actual regular parameter space. -/
def regularCircleLoop {n : ℕ} (a : Point n) (y : RegularParameter a)
    (havoid : ∀ t : unitInterval, circleLoop 0 y.1 t ∉ criticalValueSet a) : Path y y where
  toFun t := ⟨circleLoop 0 y.1 t, havoid t⟩
  continuous_toFun := (circleLoop 0 y.1).continuous.subtype_mk _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

@[simp] theorem regularCircleLoop_apply {n : ℕ} (a : Point n) (y : RegularParameter a)
    (havoid : ∀ t : unitInterval, circleLoop 0 y.1 t ∉ criticalValueSet a) (t : unitInterval) :
    (regularCircleLoop a y havoid t).1 = circleLoop 0 y.1 t := rfl

/-- Reciprocal coordinates reverse the orientation of a single circle. -/
theorem negative_rotation_pow {n : ℕ} (hn : 0 < n) {y w : ℂ}
    (hw : w ^ n = y⁻¹) (t : unitInterval) :
    rotationPath w (-2 * Real.pi / n) t ^ n = (circleLoop 0 y t)⁻¹ := by
  rw [rotationPath_pow, hw]
  have hθ : (n : ℝ) * (-2 * Real.pi / n) = -(2 * Real.pi) := by
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
  rw [hθ, ← rotationPath_inv]
  congr 1
  simp only [rotationPath_apply, circleLoop_apply, zero_add]
  push_cast
  rfl

/-- Critical values fit in a disk, so the exterior circles used below enclose all of them. -/
theorem exists_criticalValue_radius {n : ℕ} (a : Point n) (hn : 0 < n) :
    ∃ R : ℝ, 0 < R ∧ ∀ b ∈ criticalValueSet a, ‖b‖ < R := by
  obtain ⟨M, hM⟩ := (criticalValueSet_finite a hn).isCompact.bddAbove_image
    continuous_norm.continuousOn
  refine ⟨max M 0 + 1, by positivity, ?_⟩
  intro b hb
  exact lt_of_le_of_lt (hM (Set.mem_image_of_mem _ hb)) (by linarith [le_max_left M 0])

theorem large_circle_avoids {n : ℕ} (a : Point n) {R : ℝ}
    (hR : ∀ b ∈ criticalValueSet a, ‖b‖ < R) {y : ℂ} (hy : R ≤ ‖y‖)
    (t : unitInterval) : circleLoop 0 y t ∉ criticalValueSet a := by
  intro hmem
  have := hR _ hmem
  have heq : ‖circleLoop 0 y t‖ = ‖y‖ := by
    simpa only [dist_zero_right] using circleLoop_dist_center 0 y t
  rw [heq] at this
  exact (not_lt_of_ge hy) this

namespace InfinityChart

variable {n : ℕ} {a : Point n} (C : InfinityChart a)

/-- Every root admits the explicit lifted circle obtained from the negative power-map
rotation. This is an actual continuous root path with verified initial point. -/
theorem exists_circle_root_lift (hn : 0 < n) {y : ℂ} (hy : C.radius < ‖y‖)
    (z : {z : ℂ // (fiberPolynomial a y).eval z = 0}) :
    ∃ f : unitInterval → ℂ, Continuous f ∧ f 0 = z.1 ∧
      (∀ t, (fiberPolynomial a (circleLoop 0 y t)).eval (f t) = 0) ∧
      C.coordinate (f 1)⁻¹ =
        rotationPath (C.coordinate z.1⁻¹) (-2 * Real.pi / n) 1 := by
  let w := rotationPath (C.coordinate z.1⁻¹) (-2 * Real.pi / n)
  have hw0 : C.coordinate z.1⁻¹ ^ n = y⁻¹ := (C.rootEquiv hn hy z).2
  have hwpow (t : unitInterval) : w t ^ n = (circleLoop 0 y t)⁻¹ :=
    negative_rotation_pow hn hw0 t
  have hlarge (t : unitInterval) : C.radius < ‖circleLoop 0 y t‖ := by
    simpa only [← dist_zero_right, circleLoop_dist_center] using hy
  have htarget (t : unitInterval) : w t ∈ C.coordinate.target :=
    C.large_power_roots (hlarge t) (hwpow t)
  have hs0 (t : unitInterval) : C.coordinate.symm (w t) ≠ 0 :=
    C.inverse_coordinate_ne_zero (htarget t)
      (C.power_root_ne_zero hn (hlarge t) (hwpow t))
  have hcont : Continuous (fun t => C.coordinate.symm (w t)) :=
    C.coordinate.continuousOn_symm.comp_continuous w.continuous htarget
  refine ⟨fun t => (C.coordinate.symm (w t))⁻¹, hcont.inv₀ hs0, ?_, ?_, ?_⟩
  · dsimp only
    rw [Path.source, C.coordinate.left_inv (C.large_roots hy z.2).2, inv_inv]
  · intro t
    apply (C.root_equation (C.coordinate.map_target (htarget t)) (hs0 t)
      (C.parameter_ne_zero (hlarge t))).mpr
    rw [C.coordinate.right_inv (htarget t)]
    exact hwpow t
  · rw [inv_inv, C.coordinate.right_inv (htarget 1)]

/-- Actual root transport agrees with the explicit reciprocal-coordinate lift. -/
theorem circle_transport_coordinate (hn : 0 < n) (y : RegularParameter a)
    (hy : C.radius < ‖y.1‖)
    (havoid : ∀ t : unitInterval, circleLoop 0 y.1 t ∉ criticalValueSet a)
    (z : RootFiber a y) :
    C.coordinate (rootPathTransport a (regularCircleLoop a y havoid) z).1⁻¹ =
      rotationPath (C.coordinate z.1⁻¹) (-2 * Real.pi / n) 1 := by
  obtain ⟨f, hf, hf0, hroot, hend⟩ := C.exists_circle_root_lift hn hy z
  rw [rootPathTransport_apply_eq_of_lift a (regularCircleLoop a y havoid) z f hf hf0 hroot]
  exact hend

end InfinityChart

/-- The inverted once-circle has the inverse of the primitive positive multiplier. -/
theorem negative_rotation_endpoint (n : ℕ) (w : ℂ) :
    rotationPath w (-2 * Real.pi / n) 1 = w * (powerCircleMultiplier n)⁻¹ := by
  rw [Path.target]
  simp only [powerCircleMultiplier, ← Complex.exp_neg]
  congr 2
  push_cast
  ring

namespace InfinityChart

variable {n : ℕ} [NeZero n] {a : Point n} (C : InfinityChart a)

/-- Root monodromy of the large circle is conjugate to inverse primitive rotation.
This equality is obtained from actual continuous polynomial-root lifts. -/
theorem circle_monodromy_eq_conjugate (y : RegularParameter a)
    (hy : C.radius < ‖y.1‖)
    (havoid : ∀ t : unitInterval, circleLoop 0 y.1 t ∉ criticalValueSet a) :
    rootMonodromy a y (.mk (regularCircleLoop a y havoid)) =
      (((C.rootEquiv (NeZero.pos n) hy).trans
        (powerFiberRotation y.1⁻¹
          (powerCircleMultiplier_isPrimitiveRoot (NeZero.ne n)).pow_eq_one)⁻¹).trans
            (C.rootEquiv (NeZero.pos n) hy).symm) := by
  apply Equiv.ext
  intro z
  apply (C.rootEquiv (NeZero.pos n) hy).injective
  apply Subtype.ext
  simpa only [Equiv.trans_apply, Equiv.apply_symm_apply, rootEquiv_apply,
    powerFiberRotation_inv_apply, rootMonodromy_apply, rootPathTransport,
    negative_rotation_endpoint] using C.circle_transport_coordinate (NeZero.pos n) y hy havoid z

end InfinityChart

namespace InfinityChart

variable {n : ℕ} [NeZero n] {a : Point n} (C : InfinityChart a)

/-- No root is fixed by the large-circle monodromy. -/
theorem circle_monodromy_has_no_fixed_points (hn : 2 ≤ n) (y : RegularParameter a)
    (hy : C.radius < ‖y.1‖)
    (havoid : ∀ t : unitInterval, circleLoop 0 y.1 t ∉ criticalValueSet a)
    (z : RootFiber a y) :
    rootMonodromy a y (.mk (regularCircleLoop a y havoid)) z ≠ z := by
  classical
  let e := C.rootEquiv (NeZero.pos n) hy
  let ρ := powerFiberRotation y.1⁻¹
    (powerCircleMultiplier_isPrimitiveRoot (NeZero.ne n)).pow_eq_one
  intro h
  rw [C.circle_monodromy_eq_conjugate y hy havoid] at h
  have hfix : ρ⁻¹ (e z) = e z := by
    simpa only [e, ρ, Equiv.trans_apply, Equiv.apply_symm_apply] using congrArg e h
  have hmem : e z ∈ (ρ⁻¹).support := by
    rw [powerFiberRotation_inv_support hn (inv_ne_zero (C.parameter_ne_zero hy))
      (powerCircleMultiplier_isPrimitiveRoot (NeZero.ne n))]
    exact Finset.mem_univ _
  exact (Equiv.Perm.mem_support.mp hmem) hfix

/-- The entire root fiber has exactly `n` members, by its constructed power-fiber equivalence. -/
theorem fiber_card (y : RegularParameter a) (hy : C.radius < ‖y.1‖) :
    Nat.card (RootFiber a y) = n := by
  rw [Nat.card_congr (C.rootEquiv (NeZero.pos n) hy), Nat.card_eq_fintype_card]
  exact powerFiber_card (inv_ne_zero (C.parameter_ne_zero hy))

end InfinityChart

namespace InfinityChart

variable {n : ℕ} [NeZero n] {a : Point n} (C : InfinityChart a)

/-- The genuine monodromy of a sufficiently large once-circle is a cycle. -/
theorem circle_monodromy_isCycle (hn : 2 ≤ n) (y : RegularParameter a)
    (hy : C.radius < ‖y.1‖)
    (havoid : ∀ t : unitInterval, circleLoop 0 y.1 t ∉ criticalValueSet a) :
    (rootMonodromy a y (.mk (regularCircleLoop a y havoid))).IsCycle := by
  rw [C.circle_monodromy_eq_conjugate y hy havoid]
  exact isCycle_equiv_transport _ _
    (powerCircleRotation_inv_isCycle hn (inv_ne_zero (C.parameter_ne_zero hy)))

/-- Its cycle length is the degree `n`, since every one of the `n` roots moves. -/
theorem circle_monodromy_orderOf (hn : 2 ≤ n) (y : RegularParameter a)
    (hy : C.radius < ‖y.1‖)
    (havoid : ∀ t : unitInterval, circleLoop 0 y.1 t ∉ criticalValueSet a) :
    orderOf (rootMonodromy a y (.mk (regularCircleLoop a y havoid))) = n := by
  letI : Fintype (RootFiber a y) :=
    Fintype.ofEquiv (PowerFiber n y.1⁻¹) (C.rootEquiv (NeZero.pos n) hy).symm
  classical
  have hsupp : (rootMonodromy a y (.mk (regularCircleLoop a y havoid))).support = Finset.univ := by
    ext z
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    exact C.circle_monodromy_has_no_fixed_points hn y hy havoid z
  rw [(C.circle_monodromy_isCycle hn y hy havoid).orderOf, hsupp,
    Finset.card_univ, ← Nat.card_eq_fintype_card, C.fiber_card y hy]

end InfinityChart

/-- **Claim 5.** There is a positive radius containing every critical value such that every
larger positively oriented once-traversed circle has genuine root monodromy an `n`-cycle.
The basepoint is its initial value `y`; the circle is `t ↦ y * exp(2πit)`.
The inverse primitive rotation in the proof records the reversal under `y ↦ 1/y`. -/
theorem large_circle_root_monodromy_is_nCycle {n : ℕ} (a : Point n) (hn : 2 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ (∀ b ∈ criticalValueSet a, ‖b‖ < R) ∧
      ∀ y : RegularParameter a, R < ‖y.1‖ →
        ∃ havoid : ∀ t : unitInterval, circleLoop 0 y.1 t ∉ criticalValueSet a,
          (rootMonodromy a y (.mk (regularCircleLoop a y havoid))).IsCycle ∧
          orderOf (rootMonodromy a y (.mk (regularCircleLoop a y havoid))) = n ∧
          (∀ z : RootFiber a y,
            rootMonodromy a y (.mk (regularCircleLoop a y havoid)) z ≠ z) ∧
          Nat.card (RootFiber a y) = n := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨C⟩ := exists_infinityChartData a (NeZero.pos n)
  obtain ⟨B, hBpos, hB⟩ := exists_criticalValue_radius a (NeZero.pos n)
  refine ⟨max C.radius B, lt_of_lt_of_le C.radius_pos (le_max_left _ _),
    fun b hb => lt_of_lt_of_le (hB b hb) (le_max_right _ _), ?_⟩
  intro y hy
  have hyC : C.radius < ‖y.1‖ := lt_of_le_of_lt (le_max_left _ _) hy
  have havoid : ∀ t : unitInterval, circleLoop 0 y.1 t ∉ criticalValueSet a :=
    large_circle_avoids a hB (le_trans (le_max_right _ _) hy.le)
  exact ⟨havoid, C.circle_monodromy_isCycle hn y hyC havoid,
    C.circle_monodromy_orderOf hn y hyC havoid,
    C.circle_monodromy_has_no_fixed_points hn y hyC havoid, C.fiber_card y hyC⟩

end
end PermutohedronCover
