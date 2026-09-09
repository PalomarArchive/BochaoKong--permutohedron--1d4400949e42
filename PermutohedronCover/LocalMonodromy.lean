import PermutohedronCover.Meridians
import PermutohedronCover.WPTBridge
import PermutohedronCover.LocalBranchLifting
import PermutohedronCover.CriticalValues
import Mathlib.Analysis.Complex.CoveringMap

noncomputable section
open unitInterval Complex Set Filter
namespace PermutohedronCover

abbrev PuncturedComplex := {z : ℂ // z ≠ 0}

def complexPowerMap (n : ℕ) (z : PuncturedComplex) : PuncturedComplex :=
  ⟨z.1 ^ n, pow_ne_zero _ z.2⟩

theorem complexPowerMap_isCoveringMap (n : ℕ) (hn : n ≠ 0) :
    IsCoveringMap (complexPowerMap n) :=
  isCoveringMap_npow n (by exact_mod_cast hn)

/-- A once-traversed circle, now in the punctured complex plane. -/
def puncturedCircleLoop (z : PuncturedComplex) : Path z z where
  toFun t := ⟨circleLoop 0 z.1 t, by
    simpa only [zero_add] using circleLoop_ne_center 0 z.2 t⟩
  continuous_toFun := (circleLoop 0 z.1).continuous.subtype_mk _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

/-- The endpoint of the explicit lift to the nonzero complex plane. -/
def powerCircleEndpoint (n : ℕ) (z : PuncturedComplex) : PuncturedComplex :=
  ⟨z.1 * Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I),
    mul_ne_zero z.2 (Complex.exp_ne_zero _)⟩

def puncturedPowerCircleLift (n : ℕ) (z : PuncturedComplex) :
    Path z (powerCircleEndpoint n z) where
  toFun t := ⟨powerCircleLift n z.1 t, powerCircleLift_ne_zero n z.2 t⟩
  continuous_toFun := (powerCircleLift n z.1).continuous.subtype_mk _
  source' := Subtype.ext (Path.source _)
  target' := Subtype.ext (Path.target _)

@[simp] theorem powerCircleEndpoint_pow (n : ℕ) (hn : n ≠ 0) (z : PuncturedComplex) :
    complexPowerMap n (powerCircleEndpoint n z) = complexPowerMap n z := by
  apply Subtype.ext
  have he := powerCircleLift_pow n hn z.1 1
  simpa only [Path.target, zero_add, complexPowerMap, powerCircleEndpoint] using he

/-- The actual covering monodromy agrees with the explicit exponential lift. -/
theorem complexPowerMap_monodromy (n : ℕ) (hn : n ≠ 0) (z : PuncturedComplex) :
    (complexPowerMap_isCoveringMap n hn).monodromy
      (.mk (puncturedCircleLoop (complexPowerMap n z))) ⟨z, rfl⟩ =
        ⟨powerCircleEndpoint n z, powerCircleEndpoint_pow n hn z⟩ := by
  apply (complexPowerMap_isCoveringMap n hn).monodromy_eq_of_map_eq
    (.mk (puncturedPowerCircleLift n z))
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  apply Subtype.ext
  exact powerCircleLift_pow n hn z.1 t


/-- On a square-map fiber, actual positive-circle monodromy negates the root. -/
theorem complexSquare_monodromy_apply (q : PuncturedComplex)
    (z : (complexPowerMap 2) ⁻¹' {q}) :
    ((complexPowerMap_isCoveringMap 2 (by decide)).monodromy
      (.mk (puncturedCircleLoop q)) z).1.1 = -z.1.1 := by
  rcases z with ⟨z, hz⟩
  change complexPowerMap 2 z = q at hz
  subst q
  have h := complexPowerMap_monodromy 2 (by decide) z
  have h' := congrArg (fun x ↦ x.1.1) h
  simpa [powerCircleEndpoint, Complex.exp_pi_mul_I] using h'

/-- Exactly two points lie over a nonzero square, and one positive circuit swaps them. -/
theorem complexSquare_monodromy_isSwap (z : PuncturedComplex) :
    ((complexPowerMap_isCoveringMap 2 (by decide)).monodromyPerm
      (complexPowerMap 2 z) (.mk (puncturedCircleLoop (complexPowerMap 2 z)))).IsSwap := by
  classical
  let a : (complexPowerMap 2) ⁻¹' {complexPowerMap 2 z} := ⟨z, rfl⟩
  let b : (complexPowerMap 2) ⁻¹' {complexPowerMap 2 z} :=
    ⟨⟨-z.1, neg_ne_zero.mpr z.2⟩, by apply Subtype.ext; simp [complexPowerMap]⟩
  have hab : a ≠ b := by
    intro h
    have h' : z.1 = -z.1 := congrArg (fun x ↦ x.1.1) h
    exact z.2 (neg_eq_self.mp h'.symm)
  refine ⟨a, b, hab, ?_⟩
  ext w
  rw [IsCoveringMap.coe_monodromyPerm, complexSquare_monodromy_apply]
  have hw : w.1.1 ^ 2 = z.1 ^ 2 := congrArg Subtype.val w.2
  have hcases : w = a ∨ w = b := by
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hw with h | h
    · exact Or.inl (Subtype.ext (Subtype.ext h))
    · exact Or.inr (Subtype.ext (Subtype.ext h))
  rcases hcases with rfl | rfl
  · simp [a, b]
  · simp [a, b]


/-- Closedness of polynomial evaluation controls the whole nearby fiber, not just one branch. -/
theorem polynomial_exists_open_preimage_subset (P : Polynomial ℂ) (v : ℂ)
    (U : Set ℂ) (hU : IsOpen U) (hfiber : P.eval ⁻¹' {v} ⊆ U) :
    ∃ V : Set ℂ, IsOpen V ∧ v ∈ V ∧ P.eval ⁻¹' V ⊆ U := by
  refine ⟨(P.eval '' Uᶜ)ᶜ, (P.isClosedMap_eval _ hU.isClosed_compl).isOpen_compl, ?_, ?_⟩
  · rintro ⟨z, hz, hzv⟩
    exact hz (hfiber hzv)
  · intro z hz
    by_contra hn
    exact hz ⟨z, hn, rfl⟩

/-- A continuous local section supplies a closed lift, so its root is fixed by monodromy. -/
theorem monodromy_fixes_local_section {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    (cov : IsCoveringMap p) (U : Set X) (s : U → E) (hs : Continuous s)
    (hsection : ∀ y : U, p (s y) = y.1) (y : U) (γ : Path y y) :
    cov.monodromy (.mk (γ.map continuous_subtype_val)) ⟨s y, hsection y⟩ =
      ⟨s y, hsection y⟩ := by
  apply cov.monodromy_eq_of_map_eq (.mk (γ.map hs))
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  exact hsection (γ t)


/-- WPT gives analytic source and target coordinates in which the polynomial family is the
square map. The source coordinate has derivative one at the critical point. -/
theorem exists_analytic_square_parametrization (F : Polynomial ℂ) (p v c : ℂ)
    (hc : c ≠ 0) (hzero : F.eval p + c * v = 0)
    (hcrit : F.derivative.eval p = 0)
    (hsimple : F.derivative.derivative.eval p ≠ 0) :
    ∃ η ψ : ℂ → ℂ, AnalyticAt ℂ η 0 ∧ AnalyticAt ℂ ψ 0 ∧
      η 0 = v ∧ ψ 0 = p ∧ HasDerivAt ψ 1 0 ∧ deriv η 0 ≠ 0 ∧
      (∀ᶠ w in nhds 0, F.eval (ψ w) + c * η (w ^ 2) = 0) := by
  obtain ⟨b, β, g, s, hb, hβ, hg, hb0, hβ0, hg0, hβderiv, hβne,
    hsOpen, hspv, hgunit, hfac⟩ :=
    exists_quadratic_ramification_model F p v c hc hzero hcrit hsimple
  obtain ⟨η, hη, hη0, hηright, hηleft⟩ := exists_analytic_local_inverse hβ hβne
  rw [hβ0] at hη hη0 hηright
  let ψ : ℂ → ℂ := fun w ↦ p - b (η (w ^ 2)) / 2 + w
  have hsquare : AnalyticAt ℂ (fun w : ℂ ↦ w ^ 2) 0 := analyticAt_id.pow 2
  have hηsquare : AnalyticAt ℂ (fun w : ℂ ↦ η (w ^ 2)) 0 := by
    exact hη.comp_of_eq hsquare (by simp)
  have hbηsquare : AnalyticAt ℂ (fun w : ℂ ↦ b (η (w ^ 2))) 0 := by
    exact hb.comp_of_eq hηsquare (by simp [hη0])
  have hψ : AnalyticAt ℂ ψ 0 :=
    (analyticAt_const.sub hbηsquare.div_const).add analyticAt_id
  have hψ0 : ψ 0 = p := by simp [ψ, hη0, hb0]
  have hηderiv : HasDerivAt (fun w : ℂ ↦ η (w ^ 2)) 0 0 := by
    have h := hη.differentiableAt.hasDerivAt.comp_of_eq 0 ((hasDerivAt_id (0 : ℂ)).pow 2) (by simp)
    simpa [Function.comp_def] using h
  have hbderiv : HasDerivAt (fun w : ℂ ↦ b (η (w ^ 2))) 0 0 := by
    have h := hb.differentiableAt.hasDerivAt.comp_of_eq 0 hηderiv (by simp [hη0])
    simpa [Function.comp_def] using h
  have hψderiv : HasDerivAt ψ 1 0 := by
    convert ((hbderiv.div_const 2).const_sub p).add (hasDerivAt_id (0 : ℂ)) using 1 <;> first | rfl | simp
  have hηne : deriv η 0 ≠ 0 := by
    have hcomp := hβ.differentiableAt.hasDerivAt.comp_of_eq 0
      hη.differentiableAt.hasDerivAt hη0.symm
    have heq : (fun y : ℂ ↦ y) =ᶠ[nhds 0] (fun y ↦ β (η y)) :=
      hηright.mono fun y hy ↦ hy.symm
    have hid := hcomp.congr_of_eventuallyEq heq
    have hone := hid.unique (hasDerivAt_id (0 : ℂ))
    intro hzero
    rw [hzero, mul_zero] at hone
    exact zero_ne_one hone
  refine ⟨η, ψ, hη, hψ, hη0, hψ0, hψderiv, hηne, ?_⟩
  have hin : ∀ᶠ w in nhds 0, (ψ w, η (w ^ 2)) ∈ s := by
    apply (hψ.continuousAt.prodMk hηsquare.continuousAt).eventually
    simpa [hψ0, hη0] using hsOpen.mem_nhds hspv
  have hright : ∀ᶠ w : ℂ in nhds 0, β (η (w ^ 2)) = w ^ 2 :=
    hsquare.continuousAt.eventually (by simpa using hηright)
  filter_upwards [hin, hright] with w hw hweq
  rw [hfac _ hw, hweq]
  dsimp [ψ]
  convert zero_mul (g (ψ w, η (w ^ 2))) using 1
  ring


/-- The completed-square factor describes all roots in its unit neighborhood. -/
theorem quadratic_unit_root_iff (F : Polynomial ℂ) (p c y z b q g : ℂ)
    (hg : g ≠ 0)
    (hfac : F.eval z + c * y = ((z - p + b / 2) ^ 2 - q ^ 2) * g) :
    F.eval z + c * y = 0 ↔
      z = p - b / 2 + q ∨ z = p - b / 2 - q := by
  rw [hfac, mul_eq_zero, or_iff_left hg, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h
  · rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h

/-- WPT gives a common root neighborhood in which every nearby root is one of
exactly the two square-coordinate branches. This is an exhaustion statement. -/
theorem exists_analytic_square_chart (F : Polynomial ℂ) (p v c : ℂ)
    (hc : c ≠ 0) (hzero : F.eval p + c * v = 0)
    (hcrit : F.derivative.eval p = 0)
    (hsimple : F.derivative.derivative.eval p ≠ 0) :
    ∃ (η ψ : ℂ → ℂ) (A T : Set ℂ),
      AnalyticAt ℂ η 0 ∧ AnalyticAt ℂ ψ 0 ∧ η 0 = v ∧ ψ 0 = p ∧
      deriv η 0 ≠ 0 ∧ IsOpen A ∧ p ∈ A ∧ IsOpen T ∧ 0 ∈ T ∧
      ∀ q ∈ T, ψ q ∈ A ∧ ψ (-q) ∈ A ∧
        (q ≠ 0 → ψ q ≠ ψ (-q)) ∧
        (∀ z ∈ A, F.eval z + c * η (q ^ 2) = 0 ↔ z = ψ q ∨ z = ψ (-q)) := by
  obtain ⟨b, β, g, s, hb, hβ, hg, hb0, hβ0, hg0, hβderiv, hβne,
    hsOpen, hspv, hgunit, hfac⟩ :=
    exists_quadratic_ramification_model F p v c hc hzero hcrit hsimple
  obtain ⟨η, hη, hη0, hηright, hηleft⟩ := exists_analytic_local_inverse hβ hβne
  rw [hβ0] at hη hη0 hηright
  let ψ : ℂ → ℂ := fun w ↦ p - b (η (w ^ 2)) / 2 + w
  have hsquare : AnalyticAt ℂ (fun w : ℂ ↦ w ^ 2) 0 := analyticAt_id.pow 2
  have hηsquare : AnalyticAt ℂ (fun w : ℂ ↦ η (w ^ 2)) 0 :=
    hη.comp_of_eq hsquare (by simp)
  have hbηsquare : AnalyticAt ℂ (fun w : ℂ ↦ b (η (w ^ 2))) 0 :=
    hb.comp_of_eq hηsquare (by simp [hη0])
  have hψ : AnalyticAt ℂ ψ 0 :=
    (analyticAt_const.sub hbηsquare.div_const).add analyticAt_id
  have hψ0 : ψ 0 = p := by simp [ψ, hη0, hb0]
  have hηne : deriv η 0 ≠ 0 := by
    have hcomp := hβ.differentiableAt.hasDerivAt.comp_of_eq 0
      hη.differentiableAt.hasDerivAt hη0.symm
    have heq : (fun y : ℂ ↦ y) =ᶠ[nhds 0] (fun y ↦ β (η y)) :=
      hηright.mono fun y hy ↦ hy.symm
    have hone := (hcomp.congr_of_eventuallyEq heq).unique (hasDerivAt_id (0 : ℂ))
    intro hz
    rw [hz, mul_zero] at hone
    exact zero_ne_one hone
  obtain ⟨A, hA, V, hV, hAV⟩ := mem_nhds_prod_iff.mp (hsOpen.mem_nhds hspv)
  obtain ⟨A', hA'A, hA'open, hpA'⟩ := mem_nhds_iff.mp hA
  obtain ⟨V', hV'V, hV'open, hvV'⟩ := mem_nhds_iff.mp hV
  have hpair : ∀ z ∈ A', ∀ y ∈ V', (z, y) ∈ s := by
    intro z hz y hy
    exact hAV ⟨hA'A hz, hV'V hy⟩
  have hψin : ∀ᶠ q in nhds 0, ψ q ∈ A' :=
    hψ.continuousAt.eventually (hψ0 ▸ hA'open.mem_nhds hpA')
  have hψnegin : ∀ᶠ q : ℂ in nhds 0, ψ (-q) ∈ A' := by
    have hcont : ContinuousAt (fun q : ℂ ↦ ψ (-q)) 0 :=
      hψ.continuousAt.comp_of_eq continuous_neg.continuousAt (by simp)
    apply hcont.eventually
    simpa [hψ0] using hA'open.mem_nhds hpA'
  have hηin : ∀ᶠ q in nhds 0, η (q ^ 2) ∈ V' := by
    apply hηsquare.continuousAt.eventually
    simpa [hη0] using hV'open.mem_nhds hvV'
  have hright : ∀ᶠ q : ℂ in nhds 0, β (η (q ^ 2)) = q ^ 2 :=
    hsquare.continuousAt.eventually (by simpa using hηright)
  obtain ⟨T, hT, hTopen, h0T⟩ := mem_nhds_iff.mp
    (hψin.and (hψnegin.and (hηin.and hright)))
  refine ⟨η, ψ, A', T, hη, hψ, hη0, hψ0, hηne, hA'open, hpA', hTopen, h0T, ?_⟩
  intro q hq
  obtain ⟨hqp, hqm, hqy, hqr⟩ := hT hq
  refine ⟨hqp, hqm, ?_, ?_⟩
  · intro hq0 heq
    apply hq0
    dsimp [ψ] at heq
    rw [neg_sq] at heq
    linear_combination (1 / 2 : ℂ) * heq
  · intro z hz
    have hzpair := hpair z hz (η (q ^ 2)) hqy
    have heq := hfac (z, η (q ^ 2)) hzpair
    rw [hqr] at heq
    simpa [ψ, neg_sq, sub_eq_add_neg] using
      quadratic_unit_root_iff F p c (η (q ^ 2)) z (b (η (q ^ 2))) q
        (g (z, η (q ^ 2))) (hgunit _ hzpair) heq

/-- In a genuine square chart, one positive coordinate meridian sends the positive
local root to the negative local root under actual root-cover lifting. -/
theorem rootMonodromy_conformalMeridian_apply {n : ℕ} (a : Point n)
    (η ψ : ℂ → ℂ) (z : ℂ)
    (hη : ContinuousOn η (Metric.sphere 0 ‖z ^ 2‖))
    (havoid : ∀ u ∈ Metric.sphere 0 ‖z ^ 2‖, η u ∉ criticalValueSet a)
    (hψ : ContinuousOn ψ (Metric.sphere 0 ‖z‖))
    (hmodel : ∀ w ∈ Metric.sphere 0 ‖z‖,
      (familyPolynomial a).eval (ψ w) + (-1 : ℂ) ^ n * η (w ^ 2) = 0) :
    let y : RegularParameter a := ⟨η (z ^ 2), havoid (z ^ 2) (by simp)⟩
    let r : RootFiber a y := ⟨ψ z, by simpa [fiberPolynomial] using hmodel z (by simp)⟩
    (rootMonodromy a y (.mk (conformalMeridianLoop (criticalValueSet a) η
      (z ^ 2) hη havoid)) r).1 = ψ (-z) := by
  dsimp only
  let γ := conformalMeridianLoop (criticalValueSet a) η (z ^ 2) hη havoid
  let y : RegularParameter a := ⟨η (z ^ 2), havoid (z ^ 2) (by simp)⟩
  let r : RootFiber a y := ⟨ψ z, by simpa [fiberPolynomial] using hmodel z (by simp)⟩
  let s : RootFiber a y := ⟨ψ (-z), by
    simpa [fiberPolynomial] using hmodel (-z) (by simp)⟩
  have ht : rootPathTransport a γ r = s := by
    apply rootPathTransport_eq_of_continuous_roots a γ r s
      (fun t ↦ ψ (powerCircleLift 2 z t))
    · apply hψ.comp_continuous (powerCircleLift 2 z).continuous
      intro t
      simpa [Metric.mem_sphere, dist_eq_norm, powerCircleLift] using rotationPath_norm z (2 * Real.pi / 2) t
    · intro t
      have hw : powerCircleLift 2 z t ∈ Metric.sphere 0 ‖z‖ := by
        simpa [Metric.mem_sphere, dist_eq_norm, powerCircleLift] using rotationPath_norm z (2 * Real.pi / 2) t
      have heq := hmodel (powerCircleLift 2 z t) hw
      rw [powerCircleLift_pow 2 (by decide)] at heq
      simpa [fiberPolynomial, γ, conformalMeridianLoop] using heq
    · simp [r]
    · simp [s]
  exact congrArg Subtype.val ht

/-- The other local root returns along the opposite half-circle. -/
theorem rootMonodromy_conformalMeridian_apply_neg {n : ℕ} (a : Point n)
    (η ψ : ℂ → ℂ) (z : ℂ)
    (hη : ContinuousOn η (Metric.sphere 0 ‖z ^ 2‖))
    (havoid : ∀ u ∈ Metric.sphere 0 ‖z ^ 2‖, η u ∉ criticalValueSet a)
    (hψ : ContinuousOn ψ (Metric.sphere 0 ‖z‖))
    (hmodel : ∀ w ∈ Metric.sphere 0 ‖z‖,
      (familyPolynomial a).eval (ψ w) + (-1 : ℂ) ^ n * η (w ^ 2) = 0) :
    let y : RegularParameter a := ⟨η (z ^ 2), havoid (z ^ 2) (by simp)⟩
    let r : RootFiber a y := ⟨ψ (-z), by
      simpa [fiberPolynomial] using hmodel (-z) (by simp)⟩
    (rootMonodromy a y (.mk (conformalMeridianLoop (criticalValueSet a) η
      (z ^ 2) hη havoid)) r).1 = ψ z := by
  dsimp only
  let γ := conformalMeridianLoop (criticalValueSet a) η (z ^ 2) hη havoid
  let y : RegularParameter a := ⟨η (z ^ 2), havoid (z ^ 2) (by simp)⟩
  let r : RootFiber a y := ⟨ψ (-z), by simpa [fiberPolynomial] using hmodel (-z) (by simp)⟩
  let s : RootFiber a y := ⟨ψ z, by simpa [fiberPolynomial] using hmodel z (by simp)⟩
  have ht : rootPathTransport a γ r = s := by
    apply rootPathTransport_eq_of_continuous_roots a γ r s
      (fun t ↦ ψ (-powerCircleLift 2 z t))
    · apply hψ.comp_continuous (powerCircleLift 2 z).continuous.neg
      intro t
      simpa [Metric.mem_sphere, dist_eq_norm, powerCircleLift] using rotationPath_norm z (2 * Real.pi / 2) t
    · intro t
      have hw : -powerCircleLift 2 z t ∈ Metric.sphere 0 ‖z‖ := by
        simpa [Metric.mem_sphere, dist_eq_norm, powerCircleLift] using rotationPath_norm z (2 * Real.pi / 2) t
      have heq := hmodel (-powerCircleLift 2 z t) hw
      rw [neg_sq, powerCircleLift_pow 2 (by decide)] at heq
      simpa [fiberPolynomial, γ, conformalMeridianLoop] using heq
    · simp [r]
    · simp [s]
  exact congrArg Subtype.val ht

/-- A nonzero analytic derivative supplies an injective source neighborhood. -/
theorem exists_open_injOn_of_analytic_deriv_ne_zero {f : ℂ → ℂ} {v : ℂ}
    (hf : AnalyticAt ℂ f v) (hd : deriv f v ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ v ∈ U ∧ Set.InjOn f U := by
  obtain ⟨q, _, _, _, hleft⟩ := exists_analytic_local_inverse hf hd
  obtain ⟨U, hU, hUopen, hv⟩ := mem_nhds_iff.mp hleft
  refine ⟨U, hUopen, hv, ?_⟩
  intro x hx y hy hxy
  rw [← hU hx, ← hU hy, hxy]

/-- A conformal coordinate centered at one point of a finite branch set avoids
that entire set on a sufficiently small punctured neighborhood. -/
theorem exists_ball_conformal_avoids_finite {B : Set ℂ} (hB : B.Finite)
    {η : ℂ → ℂ} (hη : AnalyticAt ℂ η 0) (hd : deriv η 0 ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℂ, ‖w‖ < ε → w ≠ 0 → η w ∉ B := by
  obtain ⟨U, hUopen, hU0, hUinj⟩ := exists_open_injOn_of_analytic_deriv_ne_zero hη hd
  have hclosed : IsClosed (B \ {η 0}) := (hB.sdiff (t := {η 0})).isClosed
  have hηne : ∀ᶠ w in nhds 0, η w ∉ B \ {η 0} :=
    hη.continuousAt.eventually (hclosed.isOpen_compl.mem_nhds (by simp))
  have hmem : ∀ᶠ w in nhds 0, w ∈ U := hUopen.mem_nhds hU0
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff_ball.mp (hmem.and hηne)
  refine ⟨ε, hε, ?_⟩
  intro w hw hw0 hwB
  have hh := he w (by simpa [dist_eq_norm] using hw)
  have hwv : η w = η 0 := by
    by_contra hn
    exact hh.2 ⟨hwB, hn⟩
  exact hw0 (hUinj hh.1 hU0 hwv)

/-- Analytic square charts and simple continuation outside the critical chart
compute the entire actual root permutation around small coordinate meridians. -/
theorem local_square_chart_meridian_monodromy_isSwap {n : ℕ} (a : Point n)
    (hn : 1 ≤ n) (p v : ℂ)
    (hregular : ∀ q, (fiberPolynomial a v).eval q = 0 → q ≠ p →
      (familyPolynomial a).derivative.eval q ≠ 0)
    (η ψ : ℂ → ℂ) (A T : Set ℂ)
    (hη : AnalyticAt ℂ η 0) (hψ : AnalyticAt ℂ ψ 0)
    (hη0 : η 0 = v) (hηne : deriv η 0 ≠ 0)
    (hA : IsOpen A) (hpA : p ∈ A) (hT : IsOpen T) (h0T : 0 ∈ T)
    (hchart : ∀ q ∈ T, ψ q ∈ A ∧ ψ (-q) ∈ A ∧
      (q ≠ 0 → ψ q ≠ ψ (-q)) ∧
      (∀ z ∈ A, (familyPolynomial a).eval z + (-1 : ℂ) ^ n * η (q ^ 2) = 0 ↔
        z = ψ q ∨ z = ψ (-q))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℂ, q ≠ 0 → ‖q‖ < ε →
      ∃ (hηc : ContinuousOn η (Metric.sphere 0 ‖q ^ 2‖))
        (havoid : ∀ u ∈ Metric.sphere 0 ‖q ^ 2‖, η u ∉ criticalValueSet a),
        (rootMonodromy a ⟨η (q ^ 2), havoid (q ^ 2) (by simp)⟩
          (.mk (conformalMeridianLoop (criticalValueSet a) η (q ^ 2) hηc havoid))).IsSwap := by
  classical
  obtain ⟨V, hV, hvV, hfix⟩ :=
    exists_neighborhood_monodromy_fixes_outside a hn p v hregular A hA hpA
  obtain ⟨δ, hδ, hδavoid⟩ :=
    exists_ball_conformal_avoids_finite (criticalValueSet_finite a hn) hη hηne
  have hηV : ∀ᶠ u in nhds 0, η u ∈ V :=
    hη.continuousAt.eventually (hη0 ▸ hV.mem_nhds hvV)
  have hTin : ∀ᶠ u in nhds 0, u ∈ T := hT.mem_nhds h0T
  have hδin : ∀ᶠ u : ℂ in nhds 0, ‖u‖ < δ := by
    change {u : ℂ | ‖u‖ < δ} ∈ nhds 0
    simpa [Metric.ball, dist_eq_norm] using Metric.ball_mem_nhds (0 : ℂ) hδ
  obtain ⟨ε₀, hε₀, hgood⟩ := Metric.eventually_nhds_iff_ball.mp
    (hTin.and (hψ.eventually_continuousAt.and
      (hη.eventually_continuousAt.and (hηV.and hδin))))
  let ε := min ε₀ 1
  have hε : 0 < ε := lt_min hε₀ (by norm_num)
  have small {u : ℂ} (hu : ‖u‖ < ε) : ‖u‖ < ε₀ :=
    lt_of_lt_of_le hu (min_le_left _ _)
  have smallSq {u : ℂ} (hu : ‖u‖ < ε) : ‖u ^ 2‖ < ε₀ := by
    rw [norm_pow]
    have hlt : ‖u‖ < 1 := lt_of_lt_of_le hu (min_le_right _ _)
    have hu' := small hu
    nlinarith [norm_nonneg u]
  have good {u : ℂ} (hu : ‖u‖ < ε₀) := hgood u (by simpa [dist_eq_norm] using hu)
  refine ⟨ε, hε, ?_⟩
  intro q hq0 hq
  have hq₂ := smallSq hq
  have sphere_norm {u z : ℂ} (hu : u ∈ Metric.sphere 0 ‖z‖) : ‖u‖ = ‖z‖ := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hu
  have hηc : ContinuousOn η (Metric.sphere 0 ‖q ^ 2‖) := by
    intro u hu
    exact (good (by simpa only [sphere_norm hu] using hq₂)).2.2.1.continuousWithinAt
  have havoid : ∀ u ∈ Metric.sphere 0 ‖q ^ 2‖, η u ∉ criticalValueSet a := by
    intro u hu
    have hugood := good (u := u) (by rw [sphere_norm hu]; exact hq₂)
    apply hδavoid u hugood.2.2.2.2
    intro hu0
    have heq := sphere_norm hu
    rw [hu0, norm_zero] at heq
    exact pow_ne_zero 2 hq0 (norm_eq_zero.mp heq.symm)
  have hψc : ContinuousOn ψ (Metric.sphere 0 ‖q‖) := by
    intro u hu
    exact (good (by simpa only [sphere_norm hu] using small hq)).2.1.continuousWithinAt
  have hmodel : ∀ w ∈ Metric.sphere 0 ‖q‖,
      (familyPolynomial a).eval (ψ w) + (-1 : ℂ) ^ n * η (w ^ 2) = 0 := by
    intro w hw
    have hh := hchart w (good (by simpa only [sphere_norm hw] using small hq)).1
    exact (hh.2.2.2 (ψ w) hh.1).mpr (Or.inl rfl)
  refine ⟨hηc, havoid, ?_⟩
  let y : RegularParameter a := ⟨η (q ^ 2), havoid (q ^ 2) (by simp)⟩
  let γ : Path y y := conformalMeridianLoop (criticalValueSet a) η (q ^ 2) hηc havoid
  let r : RootFiber a y := ⟨ψ q, by simpa [fiberPolynomial] using hmodel q (by simp)⟩
  let s : RootFiber a y := ⟨ψ (-q), by simpa [fiberPolynomial] using hmodel (-q) (by simp)⟩
  have hr : rootMonodromy a y (.mk γ) r = s := Subtype.ext
    (rootMonodromy_conformalMeridian_apply a η ψ q hηc havoid hψc hmodel)
  have hs : rootMonodromy a y (.mk γ) s = r := Subtype.ext
    (rootMonodromy_conformalMeridian_apply_neg a η ψ q hηc havoid hψc hmodel)
  have hrs : r ≠ s := by
    intro heq
    exact (hchart q (good (small hq)).1).2.2.1 hq0 (congrArg Subtype.val heq)
  refine ⟨r, s, hrs, ?_⟩
  apply Equiv.ext
  intro w
  by_cases hwr : w = r
  · subst w
    simpa using hr
  by_cases hws : w = s
  · subst w
    simpa using hs
  rw [Equiv.swap_apply_of_ne_of_ne hwr hws]
  apply hfix y γ w
  · intro hwA
    have hcases := ((hchart q (good (small hq)).1).2.2.2 w.1 hwA).mp
      (by simpa [fiberPolynomial] using w.2)
    rcases hcases with heq | heq
    · exact hwr (Subtype.ext heq)
    · exact hws (Subtype.ext heq)
  · intro t
    have hnorm : ‖circleLoop 0 (q ^ 2) t‖ = ‖q ^ 2‖ := by
      simpa only [dist_zero_right] using circleLoop_dist_center 0 (q ^ 2) t
    exact (good (u := circleLoop 0 (q ^ 2) t) (by rw [hnorm]; exact hq₂)).2.2.2.1

/-- A simple critical point isolated in its critical fiber has actual transposition
monodromy on every sufficiently small once-positive coordinate meridian. All roots
outside the two local branches are fixed. The coordinate is constructed from WPT. -/
theorem exists_local_meridian_root_monodromy_isSwap {n : ℕ} (a : Point n)
    (hn : 1 ≤ n) (p v : ℂ)
    (hzero : (fiberPolynomial a v).eval p = 0)
    (hcrit : (familyPolynomial a).derivative.eval p = 0)
    (hsimple : (familyPolynomial a).derivative.derivative.eval p ≠ 0)
    (hregular : ∀ q, (fiberPolynomial a v).eval q = 0 → q ≠ p →
      (familyPolynomial a).derivative.eval q ≠ 0) :
    ∃ η : ℂ → ℂ, AnalyticAt ℂ η 0 ∧ η 0 = v ∧ deriv η 0 ≠ 0 ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℂ, q ≠ 0 → ‖q‖ < ε →
        ∃ (hηc : ContinuousOn η (Metric.sphere 0 ‖q ^ 2‖))
          (havoid : ∀ u ∈ Metric.sphere 0 ‖q ^ 2‖, η u ∉ criticalValueSet a),
          (rootMonodromy a ⟨η (q ^ 2), havoid (q ^ 2) (by simp)⟩
            (.mk (conformalMeridianLoop (criticalValueSet a) η (q ^ 2) hηc havoid))).IsSwap := by
  classical
  obtain ⟨η, ψ, A, T, hη, hψ, hη0, hψ0, hηne, hA, hpA, hT, h0T, hchart⟩ :=
    exists_analytic_square_chart (familyPolynomial a) p v ((-1 : ℂ) ^ n)
      (pow_ne_zero _ (by norm_num)) (by simpa [fiberPolynomial] using hzero) hcrit hsimple
  obtain ⟨ε, hε, hmono⟩ := local_square_chart_meridian_monodromy_isSwap a hn p v
    hregular η ψ A T hη hψ hη0 hηne hA hpA hT h0T hchart
  exact ⟨η, hη, hη0, hηne, ε, hε, hmono⟩

/-- Change of basepoint preserves the actual transposition on roots. -/
theorem rootMonodromy_transported_isSwap {n : ℕ} (a : Point n)
    {x y : RegularParameter a} (δ : Path x y) (γ : Path y y)
    (hswap : (rootMonodromy a y (.mk γ)).IsSwap) :
    (rootMonodromy a x (.mk (transportedLoop δ γ))).IsSwap := by
  classical
  have he : rootMonodromy a x (.mk (transportedLoop δ γ)) =
      rootTransport a (.mk (transportedLoop δ γ)) := by ext r; rfl
  have hγ : rootTransport a (.mk γ) = rootMonodromy a y (.mk γ) := by ext r; rfl
  rw [he]
  simp only [transportedLoop, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, rootTransport_conjugate, hγ]
  obtain ⟨r, s, hrs, hperm⟩ := hswap
  let e := rootTransport a (.mk δ)
  refine ⟨e.symm r, e.symm s, e.symm.injective.ne hrs, ?_⟩
  change (e.trans (rootMonodromy a y (.mk γ))).trans e.symm = _
  rw [hperm, Equiv.trans_swap_trans_symm]

/-- The source chart distinguishes its two square roots whenever it is injective
on the circle and the starting root is nonzero. -/
theorem square_chart_roots_distinct (ψ : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0)
    (hinj : Set.InjOn ψ (Metric.sphere 0 ‖z‖)) : ψ z ≠ ψ (-z) := by
  intro heq
  have hzneg : z = -z := hinj (by simp) (by simp) heq
  exact hz (neg_eq_self.mp hzneg.symm)

end PermutohedronCover
