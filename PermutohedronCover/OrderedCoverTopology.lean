import PermutohedronCover.RootCover

open Set Filter
open scoped Topology

namespace PermutohedronCover
noncomputable section
open Classical

universe u v w z
variable {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X]

/-- A complete injective ordering of one fiber of a map. -/
abbrev CoveringConfiguration (f : E → X) (ι : Type w) :=
  {q : X × (ι → E) // (∀ i, f (q.2 i) = q.1) ∧ Function.Injective q.2 ∧
    ∀ e, f e = q.1 → ∃ i, q.2 i = e}

def configurationProjection (f : E → X) (ι : Type w) : CoveringConfiguration f ι → X :=
  fun q => q.val.1

abbrev CoveringLabeling (ι : Type w) (I : Type z) :=
  {l : ι → I // Function.Bijective l}

variable {f : E → X} {ι : Type w} {I : Type z} [TopologicalSpace I]

/-- Each coordinate of a configuration over `U` lies over `U`. -/
def configurationCoordinate {U : Set X}
    (q : (configurationProjection f ι ⁻¹' U)) (i : ι) : (f ⁻¹' U) :=
  ⟨q.val.val.2 i, by
    change f (q.val.val.2 i) ∈ U
    rw [q.val.property.1 i]
    exact q.property⟩

theorem continuous_configurationCoordinate {U : Set X} (i : ι) :
    Continuous (fun q : configurationProjection f ι ⁻¹' U => configurationCoordinate q i) := by
  fun_prop [configurationCoordinate]

variable {U : Set X} (H : (f ⁻¹' U) ≃ₜ U × I)
    (hH : ∀ t, (H t).1.val = f t.val)

include hH in
lemma configurationCoordinate_base (q : configurationProjection f ι ⁻¹' U) (i : ι) :
    (H (configurationCoordinate q i)).1 = ⟨q.val.val.1, q.property⟩ := by
  apply Subtype.ext
  exact (hH _).trans (q.val.property.1 i)

def configurationChartLabels (q : configurationProjection f ι ⁻¹' U) : CoveringLabeling ι I :=
  ⟨fun i => (H (configurationCoordinate q i)).2, by
    constructor
    · intro i j hij
      apply q.val.property.2.1
      change (configurationCoordinate q i).val = (configurationCoordinate q j).val
      apply congrArg Subtype.val
      apply H.injective
      exact Prod.ext ((configurationCoordinate_base H hH q i).trans
        (configurationCoordinate_base H hH q j).symm) hij
    · intro j
      let t := H.symm (⟨q.val.val.1, q.property⟩, j)
      have ht : f t.val = q.val.val.1 := by
        simpa [t] using (hH t).symm
      obtain ⟨i, hi⟩ := q.val.property.2.2 t.val ht
      refine ⟨i, ?_⟩
      have hcoord : configurationCoordinate q i = t := Subtype.ext hi
      change (H (configurationCoordinate q i)).2 = j
      rw [hcoord]
      simp [t]⟩

def configurationChartInverse (ul : U × CoveringLabeling ι I) :
    configurationProjection f ι ⁻¹' U :=
  ⟨⟨(ul.1.val, fun i => (H.symm (ul.1, ul.2.val i)).val), by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simpa using (hH (H.symm (ul.1, ul.2.val i))).symm
    · intro i j hij
      apply ul.2.property.1
      have hs : H.symm (ul.1, ul.2.val i) = H.symm (ul.1, ul.2.val j) :=
        Subtype.ext hij
      have hp := congrArg H hs
      simpa using congrArg Prod.snd hp
    · intro e he
      have heU : e ∈ f ⁻¹' U := by change f e ∈ U; rw [he]; exact ul.1.property
      obtain ⟨i, hi⟩ := ul.2.property.2 (H ⟨e, heU⟩).2
      refine ⟨i, ?_⟩
      have ht : (ul.1, ul.2.val i) = H ⟨e, heU⟩ := by
        apply Prod.ext
        · exact Subtype.ext ((hH ⟨e, heU⟩).trans he).symm
        · exact hi
      change (H.symm (ul.1, ul.2.val i)).val = e
      rw [ht]
      simp⟩, ul.1.property⟩

/-- An evenly covered chart induces a chart on complete fiber configurations. -/
def configurationChart : (configurationProjection f ι ⁻¹' U) ≃ₜ U × CoveringLabeling ι I where
  toFun q := (⟨q.val.val.1, q.property⟩, configurationChartLabels H hH q)
  invFun := configurationChartInverse H hH
  left_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    change (q.val.val.1, _) = q.val.val
    apply Prod.ext
    · rfl
    funext i
    change (H.symm (⟨q.val.val.1, q.property⟩,
      (H (configurationCoordinate q i)).2)).val = q.val.val.2 i
    rw [← configurationCoordinate_base H hH q i]
    exact congrArg Subtype.val (H.symm_apply_apply (configurationCoordinate q i))
  right_inv ul := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      funext i
      change (H (configurationCoordinate (configurationChartInverse H hH ul) i)).2 = ul.2.val i
      have ht : configurationCoordinate (configurationChartInverse H hH ul) i =
          H.symm (ul.1, ul.2.val i) := rfl
      rw [ht]
      simp
  continuous_toFun := by
    apply Continuous.prodMk
    · fun_prop
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      exact continuous_snd.comp (H.continuous.comp (continuous_configurationCoordinate i))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · fun_prop
    · apply continuous_pi
      intro i
      exact continuous_subtype_val.comp (H.symm.continuous.comp
        (continuous_fst.prodMk ((continuous_apply i).comp
          (continuous_subtype_val.comp continuous_snd))))

/-- Finite ordered configuration spaces inherit covering maps. -/
theorem configurationProjection_isCoveringMap [Finite ι] (hf : IsCoveringMap f) :
    IsCoveringMap (configurationProjection f ι) := by
  intro x
  obtain ⟨hI, U, hxU, hU, hfU, H, hH⟩ := hf x
  letI := hI
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage
    (I := CoveringLabeling ι (f ⁻¹' {x}))
  refine ⟨inferInstance, U, hxU, hU, ?_, configurationChart H hH, ?_⟩
  · exact hU.preimage (by fun_prop [configurationProjection])
  · intro q
    rfl


def orderedSpaceRootTuple {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (x : OrderedRootSpace a) :
    OrderedRootTuple n (fiberPolynomial a (orderedRootProjection a x).val) :=
  symmetricRootFiberEquivTuple a hn _ x.property.2 ⟨x.val, x.property.1, rfl⟩

def orderedSpaceConfiguration {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (x : OrderedRootSpace a) : CoveringConfiguration (rootProjection a) (Fin n) := by
  let q : Fin n → RootSpace a := fun i =>
    ⟨(orderedRootProjection a x, x.val i),
      ((orderedSpaceRootTuple a hn x).property.2 (x.val i)).mpr ⟨i, rfl⟩⟩
  refine ⟨(orderedRootProjection a x, q), fun _ => rfl, ?_, ?_⟩
  · intro i j hij
    exact (orderedSpaceRootTuple a hn x).property.1
      (congrArg (fun e : RootSpace a => e.val.2) hij)
  · intro e he
    change e.val.1 = orderedRootProjection a x at he
    have hr : (fiberPolynomial a (orderedRootProjection a x).val).eval e.val.2 = 0 := by
      simpa only [← he] using e.property
    obtain ⟨i, hi⟩ := ((orderedSpaceRootTuple a hn x).property.2 e.val.2).mp hr
    exact ⟨i, Subtype.ext (Prod.ext he.symm hi)⟩

def configurationRootTuple {n : ℕ} (a : Point n)
    (q : CoveringConfiguration (rootProjection a) (Fin n)) :
    OrderedRootTuple n (fiberPolynomial a q.val.1.val) := by
  refine ⟨fun i => (q.val.2 i).val.2, ?_, ?_⟩
  · intro i j hij
    apply q.property.2.1
    apply Subtype.ext
    exact Prod.ext ((q.property.1 i).trans (q.property.1 j).symm) hij
  · intro z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := q.property.2.2 ⟨(q.val.1, z), hz⟩ rfl
      exact ⟨i, congrArg (fun e : RootSpace a => e.val.2) hi⟩
    · rintro ⟨i, rfl⟩
      have he := q.property.1 i
      change (q.val.2 i).val.1 = q.val.1 at he
      simpa only [← he] using (q.val.2 i).property

def configurationOrderedSpace {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (q : CoveringConfiguration (rootProjection a) (Fin n)) : OrderedRootSpace a := by
  let x := (symmetricRootFiberEquivTuple a hn q.val.1.val q.val.1.property).symm
    (configurationRootTuple a q)
  exact ⟨x.val, x.property.1, by rw [x.property.2]; exact q.val.1.property⟩

@[simp] theorem configurationOrderedSpace_val {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (q : CoveringConfiguration (rootProjection a) (Fin n)) :
    (configurationOrderedSpace a hn q).val = fun i => (q.val.2 i).val.2 := rfl

@[simp] theorem configurationOrderedSpace_projection {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (q : CoveringConfiguration (rootProjection a) (Fin n)) :
    orderedRootProjection a (configurationOrderedSpace a hn q) = q.val.1 := by
  apply Subtype.ext
  exact ((symmetricRootFiberEquivTuple a hn q.val.1.val q.val.1.property).symm
    (configurationRootTuple a q)).property.2

def orderedRootSpaceHomeomorphConfiguration {n : ℕ} (a : Point n) (hn : 1 ≤ n) :
    OrderedRootSpace a ≃ₜ CoveringConfiguration (rootProjection a) (Fin n) where
  toFun := orderedSpaceConfiguration a hn
  invFun := configurationOrderedSpace a hn
  left_inv x := by apply Subtype.ext; rfl
  right_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · exact configurationOrderedSpace_projection a hn q
    · funext i
      apply Subtype.ext
      apply Prod.ext
      · exact (configurationOrderedSpace_projection a hn q).trans (q.property.1 i).symm
      · rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk (continuous_orderedRootProjection a)
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    exact (continuous_orderedRootProjection a).prodMk
      ((continuous_apply i).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact continuous_snd.comp (continuous_subtype_val.comp
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)))

@[simp] theorem orderedRootSpaceHomeomorphConfiguration_projection {n : ℕ}
    (a : Point n) (hn : 1 ≤ n) (x : OrderedRootSpace a) :
    configurationProjection (rootProjection a) (Fin n)
      (orderedRootSpaceHomeomorphConfiguration a hn x) = orderedRootProjection a x := rfl


/-- The projection of the paper's exact ordered-root space is a genuine covering map. -/
theorem orderedRootProjection_isCoveringMap {n : ℕ} (a : Point n) (hn : 1 ≤ n) :
    IsCoveringMap (orderedRootProjection a) := by
  have h := (configurationProjection_isCoveringMap (ι := Fin n)
    (rootProjection_isCoveringMap a)).comp_homeomorph
      (orderedRootSpaceHomeomorphConfiguration a hn)
  exact h

/-- The final symmetric coordinate is a local homeomorphism into the complex plane. -/
theorem orderedRootCoordinate_isLocalHomeomorph {n : ℕ} (a : Point n) (hn : 1 ≤ n) :
    IsLocalHomeomorph (fun x : OrderedRootSpace a => elementarySymmetric x.val n) := by
  have hreg : IsOpen (criticalValueSet a)ᶜ := (criticalValueSet_finite a hn).isClosed.isOpen_compl
  exact hreg.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
    (orderedRootProjection_isCoveringMap a hn).isLocalHomeomorph


/-- Every coordinate of an ordered-root point maps to its symmetric parameter. -/
theorem orderedRootSpace_parameter_coordinate {n : ℕ} (a : Point n)
    (x : OrderedRootSpace a) (i : Fin n) :
    (parameterPolynomial a).eval (x.val i) = elementarySymmetric x.val n := by
  apply (fiberPolynomial_eval_eq_zero_iff_parameter a _ _).mp
  rw [← (prod_X_sub_C_eq_fiberPolynomial_iff a _ x.val).mpr ⟨x.property.1, rfl⟩]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

/-- A local ordered-root chart over the symmetric parameter has analytic coordinates. -/
theorem orderedRootChart_analytic_coordinate {n : ℕ} (a : Point n)
    (e : OpenPartialHomeomorph (OrderedRootSpace a) ℂ) (x : OrderedRootSpace a)
    (hx : x ∈ e.source)
    (he : ∀ z ∈ e.source, e z = elementarySymmetric z.val n) (i : Fin n) :
    AnalyticAt ℂ (fun y => (e.symm y).val i) (e x) := by
  have hparam := orderedRootSpace_parameter_coordinate a x i
  have hP : (parameterPolynomial a).eval (x.val i) = e x := hparam.trans (he x hx).symm
  have hreg : (parameterPolynomial a).eval (x.val i) ∉ criticalValueSet a := by
    rw [hparam]
    exact x.property.2
  have ha : AnalyticAt ℂ (parameterPolynomial a).eval (x.val i) :=
    (AnalyticOnNhd.eval_polynomial (parameterPolynomial a)) _ (Set.mem_univ _)
  have hd : deriv (parameterPolynomial a).eval (x.val i) ≠ 0 := by
    simpa only [Polynomial.deriv] using parameterPolynomial_derivative_ne_zero a _ hreg
  let g := ha.hasStrictDerivAt.localInverse (parameterPolynomial a).eval _ (x.val i) hd
  have hag : AnalyticAt ℂ g (e x) := by
    rw [← hP]
    exact ha.analyticAt_localInverse hd
  have hc : Tendsto (fun y => (e.symm y).val i) (𝓝 (e x)) (𝓝 (x.val i)) := by
    have hcont := ((continuous_apply i).comp continuous_subtype_val).continuousAt.comp
      (e.continuousAt_symm (e.map_source hx))
    simpa only [ContinuousAt, Function.comp_def, e.left_inv hx] using hcont
  have hleft : ∀ᶠ y in 𝓝 (e x),
      g ((parameterPolynomial a).eval ((e.symm y).val i)) = (e.symm y).val i :=
    hc.eventually (ha.hasStrictDerivAt.eventually_left_inverse hd)
  have htarget : ∀ᶠ y in 𝓝 (e x), y ∈ e.target :=
    e.open_target.mem_nhds (e.map_source hx)
  apply hag.congr
  filter_upwards [hleft, htarget] with y hleft htarget
  have hroot : (parameterPolynomial a).eval ((e.symm y).val i) = y := by
    rw [orderedRootSpace_parameter_coordinate a (e.symm y) i,
      ← he (e.symm y) (e.map_target htarget), e.right_inv htarget]
  simpa only [hroot] using hleft

/-- The full inverse-chart tuple is an analytic map into complex coordinate space. -/
theorem orderedRootChart_analytic_tuple {n : ℕ} (a : Point n)
    (e : OpenPartialHomeomorph (OrderedRootSpace a) ℂ) (x : OrderedRootSpace a)
    (hx : x ∈ e.source)
    (he : ∀ z ∈ e.source, e z = elementarySymmetric z.val n) :
    AnalyticAt ℂ (fun y => (e.symm y).val) (e x) :=
  AnalyticAt.pi (fun i => orderedRootChart_analytic_coordinate a e x hx he i)


/-- Every point of the paper's ordered-root space has an analytic coordinate chart
whose coordinate is the final elementary symmetric function. -/
theorem exists_orderedRoot_analytic_chart {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (x : OrderedRootSpace a) :
    ∃ e : OpenPartialHomeomorph (OrderedRootSpace a) ℂ,
      x ∈ e.source ∧
      (∀ z, e z = elementarySymmetric z.val n) ∧
      ∀ i : Fin n, AnalyticAt ℂ (fun y => (e.symm y).val i) (e x) := by
  obtain ⟨e, hx, he⟩ := orderedRootCoordinate_isLocalHomeomorph a hn x
  refine ⟨e, hx, fun z => (congrFun he z).symm, ?_⟩
  intro i
  exact orderedRootChart_analytic_coordinate a e x hx
    (fun z _ => (congrFun he z).symm) i


/-- The actual monodromy of the ordered-root covering is exactly coordinatewise
transport in the root covering. -/
theorem orderedCover_monodromy_point {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    {x y : RegularParameter a} (γ : Path.Homotopic.Quotient x y)
    (e : OrderedPolynomialRoots n (fiberPolynomial a x.val)) :
    (orderedRootProjection_isCoveringMap a hn).monodromy γ
      ⟨orderedRootPoint a hn x e, orderedRootPoint_projection a hn x e⟩ =
    ⟨orderedRootPoint a hn y (e.trans (rootTransport a γ)),
      orderedRootPoint_projection a hn y (e.trans (rootTransport a γ))⟩ := by
  induction γ using Quotient.inductionOn with
  | h γ =>
    let cov := orderedRootProjection_isCoveringMap a hn
    let Γ := orderedRootPathLift a hn γ e
    apply Subtype.ext
    change cov.liftPath γ (orderedRootPoint a hn x e)
      (γ.source.trans (orderedRootPoint_projection a hn x e).symm) 1 = _
    have hΓ : Γ.toContinuousMap = cov.liftPath γ (orderedRootPoint a hn x e)
        (γ.source.trans (orderedRootPoint_projection a hn x e).symm) := by
      apply (cov.eq_liftPath_iff' _).mpr
      exact ⟨funext fun t => orderedRootPathLift_projects a hn γ e t, Γ.source⟩
    exact (congrArg (fun f => f 1) hΓ).symm.trans Γ.target

/-- In particular, root-monodromy's induced action agrees with the actual
ordered-cover monodromy on every point of the ordered fiber. -/
theorem orderedCover_monodromy_eq_induced {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (y : RegularParameter a) (γ : FundamentalGroup (RegularParameter a) y)
    (e : OrderedPolynomialRoots n (fiberPolynomial a y.val)) :
    (orderedRootProjection_isCoveringMap a hn).monodromy γ
      ⟨orderedRootPoint a hn y e, orderedRootPoint_projection a hn y e⟩ =
    ⟨orderedRootPoint a hn y (orderedRootMonodromy a y γ e),
      orderedRootPoint_projection a hn y (orderedRootMonodromy a y γ e)⟩ :=
  orderedCover_monodromy_point a hn γ e


end
end PermutohedronCover
