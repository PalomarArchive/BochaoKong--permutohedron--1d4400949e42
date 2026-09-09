import PermutohedronCover.RootCover
import PermutohedronCover.InfinityMonodromy
import PermutohedronCover.EuclideanLocalMonodromy
import PermutohedronCover.MonodromyBasepoint

/-! Public monodromy contracts expressed entirely through genuine polynomial root paths.
The definition below uses only Mathlib objects and can be copied into an independent Challenge. -/
namespace PermutohedronCover

noncomputable section
open unitInterval

/-- A loop permutation is polynomial root monodromy when each root follows an actual
continuous root path to its image, and every continuous root lift with that starting
root has precisely that endpoint. This definition does not select a permutation. -/
def IsPolynomialLoopMonodromy (F : ℂ → Polynomial ℂ) (y : ℂ) (loop : Path y y)
    (perm : Equiv.Perm {z : ℂ // (F y).eval z = 0}) : Prop :=
  ∀ z : {z : ℂ // (F y).eval z = 0},
    (∃ lift : Path z.1 (perm z).1, ∀ t : I, (F (loop t)).eval (lift t) = 0) ∧
      ∀ lift : I → ℂ, Continuous lift → lift 0 = z.1 →
        (∀ t : I, (F (loop t)).eval (lift t) = 0) → lift 1 = (perm z).1

/-- The path-lifting contract determines at most one permutation. -/
theorem IsPolynomialLoopMonodromy.unique {F : ℂ → Polynomial ℂ} {y : ℂ}
    {loop : Path y y} {perm perm' : Equiv.Perm {z : ℂ // (F y).eval z = 0}}
    (hperm : IsPolynomialLoopMonodromy F y loop perm)
    (hperm' : IsPolynomialLoopMonodromy F y loop perm') : perm = perm' := by
  ext z
  obtain ⟨lift, hlift⟩ := (hperm z).1
  have he := (hperm' z).2 lift lift.continuous lift.source hlift
  simpa only [lift.target] using he

/-- The project's monodromy satisfies the elementary public root-lifting contract.
Existence uses Mathlib's covering `liftPath`; endpoint uniqueness uses the genuine
covering transport, not a prescribed permutation or an assumed branch enumeration. -/
theorem rootMonodromy_isPolynomialLoopMonodromy {n : ℕ} (a : Point n)
    (y : RegularParameter a) (γ : Path y y) :
    IsPolynomialLoopMonodromy (fiberPolynomial a) y.1
      (γ.map continuous_subtype_val) (rootMonodromy a y (.mk γ)) := by
  intro z
  let e : RootSpace a := ⟨(y, z.1), z.2⟩
  let Γ := (rootProjection_isCoveringMap a).liftPath γ e γ.source
  let f : I → ℂ := fun t => (Γ t).1.2
  have hf : Continuous f := Γ.continuous.subtype_val.snd
  have hf0 : f 0 = z.1 := by
    have hzero := (rootProjection_isCoveringMap a).liftPath_zero γ e γ.source
    exact congrArg (fun w : RootSpace a => w.1.2) hzero
  have hroot (t : I) : (fiberPolynomial a (γ t).1).eval (f t) = 0 := by
    have hproj : (Γ t).1.1 = γ t :=
      congrFun ((rootProjection_isCoveringMap a).liftPath_lifts γ e γ.source) t
    simpa only [f, hproj] using (Γ t).2
  have hf1 : f 1 = (rootMonodromy a y (.mk γ) z).1 :=
    (rootPathTransport_apply_eq_of_lift a γ z f hf hf0 hroot).symm
  constructor
  · exact ⟨⟨⟨f, hf⟩, hf0, hf1⟩, hroot⟩
  · intro lift hlift hlift0 hroots
    exact (rootPathTransport_apply_eq_of_lift a γ z lift hlift hlift0 hroots).symm

/-- **Claim 5 in elementary path-lifting form.** Every sufficiently large positive
once-circle permutes all `n` roots in one cycle, with genuine continuous root lifts
and their unique endpoints stated explicitly. -/
theorem large_circle_root_path_lifting_is_nCycle {n : ℕ} (a : Point n) (hn : 2 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ (∀ b ∈ criticalValueSet a, ‖b‖ < R) ∧
      ∀ y : ℂ, R < ‖y‖ →
        (∀ t : I, positiveCircleLoop y t ∉ criticalValueSet a) ∧
        ∃ perm : Equiv.Perm {z : ℂ // (fiberPolynomial a y).eval z = 0},
          IsPolynomialLoopMonodromy (fiberPolynomial a) y (positiveCircleLoop y) perm ∧
          perm.IsCycle ∧ orderOf perm = n ∧ (∀ z, perm z ≠ z) ∧
          Nat.card {z : ℂ // (fiberPolynomial a y).eval z = 0} = n := by
  obtain ⟨R, hR, hB, hmono⟩ := large_circle_root_monodromy_is_nCycle a hn
  refine ⟨R, hR, hB, ?_⟩
  intro y hy
  have hyreg : y ∉ criticalValueSet a := by
    intro hb
    exact lt_asymm hy (hB y hb)
  let yreg : RegularParameter a := ⟨y, hyreg⟩
  obtain ⟨havoid, hcycle, horder, hfixed, hcard⟩ := hmono yreg hy
  let γ := regularCircleLoop a yreg havoid
  have hγ : γ.map continuous_subtype_val = positiveCircleLoop y := by
    ext t
    simp [γ, regularCircleLoop, positiveCircleLoop, circleLoop, yreg]
  have hlift := rootMonodromy_isPolynomialLoopMonodromy a yreg γ
  rw [hγ] at hlift
  refine ⟨?_, rootMonodromy a yreg (.mk γ), hlift, hcycle, horder, hfixed, hcard⟩
  intro t
  simpa [positiveCircleLoop, circleLoop, yreg] using havoid t

/-- **Corrected Claim 4 in elementary path-lifting form.** A once-positive small
Euclidean circle about a simple isolated critical value gives a transposition after
transport along every branch-avoiding connector from any admissible basepoint.
Existence of such connectors is part of the conclusion. -/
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
  have hn1 : 1 ≤ n := by omega
  obtain ⟨R, hR, hlocal⟩ := exists_euclidean_meridian_root_monodromy_isSwap
    a hn1 p v hzero hcrit hsimple hregular
  refine ⟨R, hR, ?_⟩
  intro z hz hzR
  obtain ⟨hsmall, hswap⟩ := hlocal z hz hzR
  have hcircle (t : I) : circleLoop v z t ∉ criticalValueSet a :=
    circleLoop_avoids v hz hsmall t
  have hbase : v + z ∉ criticalValueSet a := by simpa using hcircle 0
  let vreg : RegularParameter a := ⟨v + z, hbase⟩
  let γ : Path vreg vreg := smallMeridianLoop (criticalValueSet a) v z hz hsmall
  refine ⟨hsmall, hcircle, ?_⟩
  intro y hy
  let yreg : RegularParameter a := ⟨y, hy⟩
  constructor
  · obtain ⟨δ⟩ := regularParameter_nonempty_path a hn1 yreg vreg
    exact ⟨δ.map continuous_subtype_val, fun t => (δ t).2⟩
  · intro connector hconnector
    let δ : Path yreg vreg :=
      { toFun t := ⟨connector t, hconnector t⟩
        continuous_toFun := connector.continuous.subtype_mk _
        source' := Subtype.ext connector.source
        target' := Subtype.ext connector.target }
    let loop := transportedLoop δ γ
    have hδ : δ.map continuous_subtype_val = connector := by ext t; rfl
    have hγ : γ.map continuous_subtype_val = circleLoop v z := by ext t; rfl
    have hloop : loop.map continuous_subtype_val =
        (connector.trans (circleLoop v z)).trans connector.symm := by
      simp only [loop, transportedLoop, Path.map_trans, ← Path.map_symm, hδ, hγ]
    have hlift := rootMonodromy_isPolynomialLoopMonodromy a yreg loop
    rw [hloop] at hlift
    exact ⟨rootMonodromy a yreg (.mk loop), hlift,
      rootMonodromy_transported_isSwap a δ γ hswap⟩

end
end PermutohedronCover
