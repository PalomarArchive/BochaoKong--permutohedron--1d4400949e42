import PermutohedronCover.RootCover
import PermutohedronCover.WPTBridge

/-!
# Computing root transport from continuous local branches

The transport in this file is the actual covering-space transport defined in
`RootCover`. A continuous family of genuine roots is a path in that root
space; uniqueness of covering lifts identifies its endpoint with transport.
-/

open Set Filter unitInterval
open scoped Topology

namespace PermutohedronCover
noncomputable section

/-- A supplied continuous root path computes genuine root transport. -/
theorem rootPathTransport_eq_of_continuous_roots {n : ℕ} (a : Point n)
    {x y : RegularParameter a} (γ : Path x y)
    (r : RootFiber a x) (s : RootFiber a y) (z : I → ℂ)
    (hz : Continuous z)
    (hroot : ∀ t, (fiberPolynomial a (γ t).1).eval (z t) = 0)
    (hzero : z 0 = r.1) (hone : z 1 = s.1) :
    rootPathTransport a γ r = s := by
  let Γ : Path ((rootFiberEquiv a x).symm r).1 ((rootFiberEquiv a y).symm s).1 :=
    { toFun := fun t ↦ ⟨(γ t, z t), hroot t⟩
      continuous_toFun := (γ.continuous.prodMk hz).subtype_mk _
      source' := Subtype.ext (Prod.ext γ.source hzero)
      target' := Subtype.ext (Prod.ext γ.target hone) }
  apply rootTransport_eq_of_lift a (.mk γ) r s Γ
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  rfl

/-- A single-valued continuous branch along a closed parameter path returns
to its original root under the genuine root-cover monodromy. -/
theorem rootPathTransport_fixes_of_continuous_branch {n : ℕ} (a : Point n)
    {y : RegularParameter a} (γ : Path y y) (r : RootFiber a y)
    (U : Set ℂ) (b : ℂ → ℂ) (hb : ContinuousOn b U)
    (hγ : ∀ t, (γ t).1 ∈ U)
    (hroot : ∀ v ∈ U, (fiberPolynomial a v).eval (b v) = 0)
    (hbase : b y.1 = r.1) :
    rootPathTransport a γ r = r := by
  apply rootPathTransport_eq_of_continuous_roots a γ r r (fun t ↦ b (γ t).1)
  · exact hb.comp_continuous (continuous_subtype_val.comp γ.continuous) hγ
  · intro t
    exact hroot (γ t).1 (hγ t)
  · simpa using hbase
  · simpa using hbase

/-- The fixed-branch statement expressed with the root monodromy action. -/
theorem rootMonodromy_fixes_of_continuous_branch {n : ℕ} (a : Point n)
    {y : RegularParameter a} (γ : Path y y) (r : RootFiber a y)
    (U : Set ℂ) (b : ℂ → ℂ) (hb : ContinuousOn b U)
    (hγ : ∀ t, (γ t).1 ∈ U)
    (hroot : ∀ v ∈ U, (fiberPolynomial a v).eval (b v) = 0)
    (hbase : b y.1 = r.1) :
    rootMonodromy a y (.mk γ) r = r :=
  rootPathTransport_fixes_of_continuous_branch a γ r U b hb hγ hroot hbase

/-- Degree-one preparation supplies a branch analytic throughout an actual
open parameter neighborhood, with the root equation throughout that set. -/
theorem exists_simple_root_branch_on_open (F : Polynomial ℂ) (p v c : ℂ)
    (hzero : F.eval p + c * v = 0) (hregular : F.derivative.eval p ≠ 0) :
    ∃ (b : ℂ → ℂ) (U : Set ℂ),
      IsOpen U ∧ v ∈ U ∧ AnalyticOnNhd ℂ b U ∧ b v = p ∧
      ∀ y ∈ U, F.eval (b y) + c * y = 0 := by
  obtain ⟨b, _, hb, hbv, _, _, hroot, _⟩ :=
    exists_simple_root_branch F p v c hzero hregular
  obtain ⟨U, hU, hUOpen, hUv⟩ :=
    mem_nhds_iff.mp (hb.eventually_analyticAt.and hroot)
  exact ⟨b, U, hUOpen, hUv, fun y hy ↦ (hU hy).1, hbv,
    fun y hy ↦ (hU hy).2⟩

/-- Finitely many simple roots have single-valued analytic branches on one
common parameter neighborhood. No global root labelling is asserted. -/
theorem exists_finite_simple_root_branches_on_open {ι : Type*} [Finite ι]
    (F : Polynomial ℂ) (p : ι → ℂ) (v c : ℂ)
    (hzero : ∀ i, F.eval (p i) + c * v = 0)
    (hregular : ∀ i, F.derivative.eval (p i) ≠ 0) :
    ∃ (b : ι → ℂ → ℂ) (U : Set ℂ),
      IsOpen U ∧ v ∈ U ∧
      (∀ i, AnalyticOnNhd ℂ (b i) U ∧ b i v = p i) ∧
      ∀ i y, y ∈ U → F.eval (b i y) + c * y = 0 := by
  classical
  choose b U hUOpen hUv hb hbp hroot using
    fun i ↦ exists_simple_root_branch_on_open F (p i) v c (hzero i) (hregular i)
  refine ⟨b, ⋂ i, U i, isOpen_iInter_of_finite hUOpen,
    Set.mem_iInter.mpr hUv, ?_, ?_⟩
  · intro i
    exact ⟨fun y hy ↦ hb i y (Set.mem_iInter.mp hy i), hbp i⟩
  · intro i y hy
    exact hroot i y (Set.mem_iInter.mp hy i)

/-- A simple root has a rectangular branch chart inside any prescribed open
root neighborhood. The chart characterizes every root in that rectangle. -/
theorem exists_simple_root_chart (F : Polynomial ℂ) (p v c : ℂ)
    (hzero : F.eval p + c * v = 0) (hregular : F.derivative.eval p ≠ 0)
    (W : Set ℂ) (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ (b : ℂ → ℂ) (A V : Set ℂ),
      IsOpen A ∧ p ∈ A ∧ A ⊆ W ∧ IsOpen V ∧ v ∈ V ∧
      AnalyticOnNhd ℂ b V ∧ b v = p ∧ (∀ y ∈ V, b y ∈ A) ∧
      ∀ z ∈ A, ∀ y ∈ V, F.eval z + c * y = 0 ↔ z = b y := by
  obtain ⟨b, s, hb, hbv, hs, hspv, _, hroots⟩ :=
    exists_simple_root_branch F p v c hzero hregular
  have hsW : s ∩ (W ×ˢ Set.univ) ∈ 𝓝 (p, v) :=
    (hs.inter (hW.prod isOpen_univ)).mem_nhds ⟨hspv, hpW, Set.mem_univ v⟩
  obtain ⟨A, B, hA, hpA, hB, hvB, hAB⟩ := mem_nhds_prod_iff'.mp hsW
  have hbA : ∀ᶠ y in 𝓝 v, b y ∈ A :=
    hb.continuousAt.eventually (hbv ▸ hA.mem_nhds hpA)
  have hB' : ∀ᶠ y in 𝓝 v, y ∈ B := hB.mem_nhds hvB
  obtain ⟨V, hV, hVOpen, hvV⟩ := mem_nhds_iff.mp
    (hB'.and (hbA.and hb.eventually_analyticAt))
  refine ⟨b, A, V, hA, hpA, ?_, hVOpen, hvV,
    fun y hy ↦ (hV hy).2.2, hbv, fun y hy ↦ (hV hy).2.1, ?_⟩
  · intro z hz
    exact (hAB (show (z, v) ∈ A ×ˢ B from ⟨hz, hvB⟩)).2.1
  · intro z hz y hy
    exact hroots (z, y) (hAB ⟨hz, (hV hy).1⟩).1

/-- Every root that is simple in the central fiber has a neighborhood whose
nearby roots are fixed by every parameter loop in one common open set. This
applies to the other roots of a fiber containing a quadratic critical root. -/
theorem exists_simple_root_neighborhood_fixed_by_loops {n : ℕ} (a : Point n)
    (p v : ℂ) (hzero : (fiberPolynomial a v).eval p = 0)
    (hregular : (familyPolynomial a).derivative.eval p ≠ 0)
    (W : Set ℂ) (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ A V : Set ℂ,
      IsOpen A ∧ p ∈ A ∧ A ⊆ W ∧ IsOpen V ∧ v ∈ V ∧
      ∀ (y : RegularParameter a) (γ : Path y y) (r : RootFiber a y),
        r.1 ∈ A → (∀ t, (γ t).1 ∈ V) → rootMonodromy a y (.mk γ) r = r := by
  have hzero' : (familyPolynomial a).eval p + (-1 : ℂ) ^ n * v = 0 := by
    simpa [fiberPolynomial] using hzero
  obtain ⟨b, A, V, hA, hpA, hAW, hV, hvV, hb, hbv, hbA, hchart⟩ :=
    exists_simple_root_chart (familyPolynomial a) p v ((-1 : ℂ) ^ n)
      hzero' hregular W hW hpW
  refine ⟨A, V, hA, hpA, hAW, hV, hvV, ?_⟩
  intro y γ r hrA hγ
  apply rootMonodromy_fixes_of_continuous_branch a γ r V b
  · exact fun y hy ↦ (hb y hy).continuousAt.continuousWithinAt
  · exact hγ
  · intro y hy
    simpa [fiberPolynomial] using (hchart (b y) (hbA y hy) y hy).mpr rfl
  · have hyV : y.1 ∈ V := by simpa using hγ 0
    exact ((hchart r.1 hrA y.1 hyV).mp (by simpa [fiberPolynomial] using r.2)).symm

/-- Finitely many simple central roots have fixed-monodromy neighborhoods
over one common open parameter set. -/
theorem exists_finite_simple_root_neighborhoods_fixed_by_loops
    {ι : Type*} [Finite ι] {n : ℕ} (a : Point n)
    (p : ι → ℂ) (v : ℂ)
    (hzero : ∀ i, (fiberPolynomial a v).eval (p i) = 0)
    (hregular : ∀ i, (familyPolynomial a).derivative.eval (p i) ≠ 0) :
    ∃ (A : ι → Set ℂ) (V : Set ℂ),
      (∀ i, IsOpen (A i) ∧ p i ∈ A i) ∧ IsOpen V ∧ v ∈ V ∧
      ∀ (i : ι) (y : RegularParameter a) (γ : Path y y) (r : RootFiber a y),
        r.1 ∈ A i → (∀ t, (γ t).1 ∈ V) → rootMonodromy a y (.mk γ) r = r := by
  classical
  choose A V hA hpA _ hV hvV hfix using fun i ↦
    exists_simple_root_neighborhood_fixed_by_loops a (p i) v (hzero i) (hregular i)
      Set.univ isOpen_univ (Set.mem_univ _)
  refine ⟨A, ⋂ i, V i, fun i ↦ ⟨hA i, hpA i⟩,
    isOpen_iInter_of_finite hV, Set.mem_iInter.mpr hvV, ?_⟩
  intro i y γ r hr hγ
  exact hfix i y γ r hr (fun t ↦ Set.mem_iInter.mp (hγ t) i)

/-- If only one central root can be critical, all nearby monodromy support
is confined to any prescribed open neighborhood of that root. Closedness of
the polynomial map ensures that the local root neighborhoods exhaust the
whole nearby fiber; the conclusion concerns every other root. -/
theorem exists_neighborhood_monodromy_fixes_outside {n : ℕ} (a : Point n)
    (hn : 1 ≤ n) (p v : ℂ)
    (hregular : ∀ q, (fiberPolynomial a v).eval q = 0 → q ≠ p →
      (familyPolynomial a).derivative.eval q ≠ 0)
    (W : Set ℂ) (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ V : Set ℂ, IsOpen V ∧ v ∈ V ∧
      ∀ (y : RegularParameter a) (γ : Path y y) (r : RootFiber a y),
        r.1 ∉ W → (∀ t, (γ t).1 ∈ V) → rootMonodromy a y (.mk γ) r = r := by
  classical
  let Other := {q : ℂ // (fiberPolynomial a v).eval q = 0 ∧ q ≠ p}
  have hfinite : ({q : ℂ | (fiberPolynomial a v).eval q = 0 ∧ q ≠ p}).Finite :=
    (Polynomial.finite_setOf_isRoot (fiberPolynomial_monic a hn v).ne_zero).subset
      (fun _ hq ↦ hq.1)
  letI : Finite Other := hfinite
  obtain ⟨A, V₀, hA, hV₀, hvV₀, hfix⟩ :=
    exists_finite_simple_root_neighborhoods_fixed_by_loops a (fun q : Other ↦ q.1) v
      (fun q ↦ q.2.1) (fun q ↦ hregular q.1 q.2.1 q.2.2)
  let U := W ∪ ⋃ q : Other, A q
  have hU : IsOpen U := hW.union (isOpen_iUnion fun q ↦ (hA q).1)
  have hcover : ∀ q, (parameterPolynomial a).eval q = v → q ∈ U := by
    intro q hq
    by_cases hqp : q = p
    · subst q
      exact Or.inl hpW
    · exact Or.inr (Set.mem_iUnion.mpr
        ⟨⟨q, (fiberPolynomial_eval_eq_zero_iff_parameter a v q).mpr hq, hqp⟩,
          (hA ⟨q, (fiberPolynomial_eval_eq_zero_iff_parameter a v q).mpr hq, hqp⟩).2⟩)
  have hnear : ∀ᶠ y in 𝓝 v, ∀ q, (parameterPolynomial a).eval q = y → q ∈ U :=
    (parameterPolynomial a).isClosedMap_eval.eventually_nhds_fiber v
      (fun q hq ↦ hU.mem_nhds (hcover q hq))
  have hnearV₀ : ∀ᶠ y in 𝓝 v, y ∈ V₀ := hV₀.mem_nhds hvV₀
  obtain ⟨V, hV, hVOpen, hvV⟩ := mem_nhds_iff.mp (hnearV₀.and hnear)
  refine ⟨V, hVOpen, hvV, ?_⟩
  intro y γ r hrW hγ
  have hyV : y.1 ∈ V := by simpa using hγ 0
  have hrU : r.1 ∈ U := (hV hyV).2 r.1
    ((fiberPolynomial_eval_eq_zero_iff_parameter a y.1 r.1).mp r.2)
  rcases hrU with h | h
  · exact (hrW h).elim
  · obtain ⟨q, hq⟩ := Set.mem_iUnion.mp h
    exact hfix q y γ r hq (fun t ↦ (hV (hγ t)).1)

end
end PermutohedronCover
