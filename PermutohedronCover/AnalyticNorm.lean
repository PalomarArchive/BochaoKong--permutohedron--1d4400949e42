import PermutohedronCover.Hyperplanes
import PermutohedronCover.NormPolynomial
import PermutohedronCover.OrderedRootCover
import PermutohedronCover.RootCover
import PermutohedronCover.OrderedCoverTopology

/-! Analytic continuation tools for the symmetric norm argument. The hypotheses
below are local analyticity in genuine topological charts; no conclusion about
monodromy or irreducibility is built into an auxiliary structure. -/
namespace PermutohedronCover
noncomputable section
open Set Filter
open scoped Topology BigOperators

/-- A finite product of analytic germs is zero only if one of its factors is
zero as a germ. This is stronger than choosing a factor at a single point. -/
theorem analytic_prod_eventually_zero {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (z : ℂ) (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z)
    (hzero : ∀ᶠ w in 𝓝 z, ∏ i ∈ s, f i w = 0) :
    ∃ i ∈ s, ∀ᶠ w in 𝓝 z, f i w = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hh : (1 : ℂ) = 0 := by simpa using (mem_of_mem_nhds hzero)
    exact (one_ne_zero hh).elim
  | @insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, AnalyticAt ℂ (f j) z :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hprod := s.analyticAt_fun_prod hfs
    have hz : analyticOrderAt (f i * (fun w => ∏ j ∈ s, f j w)) z = ⊤ := by
      apply analyticOrderAt_eq_top.mpr
      simpa [Finset.prod_insert hi] using hzero
    rw [analyticOrderAt_mul hfi hprod, ENat.add_eq_top] at hz
    rcases hz with hz | hz
    · exact ⟨i, Finset.mem_insert_self _ _, analyticOrderAt_eq_top.mp hz⟩
    · obtain ⟨j, hj, hgj⟩ := ih hfs (analyticOrderAt_eq_top.mp hz)
      exact ⟨j, Finset.mem_insert_of_mem hj, hgj⟩

/-- The points where a function vanishes as a germ form an open and closed set
on a space with one-dimensional analytic coordinate charts. The chart condition
is stated directly using open partial homeomorphisms. -/
theorem isClopen_zeroGerm_of_analytic_charts {X : Type*} [TopologicalSpace X]
    (f : X → ℂ)
    (hcharts : ∀ x, ∃ e : OpenPartialHomeomorph X ℂ,
      x ∈ e.source ∧ AnalyticAt ℂ (f ∘ e.symm) (e x)) :
    IsClopen {x | ∀ᶠ y in 𝓝 x, f y = 0} := by
  refine ⟨?_, isOpen_setOf_eventually_nhds⟩
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨e, hex, heanalytic⟩ := hcharts x
  obtain ⟨r, hr, hball⟩ := heanalytic.exists_ball_analyticOnNhd
  have hsource : ∀ᶠ y in 𝓝 x, y ∈ e.source := e.open_source.mem_nhds hex
  have hneigh : ∀ᶠ y in 𝓝 x,
      y ∈ e.source ∧ e y ∈ Metric.ball (e x) r :=
    hsource.and
      ((e.continuousAt hex).eventually (Metric.ball_mem_nhds (e x) hr))
  obtain ⟨y, hyzero, hysource, hyball⟩ :=
    ((mem_closure_iff_frequently.mp hx).and_eventually hneigh).exists
  have hychart : (f ∘ e.symm) =ᶠ[𝓝 (e y)] 0 :=
    (e.eventually_nhds' (fun y => f y = 0) hysource).mpr hyzero
  have hballzero := hball.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (e x) r).isPreconnected hyball hychart
  apply (e.eventually_nhds' (fun y => f y = 0) hex).mp
  filter_upwards [Metric.ball_mem_nhds (e x) hr] with z hz
  exact hballzero hz

/-- Identity continuation across analytic charts on any preconnected total
space, including an ordered-root cover once its analytic charts are supplied. -/
theorem eq_zero_of_preconnected_analytic_charts {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (f : X → ℂ)
    (hcharts : ∀ x, ∃ e : OpenPartialHomeomorph X ℂ,
      x ∈ e.source ∧ AnalyticAt ℂ (f ∘ e.symm) (e x))
    {x₀ : X} (hzero : ∀ᶠ y in 𝓝 x₀, f y = 0) : f = 0 := by
  have hclopen := isClopen_zeroGerm_of_analytic_charts f hcharts
  have hall := hclopen.eq_univ ⟨x₀, hzero⟩
  funext x
  have hx : x ∈ {x | ∀ᶠ y in 𝓝 x, f y = 0} := by rw [hall]; trivial
  change ∀ᶠ y in 𝓝 x, f y = 0 at hx
  change f x = 0
  exact @mem_of_mem_nhds X _ x {y | f y = 0} hx

/-- Analytic vanishing as a germ is preserved along an actual continuous path
in the charted total space. -/
theorem zeroGerm_of_path_analytic_charts {X : Type*} [TopologicalSpace X]
    (f : X → ℂ)
    (hcharts : ∀ x, ∃ e : OpenPartialHomeomorph X ℂ,
      x ∈ e.source ∧ AnalyticAt ℂ (f ∘ e.symm) (e x))
    {x y : X} (p : Path x y) (hzero : ∀ᶠ z in 𝓝 x, f z = 0) :
    ∀ᶠ z in 𝓝 y, f z = 0 :=
  (isClopen_zeroGerm_of_analytic_charts f hcharts).connectedComponent_subset hzero
    (pathComponent_subset_component x (show y ∈ pathComponent x from ⟨p⟩))

/-- In particular, continuation of a zero germ gives zero at the endpoint. -/
theorem zero_at_path_endpoint_of_analytic_charts {X : Type*} [TopologicalSpace X]
    (f : X → ℂ)
    (hcharts : ∀ x, ∃ e : OpenPartialHomeomorph X ℂ,
      x ∈ e.source ∧ AnalyticAt ℂ (f ∘ e.symm) (e x))
    {x y : X} (p : Path x y) (hzero : ∀ᶠ z in 𝓝 x, f z = 0) : f y = 0 :=
  @mem_of_mem_nhds X _ y {z | f z = 0}
    (zeroGerm_of_path_analytic_charts f hcharts p hzero)

/-- Complexifying a real affine equation does not change membership. -/
theorem complex_affineEquation_eq_zero_iff {n : ℕ} (b x : Point n) (c : ℝ) :
    ((∑ i, (b i : ℂ) * (x i : ℂ)) - (c : ℂ) = 0) ↔
      x ∈ hyperplaneCarrier b c := by
  change ((∑ i, (b i : ℂ) * (x i : ℂ)) - (c : ℂ) = 0) ↔ (∑ i, b i * x i = c)
  rw [sub_eq_zero]
  norm_cast

/-- An affine form in locally analytic tuple coordinates is analytic. -/
theorem analyticAt_affine_form {n : ℕ} (b : Fin n → ℂ) (c : ℂ)
    (g : ℂ → Fin n → ℂ) {z : ℂ}
    (hg : ∀ i, AnalyticAt ℂ (fun w => g w i) z) :
    AnalyticAt ℂ (fun w => (∑ i, b i * g w i) - c) z := by
  apply AnalyticAt.sub _ analyticAt_const
  exact Finset.univ.analyticAt_fun_sum (fun i _ => analyticAt_const.mul (hg i))

/-- A zero affine germ transported by genuine paths to all permutation vertices
would contradict admissibility. The path and chart hypotheses are explicit
geometric inputs, to be supplied by ordered-root covering theory. -/
theorem affine_germ_not_zero_of_paths_to_vertices {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 0 < n) {a : Point n} (ha : Function.Injective a)
    (H : AffineHyperplane n) (hH : IsAdmissible a H)
    (coordinates : X → Fin n → ℂ)
    (hcharts : ∀ x, ∃ e : OpenPartialHomeomorph X ℂ,
      x ∈ e.source ∧ ∀ i, AnalyticAt ℂ
        (fun z => coordinates (e.symm z) i) (e x))
    (v : Equiv.Perm (Fin n) → X)
    (hv : ∀ σ i, coordinates (v σ) i = (a (σ i) : ℂ))
    {x : X} (hpaths : ∀ σ, Nonempty (Path x (v σ))) :
    ¬ (∀ᶠ y in 𝓝 x, (∑ i, (H.normal i : ℂ) * coordinates y i) -
      (H.constant : ℂ) = 0) := by
  intro hzero
  apply hH
  apply hyperplane_eq_ambient_of_vertexSet_subset hn ha H
  rintro y ⟨σ, rfl⟩
  have hchartscalar : ∀ x, ∃ e : OpenPartialHomeomorph X ℂ,
      x ∈ e.source ∧ AnalyticAt ℂ
        ((fun y => (∑ i, (H.normal i : ℂ) * coordinates y i) -
          (H.constant : ℂ)) ∘ e.symm) (e x) := by
    intro x
    obtain ⟨e, hex, he⟩ := hcharts x
    exact ⟨e, hex, analyticAt_affine_form _ _ _ he⟩
  obtain ⟨p⟩ := hpaths σ
  have hh := zero_at_path_endpoint_of_analytic_charts
    (fun y => (∑ i, (H.normal i : ℂ) * coordinates y i) - (H.constant : ℂ))
    hchartscalar p hzero
  simp only [hv] at hh
  exact (complex_affineEquation_eq_zero_iff H.normal (permute a σ) H.constant).mp hh

/-- The symmetric norm is nonzero once a genuine analytic root-configuration
space supplies charts and paths to all original vertices. This theorem exposes
exactly the geometric inputs still to be discharged by the covering and
monodromy construction; it assumes no nonvanishing or irreducibility statement. -/
theorem hyperplaneNorm_ne_zero_of_charts_and_vertex_paths
    {X : Type*} [TopologicalSpace X] {n : ℕ} {a : Point (n + 1)}
    (ha : Function.Injective a) (H : AffineHyperplane (n + 1))
    (hH : IsAdmissible a H) (coordinates : X → Fin (n + 1) → ℂ)
    (parameter : X → ℂ)
    (hfactor : ∀ x, (∏ i, (Polynomial.X - Polynomial.C (coordinates x i))) =
      fiberPolynomial a (parameter x))
    (hcharts : ∀ x, ∃ e : OpenPartialHomeomorph X ℂ,
      x ∈ e.source ∧ ∀ i, AnalyticAt ℂ
        (fun z => coordinates (e.symm z) i) (e x))
    (v : Equiv.Perm (Fin (n + 1)) → X)
    (hv : ∀ σ i, coordinates (v σ) i = (a (σ i) : ℂ))
    (hpaths : ∀ σ, Nonempty (Path (v (Equiv.refl _)) (v σ))) :
    hyperplaneNorm a H ≠ 0 := by
  classical
  intro hQ
  let x₀ := v (Equiv.refl _)
  obtain ⟨e, hex, he⟩ := hcharts x₀
  let f : Equiv.Perm (Fin (n + 1)) → ℂ → ℂ := fun σ z =>
    (∑ i, (H.normal i : ℂ) * coordinates (e.symm z) (σ i)) - (H.constant : ℂ)
  have hf (σ : Equiv.Perm (Fin (n + 1))) : AnalyticAt ℂ (f σ) (e x₀) :=
    analyticAt_affine_form _ _ _ (fun i => he (σ i))
  have hprod : ∀ᶠ z in 𝓝 (e x₀), ∏ σ, f σ z = 0 := by
    apply Filter.Eventually.of_forall
    intro z
    have hh := hyperplaneNorm_eval_eq_product a H (coordinates (e.symm z))
      (parameter (e.symm z)) (hfactor (e.symm z))
    rw [hQ, Polynomial.eval_zero] at hh
    exact hh.symm
  obtain ⟨σ, _, hσzero⟩ := analytic_prod_eventually_zero Finset.univ f (e x₀)
    (fun σ _ => hf σ) hprod
  have hzeroX : ∀ᶠ y in 𝓝 x₀,
      (∑ i, (H.normal i : ℂ) * coordinates y (σ i)) - (H.constant : ℂ) = 0 :=
    (e.eventually_nhds' _ hex).mp hσzero
  apply affine_germ_not_zero_of_paths_to_vertices (Nat.succ_pos _) ha H hH
    (fun y i => coordinates y (σ i)) ?_
    (fun τ => v (σ.symm.trans τ)) ?_ (fun τ => hpaths (σ.symm.trans τ)) hzeroX
  · intro y
    obtain ⟨d, hyd, hd⟩ := hcharts y
    exact ⟨d, hyd, fun i => hd (σ i)⟩
  · intro τ i
    simp only [hv, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- The unbranched product parameter used as the original vertex fiber. -/
def originalRootParameter {n : ℕ} (a : Point n) (ha : Function.Injective a) :
    {y : ℂ // y ∉ criticalValueSet a} :=
  ⟨∏ i, (a i : ℂ), product_not_mem_criticalValueSet ha⟩

/-- An original permutation vertex as a point of the actual ordered-root space. -/
def originalOrderedVertex {n : ℕ} (a : Point n) (ha : Function.Injective a)
    (σ : Equiv.Perm (Fin n)) : OrderedRootSpace a := by
  refine ⟨fun i => (a (σ i) : ℂ), ?_, ?_⟩
  · intro k _ _
    exact elementarySymmetric_permute (fun i => (a i : ℂ)) σ k
  · change elementarySymmetric ((fun i => (a i : ℂ)) ∘ σ) n ∉ criticalValueSet a
    rw [elementarySymmetric_permute, elementarySymmetric_top]
    exact product_not_mem_criticalValueSet ha

@[simp] theorem originalOrderedVertex_apply {n : ℕ} (a : Point n)
    (ha : Function.Injective a) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (originalOrderedVertex a ha σ).val i = (a (σ i) : ℂ) := rfl

@[simp] theorem originalOrderedVertex_projection {n : ℕ} (a : Point n)
    (ha : Function.Injective a) (σ : Equiv.Perm (Fin n)) :
    orderedRootProjection a (originalOrderedVertex a ha σ) = originalRootParameter a ha := by
  apply Subtype.ext
  change elementarySymmetric ((fun i => (a i : ℂ)) ∘ σ) n = ∏ i, (a i : ℂ)
  rw [elementarySymmetric_permute, elementarySymmetric_top]

/-- Every point of the ordered-root total space supplies the exact polynomial
factorization needed by the symmetric norm identity. -/
theorem orderedRootSpace_factorization {n : ℕ} (a : Point n)
    (x : OrderedRootSpace a) :
    (∏ i, (Polynomial.X - Polynomial.C (x.val i))) =
      fiberPolynomial a (orderedRootProjection a x).val := by
  apply (prod_X_sub_C_eq_fiberPolynomial_iff a _ x.val).mpr
  exact ⟨x.property.1, rfl⟩

/-- The original vertex ordering as an equivalence onto the actual root fiber. -/
def originalRootOrdering {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (ha : Function.Injective a) (σ : Equiv.Perm (Fin n)) :
    OrderedPolynomialRoots n (fiberPolynomial a (originalRootParameter a ha).val) :=
  orderedRootsEquivTuple.symm
    (symmetricRootFiberEquivTuple a hn (originalRootParameter a ha).val
      (originalRootParameter a ha).property
      ⟨(originalOrderedVertex a ha σ).val,
        (originalOrderedVertex a ha σ).property.1,
        congrArg Subtype.val (originalOrderedVertex_projection a ha σ)⟩)

@[simp] theorem originalRootOrdering_apply {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (ha : Function.Injective a) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (originalRootOrdering a hn ha σ i).val = (a (σ i) : ℂ) := rfl

@[simp] theorem orderedRootPoint_originalRootOrdering {n : ℕ}
    (a : Point n) (hn : 1 ≤ n) (ha : Function.Injective a) (σ : Equiv.Perm (Fin n)) :
    orderedRootPoint a hn (originalRootParameter a ha) (originalRootOrdering a hn ha σ) =
      originalOrderedVertex a ha σ := by
  apply Subtype.ext
  rfl

/-- Full monodromy of the actual root covering gives genuine continuous paths
between every pair of original permutation vertices in the ordered-root space. -/
theorem original_vertices_joined_of_rootMonodromy_surjective {n : ℕ}
    (a : Point n) (hn : 1 ≤ n) (ha : Function.Injective a)
    (hmono : Function.Surjective (rootMonodromy a (originalRootParameter a ha)))
    (σ τ : Equiv.Perm (Fin n)) :
    Nonempty (Path (originalOrderedVertex a ha σ) (originalOrderedVertex a ha τ)) := by
  let e := originalRootOrdering a hn ha σ
  let f := originalRootOrdering a hn ha τ
  obtain ⟨ρ, hρ⟩ := orderedRootAction_transitive e f
  obtain ⟨γ, rfl⟩ := hmono ρ
  have hp := orderedRootPath_of_monodromy a hn (originalRootParameter a ha) e f ⟨γ, hρ⟩
  simpa only [e, f, orderedRootPoint_originalRootOrdering] using hp

/-- Full monodromy of the genuine root covering forces the specialized symmetric
norm to be nonzero for every admissible genuine hyperplane. The analytic charts,
identity continuation, ordered paths, and all vertex-factor identifications are
proved internally. -/
theorem hyperplaneNorm_ne_zero_of_full_rootMonodromy {n : ℕ} {a : Point (n + 1)}
    (ha : Function.Injective a) (H : AffineHyperplane (n + 1))
    (hH : IsAdmissible a H)
    (hmono : Function.Surjective (rootMonodromy a (originalRootParameter a ha))) :
    hyperplaneNorm a H ≠ 0 := by
  have hn : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  apply hyperplaneNorm_ne_zero_of_charts_and_vertex_paths ha H hH
    (fun x : OrderedRootSpace a => x.val)
    (fun x => (orderedRootProjection a x).val)
    (orderedRootSpace_factorization a) ?_
    (originalOrderedVertex a ha) (originalOrderedVertex_apply a ha) ?_
  · intro x
    obtain ⟨e, hx, _, he⟩ := exists_orderedRoot_analytic_chart a hn x
    exact ⟨e, hx, he⟩
  · intro σ
    exact original_vertices_joined_of_rootMonodromy_surjective a hn ha hmono _ σ

end
end PermutohedronCover
