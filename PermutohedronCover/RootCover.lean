import PermutohedronCover.OrderedRootCover

open Set Filter
open scoped Topology

namespace PermutohedronCover
noncomputable section

/-- Away from its critical values, every complex polynomial is an actual covering map. -/
theorem polynomial_isCoveringMapOn_regular (P : Polynomial ℂ) (U : Set ℂ)
    (hU : ∀ z, P.eval z ∈ U → P.derivative.eval z ≠ 0) :
    IsCoveringMapOn P.eval U := by
  apply P.isClosedMap_eval.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro y hy
    by_cases he : ∃ z, P.eval z = y
    · obtain ⟨z, hz⟩ := he
      have hn : P - Polynomial.C y ≠ 0 := by
        intro h
        have hP : P = Polynomial.C y := sub_eq_zero.mp h
        have := hU z (hz ▸ hy)
        simp [hP] at this
      simpa [Polynomial.IsRoot, sub_eq_zero, Set.preimage, Set.mem_singleton_iff] using Polynomial.finite_setOf_isRoot hn
    · have hf : P.eval ⁻¹' {y} = ∅ := by ext z; simp_all
      simp [hf]
  · intro z hz
    have hd := (P.hasStrictDerivAt z).hasStrictFDerivAt_equiv (hU z hz)
    exact ⟨hd.toOpenPartialHomeomorph P.eval,
      hd.mem_toOpenPartialHomeomorph_source, hd.toOpenPartialHomeomorph_coe⟩

/-- The base of the unbranched root cover, using the paper's signed branch values. -/
abbrev RegularParameter {n : ℕ} (a : Point n) := {y : ℂ // y ∉ criticalValueSet a}

/-- The polynomial mapping a root to its parameter in the paper's family. -/
def parameterPolynomial {n : ℕ} (a : Point n) : Polynomial ℂ :=
  Polynomial.C (-((-1 : ℂ)^n)⁻¹) * familyPolynomial a

lemma fiberPolynomial_eval_eq_zero_iff_parameter {n : ℕ} (a : Point n) (y z : ℂ) :
    (fiberPolynomial a y).eval z = 0 ↔ (parameterPolynomial a).eval z = y := by
  have hs : (-1 : ℂ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [fiberPolynomial, parameterPolynomial, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_mul]
  constructor
  · intro h
    apply (mul_left_cancel₀ hs)
    calc
      (-1 : ℂ)^n * (-((-1 : ℂ)^n)⁻¹ * (familyPolynomial a).eval z) =
          -(familyPolynomial a).eval z := by field_simp
      _ = (-1 : ℂ)^n * y := by linear_combination -h
  · intro h
    rw [← h]
    field_simp
    ring

/-- The total space records both the admissible parameter and one genuine root. -/
abbrev RootSpace {n : ℕ} (a : Point n) :=
  {yz : RegularParameter a × ℂ // (fiberPolynomial a yz.1.1).eval yz.2 = 0}

def rootProjection {n : ℕ} (a : Point n) : RootSpace a → RegularParameter a :=
  fun e => e.1.1

/-- The graph root space is homeomorphic to the preimage of the regular parameter set. -/
def rootSpaceHomeomorph {n : ℕ} (a : Point n) :
    RootSpace a ≃ₜ {z : ℂ // (parameterPolynomial a).eval z ∉ criticalValueSet a} where
  toFun e := ⟨e.1.2, by
    rw [(fiberPolynomial_eval_eq_zero_iff_parameter a _ _).mp e.2]
    exact e.1.1.2⟩
  invFun z := ⟨(⟨(parameterPolynomial a).eval z.1, z.2⟩, z.1),
    (fiberPolynomial_eval_eq_zero_iff_parameter a _ _).mpr rfl⟩
  left_inv e := by
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext ((fiberPolynomial_eval_eq_zero_iff_parameter a _ _).mp e.2)
    · rfl
  right_inv z := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact ((parameterPolynomial a).continuous.comp continuous_subtype_val).subtype_mk _
      |>.prodMk continuous_subtype_val

lemma parameterPolynomial_derivative_ne_zero {n : ℕ} (a : Point n) (z : ℂ)
    (hz : (parameterPolynomial a).eval z ∉ criticalValueSet a) :
    (parameterPolynomial a).derivative.eval z ≠ 0 := by
  have hs : (-1 : ℂ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  intro h
  have hF : (familyPolynomial a).derivative.eval z = 0 := by
    simpa [parameterPolynomial, hs] using h
  apply hz
  refine ⟨z, hF, ?_⟩
  simpa [fiberPolynomial] using (fiberPolynomial_eval_eq_zero_iff_parameter a ((parameterPolynomial a).eval z) z).mpr rfl

/-- The genuine projection from parameter-root pairs is a covering map. -/
theorem rootProjection_isCoveringMap {n : ℕ} (a : Point n) :
    IsCoveringMap (rootProjection a) := by
  have hc := polynomial_isCoveringMapOn_regular (parameterPolynomial a)
    (criticalValueSet a)ᶜ (parameterPolynomial_derivative_ne_zero a)
  have heq : ((criticalValueSet a)ᶜ.restrictPreimage (parameterPolynomial a).eval) ∘
      rootSpaceHomeomorph a = rootProjection a := by
    funext e
    exact Subtype.ext ((fiberPolynomial_eval_eq_zero_iff_parameter a _ _).mp e.2)
  rw [← heq]
  exact hc.isCoveringMap_restrictPreimage.comp_homeomorph (rootSpaceHomeomorph a)

/-- Analytic simple-root continuation is obtained from the analytic inverse function theorem. -/
theorem polynomial_exists_analytic_local_inverse (P : Polynomial ℂ) (z : ℂ)
    (hz : P.derivative.eval z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (P.eval z) ∧ g (P.eval z) = z ∧
      ∀ᶠ y in 𝓝 (P.eval z), P.eval (g y) = y := by
  have ha : AnalyticAt ℂ P.eval z := (AnalyticOnNhd.eval_polynomial P) z (Set.mem_univ z)
  have hd : deriv P.eval z ≠ 0 := by simpa only [Polynomial.deriv] using hz
  refine ⟨ha.hasStrictDerivAt.localInverse P.eval _ z hd,
    ha.analyticAt_localInverse hd, ?_, ha.hasStrictDerivAt.eventually_right_inverse hd⟩
  exact HasStrictFDerivAt.localInverse_apply_image ..

/-- Every root over an admissible parameter has an actual local analytic branch. -/
theorem exists_analytic_root_branch {n : ℕ} (a : Point n) (y : RegularParameter a)
    (z : ℂ) (hz : (fiberPolynomial a y.1).eval z = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g y.1 ∧ g y.1 = z ∧
      ∀ᶠ y' in 𝓝 y.1, (fiberPolynomial a y').eval (g y') = 0 := by
  have he := (fiberPolynomial_eval_eq_zero_iff_parameter a _ _).mp hz
  obtain ⟨g, hg, hgz, hroot⟩ := polynomial_exists_analytic_local_inverse
    (parameterPolynomial a) z
    (parameterPolynomial_derivative_ne_zero a z (he ▸ y.2))
  rw [he] at hg hgz hroot
  exact ⟨g, hg, hgz, hroot.mono fun y' hy' =>
    (fiberPolynomial_eval_eq_zero_iff_parameter a _ _).mpr hy'⟩

abbrev RootFiber {n : ℕ} (a : Point n) (y : RegularParameter a) :=
  {z : ℂ // (fiberPolynomial a y.1).eval z = 0}

/-- The topological fiber of the projection is exactly the set of roots. -/
def rootFiberEquiv {n : ℕ} (a : Point n) (y : RegularParameter a) :
    (rootProjection a ⁻¹' {y}) ≃ RootFiber a y where
  toFun e := ⟨e.1.1.2, by
    have he : e.1.1.1 = y := e.2
    simpa only [he] using e.1.2⟩
  invFun z := ⟨⟨(y, z.1), z.2⟩, rfl⟩
  left_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (show y = e.1.1.1 from e.2.symm) rfl
  right_inv z := rfl

/-- Root transport is the endpoint of Mathlib's actual unique covering lift. -/
def rootTransport {n : ℕ} (a : Point n) {x y : RegularParameter a}
    (γ : Path.Homotopic.Quotient x y) : RootFiber a x ≃ RootFiber a y :=
  (rootFiberEquiv a x).symm.trans
    ((Equiv.ofBijective ((rootProjection_isCoveringMap a).monodromy γ)
      ((rootProjection_isCoveringMap a).monodromy_bijective γ)).trans (rootFiberEquiv a y))

@[simp] lemma rootTransport_apply {n : ℕ} (a : Point n) {x y : RegularParameter a}
    (γ : Path.Homotopic.Quotient x y) (z : RootFiber a x) :
    rootTransport a γ z = rootFiberEquiv a y
      ((rootProjection_isCoveringMap a).monodromy γ ((rootFiberEquiv a x).symm z)) := rfl

@[simp] theorem rootTransport_refl {n : ℕ} (a : Point n) (x : RegularParameter a) :
    rootTransport a (Path.Homotopic.Quotient.refl x) = Equiv.refl _ := by
  ext z
  simp [rootTransport, IsCoveringMap.monodromy_refl]

theorem rootTransport_trans {n : ℕ} (a : Point n) {x y z : RegularParameter a}
    (γ : Path.Homotopic.Quotient x y) (δ : Path.Homotopic.Quotient y z) :
    rootTransport a (γ.trans δ) = (rootTransport a γ).trans (rootTransport a δ) := by
  ext r
  simp [IsCoveringMap.monodromy_trans_apply]

def rootPathTransport {n : ℕ} (a : Point n) {x y : RegularParameter a}
    (γ : Path x y) : RootFiber a x ≃ RootFiber a y :=
  rootTransport a (.mk γ)

theorem rootPathTransport_homotopic {n : ℕ} (a : Point n) {x y : RegularParameter a}
    {γ δ : Path x y} (h : γ.Homotopic δ) : rootPathTransport a γ = rootPathTransport a δ := by
  unfold rootPathTransport
  rw [Path.Homotopic.Quotient.eq.mpr h]

/-- The monodromy action on the n roots, defined by actual covering lifts. -/
def rootMonodromy {n : ℕ} (a : Point n) (y : RegularParameter a) :
    FundamentalGroup (RegularParameter a) y →* Equiv.Perm (RootFiber a y) :=
  (rootFiberEquiv a y).permCongrHom.toMonoidHom.comp
    ((rootProjection_isCoveringMap a).monodromyPerm y)

@[simp] theorem rootMonodromy_apply {n : ℕ} (a : Point n) (y : RegularParameter a)
    (γ : FundamentalGroup (RegularParameter a) y) (z : RootFiber a y) :
    rootMonodromy a y γ z = rootTransport a γ z := rfl

/-- A supplied genuine path in the root space computes transport by its endpoint. -/
theorem rootTransport_eq_of_lift {n : ℕ} (a : Point n)
    {x y : RegularParameter a} (γ : Path.Homotopic.Quotient x y)
    (r : RootFiber a x) (s : RootFiber a y)
    (Γ : Path ((rootFiberEquiv a x).symm r).1 ((rootFiberEquiv a y).symm s).1)
    (hΓ : (Path.Homotopic.Quotient.mk Γ).map
      ⟨rootProjection a, (rootProjection_isCoveringMap a).continuous⟩ =
      γ.cast ((rootFiberEquiv a x).symm r).2 ((rootFiberEquiv a y).symm s).2) :
    rootTransport a γ r = s := by
  have h := (rootProjection_isCoveringMap a).monodromy_eq_of_map_eq (.mk Γ) hΓ
  simpa using congrArg (rootFiberEquiv a y) h

@[simp] theorem rootTransport_symm {n : ℕ} (a : Point n) {x y : RegularParameter a}
    (γ : Path.Homotopic.Quotient x y) :
    rootTransport a γ.symm = (rootTransport a γ).symm := by
  apply Equiv.ext
  intro z
  apply (rootTransport a γ).injective
  change ((rootTransport a γ.symm).trans (rootTransport a γ)) z = _
  rw [← rootTransport_trans, Path.Homotopic.Quotient.symm_trans, rootTransport_refl]
  simp

/-- Transporting a local loop conjugates its root permutation by path transport. -/
theorem rootTransport_conjugate {n : ℕ} (a : Point n) {x y : RegularParameter a}
    (δ : Path.Homotopic.Quotient x y) (γ : Path.Homotopic.Quotient y y) :
    rootTransport a ((δ.trans γ).trans δ.symm) =
      ((rootTransport a δ).trans (rootTransport a γ)).trans (rootTransport a δ).symm := by
  rw [rootTransport_trans, rootTransport_trans, rootTransport_symm]

open unitInterval

/-- The root projection has precisely `n` sheets; fiber finiteness is explicit. -/
theorem rootProjection_finite_fiber {n : ℕ} (a : Point n) (y : RegularParameter a) :
    Finite (rootProjection a ⁻¹' {y}) := by
  letI := regularPolynomialRoot_finite a y.1 y.2
  exact Finite.of_equiv (RootFiber a y) (rootFiberEquiv a y).symm

theorem rootProjection_card_fiber {n : ℕ} (a : Point n) (y : RegularParameter a) :
    Nat.card (rootProjection a ⁻¹' {y}) = n := by
  rw [Nat.card_congr (rootFiberEquiv a y)]
  exact regularPolynomialRoot_card a y.1 y.2

/-- The root monodromy induces the separate action on the `n!` ordered fibers. -/
def orderedRootMonodromy {n : ℕ} (a : Point n) (y : RegularParameter a) :
    FundamentalGroup (RegularParameter a) y →*
      Equiv.Perm (OrderedPolynomialRoots n (fiberPolynomial a y.1)) :=
  orderedRootActionHom.comp (rootMonodromy a y)

@[simp] theorem orderedRootMonodromy_apply {n : ℕ} (a : Point n) (y : RegularParameter a)
    (γ : FundamentalGroup (RegularParameter a) y)
    (e : OrderedPolynomialRoots n (fiberPolynomial a y.1)) (i : Fin n) :
    orderedRootMonodromy a y γ e i = rootMonodromy a y γ (e i) := rfl

/-- A continuous solution of the root equation along a path is its unique root lift. -/
theorem rootPathTransport_apply_eq_of_lift {n : ℕ} (a : Point n)
    {x y : RegularParameter a} (γ : Path x y) (z : RootFiber a x)
    (f : I → ℂ) (hf : Continuous f) (hf0 : f 0 = z.1)
    (hroot : ∀ t, (fiberPolynomial a (γ t).1).eval (f t) = 0) :
    (rootPathTransport a γ z).1 = f 1 := by
  let s : RootFiber a y := ⟨f 1, by simpa using hroot 1⟩
  let Γ : Path ((rootFiberEquiv a x).symm z).1 ((rootFiberEquiv a y).symm s).1 :=
    { toContinuousMap := ⟨fun t => ⟨(γ t, f t), hroot t⟩,
        (γ.continuous.prodMk hf).subtype_mk _⟩
      source' := Subtype.ext (Prod.ext γ.source hf0)
      target' := Subtype.ext (Prod.ext γ.target rfl) }
  have he : Γ.map (rootProjection_isCoveringMap a).continuous = γ := by
    ext t
    rfl
  have hq : (Path.Homotopic.Quotient.mk Γ).map
      ⟨rootProjection a, (rootProjection_isCoveringMap a).continuous⟩ =
      (Path.Homotopic.Quotient.mk γ).cast
        ((rootFiberEquiv a x).symm z).2 ((rootFiberEquiv a y).symm s).2 := by
    rw [← Path.Homotopic.Quotient.mk_map, he]
    rfl
  exact congrArg Subtype.val (rootTransport_eq_of_lift a (.mk γ) z s Γ hq)

/-- A monic degree-`n` polynomial is exhausted by any `n` distinct roots. -/
theorem polynomial_roots_complete_of_injective {n : ℕ} (P : Polynomial ℂ)
    (hmonic : P.Monic) (hdegree : P.natDegree = n) (x : Fin n → ℂ)
    (hinj : Function.Injective x) (hroot : ∀ i, P.eval (x i) = 0) :
    ∀ z, P.eval z = 0 ↔ ∃ i, x i = z := by
  have hdvd : (∏ i, (Polynomial.X - Polynomial.C (x i))) ∣ P := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact Polynomial.pairwise_coprime_X_sub_C hinj hij
    · intro i _
      exact Polynomial.dvd_iff_isRoot.mpr (hroot i)
  have hprod : (∏ i, (Polynomial.X - Polynomial.C (x i))) = P := by
    apply (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (Polynomial.monic_prod_X_sub_C x Finset.univ) hmonic hdvd ?_).symm
    rw [hdegree, Polynomial.natDegree_prod_of_monic _ _
      (fun i _ => Polynomial.monic_X_sub_C (x i))]
    simp
  intro z
  rw [← hprod]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
  exact exists_congr fun _ => eq_comm

/-- All roots admit simultaneous analytic labels near every regular parameter.
The labels are distinct and exhaust every nearby polynomial fiber. -/
theorem exists_analytic_root_enumeration {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (y : RegularParameter a) :
    ∃ g : Fin n → ℂ → ℂ,
      (∀ i, AnalyticAt ℂ (g i) y.1 ∧ g i y.1 = (fiberRootEnumeration a y.1 y.2 i).1) ∧
      ∀ᶠ y' in 𝓝 y.1, Function.Injective (fun i => g i y') ∧
        (∀ i, AnalyticAt ℂ (g i) y') ∧
        ∀ z, (fiberPolynomial a y').eval z = 0 ↔ ∃ i, g i y' = z := by
  classical
  have hb (i : Fin n) := exists_analytic_root_branch a y
    (fiberRootEnumeration a y.1 y.2 i).1 (fiberRootEnumeration a y.1 y.2 i).2
  choose g hg hgy hroot using hb
  have hg0 : Function.Injective (fun i => g i y.1) := by
    intro i j hij
    apply (fiberRootEnumeration a y.1 y.2).injective
    exact Subtype.ext (by simpa only [hgy] using hij)
  have hne : ∀ᶠ y' in 𝓝 y.1, ∀ i j, i ≠ j → g i y' ≠ g j y' := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
    · have hc := ((hg i).continuousAt.sub (hg j).continuousAt).eventually_ne
        (sub_ne_zero.mpr (fun h => hij (hg0 h)))
      exact hc.mono fun y' hy' _ => sub_ne_zero.mp hy'
  have hall := Filter.eventually_all.mpr hroot
  have hana := Filter.eventually_all.mpr (fun i => (hg i).eventually_analyticAt)
  refine ⟨g, fun i => ⟨hg i, hgy i⟩, ?_⟩
  filter_upwards [hne, hall, hana] with y' hne' hall' hana'
  have hi : Function.Injective (fun i => g i y') := by
    intro i j he
    by_contra hn
    exact hne' i j hn he
  exact ⟨hi, hana', polynomial_roots_complete_of_injective (fiberPolynomial a y')
    (fiberPolynomial_monic a hn y') (fiberPolynomial_natDegree a y') (fun i => g i y') hi hall'⟩

/-- A complete collection of distinct roots gives the monic factorization. -/
theorem polynomial_eq_prod_of_injective_roots {n : ℕ} (P : Polynomial ℂ)
    (hmonic : P.Monic) (hdegree : P.natDegree = n) (x : Fin n → ℂ)
    (hinj : Function.Injective x) (hroot : ∀ i, P.eval (x i) = 0) :
    (∏ i, (Polynomial.X - Polynomial.C (x i))) = P := by
  have hdvd : (∏ i, (Polynomial.X - Polynomial.C (x i))) ∣ P := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact Polynomial.pairwise_coprime_X_sub_C hinj hij
    · intro i _
      exact Polynomial.dvd_iff_isRoot.mpr (hroot i)
  apply (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (Polynomial.monic_prod_X_sub_C x Finset.univ) hmonic hdvd ?_).symm
  rw [hdegree, Polynomial.natDegree_prod_of_monic _ _
    (fun i _ => Polynomial.monic_X_sub_C (x i))]
  simp

/-- Simultaneous analytic branches can be prescribed in any initial root ordering. -/
theorem exists_analytic_root_tuple_through {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (y : RegularParameter a) (x : Fin n → ℂ) (hinj : Function.Injective x)
    (hroot : ∀ i, (fiberPolynomial a y.1).eval (x i) = 0) :
    ∃ g : Fin n → ℂ → ℂ,
      (∀ i, AnalyticAt ℂ (g i) y.1 ∧ g i y.1 = x i) ∧
      ∀ᶠ y' in 𝓝 y.1,
        (∏ i, (Polynomial.X - Polynomial.C (g i y'))) = fiberPolynomial a y' := by
  classical
  obtain ⟨g, hg, hall⟩ := exists_analytic_root_enumeration a hn y
  let φ : Fin n → Fin n := fun i =>
    (fiberRootEnumeration a y.1 y.2).symm ⟨x i, hroot i⟩
  have hφ : Function.Injective φ := by
    intro i j hij
    apply hinj
    exact congrArg Subtype.val ((fiberRootEnumeration a y.1 y.2).symm.injective hij)
  refine ⟨fun i => g (φ i), ?_, ?_⟩
  · intro i
    refine ⟨(hg (φ i)).1, (hg (φ i)).2.trans ?_⟩
    exact congrArg Subtype.val ((fiberRootEnumeration a y.1 y.2).apply_symm_apply ⟨x i, hroot i⟩)
  · filter_upwards [hall] with y' hy'
    apply polynomial_eq_prod_of_injective_roots (fiberPolynomial a y')
      (fiberPolynomial_monic a hn y') (fiberPolynomial_natDegree a y')
      (fun i => g (φ i) y') (hy'.1.comp hφ)
    intro i
    exact (hy'.2.2 _).mpr ⟨φ i, rfl⟩

/-- Root monodromy expressed in the fixed complete enumeration of the `n` roots. -/
def labelledRootMonodromy {n : ℕ} (a : Point n) (y : RegularParameter a) :
    FundamentalGroup (RegularParameter a) y →* Equiv.Perm (Fin n) :=
  (fiberRootEnumeration a y.1 y.2).symm.permCongrHom.toMonoidHom.comp (rootMonodromy a y)

@[simp] theorem labelledRootMonodromy_apply {n : ℕ} (a : Point n) (y : RegularParameter a)
    (γ : FundamentalGroup (RegularParameter a) y) (i : Fin n) :
    labelledRootMonodromy a y γ i = (fiberRootEnumeration a y.1 y.2).symm
      (rootMonodromy a y γ (fiberRootEnumeration a y.1 y.2 i)) := rfl

/-- The actual unique covering lift, retaining parameter and root coordinates. -/
def rootLift {n : ℕ} (a : Point n) {x y : RegularParameter a}
    (γ : Path x y) (z : RootFiber a x) : C(I, RootSpace a) :=
  (rootProjection_isCoveringMap a).liftPath γ ((rootFiberEquiv a x).symm z).1 γ.source

@[simp] theorem rootLift_base {n : ℕ} (a : Point n) {x y : RegularParameter a}
    (γ : Path x y) (z : RootFiber a x) (t : I) :
    (rootLift a γ z t).1.1 = γ t :=
  congrFun ((rootProjection_isCoveringMap a).liftPath_lifts γ ((rootFiberEquiv a x).symm z).1 γ.source) t

@[simp] theorem rootLift_zero {n : ℕ} (a : Point n) {x y : RegularParameter a}
    (γ : Path x y) (z : RootFiber a x) :
    (rootLift a γ z 0).1.2 = z.1 :=
  congrArg (fun e : RootSpace a => e.1.2)
    ((rootProjection_isCoveringMap a).liftPath_zero γ ((rootFiberEquiv a x).symm z).1 γ.source)

 theorem rootLift_root {n : ℕ} (a : Point n) {x y : RegularParameter a}
    (γ : Path x y) (z : RootFiber a x) (t : I) :
    (fiberPolynomial a (γ t).1).eval (rootLift a γ z t).1.2 = 0 := by
  have h := (rootLift a γ z t).2
  simpa only [rootLift_base] using h

 theorem rootLift_continuous_coordinate {n : ℕ} (a : Point n) {x y : RegularParameter a}
    (γ : Path x y) (z : RootFiber a x) :
    Continuous (fun t => (rootLift a γ z t).1.2) := by
  exact continuous_snd.comp (continuous_subtype_val.comp (rootLift a γ z).continuous)

@[simp] theorem rootLift_one {n : ℕ} (a : Point n) {x y : RegularParameter a}
    (γ : Path x y) (z : RootFiber a x) :
    (rootLift a γ z 1).1.2 = (rootPathTransport a γ z).1 := by
  exact (rootPathTransport_apply_eq_of_lift a γ z (fun t => (rootLift a γ z t).1.2)
    (rootLift_continuous_coordinate a γ z) (rootLift_zero a γ z)
    (rootLift_root a γ z)).symm

/-- Distinct roots lift to distinct roots at every point of the path. -/
theorem rootLift_injective {n : ℕ} (a : Point n) {x y : RegularParameter a}
    (γ : Path x y) (t : I) :
    Function.Injective (fun z : RootFiber a x => (rootLift a γ z t).1.2) := by
  intro z w hzw
  have ht : rootLift a γ z t = rootLift a γ w t := by
    apply Subtype.ext
    exact Prod.ext (by simp) hzw
  have he : (rootLift a γ z : I → RootSpace a) = rootLift a γ w :=
    (rootProjection_isCoveringMap a).eq_of_comp_eq
      (rootLift a γ z).continuous (rootLift a γ w).continuous
      (by funext s; exact (rootLift_base a γ z s).trans (rootLift_base a γ w s).symm) t ht
  apply Subtype.ext
  have h := congrArg (fun e : RootSpace a => e.1.2) (congrFun he 0)
  simpa only [rootLift_zero] using h

/-- An ordered root fiber realized as a point of the paper's symmetric-coordinate space. -/
def orderedRootPoint {n : ℕ} (a : Point n) (hn : 1 ≤ n) (y : RegularParameter a)
    (e : OrderedPolynomialRoots n (fiberPolynomial a y.1)) : OrderedRootSpace a :=
  let x := (symmetricRootFiberEquivTuple a hn y.1 y.2).symm (orderedRootsEquivTuple e)
  ⟨x.1, x.2.1, by rw [x.2.2]; exact y.2⟩

@[simp] theorem orderedRootPoint_apply {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (y : RegularParameter a) (e : OrderedPolynomialRoots n (fiberPolynomial a y.1))
    (i : Fin n) : (orderedRootPoint a hn y e).1 i = (e i).1 := rfl

@[simp] theorem orderedRootPoint_projection {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (y : RegularParameter a) (e : OrderedPolynomialRoots n (fiberPolynomial a y.1)) :
    orderedRootProjection a (orderedRootPoint a hn y e) = y := by
  exact Subtype.ext ((symmetricRootFiberEquivTuple a hn y.1 y.2).symm
    (orderedRootsEquivTuple e)).2.2

/-- Pointwise root transport produces a genuine path of ordered root tuples. -/
def orderedRootPathLift {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    {x y : RegularParameter a} (γ : Path x y)
    (e : OrderedPolynomialRoots n (fiberPolynomial a x.1)) :
    Path (orderedRootPoint a hn x e)
      (orderedRootPoint a hn y (e.trans (rootPathTransport a γ))) := by
  let f : I → Fin n → ℂ := fun t i => (rootLift a γ (e i) t).1.2
  have hf (t : I) :
      (∏ i, (Polynomial.X - Polynomial.C (f t i))) = fiberPolynomial a (γ t).1 := by
    exact polynomial_eq_prod_of_injective_roots (fiberPolynomial a (γ t).1)
      (fiberPolynomial_monic a hn _) (fiberPolynomial_natDegree a _)
      (f t) ((rootLift_injective a γ t).comp e.injective)
      (fun i => rootLift_root a γ (e i) t)
  have hsym (t : I) :
      (∀ k, 1 ≤ k → k < n → elementarySymmetric (f t) k =
        elementarySymmetric (fun i => (a i : ℂ)) k) ∧
      elementarySymmetric (f t) n = (γ t).1 :=
    (prod_X_sub_C_eq_fiberPolynomial_iff a _ _).mp (hf t)
  refine
    { toContinuousMap := ⟨fun t => ⟨f t, (hsym t).1, ?_⟩, ?_⟩
      source' := ?_
      target' := ?_ }
  · rw [(hsym t).2]
    exact (γ t).2
  · apply Continuous.subtype_mk
    exact continuous_pi (fun i => rootLift_continuous_coordinate a γ (e i))
  · apply Subtype.ext
    funext i
    exact rootLift_zero a γ (e i)
  · apply Subtype.ext
    funext i
    exact rootLift_one a γ (e i)

@[simp] theorem orderedRootPathLift_apply {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    {x y : RegularParameter a} (γ : Path x y)
    (e : OrderedPolynomialRoots n (fiberPolynomial a x.1)) (t : I) (i : Fin n) :
    (orderedRootPathLift a hn γ e t).1 i = (rootLift a γ (e i) t).1.2 := rfl

/-- The ordered path projects to the prescribed base path. -/
theorem orderedRootPathLift_projects {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    {x y : RegularParameter a} (γ : Path x y)
    (e : OrderedPolynomialRoots n (fiberPolynomial a x.1)) (t : I) :
    orderedRootProjection a (orderedRootPathLift a hn γ e t) = γ t := by
  apply Subtype.ext
  exact ((prod_X_sub_C_eq_fiberPolynomial_iff a _ _).mp
    (polynomial_eq_prod_of_injective_roots (fiberPolynomial a (γ t).1)
      (fiberPolynomial_monic a hn _) (fiberPolynomial_natDegree a _)
      (fun i => (rootLift a γ (e i) t).1.2)
      ((rootLift_injective a γ t).comp e.injective)
      (fun i => rootLift_root a γ (e i) t))).2

/-- For loops, the endpoint is exactly the ordered action induced by root monodromy. -/
def orderedRootMonodromyPath {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (y : RegularParameter a) (γ : Path y y)
    (e : OrderedPolynomialRoots n (fiberPolynomial a y.1)) :
    Path (orderedRootPoint a hn y e)
      (orderedRootPoint a hn y (orderedRootMonodromy a y (.mk γ) e)) :=
  orderedRootPathLift a hn γ e


/-- Every homotopy class gives an actual path between the corresponding ordered points. -/
theorem orderedRootMonodromy_joined {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (y : RegularParameter a) (γ : FundamentalGroup (RegularParameter a) y)
    (e : OrderedPolynomialRoots n (fiberPolynomial a y.1)) :
    Nonempty (Path (orderedRootPoint a hn y e)
      (orderedRootPoint a hn y (orderedRootMonodromy a y γ e))) := by
  induction γ using Quotient.inductionOn with
  | h γ => exact ⟨orderedRootMonodromyPath a hn y γ e⟩

/-- Reachability under genuine root monodromy gives a genuine path of ordered roots. -/
theorem orderedRootPath_of_monodromy {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (y : RegularParameter a) (e f : OrderedPolynomialRoots n (fiberPolynomial a y.1))
    (h : ∃ γ : FundamentalGroup (RegularParameter a) y,
      orderedRootMonodromy a y γ e = f) :
    Nonempty (Path (orderedRootPoint a hn y e) (orderedRootPoint a hn y f)) := by
  obtain ⟨γ, rfl⟩ := h
  exact orderedRootMonodromy_joined a hn y γ e

end
end PermutohedronCover
