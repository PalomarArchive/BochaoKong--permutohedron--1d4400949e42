import PermutohedronCover.OrderedRootCover
import PermutohedronCover.OrderedCoverTopology
import PermutohedronCover.AnalyticNorm

/-! Elementary geometric foundations for the symmetric curve in the paper.
These lemmas do not assert irreducibility or a Bézout bound. -/
namespace PermutohedronCover

noncomputable section
open scoped BigOperators
open Classical Polynomial

/-- The complex curve defined by the first `n - 1` elementary symmetric equations. -/
def symmetricCurve {n : ℕ} (a : Point n) : Set (Fin n → ℂ) :=
  {x | ∀ k, 1 ≤ k → k < n →
    elementarySymmetric x k = elementarySymmetric (fun i => (a i : ℂ)) k}

/-- The last elementary symmetric coordinate on the curve. -/
def symmetricCurveParameter {n : ℕ} (x : Fin n → ℂ) : ℂ :=
  elementarySymmetric x n

/-- Fibers include repeated-root orderings at critical values. -/
def symmetricCurveFiber {n : ℕ} (a : Point n) (y : ℂ) : Set (Fin n → ℂ) :=
  {x | x ∈ symmetricCurve a ∧ symmetricCurveParameter x = y}

/-- Root polynomial of an arbitrary complex tuple, including repetitions. -/
def tupleRootPolynomial {n : ℕ} (x : Fin n → ℂ) : Polynomial ℂ :=
  ∏ i, (Polynomial.X - Polynomial.C (x i))

theorem tupleRootPolynomial_eq_sum {n : ℕ} (x : Fin n → ℂ) :
    tupleRootPolynomial x = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((-1 : ℂ)^k * elementarySymmetric x k) *
        Polynomial.X ^ (n - k) := by
  have h := Multiset.prod_X_sub_X_eq_sum_esymm
    ((Finset.univ : Finset (Fin n)).val.map x)
  simpa [tupleRootPolynomial, Finset.prod, Multiset.map_map, Function.comp_def,
    elementarySymmetric_eq_esymm, map_mul, map_pow, mul_assoc] using h

theorem tupleRootPolynomial_eq_fiber {n : ℕ} {a : Point n} {x : Fin n → ℂ}
    (hx : x ∈ symmetricCurve a) :
    tupleRootPolynomial x = fiberPolynomial a (symmetricCurveParameter x) := by
  rw [tupleRootPolynomial_eq_sum, Finset.sum_range_succ, fiberPolynomial,
    familyPolynomial_eq_sum_elementarySymmetric]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    congr 2
    by_cases hk0 : k = 0
    · simp [hk0]
    · rw [hx k (by omega) (Finset.mem_range.mp hk)]
  · simp [symmetricCurveParameter]

/-- Every coordinate of a curve point is a root of the corresponding fiber polynomial. -/
theorem symmetricCurve_coordinate_isRoot {n : ℕ} {a : Point n} {x : Fin n → ℂ}
    (hx : x ∈ symmetricCurve a) (i : Fin n) :
    (fiberPolynomial a (symmetricCurveParameter x)).IsRoot (x i) := by
  rw [← tupleRootPolynomial_eq_fiber hx]
  simp only [Polynomial.IsRoot, tupleRootPolynomial, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (x i))

/-- Actual finiteness of every fiber, including the critical fibers. -/
theorem symmetricCurveFiber_finite {n : ℕ} (a : Point n) (hn : 1 ≤ n) (y : ℂ) :
    (symmetricCurveFiber a y).Finite := by
  have hroots := Polynomial.finite_setOf_isRoot (fiberPolynomial_monic a hn y).ne_zero
  apply (Set.Finite.pi fun _ : Fin n => hroots).subset
  intro x hx i hi
  have h := symmetricCurve_coordinate_isRoot hx.1 i
  rwa [hx.2] at h

/-- Any finite set of parameters has only finitely many curve points above it. -/
theorem symmetricCurve_finite_over_finite {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    {s : Set ℂ} (hs : s.Finite) :
    {x : Fin n → ℂ | x ∈ symmetricCurve a ∧ symmetricCurveParameter x ∈ s}.Finite := by
  have hfin := hs.biUnion (fun y _ => symmetricCurveFiber_finite a hn y)
  apply hfin.subset
  intro x hx
  exact Set.mem_iUnion.mpr ⟨symmetricCurveParameter x,
    Set.mem_iUnion.mpr ⟨hx.2, ⟨hx.1, rfl⟩⟩⟩

/-- The complement of the unramified ordered-root locus inside the curve is finite. -/
theorem symmetricCurve_ramified_finite {n : ℕ} (a : Point n) (hn : 1 ≤ n) :
    {x : Fin n → ℂ | x ∈ symmetricCurve a ∧
      symmetricCurveParameter x ∈ criticalValueSet a}.Finite :=
  symmetricCurve_finite_over_finite a hn (criticalValueSet_finite a hn)

/-- Outside the branch values, every curve point has distinct coordinates. -/
theorem symmetricCurve_injective_of_not_critical {n : ℕ} {a : Point n} {x : Fin n → ℂ}
    (hx : x ∈ symmetricCurve a) (hy : symmetricCurveParameter x ∉ criticalValueSet a) :
    Function.Injective x := by
  apply Polynomial.separable_prod_X_sub_C_iff.mp
  change (tupleRootPolynomial x).Separable
  rw [tupleRootPolynomial_eq_fiber hx]
  exact (fiberPolynomial_separable_iff a _).mpr hy


/-- A complete root enumeration with multiplicities exists over the complex numbers. -/
theorem exists_tupleRootPolynomial_eq {n : ℕ} (P : Polynomial ℂ)
    (hP : P.Monic) (hdeg : P.natDegree = n) :
    ∃ x : Fin n → ℂ, tupleRootPolynomial x = P := by
  let m := P.roots
  have hcard : Fintype.card m = n := by
    simpa only [Multiset.card_coe, m, IsAlgClosed.card_roots_eq_natDegree] using hdeg
  let e : Fin n ≃ m := Fintype.equivOfCardEq (by simp [hcard])
  let x : Fin n → ℂ := fun i => (e i : ℂ)
  refine ⟨x, ?_⟩
  have hmap : (Finset.univ.val.map x) = m := by
    change (Finset.univ.val.map ((fun t : m => (t : ℂ)) ∘ e)) = m
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv, Multiset.map_univ_coe]
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP
    (show P.roots.card = P.natDegree from IsAlgClosed.card_roots_eq_natDegree)
  change (m.map (fun z => Polynomial.X - Polynomial.C z)).prod = P at hprod
  rw [← hmap, Multiset.map_map] at hprod
  exact hprod

/-- Two complex tuples with the same root polynomial differ by a coordinate permutation.
Multiplicity is retained; neither tuple is assumed injective. -/
theorem tupleRootPolynomial_eq_iff_permutation {n : ℕ} (x z : Fin n → ℂ) :
    tupleRootPolynomial x = tupleRootPolynomial z ↔
      ∃ σ : Equiv.Perm (Fin n), x = z ∘ σ := by
  constructor
  · intro h
    have roots_eq (w : Fin n → ℂ) :
        (tupleRootPolynomial w).roots = Finset.univ.val.map w := by
      simpa only [tupleRootPolynomial, Finset.prod, Multiset.map_map, Function.comp_def] using
        Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map w)
    have hm : Finset.univ.val.map x = Finset.univ.val.map z := by
      rw [← roots_eq x, ← roots_eq z, h]
    have hc (c : ℂ) : Fintype.card {i // x i = c} = Fintype.card {i // z i = c} := by
      have he := congrArg (Multiset.count c) hm
      simpa only [Multiset.count_map, ← Finset.filter_val, Fintype.card_subtype,
        Finset.card, eq_comm] using he
    let e (c : ℂ) : {i // x i = c} ≃ {i // z i = c} := Fintype.equivOfCardEq (hc c)
    refine ⟨Equiv.ofFiberEquiv e, ?_⟩
    funext i
    exact (Equiv.ofFiberEquiv_map e i).symm
  · rintro ⟨σ, rfl⟩
    exact Equiv.prod_comp σ (fun i => Polynomial.X - Polynomial.C (z i))

/-- The fiber consists precisely of all coordinate permutations of any one of its points. -/
theorem symmetricCurveFiber_eq_permutation_orbit {n : ℕ} {a : Point n} {y : ℂ}
    {z : Fin n → ℂ} (hz : z ∈ symmetricCurveFiber a y) :
    symmetricCurveFiber a y = Set.range (fun σ : Equiv.Perm (Fin n) => z ∘ σ) := by
  ext x
  constructor
  · intro hx
    have hxP := tupleRootPolynomial_eq_fiber hx.1
    have hzP := tupleRootPolynomial_eq_fiber hz.1
    rw [hx.2] at hxP
    rw [hz.2] at hzP
    obtain ⟨σ, hσ⟩ := (tupleRootPolynomial_eq_iff_permutation x z).mp (hxP.trans hzP.symm)
    exact ⟨σ, hσ.symm⟩
  · rintro ⟨σ, rfl⟩
    have hzP := tupleRootPolynomial_eq_fiber hz.1
    rw [hz.2] at hzP
    apply (prod_X_sub_C_eq_fiberPolynomial_iff a y _).mp
    exact ((tupleRootPolynomial_eq_iff_permutation (z ∘ σ) z).mpr ⟨σ, rfl⟩).trans hzP

/-- A genuine finite-fiber cardinal bound, also valid above ramification values. -/
theorem symmetricCurveFiber_ncard_le {n : ℕ} (a : Point n) (hn : 1 ≤ n) (y : ℂ) :
    (symmetricCurveFiber a y).ncard ≤ n.factorial := by
  obtain ⟨z, hz⟩ := exists_tupleRootPolynomial_eq (fiberPolynomial a y)
    (fiberPolynomial_monic a hn y) (fiberPolynomial_natDegree a y)
  have hz' : z ∈ symmetricCurveFiber a y :=
    (prod_X_sub_C_eq_fiberPolynomial_iff a y z).mp hz
  rw [symmetricCurveFiber_eq_permutation_orbit hz', ← Set.image_univ]
  exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp [Fintype.card_perm])


/-- Every complex parameter occurs, including every critical parameter. -/
theorem symmetricCurveFiber_nonempty {n : ℕ} (a : Point n) (hn : 1 ≤ n) (y : ℂ) :
    (symmetricCurveFiber a y).Nonempty := by
  obtain ⟨x, hx⟩ := exists_tupleRootPolynomial_eq (fiberPolynomial a y)
    (fiberPolynomial_monic a hn y) (fiberPolynomial_natDegree a y)
  exact ⟨x, (prod_X_sub_C_eq_fiberPolynomial_iff a y x).mp hx⟩

/-- Unramified fibers contain exactly the `n!` orderings of their distinct roots. -/
theorem symmetricCurveFiber_ncard_of_not_critical {n : ℕ} (a : Point n)
    (hn : 1 ≤ n) {y : ℂ} (hy : y ∉ criticalValueSet a) :
    (symmetricCurveFiber a y).ncard = n.factorial := by
  obtain ⟨z, hz⟩ := symmetricCurveFiber_nonempty a hn y
  have hz_inj : Function.Injective z := symmetricCurve_injective_of_not_critical hz.1
    (by rwa [hz.2])
  rw [symmetricCurveFiber_eq_permutation_orbit hz,
    Set.ncard_range_of_injective]
  · simp [Fintype.card_perm]
  · intro σ τ h
    apply Equiv.ext
    intro i
    exact hz_inj (congrFun h i)


/-- Projection to the last symmetric coordinate is a surjective map of actual point sets. -/
theorem symmetricCurveParameter_surjective {n : ℕ} (a : Point n) (hn : 1 ≤ n) :
    Function.Surjective (fun x : symmetricCurve a => symmetricCurveParameter x.val) := by
  intro y
  obtain ⟨x, hx⟩ := symmetricCurveFiber_nonempty a hn y
  exact ⟨⟨x, hx.1⟩, hx.2⟩


/-- Permutation vertices lie on the complex symmetric curve. -/
theorem permutation_mem_symmetricCurve {n : ℕ} (a : Point n)
    (σ : Equiv.Perm (Fin n)) :
    (fun i => (a (σ i) : ℂ)) ∈ symmetricCurve a := by
  intro k hk hkn
  exact elementarySymmetric_permute (fun i => (a i : ℂ)) σ k

/-- The symmetric curve is closed in the usual complex topology. -/
theorem symmetricCurve_isClosed {n : ℕ} (a : Point n) : IsClosed (symmetricCurve a) := by
  change IsClosed {x : Fin n → ℂ | ∀ k, ∀ (_ : 1 ≤ k), ∀ (_ : k < n),
    elementarySymmetric x k = elementarySymmetric (fun i => (a i : ℂ)) k}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (continuous_elementarySymmetric k) continuous_const

/-- The actual polynomial equations cutting out the symmetric curve. -/
def symmetricCurveEquation {n : ℕ} (a : Point n) (k : ℕ) : MvPolynomial (Fin n) ℂ :=
  MvPolynomial.esymm (Fin n) ℂ k -
    MvPolynomial.C (elementarySymmetric (fun i => (a i : ℂ)) k)

/-- A finite generating family with exactly the source's degree indices. -/
def symmetricCurveEquations {n : ℕ} (a : Point n) : Finset (MvPolynomial (Fin n) ℂ) :=
  (Finset.range (n - 1)).image (fun j => symmetricCurveEquation a (j + 1))

/-- The ideal generated by the first `n - 1` symmetric equations. -/
def symmetricCurveIdeal {n : ℕ} (a : Point n) : Ideal (MvPolynomial (Fin n) ℂ) :=
  Ideal.span (symmetricCurveEquations a : Set (MvPolynomial (Fin n) ℂ))

theorem symmetricCurveEquation_aeval {n : ℕ} (a : Point n) (k : ℕ) (x : Fin n → ℂ) :
    MvPolynomial.aeval x (symmetricCurveEquation a k) =
      elementarySymmetric x k - elementarySymmetric (fun i => (a i : ℂ)) k := by
  simp only [symmetricCurveEquation, map_sub, MvPolynomial.aeval_C,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, elementarySymmetric_eq_esymm,
    Algebra.algebraMap_self_apply]

theorem symmetricCurve_eq_zero_set {n : ℕ} (a : Point n) :
    symmetricCurve a = {x : Fin n → ℂ | ∀ p ∈ symmetricCurveEquations a,
      MvPolynomial.aeval x p = 0} := by
  ext x
  constructor
  · intro hx p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    rw [symmetricCurveEquation_aeval, sub_eq_zero]
    exact hx (j + 1) (by omega) (by have := Finset.mem_range.mp hj; omega)
  · intro hx k hk hkn
    have hmem : symmetricCurveEquation a k ∈ symmetricCurveEquations a := by
      apply Finset.mem_image.mpr
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by congr 1; omega⟩
    simpa [symmetricCurveEquation_aeval, sub_eq_zero] using hx (symmetricCurveEquation a k) hmem

/-- The ordinary point-set curve is exactly the algebraic zero locus of its defining ideal. -/
theorem symmetricCurve_eq_zeroLocus {n : ℕ} (a : Point n) :
    symmetricCurve a = MvPolynomial.zeroLocus ℂ (symmetricCurveIdeal a) := by
  rw [symmetricCurveIdeal, MvPolynomial.zeroLocus_span]
  exact symmetricCurve_eq_zero_set a

/-- Hilbert's checked Nullstellensatz identifies the curve's vanishing ideal. -/
theorem symmetricCurve_vanishingIdeal {n : ℕ} (a : Point n) :
    MvPolynomial.vanishingIdeal ℂ (symmetricCurve a) = (symmetricCurveIdeal a).radical := by
  rw [symmetricCurve_eq_zeroLocus, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]


theorem symmetricCurveEquations_card_le {n : ℕ} (a : Point n) :
    (symmetricCurveEquations a).card ≤ n - 1 := by
  exact (Finset.card_image_le).trans (by simp)

/-- Krull's checked height theorem applies to this concrete defining ideal.
This is a codimension bound; no irreducibility or intersection bound is inferred from it. -/
theorem symmetricCurveIdeal_minimalPrime_height_le {n : ℕ} (a : Point n)
    (p : Ideal (MvPolynomial (Fin n) ℂ)) (hp : p ∈ (symmetricCurveIdeal a).minimalPrimes) :
    p.height ≤ (n - 1 : ℕ) := by
  exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp).trans
    (by exact_mod_cast symmetricCurveEquations_card_le a)

/-- Each source equation has the required degree bound for a possible Bézout step. -/
theorem symmetricCurveEquation_totalDegree_le {n : ℕ} (a : Point n) (k : ℕ) :
    (symmetricCurveEquation a k).totalDegree ≤ k := by
  apply (MvPolynomial.totalDegree_sub_C_le _ _).trans
  unfold MvPolynomial.esymm
  apply MvPolynomial.totalDegree_finsetSum_le
  intro s hs
  have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
  exact (MvPolynomial.totalDegree_finsetProd s (MvPolynomial.X (R := ℂ))).trans
    (by simp [hcard])

/-- Maximal ideals of complex affine `n`-space have height `n`. -/
theorem complex_mvPolynomial_maximal_height (n : ℕ)
    (M : Ideal (MvPolynomial (Fin n) ℂ)) [M.IsMaximal] : M.height = n := by
  induction n with
  | zero =>
    have h := Ideal.height_le_ringKrullDim_of_ne_top (R := MvPolynomial (Fin 0) ℂ)
      (I := M) Ideal.IsPrime.ne_top'
    have hd : ringKrullDim (MvPolynomial (Fin 0) ℂ) = 0 := by simp
    rw [hd] at h
    have hle : M.height ≤ 0 := by exact_mod_cast h
    exact le_antisymm hle zero_le
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv ℂ n).toRingEquiv
    let P : Ideal (Polynomial (MvPolynomial (Fin n) ℂ)) := M.map e
    let Q : Ideal (MvPolynomial (Fin n) ℂ) := P.under (MvPolynomial (Fin n) ℂ)
    haveI : P.IsMaximal := Ideal.map_isMaximal_of_equiv e
    haveI : Q.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing P
    haveI : P.LiesOver Q := ⟨rfl⟩
    calc
      M.height = P.height := (e.height_map M).symm
      _ = Q.height + 1 := Polynomial.height_eq_height_add_one Q P
      _ = n + 1 := by rw [ih Q]
      _ = ↑(n + 1) := by simp

/-- No minimal prime of the symmetric-curve ideal is maximal.
This supplies the algebraic ingredient excluding zero-dimensional components. -/
theorem symmetricCurveIdeal_minimalPrime_not_maximal {n : ℕ} (a : Point n)
    (hn : 1 ≤ n) (p : Ideal (MvPolynomial (Fin n) ℂ))
    (hp : p ∈ (symmetricCurveIdeal a).minimalPrimes) : ¬ p.IsMaximal := by
  intro hmax
  letI := hmax
  have hheight := symmetricCurveIdeal_minimalPrime_height_le a p hp
  rw [complex_mvPolynomial_maximal_height n p] at hheight
  have hnat : n ≤ n - 1 := by exact_mod_cast hheight
  omega

/-- On finite point sets, the vanishing ideal is a finite intersection of point ideals. -/
theorem complex_vanishingIdeal_finset {n : ℕ} (s : Finset (Fin n → ℂ)) :
    MvPolynomial.vanishingIdeal ℂ (s : Set (Fin n → ℂ)) =
      s.inf (fun x => MvPolynomial.vanishingIdeal ℂ {x}) := by
  ext p
  simp [Submodule.mem_finsetInf, MvPolynomial.mem_vanishingIdeal_iff]

/-- A prime ideal whose complex zero locus is finite must be maximal. -/
theorem complex_prime_isMaximal_of_finite_zeroLocus {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) ℂ)) [p.IsPrime]
    (hp : (MvPolynomial.zeroLocus ℂ p).Finite) : p.IsMaximal := by
  let s := hp.toFinset
  have hsp : s.inf (fun x => MvPolynomial.vanishingIdeal ℂ {x}) = p := by
    rw [← complex_vanishingIdeal_finset, Set.Finite.coe_toFinset,
      MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
  haveI : (s.inf (fun x => MvPolynomial.vanishingIdeal ℂ {x})).IsPrime := hsp.symm ▸ ‹p.IsPrime›
  obtain ⟨x, hx, he⟩ := Ideal.eq_inf_of_isPrime_inf
    (inferInstance : (s.inf (fun x => MvPolynomial.vanishingIdeal ℂ {x})).IsPrime)
  rw [← hsp, ← he]
  infer_instance

/-- Every algebraic component supplied by a minimal prime has infinitely many complex points. -/
theorem symmetricCurveIdeal_minimalPrime_zeroLocus_infinite {n : ℕ} (a : Point n)
    (hn : 1 ≤ n) (p : Ideal (MvPolynomial (Fin n) ℂ))
    (hp : p ∈ (symmetricCurveIdeal a).minimalPrimes) :
    (MvPolynomial.zeroLocus ℂ p).Infinite := by
  haveI := hp.isPrime
  intro hfinite
  exact symmetricCurveIdeal_minimalPrime_not_maximal a hn p hp
    (complex_prime_isMaximal_of_finite_zeroLocus p hfinite)

/-- A finite point set's vanishing ideal cannot be contained in a nonmaximal prime. -/
theorem complex_vanishingIdeal_finite_not_le_prime {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) ℂ)) [p.IsPrime] (hp : ¬ p.IsMaximal)
    {s : Set (Fin n → ℂ)} (hs : s.Finite) :
    ¬ MvPolynomial.vanishingIdeal ℂ s ≤ p := by
  intro hle
  rw [← hs.coe_toFinset, complex_vanishingIdeal_finset] at hle
  obtain ⟨x, hx, hxle⟩ := (Ideal.IsPrime.inf_le' (inferInstance : p.IsPrime)).mp hle
  have he : MvPolynomial.vanishingIdeal ℂ {x} = p :=
    Ideal.IsMaximal.eq_of_le inferInstance Ideal.IsPrime.ne_top' hxle
  exact hp (he ▸ inferInstance)

/-- The vanishing ideal of a union is the intersection of the two vanishing ideals. -/
theorem complex_vanishingIdeal_union {n : ℕ} (s t : Set (Fin n → ℂ)) :
    MvPolynomial.vanishingIdeal ℂ (s ∪ t) =
      MvPolynomial.vanishingIdeal ℂ s ⊓ MvPolynomial.vanishingIdeal ℂ t := by
  ext p
  simp [MvPolynomial.mem_vanishingIdeal_iff, or_imp, forall_and]

/-- Removing finitely many points from the zero locus of a nonmaximal prime
preserves its vanishing ideal. This is a precise algebraic density statement. -/
theorem complex_vanishingIdeal_zeroLocus_sdiff_finite {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) ℂ)) [p.IsPrime] (hp : ¬ p.IsMaximal)
    {s : Set (Fin n → ℂ)} (hs : s.Finite) :
    MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ p \ s) = p := by
  let V := MvPolynomial.zeroLocus ℂ p
  have he : MvPolynomial.vanishingIdeal ℂ (V \ s) ⊓
      MvPolynomial.vanishingIdeal ℂ (V ∩ s) = p := by
    rw [← complex_vanishingIdeal_union, Set.sdiff_union_inter]
    exact MvPolynomial.IsPrime.vanishingIdeal_zeroLocus p
  have hor := (Ideal.IsPrime.inf_le (inferInstance : p.IsPrime)).mp he.le
  have hnot : ¬ MvPolynomial.vanishingIdeal ℂ (V ∩ s) ≤ p :=
    complex_vanishingIdeal_finite_not_le_prime p hp (hs.inter_of_right V)
  apply le_antisymm (hor.resolve_right hnot)
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) p]
  exact MvPolynomial.vanishingIdeal_anti_mono Set.sdiff_subset

/-- The unramified ordered-root locus as an actual subset of complex affine space. -/
def symmetricCurveUnramified {n : ℕ} (a : Point n) : Set (Fin n → ℂ) :=
  {x | x ∈ symmetricCurve a ∧ symmetricCurveParameter x ∉ criticalValueSet a}

/-- Removing the ramified points preserves the vanishing ideal of the entire curve.
The proof uses every minimal prime and rules out isolated algebraic components. -/
theorem symmetricCurveUnramified_vanishingIdeal {n : ℕ} (a : Point n) (hn : 1 ≤ n) :
    MvPolynomial.vanishingIdeal ℂ (symmetricCurveUnramified a) =
      MvPolynomial.vanishingIdeal ℂ (symmetricCurve a) := by
  apply le_antisymm
  · rw [symmetricCurve_vanishingIdeal, ← Ideal.sInf_minimalPrimes]
    apply le_sInf
    intro p hp
    haveI := hp.isPrime
    let B : Set (Fin n → ℂ) := {x | x ∈ symmetricCurve a ∧
      symmetricCurveParameter x ∈ criticalValueSet a}
    have hB : B.Finite := symmetricCurve_ramified_finite a hn
    rw [← complex_vanishingIdeal_zeroLocus_sdiff_finite p
      (symmetricCurveIdeal_minimalPrime_not_maximal a hn p hp) hB]
    apply MvPolynomial.vanishingIdeal_anti_mono
    intro x hx
    have hxV : x ∈ symmetricCurve a := by
      rw [symmetricCurve_eq_zeroLocus]
      exact MvPolynomial.zeroLocus_anti_mono hp.le hx.1
    exact ⟨hxV, fun hcrit => hx.2 ⟨hxV, hcrit⟩⟩
  · exact MvPolynomial.vanishingIdeal_anti_mono (fun x hx => hx.1)

/-- A polynomial vanishing on all unramified ordered roots vanishes on the whole curve. -/
theorem symmetricCurve_polynomial_vanishes_of_unramified {n : ℕ} (a : Point n)
    (hn : 1 ≤ n) (p : MvPolynomial (Fin n) ℂ)
    (hp : ∀ x ∈ symmetricCurveUnramified a, MvPolynomial.aeval x p = 0) :
    ∀ x ∈ symmetricCurve a, MvPolynomial.aeval x p = 0 := by
  have hp' : p ∈ MvPolynomial.vanishingIdeal ℂ (symmetricCurveUnramified a) := hp
  rw [symmetricCurveUnramified_vanishingIdeal a hn] at hp'
  exact hp'

/-- The unramified ordered-root space is nonempty in every positive dimension. -/
theorem orderedRootSpace_nonempty_of_pos {n : ℕ} (a : Point n) (hn : 1 ≤ n) :
    Nonempty (OrderedRootSpace a) := by
  obtain ⟨y, hy⟩ := (criticalValueSet_finite a hn).exists_notMem
  obtain ⟨x, hx⟩ := symmetricCurveFiber_nonempty a hn y
  exact ⟨⟨x, hx.1, by change symmetricCurveParameter x ∉ criticalValueSet a; rwa [hx.2]⟩⟩

/-- A polynomial restricted to the actual ordered-root space is analytic in its
checked one-dimensional coordinate charts. -/
theorem orderedRootSpace_polynomial_analytic_charts {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (p : MvPolynomial (Fin n) ℂ) :
    ∀ x : OrderedRootSpace a, ∃ e : OpenPartialHomeomorph (OrderedRootSpace a) ℂ,
      x ∈ e.source ∧ AnalyticAt ℂ
        ((fun z : OrderedRootSpace a => MvPolynomial.aeval z.val p) ∘ e.symm) (e x) := by
  intro x
  obtain ⟨e, hx, he, ha⟩ := exists_orderedRoot_analytic_chart a hn x
  exact ⟨e, hx, AnalyticAt.aeval_mvPolynomial ha p⟩

/-- Connectedness of the actual smooth ordered-root space implies primality of
its algebraic closure's vanishing ideal. This theorem proves the bridge, while
leaving connectedness to the monodromy argument. -/
theorem symmetricCurve_vanishingIdeal_prime_of_preconnected {n : ℕ} (a : Point n)
    (hn : 1 ≤ n) [PreconnectedSpace (OrderedRootSpace a)] :
    (MvPolynomial.vanishingIdeal ℂ (symmetricCurve a)).IsPrime := by
  haveI := orderedRootSpace_nonempty_of_pos a hn
  let x₀ : OrderedRootSpace a := Classical.choice (orderedRootSpace_nonempty_of_pos a hn)
  apply Ideal.isPrime_iff.mpr
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (Fin n) ℂ) ∈
        MvPolynomial.vanishingIdeal ℂ (symmetricCurve a) := by rw [htop]; trivial
    have hbad := h1 x₀.val x₀.property.1
    simp at hbad
  · intro p q hpq
    let f : OrderedRootSpace a → ℂ := fun x => MvPolynomial.aeval x.val p
    let g : OrderedRootSpace a → ℂ := fun x => MvPolynomial.aeval x.val q
    obtain ⟨e, hx, he, heana⟩ := exists_orderedRoot_analytic_chart a hn x₀
    have hf : AnalyticAt ℂ (f ∘ e.symm) (e x₀) := AnalyticAt.aeval_mvPolynomial heana p
    have hg : AnalyticAt ℂ (g ∘ e.symm) (e x₀) := AnalyticAt.aeval_mvPolynomial heana q
    have hprod : analyticOrderAt ((f ∘ e.symm) * (g ∘ e.symm)) (e x₀) = ⊤ := by
      apply analyticOrderAt_eq_top.mpr
      apply Filter.Eventually.of_forall
      intro z
      exact (map_mul (MvPolynomial.aeval (e.symm z).val) p q).symm.trans
        (hpq (e.symm z).val (e.symm z).property.1)
    rw [analyticOrderAt_mul hf hg, ENat.add_eq_top] at hprod
    rcases hprod with hpzero | hqzero
    · left
      have hzero : ∀ᶠ x in nhds x₀, f x = 0 :=
        (e.eventually_nhds' _ hx).mp (analyticOrderAt_eq_top.mp hpzero)
      have hall := eq_zero_of_preconnected_analytic_charts f
        (orderedRootSpace_polynomial_analytic_charts a hn p) hzero
      apply symmetricCurve_polynomial_vanishes_of_unramified a hn p
      intro x hx
      exact congrFun hall (⟨x, hx⟩ : OrderedRootSpace a)
    · right
      have hzero : ∀ᶠ x in nhds x₀, g x = 0 :=
        (e.eventually_nhds' _ hx).mp (analyticOrderAt_eq_top.mp hqzero)
      have hall := eq_zero_of_preconnected_analytic_charts g
        (orderedRootSpace_polynomial_analytic_charts a hn q) hzero
      apply symmetricCurve_polynomial_vanishes_of_unramified a hn q
      intro x hx
      exact congrFun hall (⟨x, hx⟩ : OrderedRootSpace a)

/-- The Zariski closed subset of affine prime spectrum defined by the curve equations
is irreducible once the actual ordered-root space is preconnected. -/
theorem symmetricCurveIdeal_irreducible_zeroLocus_of_preconnected {n : ℕ} (a : Point n)
    (hn : 1 ≤ n) [PreconnectedSpace (OrderedRootSpace a)] :
    IsIrreducible (PrimeSpectrum.zeroLocus (symmetricCurveIdeal a) :
      Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ))) := by
  apply (PrimeSpectrum.isIrreducible_zeroLocus_iff (symmetricCurveIdeal a)).mpr
  rw [← symmetricCurve_vanishingIdeal]
  exact symmetricCurve_vanishingIdeal_prime_of_preconnected a hn

end
end PermutohedronCover
