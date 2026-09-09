import PermutohedronCover.SymmetricPolynomials

/-! The signed critical values are exactly the parameters with a repeated fiber root. -/
namespace PermutohedronCover

noncomputable section
open Polynomial

@[simp] theorem fiberPolynomial_eval {n : ℕ} (a : Point n) (y z : ℂ) :
    (fiberPolynomial a y).eval z = (familyPolynomial a).eval z + (-1 : ℂ)^n * y := by
  simp [fiberPolynomial]

@[simp] theorem fiberPolynomial_derivative_eq_family {n : ℕ} (a : Point n) (y : ℂ) :
    (fiberPolynomial a y).derivative = (familyPolynomial a).derivative := by
  simp [fiberPolynomial]

/-- A double linear factor is equivalent to simultaneous vanishing of a polynomial and its
formal derivative. The equivalence also includes the zero polynomial. -/
theorem sq_X_sub_C_dvd_iff {f : Polynomial ℂ} {z : ℂ} :
    (X - C z)^2 ∣ f ↔ f.eval z = 0 ∧ f.derivative.eval z = 0 := by
  by_cases hf : f = 0
  · simp [hf]
  rw [← le_rootMultiplicity_iff hf]
  exact one_lt_rootMultiplicity_iff_isRoot hf

theorem mem_criticalValueSet_iff_exists_repeated_root {n : ℕ} (a : Point n) (y : ℂ) :
    y ∈ criticalValueSet a ↔ ∃ z : ℂ, (X - C z)^2 ∣ fiberPolynomial a y := by
  simp only [criticalValueSet, Set.mem_setOf_eq, sq_X_sub_C_dvd_iff,
    fiberPolynomial_eval, fiberPolynomial_derivative_eq_family]
  exact exists_congr fun _ => and_comm

theorem fiberPolynomial_derivative_eval_ne_zero {n : ℕ} (a : Point n) {y z : ℂ}
    (hy : y ∉ criticalValueSet a) (hz : (fiberPolynomial a y).eval z = 0) :
    (fiberPolynomial a y).derivative.eval z ≠ 0 := by
  intro hderiv
  apply hy
  exact ⟨z, by simpa using hderiv, by simpa using hz⟩

theorem fiberPolynomial_no_repeated_roots {n : ℕ} (a : Point n) {y : ℂ}
    (hy : y ∉ criticalValueSet a) (z : ℂ) :
    ¬ (X - C z)^2 ∣ fiberPolynomial a y := by
  intro hz
  exact hy ((mem_criticalValueSet_iff_exists_repeated_root a y).mpr ⟨z, hz⟩)

theorem fiberPolynomial_separable_iff {n : ℕ} (a : Point n) (y : ℂ) :
    (fiberPolynomial a y).Separable ↔ y ∉ criticalValueSet a := by
  rw [separable_def,
    isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ (fiberPolynomial a y)
      (fiberPolynomial a y).derivative]
  change (∀ z : ℂ, (fiberPolynomial a y).eval z ≠ 0 ∨
    (fiberPolynomial a y).derivative.eval z ≠ 0) ↔ _
  simp only [fiberPolynomial_eval, fiberPolynomial_derivative_eq_family, criticalValueSet,
    Set.mem_setOf_eq, not_exists, not_and_or]
  exact forall_congr' fun _ => or_comm

theorem fiberPolynomial_rootMultiplicity_eq_one {n : ℕ} (a : Point n) {y z : ℂ}
    (hy : y ∉ criticalValueSet a) (hz : (fiberPolynomial a y).eval z = 0) :
    (fiberPolynomial a y).rootMultiplicity z = 1 := by
  have hsep := (fiberPolynomial_separable_iff a y).mpr hy
  have hne : fiberPolynomial a y ≠ 0 := by
    intro hzero
    have := fiberPolynomial_derivative_eval_ne_zero a hy hz
    simp [hzero] at this
  exact Nat.le_antisymm (rootMultiplicity_le_one_of_separable hsep z)
    ((rootMultiplicity_pos hne).mpr hz)

theorem criticalValueSet_eq_image {n : ℕ} (a : Point n) :
    criticalValueSet a =
      (fun z : ℂ => -(familyPolynomial a).eval z / (-1 : ℂ)^n) ''
        {z : ℂ | (familyPolynomial a).derivative.eval z = 0} := by
  ext y
  have hsign : (-1 : ℂ)^n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  constructor
  · rintro ⟨z, hz, hy⟩
    refine ⟨z, hz, ?_⟩
    apply (div_eq_iff hsign).mpr
    linear_combination -hy
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z, hz, ?_⟩
    field_simp
    ring

theorem familyPolynomial_derivative_ne_zero {n : ℕ} (a : Point n) (hn : 1 ≤ n) :
    (familyPolynomial a).derivative ≠ 0 := by
  rw [Polynomial.derivative_ne_zero, familyPolynomial_natDegree]
  omega

/-- The finiteness assertion is independent of injectivity of the generating tuple. -/
theorem criticalValueSet_finite {n : ℕ} (a : Point n) (hn : 1 ≤ n) :
    (criticalValueSet a).Finite := by
  rw [criticalValueSet_eq_image]
  exact (Polynomial.finite_setOf_isRoot (familyPolynomial_derivative_ne_zero a hn)).image _

theorem criticalPointSet_ncard_le {n : ℕ} (a : Point n) (hn : 1 ≤ n) :
    {z : ℂ | (familyPolynomial a).derivative.eval z = 0}.ncard ≤ n - 1 := by
  classical
  let f := (familyPolynomial a).derivative
  have hf : f ≠ 0 := familyPolynomial_derivative_ne_zero a hn
  have hroots : {z : ℂ | f.eval z = 0} = (f.roots.toFinset : Set ℂ) := by
    ext z
    simp [Polynomial.mem_roots hf, Polynomial.IsRoot]
  calc
    _ = f.roots.toFinset.card := by rw [hroots, Set.ncard_coe_finset]
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := Polynomial.card_roots' _
    _ = n - 1 := by simp [f]

theorem criticalValueSet_ncard_le {n : ℕ} (a : Point n) (hn : 1 ≤ n) :
    (criticalValueSet a).ncard ≤ n - 1 := by
  rw [criticalValueSet_eq_image]
  exact (Set.ncard_image_le
    (Polynomial.finite_setOf_isRoot (familyPolynomial_derivative_ne_zero a hn))).trans
      (criticalPointSet_ncard_le a hn)

theorem hasDistinctCriticalValues_iff_ncard {n : ℕ} (a : Point n) (hn : 1 ≤ n) :
    HasDistinctCriticalValues a ↔ (criticalValueSet a).ncard = n - 1 := by
  classical
  constructor
  · rintro ⟨B, hB, hcard⟩
    rw [← hB, Set.ncard_coe_finset, hcard]
  · intro hcard
    refine ⟨(criticalValueSet_finite a hn).toFinset, Set.Finite.coe_toFinset _, ?_⟩
    exact (Set.ncard_eq_toFinset_card (criticalValueSet a)
      (criticalValueSet_finite a hn)).symm.trans hcard

/-- Attaining the maximal number of signed critical values separates all critical points.
This implication does not require the generating tuple to be injective. -/
theorem familyPolynomial_injOn_criticalPoints {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (hB : HasDistinctCriticalValues a) :
    Set.InjOn (familyPolynomial a).eval
      {z : ℂ | (familyPolynomial a).derivative.eval z = 0} := by
  let s := {z : ℂ | (familyPolynomial a).derivative.eval z = 0}
  let g := fun z : ℂ => -(familyPolynomial a).eval z / (-1 : ℂ)^n
  have hs : s.Finite := Polynomial.finite_setOf_isRoot
    (familyPolynomial_derivative_ne_zero a hn)
  have hcard : (g '' s).ncard = n - 1 := by
    rw [← criticalValueSet_eq_image]
    exact (hasDistinctCriticalValues_iff_ncard a hn).mp hB
  have hsame : (g '' s).ncard = s.ncard := by
    apply Nat.le_antisymm (Set.ncard_image_le hs)
    rw [hcard]
    exact criticalPointSet_ncard_le a hn
  have hinj := Set.injOn_of_ncard_image_eq hsame hs
  intro p hp q hq hpq
  apply hinj hp hq
  simp only [g, hpq]

theorem critical_point_unique_of_distinct_criticalValues {n : ℕ} (a : Point n)
    (hn : 1 ≤ n) (hB : HasDistinctCriticalValues a) {p q v : ℂ}
    (hp : (familyPolynomial a).derivative.eval p = 0)
    (hq : (familyPolynomial a).derivative.eval q = 0)
    (hpv : (familyPolynomial a).eval p + (-1 : ℂ)^n * v = 0)
    (hqv : (familyPolynomial a).eval q + (-1 : ℂ)^n * v = 0) : p = q := by
  apply familyPolynomial_injOn_criticalPoints a hn hB hp hq
  linear_combination hpv - hqv

theorem mem_criticalValueSet_iff_existsUnique_critical_point {n : ℕ} (a : Point n)
    (hn : 1 ≤ n) (hB : HasDistinctCriticalValues a) (v : ℂ) :
    v ∈ criticalValueSet a ↔ ∃! p : ℂ,
      (familyPolynomial a).derivative.eval p = 0 ∧
      (familyPolynomial a).eval p + (-1 : ℂ)^n * v = 0 := by
  constructor
  · rintro ⟨p, hp, hpv⟩
    refine ⟨p, ⟨hp, hpv⟩, ?_⟩
    intro q hq
    exact critical_point_unique_of_distinct_criticalValues a hn hB hq.1 hp hq.2 hpv
  · exact fun h => h.exists

theorem criticalPointSet_ncard_of_distinct_criticalValues {n : ℕ} (a : Point n)
    (hn : 1 ≤ n) (hB : HasDistinctCriticalValues a) :
    {z : ℂ | (familyPolynomial a).derivative.eval z = 0}.ncard = n - 1 := by
  apply Nat.le_antisymm (criticalPointSet_ncard_le a hn)
  rw [← (hasDistinctCriticalValues_iff_ncard a hn).mp hB, criticalValueSet_eq_image]
  exact Set.ncard_image_le
    (Polynomial.finite_setOf_isRoot (familyPolynomial_derivative_ne_zero a hn))

theorem criticalPoint_roots_nodup_of_distinct_criticalValues {n : ℕ} (a : Point n)
    (hn : 1 ≤ n) (hB : HasDistinctCriticalValues a) :
    (familyPolynomial a).derivative.roots.Nodup := by
  classical
  let f := (familyPolynomial a).derivative
  have hf : f ≠ 0 := familyPolynomial_derivative_ne_zero a hn
  have hroots : {z : ℂ | f.eval z = 0} = (f.roots.toFinset : Set ℂ) := by
    ext z
    simp [Polynomial.mem_roots hf, Polynomial.IsRoot]
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  calc
    _ = {z : ℂ | f.eval z = 0}.ncard := by rw [hroots, Set.ncard_coe_finset]
    _ = n - 1 := criticalPointSet_ncard_of_distinct_criticalValues a hn hB
    _ = f.roots.card := by rw [IsAlgClosed.card_roots_eq_natDegree]; simp [f]

theorem critical_point_simple_of_distinct_criticalValues {n : ℕ} (a : Point n)
    (hn : 1 ≤ n) (hB : HasDistinctCriticalValues a) {z : ℂ}
    (hz : (familyPolynomial a).derivative.eval z = 0) :
    (familyPolynomial a).derivative.derivative.eval z ≠ 0 := by
  intro hzz
  have hf := familyPolynomial_derivative_ne_zero a hn
  have hm := (Polynomial.mem_roots hf).mpr hz
  have hc := Multiset.count_eq_one_of_mem
    (criticalPoint_roots_nodup_of_distinct_criticalValues a hn hB) hm
  rw [Polynomial.count_roots] at hc
  have := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hf).mpr ⟨hz, hzz⟩
  omega

theorem critical_fiber_rootMultiplicity_eq_two_of_distinct_values {n : ℕ} (a : Point n)
    (hn : 1 ≤ n) (hB : HasDistinctCriticalValues a) {z v : ℂ}
    (hz : (familyPolynomial a).derivative.eval z = 0)
    (hzv : (familyPolynomial a).eval z + (-1 : ℂ)^n * v = 0) :
    (fiberPolynomial a v).rootMultiplicity z = 2 := by
  have hroot : (fiberPolynomial a v).IsRoot z := by simpa [Polynomial.IsRoot] using hzv
  have hderiv : (fiberPolynomial a v).derivative.IsRoot z := by
    simpa only [Polynomial.IsRoot, fiberPolynomial_derivative_eq_family] using hz
  have hmult := (Polynomial.one_lt_rootMultiplicity_iff_isRoot
    (fiberPolynomial_monic a hn v).ne_zero).mpr ⟨hroot, hderiv⟩
  have hsimple := critical_point_simple_of_distinct_criticalValues a hn hB hz
  have hle : (familyPolynomial a).derivative.rootMultiplicity z ≤ 1 := by
    apply Nat.le_of_not_gt
    intro hgt
    exact hsimple ((Polynomial.one_lt_rootMultiplicity_iff_isRoot
      (familyPolynomial_derivative_ne_zero a hn)).mp hgt).2
  have hdiff := Polynomial.derivative_rootMultiplicity_of_root hroot
  rw [fiberPolynomial_derivative_eq_family] at hdiff
  omega

theorem generatingPolynomial_separable {n : ℕ} {a : Point n}
    (ha : Function.Injective a) : (generatingPolynomial a).Separable := by
  apply Polynomial.separable_prod_X_sub_C_iff.mpr
  exact Complex.ofReal_injective.comp ha

/-- The product parameter is the unbranched basepoint whose fiber is the generating tuple. -/
theorem product_not_mem_criticalValueSet {n : ℕ} {a : Point n}
    (ha : Function.Injective a) : (∏ i, (a i : ℂ)) ∉ criticalValueSet a := by
  apply (fiberPolynomial_separable_iff a _).mp
  rw [fiberPolynomial_at_product]
  exact generatingPolynomial_separable ha


end
end PermutohedronCover
