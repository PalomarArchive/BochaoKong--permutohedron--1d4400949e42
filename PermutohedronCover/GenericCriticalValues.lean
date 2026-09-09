import PermutohedronCover.RealCriticalPoints
import PermutohedronCover.GenericWitness
import PermutohedronCover.GenericDensity

/-!
# A nonempty algebraic locus of distinct critical values

The first fixed-size resultant eliminates the critical point from
`p.derivative(z) = 0` and `p(z) = t`. Its roots, with multiplicity, are the
ordinary critical heights. A second fixed-size resultant detects repeated
roots of that eliminant. Fixed matrix sizes ensure specialization commutes
with both resultants, including over the universal real tuple polynomial.

The product with all coordinate differences gives an explicit multivariate
polynomial whose nonvanishing implies both distinct real generating entries
and the paper's signed critical-value condition. It is nonzero because the
complex root tuple of `X^n-X` supplies a nonzero specialization. Since the
coefficient field is infinite, the same nonzero real polynomial has a real
nonzero specialization; the complex witness is never asserted to be real.
-/

namespace PermutohedronCover
noncomputable section
open scoped BigOperators
open Polynomial

/-- The eliminant in the ordinary critical height `t`; all matrix sizes are fixed by `n`. -/
def criticalEliminant {R : Type*} [CommRing R] (n : ℕ) (p : Polynomial R) : Polynomial R :=
  Polynomial.resultant (p.derivative.map (Polynomial.C : R →+* Polynomial R))
    (p.map (Polynomial.C : R →+* Polynomial R) - Polynomial.C Polynomial.X) (n - 1) n

/-- A polynomial expression in coefficients detecting repeated critical heights. -/
def criticalSeparationInvariant {R : Type*} [CommRing R] (n : ℕ) (p : Polynomial R) : R :=
  Polynomial.resultant (criticalEliminant n p) (criticalEliminant n p).derivative
    (n - 1) (n - 2)

@[simp] theorem criticalEliminant_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (n : ℕ) (p : Polynomial R) :
    criticalEliminant n (p.map φ) = (criticalEliminant n p).map φ := by
  unfold criticalEliminant
  rw [Polynomial.derivative_map]
  have hcomp : (Polynomial.C : S →+* Polynomial S).comp φ =
      (Polynomial.mapRingHom φ).comp (Polynomial.C : R →+* Polynomial R) := by
    ext x
    simp
  have hmap (q : Polynomial R) :
      (q.map φ).map C = (q.map C).map (Polynomial.mapRingHom φ) := by
    rw [Polynomial.map_map, Polynomial.map_map, hcomp]
  rw [hmap, hmap]
  have hg : (p.map C).map (Polynomial.mapRingHom φ) - C X =
      (p.map C - C X).map (Polynomial.mapRingHom φ) := by simp
  rw [hg, Polynomial.resultant_map_map]
  rfl

@[simp] theorem criticalSeparationInvariant_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (n : ℕ) (p : Polynomial R) :
    criticalSeparationInvariant n (p.map φ) = φ (criticalSeparationInvariant n p) := by
  unfold criticalSeparationInvariant
  rw [criticalEliminant_map φ n p, Polynomial.derivative_map, Polynomial.resultant_map_map]

theorem criticalEliminant_eq_prod {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (p : Polynomial K) (hdeg : p.natDegree = n) (hsplit : p.derivative.Splits) :
    criticalEliminant n p = C (p.derivative.leadingCoeff ^ n) *
      (p.derivative.roots.map fun z => C (p.eval z) - X).prod := by
  have hmapdeg : (p.derivative.map (C : K →+* Polynomial K)).natDegree = n - 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective C_injective,
      Polynomial.natDegree_derivative, hdeg]
  have hg : (p.map (C : K →+* Polynomial K) - C X).natDegree ≤ n := by
    apply (Polynomial.natDegree_sub_le _ _).trans
    simp only [Polynomial.natDegree_C, max_zero]
    exact Polynomial.natDegree_map_le.trans hdeg.le
  have hm := Polynomial.resultant_eq_prod_eval
    (p.derivative.map (C : K →+* Polynomial K)) (p.map C - C X) n hg
    (hsplit.map C)
  rw [hmapdeg] at hm
  rw [criticalEliminant, hm,
    Polynomial.leadingCoeff_map_of_injective C_injective,
    hsplit.roots_map_of_injective C_injective, Multiset.map_map, ← map_pow]
  congr 2
  apply Multiset.map_congr rfl
  intro z hz
  simp


theorem multiset_prod_C_sub_X {R : Type*} [CommRing R] (s : Multiset R) :
    (s.map fun z => C z - X).prod =
      C ((-1 : R)^s.card) * (s.map fun z => X - C z).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, map_mul,
      map_neg, map_one]
    rw [ih]
    ring

theorem criticalEliminant_eq_normalized_prod {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (p : Polynomial K) (hdeg : p.natDegree = n) (hsplit : p.derivative.Splits) :
    criticalEliminant n p =
      C (p.derivative.leadingCoeff ^ n * (-1 : K)^p.derivative.roots.card) *
        ((p.derivative.roots.map p.eval).map fun z => X - C z).prod := by
  rw [criticalEliminant_eq_prod n p hdeg hsplit]
  have h := multiset_prod_C_sub_X (p.derivative.roots.map p.eval)
  simp only [Multiset.map_map, Multiset.card_map, Function.comp_def] at h
  rw [h, ← mul_assoc, ← map_mul, Multiset.map_map]
  rfl

theorem criticalEliminant_scalar_ne_zero {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (p : Polynomial K) (hdeg : p.natDegree = n) (hn : 1 ≤ n) :
    p.derivative.leadingCoeff ^ n * (-1 : K)^p.derivative.roots.card ≠ 0 := by
  apply mul_ne_zero
  · apply pow_ne_zero
    apply Polynomial.leadingCoeff_ne_zero.mpr
    rw [Polynomial.derivative_ne_zero, hdeg]
    omega
  · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

theorem criticalEliminant_natDegree {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (p : Polynomial K) (hdeg : p.natDegree = n) (hn : 1 ≤ n)
    (hsplit : p.derivative.Splits) :
    (criticalEliminant n p).natDegree = n - 1 := by
  rw [criticalEliminant_eq_normalized_prod n p hdeg hsplit,
    Polynomial.natDegree_C_mul (criticalEliminant_scalar_ne_zero n p hdeg hn),
    Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map,
    ← hsplit.natDegree_eq_card_roots, Polynomial.natDegree_derivative, hdeg]

theorem criticalEliminant_roots {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (p : Polynomial K) (hdeg : p.natDegree = n) (hn : 1 ≤ n)
    (hsplit : p.derivative.Splits) :
    (criticalEliminant n p).roots = p.derivative.roots.map p.eval := by
  rw [criticalEliminant_eq_normalized_prod n p hdeg hsplit,
    Polynomial.roots_C_mul _ (criticalEliminant_scalar_ne_zero n p hdeg hn),
    Polynomial.roots_multiset_prod_X_sub_C]

theorem criticalEliminant_ne_zero {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (p : Polynomial K) (hdeg : p.natDegree = n) (hn : 1 ≤ n)
    (hsplit : p.derivative.Splits) : criticalEliminant n p ≠ 0 := by
  rw [criticalEliminant_eq_normalized_prod n p hdeg hsplit]
  exact mul_ne_zero (by simpa using criticalEliminant_scalar_ne_zero n p hdeg hn)
    (Polynomial.monic_multisetProd_X_sub_C _).ne_zero

theorem criticalEliminant_splits {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (p : Polynomial K) (hdeg : p.natDegree = n) (hn : 1 ≤ n)
    (hsplit : p.derivative.Splits) : (criticalEliminant n p).Splits := by
  rw [Polynomial.splits_iff_card_roots, criticalEliminant_roots n p hdeg hn hsplit,
    Multiset.card_map, ← hsplit.natDegree_eq_card_roots,
    Polynomial.natDegree_derivative, hdeg, criticalEliminant_natDegree n p hdeg hn hsplit]

theorem criticalSeparationInvariant_ne_zero_iff {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (p : Polynomial K) (hdeg : p.natDegree = n) (hn : 1 ≤ n)
    (hsplit : p.derivative.Splits) :
    criticalSeparationInvariant n p ≠ 0 ↔ (criticalEliminant n p).Separable := by
  have hdegB := criticalEliminant_natDegree n p hdeg hn hsplit
  have hdegB' : (criticalEliminant n p).derivative.natDegree = n - 2 := by
    rw [Polynomial.natDegree_derivative, hdegB]
    omega
  rw [criticalSeparationInvariant, ← hdegB, ← hdegB', ne_eq,
    Polynomial.resultant_eq_zero_iff]
  simp only [criticalEliminant_ne_zero n p hdeg hn hsplit, ne_eq, not_false_eq_true,
    true_or, true_and, not_not, Polynomial.separable_def]


theorem criticalSeparationInvariant_ne_zero_iff_eval_inj {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (p : Polynomial K) (hdeg : p.natDegree = n) (hn : 1 ≤ n)
    (hsplit : p.derivative.Splits) (hnodup : p.derivative.roots.Nodup) :
    criticalSeparationInvariant n p ≠ 0 ↔
      Set.InjOn p.eval {x : K | p.derivative.eval x = 0} := by
  classical
  have hp : p.derivative ≠ 0 := by rw [Polynomial.derivative_ne_zero, hdeg]; omega
  rw [criticalSeparationInvariant_ne_zero_iff n p hdeg hn hsplit,
    ← Polynomial.nodup_roots_iff_of_splits
      (criticalEliminant_ne_zero n p hdeg hn hsplit)
      (criticalEliminant_splits n p hdeg hn hsplit),
    criticalEliminant_roots n p hdeg hn hsplit,
    Multiset.nodup_map_iff_inj_on hnodup]
  simp only [Polynomial.mem_roots hp, Polynomial.IsRoot, Set.InjOn, Set.mem_setOf_eq]

/-- The determinant criterion implies the exact signed critical-value hypothesis. -/
theorem hasDistinctCriticalValues_of_criticalSeparationInvariant_ne_zero
    {n : ℕ} {a : Point n} (ha : Function.Injective a) (hn : 1 ≤ n)
    (h : criticalSeparationInvariant n (realGeneratingPolynomial a) ≠ 0) :
    HasDistinctCriticalValues a := by
  apply hasDistinctCriticalValues_of_real_critical_eval_inj ha hn
  exact (criticalSeparationInvariant_ne_zero_iff_eval_inj n (realGeneratingPolynomial a)
    (realGeneratingPolynomial_natDegree a) hn (realGeneratingPolynomial_derivative_splits ha)
    (realGeneratingPolynomial_derivative_roots_nodup ha)).1 h

/-- The universal monic polynomial written in its generating roots. -/
def universalGeneratingPolynomial (n : ℕ) : Polynomial (MvPolynomial (Fin n) ℝ) :=
  ∏ i, (Polynomial.X - Polynomial.C (MvPolynomial.X i))

@[simp] theorem universalGeneratingPolynomial_eval {n : ℕ} (a : Point n) :
    (universalGeneratingPolynomial n).map (MvPolynomial.eval a) = realGeneratingPolynomial a := by
  simp [universalGeneratingPolynomial, realGeneratingPolynomial, Polynomial.map_prod]

@[simp] theorem universalGeneratingPolynomial_eval₂ {K : Type*} [CommRing K]
    (φ : ℝ →+* K) {n : ℕ} (a : Fin n → K) :
    (universalGeneratingPolynomial n).map (MvPolynomial.eval₂Hom φ a) =
      ∏ i, (Polynomial.X - Polynomial.C (a i)) := by
  simp [universalGeneratingPolynomial, Polynomial.map_prod]

/-- The product of coordinate differences vanishes exactly on repeated coordinates. -/
def tupleDistinctnessPolynomial (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X i - MvPolynomial.X j)

theorem tupleDistinctnessPolynomial_ne_zero (n : ℕ) : tupleDistinctnessPolynomial n ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1
    (MvPolynomial.X_injective h).symm)

@[simp] theorem tupleDistinctnessPolynomial_eval_ne_zero_iff {n : ℕ} (a : Point n) :
    MvPolynomial.eval a (tupleDistinctnessPolynomial n) ≠ 0 ↔ Function.Injective a := by
  classical
  simp only [tupleDistinctnessPolynomial, map_prod, map_sub, MvPolynomial.eval_X,
    Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left, Finset.mem_erase, ne_eq,
    and_true, sub_ne_zero]
  constructor
  · intro h i j hij
    by_contra hne
    exact h i j (fun he => hne he.symm) hij
  · intro h i j hij
    exact fun he => hij (h he).symm

/-- Explicit algebraic exceptional-set equation: repeated coordinates or repeated critical heights. -/
def genericCriticalValuesPolynomial (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  tupleDistinctnessPolynomial n * criticalSeparationInvariant n (universalGeneratingPolynomial n)

/-- This principal affine Zariski-open locus is independent of the eventual covering theorem. -/
def genericCriticalValuesLocus (n : ℕ) : Set (Point n) :=
  {a | MvPolynomial.eval a (genericCriticalValuesPolynomial n) ≠ 0}

theorem mem_genericCriticalValuesLocus_iff {n : ℕ} (a : Point n) :
    a ∈ genericCriticalValuesLocus n ↔ Function.Injective a ∧
      criticalSeparationInvariant n (realGeneratingPolynomial a) ≠ 0 := by
  rw [genericCriticalValuesLocus, Set.mem_setOf_eq, genericCriticalValuesPolynomial, map_mul,
    mul_ne_zero_iff, tupleDistinctnessPolynomial_eval_ne_zero_iff,
    ← criticalSeparationInvariant_map, universalGeneratingPolynomial_eval]

theorem genericCriticalValuesLocus_injective {n : ℕ} {a : Point n}
    (ha : a ∈ genericCriticalValuesLocus n) : Function.Injective a :=
  ((mem_genericCriticalValuesLocus_iff a).1 ha).1

theorem genericCriticalValuesLocus_hasDistinctCriticalValues {n : ℕ} (hn : 1 ≤ n)
    {a : Point n} (ha : a ∈ genericCriticalValuesLocus n) : HasDistinctCriticalValues a := by
  obtain ⟨hinj, hdet⟩ := (mem_genericCriticalValuesLocus_iff a).1 ha
  exact hasDistinctCriticalValues_of_criticalSeparationInvariant_ne_zero hinj hn hdet

/-- The affine Zariski topology, given by its usual principal-open generators. -/
@[reducible] def tupleZariskiTopology (n : ℕ) : TopologicalSpace (Point n) :=
  TopologicalSpace.generateFrom (Set.range (fun p : MvPolynomial (Fin n) ℝ =>
    {a : Point n | MvPolynomial.eval a p ≠ 0}))

theorem genericCriticalValuesLocus_isZariskiOpen (n : ℕ) :
    @IsOpen (Point n) (tupleZariskiTopology n) (genericCriticalValuesLocus n) := by
  apply TopologicalSpace.isOpen_generateFrom_of_mem
  exact ⟨genericCriticalValuesPolynomial n, rfl⟩

/-- A nonzero polynomial over the infinite real field has a nonempty principal open. -/
theorem polynomial_principal_open_nonempty {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p ≠ 0) : {a : Point n | MvPolynomial.eval a p ≠ 0}.Nonempty := by
  by_contra h
  apply hp
  apply MvPolynomial.funext
  intro a
  have hz : MvPolynomial.eval a p = 0 := by
    by_contra hn
    exact h ⟨a, hn⟩
  simpa using hz


/-- The explicit resultant polynomial is not identically zero in tuple coordinates. -/
theorem universalCriticalSeparationInvariant_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    criticalSeparationInvariant n (universalGeneratingPolynomial n) ≠ 0 := by
  have hw : criticalSeparationInvariant n (genericWitnessPolynomial n) ≠ 0 :=
    (criticalSeparationInvariant_ne_zero_iff_eval_inj n (genericWitnessPolynomial n)
      (genericWitnessPolynomial_natDegree hn) (by omega) (IsAlgClosed.splits _)
      (genericWitnessPolynomial_derivative_roots_nodup hn)).2
        (genericWitnessPolynomial_critical_eval_inj hn)
  obtain ⟨a, ha, hprod⟩ := genericWitnessPolynomial_exists_root_tuple hn
  intro hz
  apply hw
  rw [← hprod, ← universalGeneratingPolynomial_eval₂ Complex.ofRealHom a,
    criticalSeparationInvariant_map, hz, map_zero]

theorem genericCriticalValuesPolynomial_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    genericCriticalValuesPolynomial n ≠ 0 :=
  mul_ne_zero (tupleDistinctnessPolynomial_ne_zero n)
    (universalCriticalSeparationInvariant_ne_zero hn)

/-- There exist real injective tuples in the explicit principal Zariski-open locus. -/
theorem genericCriticalValuesLocus_nonempty {n : ℕ} (hn : 2 ≤ n) :
    (genericCriticalValuesLocus n).Nonempty :=
  polynomial_principal_open_nonempty (genericCriticalValuesPolynomial_ne_zero hn)

/-- The same algebraic locus is open for the usual Euclidean topology. -/
theorem genericCriticalValuesLocus_isOpen (n : ℕ) : IsOpen (genericCriticalValuesLocus n) := by
  exact isOpen_compl_singleton.preimage (MvPolynomial.continuous_eval _)

/-- Generic critical-value separation, stated through a concrete nonzero polynomial. -/
theorem exists_nonzero_polynomial_critical_value_locus {n : ℕ} (hn : 2 ≤ n) :
    ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧
      {a : Point n | MvPolynomial.eval a p ≠ 0}.Nonempty ∧
      ∀ a : Point n, MvPolynomial.eval a p ≠ 0 →
        Function.Injective a ∧ HasDistinctCriticalValues a := by
  refine ⟨genericCriticalValuesPolynomial n, genericCriticalValuesPolynomial_ne_zero hn,
    genericCriticalValuesLocus_nonempty hn, ?_⟩
  intro a ha
  exact ⟨genericCriticalValuesLocus_injective ha,
    genericCriticalValuesLocus_hasDistinctCriticalValues (by omega) ha⟩


theorem genericCriticalValuesLocus_dense {n : ℕ} (hn : 2 ≤ n) :
    Dense (genericCriticalValuesLocus n) :=
  dense_mvPolynomial_nonvanishing (genericCriticalValuesPolynomial_ne_zero hn)

/-- Every Zariski-open set is open in the usual product topology. -/
theorem euclideanTopology_le_tupleZariskiTopology (n : ℕ) :
    (inferInstance : TopologicalSpace (Point n)) ≤ tupleZariskiTopology n := by
  apply le_generateFrom
  rintro _ ⟨p, rfl⟩
  exact isOpen_mvPolynomial_nonvanishing p

theorem genericCriticalValuesLocus_zariskiDense {n : ℕ} (hn : 2 ≤ n) :
    @Dense (Point n) (tupleZariskiTopology n) (genericCriticalValuesLocus n) := by
  apply (@dense_iff_inter_open (Point n) (tupleZariskiTopology n)
    (genericCriticalValuesLocus n)).mpr
  intro U hU hUne
  have hUE : IsOpen U :=
    (euclideanTopology_le_tupleZariskiTopology n) U hU
  exact (genericCriticalValuesLocus_dense hn).inter_open_nonempty U hUE hUne

/-- The generic locus depends only on the generating set, not its enumeration. -/

theorem genericCriticalValuesLocus_permute_iff {n : ℕ} (a : Point n)
    (σ : Equiv.Perm (Fin n)) :
    permute a σ ∈ genericCriticalValuesLocus n ↔ a ∈ genericCriticalValuesLocus n := by
  have hg : realGeneratingPolynomial (permute a σ) = realGeneratingPolynomial a := by
    exact Fintype.prod_equiv σ _ _ (fun _ => rfl)
  rw [mem_genericCriticalValuesLocus_iff, mem_genericCriticalValuesLocus_iff, hg]
  constructor
  · rintro ⟨hinj, h⟩
    refine ⟨?_, h⟩
    intro i j hij
    have hi := hinj (show permute a σ (σ.symm i) = permute a σ (σ.symm j) by
      simpa [permute] using hij)
    exact σ.symm.injective hi
  · rintro ⟨hinj, h⟩
    exact ⟨hinj.comp σ.injective, h⟩

end
end PermutohedronCover
