import PermutohedronCover.Basic

/-! Polynomial identities for the paper's signed one-parameter family. -/
namespace PermutohedronCover

noncomputable section
open scoped BigOperators
open Polynomial

/-- The elementary symmetric function, with degree zero equal to one. -/
def elementarySymmetric {n : ℕ} (a : Fin n → ℂ) (k : ℕ) : ℂ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, a i

theorem elementarySymmetric_eq_esymm {n : ℕ} (a : Fin n → ℂ) (k : ℕ) :
    elementarySymmetric a k = ((Finset.univ : Finset (Fin n)).val.map a).esymm k :=
  (Finset.esymm_map_val a Finset.univ k).symm

@[simp] theorem elementarySymmetric_zero {n : ℕ} (a : Fin n → ℂ) :
    elementarySymmetric a 0 = 1 := by simp [elementarySymmetric]

@[simp] theorem elementarySymmetric_one {n : ℕ} (a : Fin n → ℂ) :
    elementarySymmetric a 1 = ∑ i, a i := by
  simp [elementarySymmetric, Finset.powersetCard_one]

@[simp] theorem elementarySymmetric_top {n : ℕ} (a : Fin n → ℂ) :
    elementarySymmetric a n = ∏ i, a i := by
  simpa [elementarySymmetric] using
    congrArg (fun s : Finset (Finset (Fin n)) => ∑ t ∈ s, ∏ i ∈ t, a i)
      (Finset.powersetCard_self (Finset.univ : Finset (Fin n)))

@[simp] theorem elementarySymmetric_permute {n : ℕ} (a : Fin n → ℂ)
    (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    elementarySymmetric (a ∘ σ) k = elementarySymmetric a k := by
  simp only [elementarySymmetric_eq_esymm, ← Multiset.map_map,
    Multiset.map_univ_val_equiv]

theorem generatingPolynomial_monic {n : ℕ} (a : Point n) :
    (generatingPolynomial a).Monic :=
  Polynomial.monic_prod_X_sub_C (fun i => (a i : ℂ)) Finset.univ

@[simp] theorem generatingPolynomial_natDegree {n : ℕ} (a : Point n) :
    (generatingPolynomial a).natDegree = n := by
  unfold generatingPolynomial
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (a i : ℂ))]
  simp

theorem generatingPolynomial_degree {n : ℕ} (a : Point n) :
    (generatingPolynomial a).degree = n := by
  rw [Polynomial.degree_eq_natDegree (generatingPolynomial_monic a).ne_zero,
    generatingPolynomial_natDegree]

@[simp] theorem generatingPolynomial_permute {n : ℕ} (a : Point n)
    (σ : Equiv.Perm (Fin n)) : generatingPolynomial (permute a σ) = generatingPolynomial a := by
  exact Equiv.prod_comp σ (fun i => Polynomial.X - Polynomial.C (a i : ℂ))

@[simp] theorem familyPolynomial_permute {n : ℕ} (a : Point n)
    (σ : Equiv.Perm (Fin n)) : familyPolynomial (permute a σ) = familyPolynomial a := by
  simp [familyPolynomial]

@[simp] theorem fiberPolynomial_permute {n : ℕ} (a : Point n)
    (σ : Equiv.Perm (Fin n)) (y : ℂ) :
    fiberPolynomial (permute a σ) y = fiberPolynomial a y := by simp [fiberPolynomial]

@[simp] theorem criticalValueSet_permute {n : ℕ} (a : Point n)
    (σ : Equiv.Perm (Fin n)) : criticalValueSet (permute a σ) = criticalValueSet a := by
  simp [criticalValueSet]

@[simp] theorem hasDistinctCriticalValues_permute {n : ℕ} (a : Point n)
    (σ : Equiv.Perm (Fin n)) :
    HasDistinctCriticalValues (permute a σ) ↔ HasDistinctCriticalValues a := by
  simp [HasDistinctCriticalValues]

@[simp] theorem generatingPolynomial_eval {n : ℕ} (a : Point n) (z : ℂ) :
    (generatingPolynomial a).eval z = ∏ i, (z - (a i : ℂ)) := by
  simp [generatingPolynomial, Polynomial.eval_prod]

@[simp] theorem generatingPolynomial_eval_zero {n : ℕ} (a : Point n) :
    (generatingPolynomial a).eval 0 = (-1 : ℂ)^n * ∏ i, (a i : ℂ) := by
  simp [Finset.prod_neg]

@[simp] theorem familyPolynomial_eval_zero {n : ℕ} (a : Point n) :
    (familyPolynomial a).eval 0 = 0 := by
  simp only [familyPolynomial, Polynomial.eval_sub, Polynomial.eval_C, sub_self]

@[simp] theorem familyPolynomial_derivative {n : ℕ} (a : Point n) :
    (familyPolynomial a).derivative = (generatingPolynomial a).derivative := by
  simp only [familyPolynomial, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero]

@[simp] theorem fiberPolynomial_derivative {n : ℕ} (a : Point n) (y : ℂ) :
    (fiberPolynomial a y).derivative = (generatingPolynomial a).derivative := by
  simp only [fiberPolynomial, Polynomial.derivative_add, Polynomial.derivative_C, add_zero,
    familyPolynomial_derivative]

@[simp] theorem familyPolynomial_natDegree {n : ℕ} (a : Point n) :
    (familyPolynomial a).natDegree = n := by
  rw [familyPolynomial, Polynomial.natDegree_sub_C, generatingPolynomial_natDegree]

theorem familyPolynomial_monic {n : ℕ} (a : Point n) (hn : 1 ≤ n) :
    (familyPolynomial a).Monic := by
  apply (generatingPolynomial_monic a).sub_of_left
  exact Polynomial.degree_C_lt.trans_le (by simpa [generatingPolynomial_degree] using hn)

@[simp] theorem fiberPolynomial_natDegree {n : ℕ} (a : Point n) (y : ℂ) :
    (fiberPolynomial a y).natDegree = n := by
  rw [fiberPolynomial, Polynomial.natDegree_add_C, familyPolynomial_natDegree]

theorem fiberPolynomial_monic {n : ℕ} (a : Point n) (hn : 1 ≤ n) (y : ℂ) :
    (fiberPolynomial a y).Monic := by
  apply (familyPolynomial_monic a hn).add_of_left
  have hdeg : (familyPolynomial a).degree = n := by
    rw [Polynomial.degree_eq_natDegree (familyPolynomial_monic a hn).ne_zero,
      familyPolynomial_natDegree]
  exact Polynomial.degree_C_lt.trans_le (by simpa [hdeg] using hn)

/-- At the product of the generating numbers the family recovers their root polynomial. -/
theorem fiberPolynomial_at_product {n : ℕ} (a : Point n) :
    fiberPolynomial a (∏ i, (a i : ℂ)) = generatingPolynomial a := by
  rw [fiberPolynomial, familyPolynomial, generatingPolynomial_eval_zero, sub_add_cancel]

theorem prod_X_sub_C_eq_sum_elementarySymmetric {n : ℕ} (x : Fin n → ℂ) :
    (∏ i, (Polynomial.X - Polynomial.C (x i))) = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((-1 : ℂ)^k * elementarySymmetric x k) * Polynomial.X ^ (n - k) := by
  have h := Multiset.prod_X_sub_X_eq_sum_esymm
    ((Finset.univ : Finset (Fin n)).val.map x)
  simpa [Finset.prod, Multiset.map_map, Function.comp_def,
    elementarySymmetric_eq_esymm, map_mul, map_pow, mul_assoc] using h

theorem prod_X_sub_C_coeff_eq_elementarySymmetric {n : ℕ} (x : Fin n → ℂ)
    {j : ℕ} (hj : j ≤ n) :
    (∏ i, (Polynomial.X - Polynomial.C (x i))).coeff j =
      (-1 : ℂ)^(n - j) * elementarySymmetric x (n - j) := by
  have h := Multiset.prod_X_sub_C_coeff
    ((Finset.univ : Finset (Fin n)).val.map x) (k := j) (by simpa using hj)
  simpa [Finset.prod, Multiset.map_map, Function.comp_def,
    elementarySymmetric_eq_esymm] using h

theorem fiberPolynomial_coeff_zero {n : ℕ} (a : Point n) (y : ℂ) :
    (fiberPolynomial a y).coeff 0 = (-1 : ℂ)^n * y := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp only [fiberPolynomial, Polynomial.eval_add, Polynomial.eval_C,
    familyPolynomial_eval_zero, zero_add]

theorem fiberPolynomial_coeff_of_pos {n : ℕ} (a : Point n) (y : ℂ)
    {j : ℕ} (hj : 0 < j) :
    (fiberPolynomial a y).coeff j = (generatingPolynomial a).coeff j := by
  simp only [fiberPolynomial, familyPolynomial, Polynomial.coeff_add,
    Polynomial.coeff_sub, Polynomial.coeff_C, if_neg (Nat.ne_of_gt hj),
    sub_zero, add_zero]

/-- The symmetric equations of an ordered fiber are exactly its root factorization. -/
theorem prod_X_sub_C_eq_fiberPolynomial_iff {n : ℕ} (a : Point n) (y : ℂ)
    (x : Fin n → ℂ) :
    (∏ i, (Polynomial.X - Polynomial.C (x i))) = fiberPolynomial a y ↔
      (∀ k, 1 ≤ k → k < n → elementarySymmetric x k =
        elementarySymmetric (fun i => (a i : ℂ)) k) ∧ elementarySymmetric x n = y := by
  constructor
  · intro h
    constructor
    · intro k hk hkn
      have hc := congrArg (fun p : Polynomial ℂ => p.coeff (n - k)) h
      rw [prod_X_sub_C_coeff_eq_elementarySymmetric x (Nat.sub_le n k),
        fiberPolynomial_coeff_of_pos a y (by omega)] at hc
      unfold generatingPolynomial at hc
      rw [prod_X_sub_C_coeff_eq_elementarySymmetric _ (Nat.sub_le n k)] at hc
      simp only [Nat.sub_sub_self (Nat.le_of_lt hkn)] at hc
      exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) hc
    · have hc := congrArg (fun p : Polynomial ℂ => p.coeff 0) h
      rw [prod_X_sub_C_coeff_eq_elementarySymmetric x (Nat.zero_le n),
        fiberPolynomial_coeff_zero, Nat.sub_zero] at hc
      exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) hc
  · rintro ⟨h, htop⟩
    ext j
    by_cases hj0 : j = 0
    · subst j
      rw [prod_X_sub_C_coeff_eq_elementarySymmetric x (Nat.zero_le n),
        fiberPolynomial_coeff_zero, Nat.sub_zero, htop]
    · by_cases hj : j ≤ n
      · rw [prod_X_sub_C_coeff_eq_elementarySymmetric x hj,
          fiberPolynomial_coeff_of_pos a y (Nat.pos_of_ne_zero hj0)]
        unfold generatingPolynomial
        rw [prod_X_sub_C_coeff_eq_elementarySymmetric _ hj]
        by_cases hjn : j = n
        · subst j
          simp
        · rw [h (n - j) (by omega) (by omega)]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt,
          Polynomial.coeff_eq_zero_of_natDegree_lt]
        · simpa using Nat.lt_of_not_ge hj
        · rw [Polynomial.natDegree_prod_of_monic _ _
            (fun i _ => Polynomial.monic_X_sub_C (x i))]
          simpa using Nat.lt_of_not_ge hj

theorem generatingPolynomial_eq_sum_elementarySymmetric {n : ℕ} (a : Point n) :
    generatingPolynomial a = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((-1 : ℂ)^k * elementarySymmetric (fun i => (a i : ℂ)) k) *
        Polynomial.X ^ (n - k) := by
  have h := Multiset.prod_X_sub_X_eq_sum_esymm
    ((Finset.univ : Finset (Fin n)).val.map (fun i => (a i : ℂ)))
  simpa [generatingPolynomial, Finset.prod, Multiset.map_map, Function.comp_def,
    elementarySymmetric_eq_esymm, map_mul, map_pow, mul_assoc] using h

/-- The missing constant term gives exactly the paper's elementary-symmetric formula. -/
theorem familyPolynomial_eq_sum_elementarySymmetric {n : ℕ} (a : Point n) :
    familyPolynomial a = ∑ k ∈ Finset.range n,
      Polynomial.C ((-1 : ℂ)^k * elementarySymmetric (fun i => (a i : ℂ)) k) *
        Polynomial.X ^ (n - k) := by
  unfold familyPolynomial
  rw [generatingPolynomial_eval_zero, generatingPolynomial_eq_sum_elementarySymmetric,
    Finset.sum_range_succ]
  simp

end
end PermutohedronCover
