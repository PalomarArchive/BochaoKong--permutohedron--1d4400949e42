import Mathlib

/-!
# A witness for generic critical-value separation

The polynomial `X^n-X`, over the complex numbers, has `n` simple roots and
`n-1` simple critical points. Its value at a critical point is a fixed nonzero
scalar multiple of that point, so all critical values are distinct.

The complete injective complex root tuple provided here is intended to show
that a universal polynomial condition in tuple coordinates is nonzero. No
claim is made that these witness roots themselves form a real tuple.
-/

namespace PermutohedronCover
noncomputable section
open Polynomial
open scoped BigOperators

/-- A complex polynomial witness for nonvanishing of the universal discriminant locus.
Its roots are used over `ℂ`; no real-rootedness is asserted. -/
def genericWitnessPolynomial (n : ℕ) : Polynomial ℂ := X ^ n - X

@[simp] theorem genericWitnessPolynomial_eval (n : ℕ) (z : ℂ) :
    (genericWitnessPolynomial n).eval z = z ^ n - z := by
  simp [genericWitnessPolynomial]

@[simp] theorem genericWitnessPolynomial_derivative (n : ℕ) :
    (genericWitnessPolynomial n).derivative = C (n : ℂ) * X ^ (n - 1) - 1 := by
  simp [genericWitnessPolynomial, derivative_X_pow]

@[simp] theorem genericWitnessPolynomial_derivative_eval (n : ℕ) (z : ℂ) :
    (genericWitnessPolynomial n).derivative.eval z = (n : ℂ) * z ^ (n - 1) - 1 := by
  simp

@[simp] theorem genericWitnessPolynomial_natDegree {n : ℕ} (hn : 2 ≤ n) :
    (genericWitnessPolynomial n).natDegree = n := by
  unfold genericWitnessPolynomial
  rw [natDegree_sub_eq_left_of_natDegree_lt (by simp; omega)]
  simp

theorem genericWitnessPolynomial_monic {n : ℕ} (hn : 2 ≤ n) :
    (genericWitnessPolynomial n).Monic := by
  apply (monic_X_pow n).sub_of_left
  simp only [degree_X, degree_X_pow]
  exact_mod_cast (show 1 < n by omega)

theorem genericWitnessPolynomial_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    genericWitnessPolynomial n ≠ 0 := (genericWitnessPolynomial_monic hn).ne_zero

/-- At a critical point, the height is a fixed nonzero scalar multiple of the point. -/
theorem genericWitnessPolynomial_critical_height {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : (genericWitnessPolynomial n).derivative.eval z = 0) :
    (n : ℂ) * (genericWitnessPolynomial n).eval z = (1 - (n : ℂ)) * z := by
  have hz' : (n : ℂ) * z ^ (n - 1) = 1 := by
    simpa only [genericWitnessPolynomial_derivative_eval, sub_eq_zero] using hz
  have hp : z ^ n = z ^ (n - 1) * z := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [genericWitnessPolynomial_eval, hp]
  calc
    (n : ℂ) * (z ^ (n - 1) * z - z) = ((n : ℂ) * z ^ (n - 1)) * z - (n : ℂ) * z := by ring
    _ = (1 - (n : ℂ)) * z := by rw [hz']; ring

/-- The critical values of the witness are pairwise distinct. -/
theorem genericWitnessPolynomial_critical_eval_inj {n : ℕ} (hn : 2 ≤ n) :
    Set.InjOn (fun z : ℂ => (genericWitnessPolynomial n).eval z)
      {z | (genericWitnessPolynomial n).derivative.eval z = 0} := by
  intro z hz w hw he
  have h := congrArg (fun y : ℂ => (n : ℂ) * y) he
  rw [genericWitnessPolynomial_critical_height hn hz,
    genericWitnessPolynomial_critical_height hn hw] at h
  apply mul_left_cancel₀ (show (1 - (n : ℂ)) ≠ 0 from ?_) h
  apply sub_ne_zero.mpr
  norm_cast
  omega

theorem genericWitnessPolynomial_critical_ne_zero {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : (genericWitnessPolynomial n).derivative.eval z = 0) : z ≠ 0 := by
  intro h
  rw [genericWitnessPolynomial_derivative_eval, h, zero_pow (by omega : n - 1 ≠ 0)] at hz
  norm_num at hz

theorem genericWitnessPolynomial_simple_roots {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : (genericWitnessPolynomial n).eval z = 0) :
    (genericWitnessPolynomial n).derivative.eval z ≠ 0 := by
  intro hd
  have h := genericWitnessPolynomial_critical_height hn hd
  rw [hz, mul_zero] at h
  have hnz : (1 - (n : ℂ)) ≠ 0 := by
    apply sub_ne_zero.mpr
    norm_cast
    omega
  have hz0 := (mul_eq_zero.mp h.symm).resolve_left hnz
  exact genericWitnessPolynomial_critical_ne_zero hn hd hz0

/-- The elementary multiplicity criterion used for both witness polynomials. -/
theorem polynomial_roots_nodup_of_derivative_ne_zero (p : Polynomial ℂ) (hp : p ≠ 0)
    (hs : ∀ z : ℂ, p.eval z = 0 → p.derivative.eval z ≠ 0) : p.roots.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro z
  rw [Polynomial.count_roots]
  by_contra h
  have hh := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp).1 (by omega : 1 < p.rootMultiplicity z)
  exact hs z hh.1 hh.2

theorem genericWitnessPolynomial_roots_nodup {n : ℕ} (hn : 2 ≤ n) :
    (genericWitnessPolynomial n).roots.Nodup :=
  polynomial_roots_nodup_of_derivative_ne_zero _ (genericWitnessPolynomial_ne_zero hn)
    (fun _ => genericWitnessPolynomial_simple_roots hn)

@[simp] theorem genericWitnessPolynomial_roots_card {n : ℕ} (hn : 2 ≤ n) :
    (genericWitnessPolynomial n).roots.card = n := by
  rw [← (IsAlgClosed.splits (genericWitnessPolynomial n)).natDegree_eq_card_roots,
    genericWitnessPolynomial_natDegree hn]

@[simp] theorem genericWitnessPolynomial_second_derivative_eval (n : ℕ) (z : ℂ) :
    (genericWitnessPolynomial n).derivative.derivative.eval z =
      (n : ℂ) * ((n - 1 : ℕ) : ℂ) * z ^ (n - 2) := by
  simp [genericWitnessPolynomial_derivative, derivative_X_pow, Nat.sub_sub, mul_assoc]

theorem genericWitnessPolynomial_simple_critical_points {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : (genericWitnessPolynomial n).derivative.eval z = 0) :
    (genericWitnessPolynomial n).derivative.derivative.eval z ≠ 0 := by
  rw [genericWitnessPolynomial_second_derivative_eval]
  apply mul_ne_zero
  · apply mul_ne_zero <;> exact_mod_cast (by omega : _ ≠ 0)
  · exact pow_ne_zero _ (genericWitnessPolynomial_critical_ne_zero hn hz)

@[simp] theorem genericWitnessPolynomial_derivative_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    (genericWitnessPolynomial n).derivative ≠ 0 := by
  rw [Polynomial.derivative_ne_zero, genericWitnessPolynomial_natDegree hn]
  omega

theorem genericWitnessPolynomial_derivative_roots_nodup {n : ℕ} (hn : 2 ≤ n) :
    (genericWitnessPolynomial n).derivative.roots.Nodup :=
  polynomial_roots_nodup_of_derivative_ne_zero _ (genericWitnessPolynomial_derivative_ne_zero hn)
    (fun _ => genericWitnessPolynomial_simple_critical_points hn)

@[simp] theorem genericWitnessPolynomial_derivative_roots_card {n : ℕ} (hn : 2 ≤ n) :
    (genericWitnessPolynomial n).derivative.roots.card = n - 1 := by
  rw [← (IsAlgClosed.splits (genericWitnessPolynomial n).derivative).natDegree_eq_card_roots,
    natDegree_derivative, genericWitnessPolynomial_natDegree hn]

/-- The witness has an injective complete complex root tuple. This supplies a point
at which a universal polynomial in the generating roots can be specialized. -/
theorem genericWitnessPolynomial_exists_root_tuple {n : ℕ} (hn : 2 ≤ n) :
    ∃ a : Fin n → ℂ, Function.Injective a ∧
      (∏ i : Fin n, (X - C (a i))) = genericWitnessPolynomial n := by
  classical
  let S := (genericWitnessPolynomial n).roots.toFinset
  have hcard : S.card = n := by
    rw [Multiset.toFinset_card_of_nodup (genericWitnessPolynomial_roots_nodup hn),
      genericWitnessPolynomial_roots_card hn]
  let e : Fin n ≃ S := (Finset.equivFinOfCardEq hcard).symm
  let a : Fin n → ℂ := fun i => (e i).val
  have hval : S.val = (genericWitnessPolynomial n).roots := by
    exact (genericWitnessPolynomial_roots_nodup hn).dedup
  have hfactor : genericWitnessPolynomial n = ∏ z ∈ S, (X - C z) := by
    calc
      genericWitnessPolynomial n = ((genericWitnessPolynomial n).roots.map (X - C ·)).prod :=
        (IsAlgClosed.splits _).eq_prod_roots_of_monic (genericWitnessPolynomial_monic hn)
      _ = (S.val.map (X - C ·)).prod := by rw [hval]
      _ = ∏ z ∈ S, (X - C z) := rfl
  refine ⟨a, ?_, ?_⟩
  · intro i j hij
    exact e.injective (Subtype.ext hij)
  · calc
      (∏ i : Fin n, (X - C (a i))) = ∏ z : S, (X - C (z.val)) :=
        Fintype.prod_equiv e _ _ (fun _ => rfl)
      _ = ∏ z ∈ S, (X - C z) := by
        simpa using Finset.prod_coe_sort S (fun z : ℂ => (X - C z : Polynomial ℂ))
      _ = genericWitnessPolynomial n := hfactor.symm

/-- The actual signed branch-value set of the witness has `n-1` elements. -/
theorem genericWitnessPolynomial_hasDistinctCriticalValues {n : ℕ} (hn : 2 ≤ n) :
    ∃ B : Finset ℂ,
      (B : Set ℂ) = {v | ∃ z : ℂ, (genericWitnessPolynomial n).derivative.eval z = 0 ∧
        (genericWitnessPolynomial n).eval z + (-1 : ℂ) ^ n * v = 0} ∧ B.card = n - 1 := by
  classical
  let R := (genericWitnessPolynomial n).derivative.roots.toFinset
  let f : ℂ → ℂ := fun z => -(genericWitnessPolynomial n).eval z / (-1 : ℂ) ^ n
  have hs : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hroot (z : ℂ) : z ∈ R ↔ (genericWitnessPolynomial n).derivative.eval z = 0 := by
    simp only [R, Multiset.mem_toFinset,
      Polynomial.mem_roots (genericWitnessPolynomial_derivative_ne_zero hn), Polynomial.IsRoot]
  have hf : Set.InjOn f R := by
    intro z hz w hw hzw
    apply genericWitnessPolynomial_critical_eval_inj hn ((hroot z).1 hz) ((hroot w).1 hw)
    exact neg_injective ((div_left_inj' hs).1 hzw)
  refine ⟨R.image f, ?_, ?_⟩
  · ext v
    constructor
    · intro hv
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
      refine ⟨z, (hroot z).1 hz, ?_⟩
      change (genericWitnessPolynomial n).eval z + (-1 : ℂ) ^ n *
        (-(genericWitnessPolynomial n).eval z / (-1 : ℂ) ^ n) = 0
      field_simp
      ring
    · rintro ⟨z, hz, hv⟩
      refine Finset.mem_image.mpr ⟨z, (hroot z).2 hz, ?_⟩
      apply (div_eq_iff hs).2
      change -(genericWitnessPolynomial n).eval z = v * (-1 : ℂ) ^ n
      linear_combination -hv
  · rw [Finset.card_image_of_injOn hf, Multiset.toFinset_card_of_nodup
      (genericWitnessPolynomial_derivative_roots_nodup hn),
      genericWitnessPolynomial_derivative_roots_card hn]

theorem genericWitnessPolynomial_separable {n : ℕ} (hn : 2 ≤ n) :
    (genericWitnessPolynomial n).Separable :=
  (Polynomial.nodup_roots_iff_of_splits (genericWitnessPolynomial_ne_zero hn)
    (IsAlgClosed.splits _)).1 (genericWitnessPolynomial_roots_nodup hn)

theorem genericWitnessPolynomial_derivative_separable {n : ℕ} (hn : 2 ≤ n) :
    (genericWitnessPolynomial n).derivative.Separable :=
  (Polynomial.nodup_roots_iff_of_splits (genericWitnessPolynomial_derivative_ne_zero hn)
    (IsAlgClosed.splits _)).1 (genericWitnessPolynomial_derivative_roots_nodup hn)

end
end PermutohedronCover
