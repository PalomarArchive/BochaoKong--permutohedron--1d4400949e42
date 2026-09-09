import PermutohedronCover.SymmetricPolynomials
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section
open scoped BigOperators
open MvPolynomial Finsupp
namespace PermutohedronCover

/-- The weight of the variable representing the `(i+1)`st elementary symmetric polynomial. -/
def elementaryWeight {n : ℕ} (i : Fin n) : ℕ := i.val + 1

lemma esymm_isHomogeneous {R σ : Type*} [CommSemiring R] [Fintype σ] (k : ℕ) :
    (MvPolynomial.esymm σ R k).IsHomogeneous k := by
  classical
  unfold MvPolynomial.esymm
  apply IsHomogeneous.sum
  intro s hs
  have hcard := (Finset.mem_powersetCard.mp hs).2
  have h := IsHomogeneous.prod s (fun i : σ => (X i : MvPolynomial σ R)) (fun _ => 1)
    (fun i _ => isHomogeneous_X R i)
  simpa [hcard] using h

lemma esymm_monomial_isHomogeneous {R : Type*} [CommSemiring R] {n : ℕ}
    (d : Fin n →₀ ℕ) (r : R) :
    (aeval (fun i : Fin n => esymm (Fin n) R (i.val + 1)) (monomial d r)).IsHomogeneous
      (weight elementaryWeight d) := by
  rw [aeval_monomial, algebraMap_eq]
  apply IsHomogeneous.C_mul
  unfold Finsupp.prod
  have h := IsHomogeneous.prod d.support
    (fun i => esymm (Fin n) R (i.val + 1) ^ d i)
    (fun i => d i * (i.val + 1)) (fun i _ => by
      simpa [nsmul_eq_mul, mul_comm] using (esymm_isHomogeneous (R := R) (σ := Fin n) (i.val + 1)).pow (d i))
  exact h

lemma esymm_component_compatibility {R : Type*} [CommSemiring R] {n : ℕ}
    (q : MvPolynomial (Fin n) R) (k : ℕ) :
    aeval (fun i : Fin n => esymm (Fin n) R (i.val + 1))
      (weightedHomogeneousComponent elementaryWeight k q) =
    homogeneousComponent k (aeval (fun i : Fin n => esymm (Fin n) R (i.val + 1)) q) := by
  classical
  induction q using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial elementaryWeight d r rfl),
      homogeneousComponent_of_mem (esymm_monomial_isHomogeneous d r)]
    split_ifs <;> simp
  | add p q hp hq => simp only [map_add, hp, hq]

/-- Injectivity of the elementary-symmetric substitution makes the usual fundamental
 theorem degree-sensitive: every elementary monomial has weight at most the resulting degree. -/
lemma weight_le_totalDegree_esymmAlgHom {R : Type*} [CommRing R] {n : ℕ}
    (q : MvPolynomial (Fin n) R) {d : Fin n →₀ ℕ} (hd : d ∈ q.support) :
    weight elementaryWeight d ≤ (esymmAlgHom (Fin n) R n q).val.totalDegree := by
  classical
  by_contra h
  have hz : homogeneousComponent (weight elementaryWeight d)
      ((esymmAlgHom (Fin n) R n q).val) = 0 :=
    homogeneousComponent_eq_zero _ _ (Nat.lt_of_not_ge h)
  rw [esymmAlgHom_apply, ← esymm_component_compatibility] at hz
  have hc : weightedHomogeneousComponent elementaryWeight (weight elementaryWeight d) q = 0 := by
    apply esymmAlgHom_fin_injective R le_rfl
    apply Subtype.ext
    simpa [esymmAlgHom_apply] using hz
  have he := congrArg (coeff d) hc
  exact MvPolynomial.mem_support_iff.mp hd (by simpa [coeff_weightedHomogeneousComponent] using he)


/-- The product of all coordinate renamings of a polynomial. -/
def permutationNorm {R : Type*} [CommSemiring R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∏ σ : Equiv.Perm (Fin n), rename σ p

lemma permutationNorm_isSymmetric {R : Type*} [CommSemiring R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) : (permutationNorm p).IsSymmetric := by
  classical
  intro τ
  unfold permutationNorm
  rw [map_prod]
  apply Fintype.prod_equiv (Equiv.mulLeft τ)
  intro σ
  simp only [rename_rename]
  rfl

lemma permutationNorm_totalDegree_le {R : Type*} [CommSemiring R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) :
    (permutationNorm p).totalDegree ≤ n.factorial * p.totalDegree := by
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), (rename σ p).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), p.totalDegree :=
      Finset.sum_le_sum fun σ _ => totalDegree_rename_le σ p
    _ = n.factorial * p.totalDegree := by simp [Fintype.card_perm]

/-- The affine equation whose norm is used to count hyperplane intersections. -/
def affineEquation {R : Type*} [CommRing R] {n : ℕ} (b : Fin n → R) (c : R) :
    MvPolynomial (Fin n) R := (∑ i, C (b i) * X i) - C c

lemma affineEquation_totalDegree_le {R : Type*} [CommRing R] {n : ℕ}
    (b : Fin n → R) (c : R) : (affineEquation b c).totalDegree ≤ 1 := by
  apply (totalDegree_sub_C_le _ _).trans
  apply totalDegree_finsetSum_le
  intro i _
  exact (isHomogeneous_C_mul_X (b i) i).totalDegree_le

lemma affineEquation_norm_totalDegree_le {R : Type*} [CommRing R] {n : ℕ}
    (b : Fin n → R) (c : R) : (permutationNorm (affineEquation b c)).totalDegree ≤ n.factorial := by
  calc
    _ ≤ n.factorial * (affineEquation b c).totalDegree := permutationNorm_totalDegree_le _
    _ ≤ n.factorial * 1 := Nat.mul_le_mul_left _ (affineEquation_totalDegree_le b c)
    _ = n.factorial := Nat.mul_one _

/-- Retain one elementary coordinate as the polynomial variable, freezing the others. -/
def specializeOne {R : Type*} [CommSemiring R] {n : ℕ} (a : Fin n → R) (j : Fin n) :
    MvPolynomial (Fin n) R →ₐ[R] Polynomial R :=
  aeval (fun i => if i = j then Polynomial.X else Polynomial.C (a i))

lemma specializeOne_monomial_natDegree_le {R : Type*} [CommSemiring R] {n : ℕ}
    (a : Fin n → R) (j : Fin n) (d : Fin n →₀ ℕ) (r : R) :
    (specializeOne a j (monomial d r)).natDegree ≤ d j := by
  classical
  rw [specializeOne, aeval_monomial]
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  unfold Finsupp.prod
  calc
    _ ≤ ∑ i ∈ d.support, ((if i = j then Polynomial.X else Polynomial.C (a i)) ^ d i).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i ∈ d.support, if i = j then d i else 0 := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with h
      · simpa using (Polynomial.natDegree_pow_le (p := (Polynomial.X : Polynomial R)) (n := d i)).trans (Nat.mul_le_mul_left _ Polynomial.natDegree_X_le)
      · rw [← map_pow, Polynomial.natDegree_C]
    _ = d j := by
      by_cases h : j ∈ d.support
      · simp [h]
      · simp [h, Finsupp.notMem_support_iff.mp h]

lemma specializeOne_natDegree_le {R : Type*} [CommSemiring R] {n : ℕ}
    (a : Fin n → R) (j : Fin n) (q : MvPolynomial (Fin n) R) (D : ℕ)
    (hD : ∀ d ∈ q.support, d j ≤ D) : (specializeOne a j q).natDegree ≤ D := by
  classical
  rw [q.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  exact (specializeOne_monomial_natDegree_le a j d _).trans (hD d hd)

lemma last_mul_exponent_le_weight {n : ℕ} (d : Fin (n + 1) →₀ ℕ) :
    (n + 1) * d (Fin.last n) ≤ weight elementaryWeight d := by
  classical
  rw [weight_apply]
  by_cases h : Fin.last n ∈ d.support
  · simpa [Finsupp.sum, elementaryWeight, mul_comm] using
      (Finset.single_le_sum (f := fun i => d i * (i.val + 1)) (fun i _ => Nat.zero_le _) h)
  · simp [Finsupp.notMem_support_iff.mp h]

/-- Freezing the first `n` elementary coordinates divides the total-degree bound by `n+1`. -/
lemma specialize_last_natDegree_le {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin (n + 1) → R) (q : MvPolynomial (Fin (n + 1)) R) :
    (specializeOne a (Fin.last n) q).natDegree ≤
      (esymmAlgHom (Fin (n + 1)) R (n + 1) q).val.totalDegree / (n + 1) := by
  apply specializeOne_natDegree_le
  intro d hd
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mpr
  simpa [mul_comm] using (last_mul_exponent_le_weight d).trans
    (weight_le_totalDegree_esymmAlgHom q hd)


/-- The uniquely determined expression of the affine norm in elementary coordinates. -/
def affineNormExpression {R : Type*} [CommRing R] {n : ℕ}
    (b : Fin n → R) (c : R) : MvPolynomial (Fin n) R :=
  (esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).symm
    ⟨permutationNorm (affineEquation b c), permutationNorm_isSymmetric _⟩

lemma esymm_affineNormExpression {R : Type*} [CommRing R] {n : ℕ}
    (b : Fin n → R) (c : R) :
    (esymmAlgHom (Fin n) R n (affineNormExpression b c)).val =
      permutationNorm (affineEquation b c) := by
  exact congrArg Subtype.val ((esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).apply_symm_apply _)

/-- The norm polynomial on the line where the lower elementary coordinates are fixed. -/
def specializedAffineNorm {R : Type*} [CommRing R] {n : ℕ}
    (s b : Fin (n + 1) → R) (c : R) : Polynomial R :=
  specializeOne s (Fin.last n) (affineNormExpression b c)

/-- The sharp factorial degree bound, including the weighted fundamental-theorem step. -/
theorem specializedAffineNorm_natDegree_le {R : Type*} [CommRing R] {n : ℕ}
    (s b : Fin (n + 1) → R) (c : R) :
    (specializedAffineNorm s b c).natDegree ≤ n.factorial := by
  calc
    _ ≤ (esymmAlgHom (Fin (n + 1)) R (n + 1) (affineNormExpression b c)).val.totalDegree /
        (n + 1) := specialize_last_natDegree_le _ _
    _ ≤ (n + 1).factorial / (n + 1) := by
      rw [esymm_affineNormExpression]
      exact Nat.div_le_div_right (affineEquation_norm_totalDegree_le b c)
    _ = n.factorial := by simp [Nat.factorial_succ]

lemma eval_affineEquation {R : Type*} [CommRing R] {n : ℕ}
    (x b : Fin n → R) (c : R) :
    aeval x (affineEquation b c) = (∑ i, b i * x i) - c := by
  simp only [affineEquation, map_sub, map_sum, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply]

lemma eval_permutationNorm_affineEquation {R : Type*} [CommRing R] {n : ℕ}
    (x b : Fin n → R) (c : R) :
    aeval x (permutationNorm (affineEquation b c)) =
      ∏ σ : Equiv.Perm (Fin n), ((∑ i, b i * x (σ i)) - c) := by
  simp only [permutationNorm, map_prod, aeval_rename, eval_affineEquation, Function.comp_apply]

/-- The algebraic norm identity holds on every tuple with the prescribed elementary
 coordinates. Local analytic root branches can therefore be substituted into it directly. -/
theorem specializedAffineNorm_eval_eq_product {R : Type*} [CommRing R] {n : ℕ}
    (s b x : Fin (n + 1) → R) (c y : R)
    (hx : ∀ i : Fin (n + 1), aeval x (esymm (Fin (n + 1)) R (i.val + 1)) =
      if i = Fin.last n then y else s i) :
    (specializedAffineNorm s b c).eval y =
      ∏ σ : Equiv.Perm (Fin (n + 1)), ((∑ i, b i * x (σ i)) - c) := by
  have h : aeval x (permutationNorm (affineEquation b c)) =
      aeval (fun i => if i = Fin.last n then y else s i) (affineNormExpression b c) := by
    rw [← esymm_affineNormExpression, esymmAlgHom_apply, comp_aeval_apply]
    simp only [hx]
  rw [← eval_permutationNorm_affineEquation, h]
  change (Polynomial.aeval y) (aeval (fun i => if i = Fin.last n then Polynomial.X
    else Polynomial.C (s i)) (affineNormExpression b c)) = _
  rw [comp_aeval_apply]
  congr 1
  ext i
  simp only [aeval_X]
  split_ifs <;> simp


/-- The fixed lower elementary coordinates of the generating tuple. -/
def frozenElementaryCoordinates {n : ℕ} (a : Point n) (i : Fin n) : ℂ :=
  elementarySymmetric (fun j => (a j : ℂ)) (i.val + 1)

/-- The concrete norm associated to the generating tuple and a real hyperplane. -/
def hyperplaneNorm {n : ℕ} (a : Point (n + 1)) (H : AffineHyperplane (n + 1)) : Polynomial ℂ :=
  specializedAffineNorm (frozenElementaryCoordinates a)
    (fun i => (H.normal i : ℂ)) (H.constant : ℂ)

theorem hyperplaneNorm_natDegree_le {n : ℕ} (a : Point (n + 1)) (H : AffineHyperplane (n + 1)) :
    (hyperplaneNorm a H).natDegree ≤ n.factorial :=
  specializedAffineNorm_natDegree_le _ _ _


/-- Vieta's equations put every ordered root tuple into the norm identity. -/
theorem hyperplaneNorm_eval_eq_product {n : ℕ} (a : Point (n + 1))
    (H : AffineHyperplane (n + 1)) (x : Fin (n + 1) → ℂ) (y : ℂ)
    (hx : (∏ i, (Polynomial.X - Polynomial.C (x i))) = fiberPolynomial a y) :
    (hyperplaneNorm a H).eval y = ∏ σ : Equiv.Perm (Fin (n + 1)),
      ((∑ i, (H.normal i : ℂ) * x (σ i)) - (H.constant : ℂ)) := by
  have hV := (prod_X_sub_C_eq_fiberPolynomial_iff a y x).mp hx
  apply specializedAffineNorm_eval_eq_product
  intro i
  rw [aeval_esymm_eq_multiset_esymm, ← elementarySymmetric_eq_esymm]
  by_cases hi : i = Fin.last n
  · subst i
    simpa using hV.2
  · rw [if_neg hi]
    apply hV.1 _ (Nat.succ_le_succ (Nat.zero_le _))
    have hil := i.isLt
    have hne : i.val ≠ n := by exact fun h => hi (Fin.ext h)
    omega

end PermutohedronCover
