import PermutohedronCover.RealCriticalPoints

/-!
# Odd standard critical values

For `Gₙ(x) = ∏_{j=1}^n (x-j)`, this file proves that the values at distinct
critical points are distinct whenever `n` is odd. The proof follows the paper's
interlacing, reflection, and comparison of absolute extrema. A square-based
extremum argument supplies the closed-interval comparison without differentiating
an absolute value at a zero.

For `n = 2*k+1`, critical intervals have zero-based indices `j < 2*k`.
Adjacent extrema are compared only when `j + 1 < 2*k`, so both intervals exist.
The signed complex critical-value convention is recovered through the bridge
in `RealCriticalPoints`.
-/
namespace PermutohedronCover
noncomputable section
open scoped BigOperators

def standardProduct (n : ℕ) (x : ℝ) : ℝ :=
  ∏ i : Fin n, (x - ((i.val : ℝ) + 1))

@[simp] theorem standardProduct_zero (x : ℝ) : standardProduct 0 x = 1 := by
  simp [standardProduct]

theorem standardProduct_succ (n : ℕ) (x : ℝ) :
    standardProduct (n + 1) x = (x - 1) * standardProduct n (x - 1) := by
  simp only [standardProduct, Fin.prod_univ_succ, Fin.val_zero, Nat.cast_zero,
    zero_add, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  ring

theorem standardProduct_succ_last (n : ℕ) (x : ℝ) :
    standardProduct (n + 1) x = standardProduct n x * (x - ((n : ℝ) + 1)) := by
  simp [standardProduct, Fin.prod_univ_castSucc]

theorem standardProduct_shift (n : ℕ) (hn : 0 < n) (x : ℝ) :
    (x - (n : ℝ)) * standardProduct n (x + 1) = x * standardProduct n x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [standardProduct_succ k (x + 1), standardProduct_succ_last]
  norm_num
  ring

theorem standardProduct_reflect (n : ℕ) (x : ℝ) :
    standardProduct n ((n : ℝ) + 1 - x) = (-1 : ℝ) ^ n * standardProduct n x := by
  unfold standardProduct
  calc
    (∏ i : Fin n, ((n : ℝ) + 1 - x - ((i.val : ℝ) + 1))) =
        ∏ i : Fin n, (-1 : ℝ) * (x - ((i.val : ℝ) + 1)) := by
      apply Fintype.prod_equiv Fin.revPerm
      intro i
      have h : i.rev.val + i.val + 1 = n := by
        simp only [Fin.val_rev]
        omega
      have hc : (i.rev.val : ℝ) + (i.val : ℝ) + 1 = n := by exact_mod_cast h
      simp only [Fin.revPerm_apply]
      linarith
    _ = (-1 : ℝ) ^ n * ∏ i : Fin n, (x - ((i.val : ℝ) + 1)) := by
      rw [Finset.prod_mul_distrib]
      simp

theorem standardProduct_odd_reflect {n : ℕ} (hn : Odd n) (x : ℝ) :
    standardProduct n ((n : ℝ) + 1 - x) = -standardProduct n x := by
  rw [standardProduct_reflect, hn.neg_one_pow, neg_one_mul]

theorem standardProduct_ne_zero_between (n j : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo ((j : ℝ) + 1) ((j : ℝ) + 2)) :
    standardProduct n x ≠ 0 := by
  unfold standardProduct
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi he
  have he' : x = (i.val : ℝ) + 1 := sub_eq_zero.mp he
  by_cases hij : i.val ≤ j
  · have hc : (i.val : ℝ) ≤ j := by exact_mod_cast hij
    linarith [hx.1]
  · have hc : (j : ℝ) + 1 ≤ i.val := by exact_mod_cast (by omega : j + 1 ≤ i.val)
    linarith [hx.2]

/-- On the unit interval `(j+1,j+2)`, precisely `n-j-1`
factors are negative. Hence the signs of successive intervals alternate. -/
theorem standardProduct_interval_sign {n j : ℕ} (hjn : j + 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo ((j : ℝ) + 1) ((j : ℝ) + 2)) :
    0 < (-1 : ℝ) ^ (n - j - 1) * standardProduct n x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjn
  clear hjn
  rw [show j + 1 + k - j - 1 = k by omega]
  induction k with
  | zero =>
      simp only [pow_zero, Nat.add_zero, one_mul]
      unfold standardProduct
      apply Finset.prod_pos
      intro i hi
      have hij : i.val ≤ j := by omega
      have hreal : (i.val : ℝ) ≤ j := by exact_mod_cast hij
      linarith [hx.1]
  | succ k ih =>
      rw [show j + 1 + (k + 1) = (j + 1 + k) + 1 by omega,
        standardProduct_succ_last, pow_succ]
      have hneg : x - (((j + 1 + k : ℕ) : ℝ) + 1) < 0 := by
        push_cast
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith [hx.2]
      have hpos := mul_pos ih (neg_pos.mpr hneg)
      nlinarith [hpos]


/-- Shifting one unit away from the center strictly increases the absolute product,
provided the starting point is not a root and both evaluations are inside the root range. -/
theorem standardProduct_abs_shift_lt {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx₀ : 0 < x) (hxn : x < n) (hxmid : (n : ℝ) < 2 * x)
    (hx : standardProduct n x ≠ 0) :
    |standardProduct n x| < |standardProduct n (x + 1)| := by
  have h := congrArg abs (standardProduct_shift n hn x)
  rw [abs_mul, abs_mul, abs_of_pos hx₀,
    abs_of_neg (sub_neg.mpr hxn)] at h
  have hpos := abs_pos.mpr hx
  have habs := abs_nonneg (standardProduct n (x + 1))
  nlinarith

/-- A unique critical point between two zeros realizes the maximum absolute value
on their closed interval.  The extremal argument uses the square to avoid differentiating
an absolute value at zero. -/
theorem polynomial_abs_le_of_unique_critical (p : Polynomial ℝ) {a b c : ℝ}
    (hc : c ∈ Set.Ioo a b) (ha : p.eval a = 0) (hb : p.eval b = 0)
    (hcz : p.eval c ≠ 0)
    (hunique : ∀ z ∈ Set.Ioo a b, p.derivative.eval z = 0 → z = c)
    {x : ℝ} (hx : x ∈ Set.Icc a b) : |p.eval x| ≤ |p.eval c| := by
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨c, hc.1.le, hc.2.le⟩
    (p.continuous.pow 2).continuousOn
  have hczsq : 0 < (p.eval c) ^ 2 := sq_pos_of_ne_zero hcz
  have hzpos : 0 < (p.eval z) ^ 2 := lt_of_lt_of_le hczsq (hmax ⟨hc.1.le, hc.2.le⟩)
  have hza : z ≠ a := by intro h; simp [h, ha] at hzpos
  have hzb : z ≠ b := by intro h; simp [h, hb] at hzpos
  have hzi : z ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hz.1 hza.symm, lt_of_le_of_ne hz.2 hzb⟩
  have hloc := hmax.isLocalMax (Icc_mem_nhds hzi.1 hzi.2)
  have hd := (p.hasDerivAt z).pow 2
  have hdz : 2 * p.eval z * p.derivative.eval z = 0 := by
    simpa using IsLocalMax.hasDerivAt_eq_zero hloc hd
  have hpz : p.eval z ≠ 0 := by intro h; simp [h] at hzpos
  have hd0 : p.derivative.eval z = 0 := (mul_eq_zero.mp hdz).resolve_left (mul_ne_zero (by norm_num) hpz)
  have hzc := hunique z hzi hd0
  subst z
  have hm : p.eval x ^ 2 ≤ p.eval c ^ 2 := hmax hx
  exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by simpa only [sq_abs] using hm)

@[simp] theorem realGeneratingPolynomial_standard_eval (n : ℕ) (x : ℝ) :
    (realGeneratingPolynomial (standardTuple n)).eval x = standardProduct n x := by
  simp [realGeneratingPolynomial_eval, standardTuple, standardProduct]

theorem standardProduct_critical_reflect {n : ℕ} {x : ℝ}
    (hx : (realGeneratingPolynomial (standardTuple n)).derivative.eval x = 0) :
    (realGeneratingPolynomial (standardTuple n)).derivative.eval ((n : ℝ) + 1 - x) = 0 := by
  let p := realGeneratingPolynomial (standardTuple n)
  have heq : (fun y : ℝ => p.eval ((n : ℝ) + 1 - y)) =
      (fun y : ℝ => (-1 : ℝ) ^ n * p.eval y) := by
    funext y
    simpa only [p, realGeneratingPolynomial_standard_eval] using standardProduct_reflect n y
  have hd := (p.hasDerivAt ((n : ℝ) + 1 - x)).comp x
    ((hasDerivAt_const x ((n : ℝ) + 1)).sub (hasDerivAt_id x))
  change HasDerivAt (fun y => p.eval ((n : ℝ) + 1 - y))
    (p.derivative.eval ((n : ℝ) + 1 - x) * (0 - 1)) x at hd
  rw [heq] at hd
  have he := hd.unique ((p.hasDerivAt x).const_mul ((-1 : ℝ) ^ n))
  change p.derivative.eval x = 0 at hx
  rw [hx] at he
  simpa using he

@[simp] theorem standardProduct_eval_nat {n j : ℕ} (hj : j < n) :
    standardProduct n ((j : ℝ) + 1) = 0 := by
  unfold standardProduct
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj⟩ : Fin n)) (by simp)


/-- Reflection in an odd function, together with strict absolute growth on the right,
separates all its nonzero extremal values. -/
theorem odd_reflected_sequence_injOn {k : ℕ} (v : ℕ → ℝ)
    (hmono : StrictMonoOn (fun j => |v j|) (Set.Ico k (2 * k)))
    (href : ∀ j, j < 2 * k → v (2 * k - 1 - j) = -v j)
    (hnz : ∀ j, j < 2 * k → v j ≠ 0) : Set.InjOn v (Set.Iio (2 * k)) := by
  have hcross : ∀ i, k ≤ i → i < 2 * k → ∀ j, j < k → j < 2 * k → v i ≠ v j := by
    intro i hik hi j hjk hj he
    have hr : 2 * k - 1 - j ∈ Set.Ico k (2 * k) := by constructor <;> omega
    have heabs : |v i| = |v (2 * k - 1 - j)| := by rw [href j hj, abs_neg, he]
    have hir := hmono.injOn ⟨hik, hi⟩ hr heabs
    rw [hir, href j hj] at he
    exact hnz j hj (by linarith)
  intro i hi j hj he
  change i < 2 * k at hi
  change j < 2 * k at hj
  by_cases hik : k ≤ i
  · by_cases hjk : k ≤ j
    · exact hmono.injOn ⟨hik, hi⟩ ⟨hjk, hj⟩ (congrArg abs he)
    · exact False.elim (hcross i hik hi j (by omega) hj he)
  · by_cases hjk : k ≤ j
    · exact False.elim (hcross j hjk hj i (by omega) hi he.symm)
    · have hri : 2 * k - 1 - i ∈ Set.Ico k (2 * k) := by constructor <;> omega
      have hrj : 2 * k - 1 - j ∈ Set.Ico k (2 * k) := by constructor <;> omega
      have heabs : |v (2 * k - 1 - i)| = |v (2 * k - 1 - j)| := by
        rw [href i hi, href j hj, he]
      have h := hmono.injOn hri hrj heabs
      omega

section CriticalSequence
variable {k : ℕ} {c : ℕ → ℝ}
variable (hinter : ∀ j, j < 2 * k → c j ∈ Set.Ioo ((j : ℝ) + 1) ((j : ℝ) + 2))
variable (hcrit : ∀ j, j < 2 * k →
  (realGeneratingPolynomial (standardTuple (2 * k + 1))).derivative.eval (c j) = 0)
variable (hunique : ∀ j, j < 2 * k → ∀ x ∈ Set.Ioo ((j : ℝ) + 1) ((j : ℝ) + 2),
  (realGeneratingPolynomial (standardTuple (2 * k + 1))).derivative.eval x = 0 → x = c j)

include hinter hunique

theorem standardProduct_critical_abs_max {j : ℕ} (hj : j < 2 * k) {x : ℝ}
    (hx : x ∈ Set.Icc ((j : ℝ) + 1) ((j : ℝ) + 2)) :
    |standardProduct (2 * k + 1) x| ≤ |standardProduct (2 * k + 1) (c j)| := by
  let p := realGeneratingPolynomial (standardTuple (2 * k + 1))
  have ha : p.eval ((j : ℝ) + 1) = 0 := by
    rw [show p = realGeneratingPolynomial (standardTuple (2 * k + 1)) from rfl,
      realGeneratingPolynomial_standard_eval]
    exact standardProduct_eval_nat (by omega)
  have hb : p.eval ((j : ℝ) + 2) = 0 := by
    have h := standardProduct_eval_nat (n := 2 * k + 1) (j := j + 1) (by omega)
    rw [show p = realGeneratingPolynomial (standardTuple (2 * k + 1)) from rfl,
      realGeneratingPolynomial_standard_eval]
    rw [show (j : ℝ) + 2 = ((j + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
    exact h
  have hc : p.eval (c j) ≠ 0 := by
    rw [show p = realGeneratingPolynomial (standardTuple (2 * k + 1)) from rfl,
      realGeneratingPolynomial_standard_eval]
    exact standardProduct_ne_zero_between _ _ (hinter j hj)
  simpa only [p, realGeneratingPolynomial_standard_eval] using
    polynomial_abs_le_of_unique_critical p (hinter j hj) ha hb hc (hunique j hj) hx

theorem standardProduct_critical_abs_step {j : ℕ} (hj₀ : k ≤ j) (hj₁ : j + 1 < 2 * k) :
    |standardProduct (2 * k + 1) (c j)| < |standardProduct (2 * k + 1) (c (j + 1))| := by
  have hj : j < 2 * k := by omega
  have hi := hinter j hj
  have hkj : (k : ℝ) ≤ j := by exact_mod_cast hj₀
  have hjk : (j : ℝ) + 2 ≤ 2 * k := by exact_mod_cast (by omega : j + 2 ≤ 2 * k)
  have hgrow := standardProduct_abs_shift_lt (n := 2 * k + 1) (by omega)
    (x := c j) (by linarith [hi.1, Nat.cast_nonneg (α := ℝ) j])
    (by push_cast; linarith [hi.2]) (by push_cast; linarith [hi.1])
    (standardProduct_ne_zero_between _ _ hi)
  apply hgrow.trans_le
  apply standardProduct_critical_abs_max hinter hunique hj₁
  constructor <;> push_cast <;> linarith [hi.1, hi.2]

theorem standardProduct_critical_abs_strictMono :
    StrictMonoOn (fun j => |standardProduct (2 * k + 1) (c j)|) (Set.Ico k (2 * k)) := by
  apply strictMonoOn_of_lt_succ Set.ordConnected_Ico
  intro j hjmax hj hjs
  exact standardProduct_critical_abs_step hinter hunique hj.1 hjs.2

include hcrit

theorem standardProduct_critical_reflected_index {j : ℕ} (hj : j < 2 * k) :
    c (2 * k - 1 - j) = (2 * (k : ℝ) + 2) - c j := by
  have hr : 2 * k - 1 - j < 2 * k := by omega
  have hsum : (2 * k - 1 - j : ℕ) + j + 1 = 2 * k := by omega
  have hc : ((2 * k - 1 - j : ℕ) : ℝ) + (j : ℝ) + 1 = 2 * k := by
    exact_mod_cast hsum
  have hi := hinter j hj
  have hri : (2 * (k : ℝ) + 2) - c j ∈
      Set.Ioo (((2 * k - 1 - j : ℕ) : ℝ) + 1) (((2 * k - 1 - j : ℕ) : ℝ) + 2) := by
    constructor <;> linarith [hi.1, hi.2]
  apply Eq.symm
  apply hunique _ hr _ hri
  have hd := standardProduct_critical_reflect (hcrit j hj)
  rw [show 2 * (k : ℝ) + 2 - c j = ((2 * k + 1 : ℕ) : ℝ) + 1 - c j by
    push_cast; ring]
  exact hd

theorem standardProduct_critical_odd_values_reflect {j : ℕ} (hj : j < 2 * k) :
    standardProduct (2 * k + 1) (c (2 * k - 1 - j)) =
      -standardProduct (2 * k + 1) (c j) := by
  rw [standardProduct_critical_reflected_index hinter hcrit hunique hj]
  rw [show 2 * (k : ℝ) + 2 - c j = ((2 * k + 1 : ℕ) : ℝ) + 1 - c j by
    push_cast; ring]
  exact standardProduct_odd_reflect (show Odd (2 * k + 1) from ⟨k, rfl⟩) (c j)

theorem standardProduct_critical_sequence_injOn :
    Set.InjOn (fun j => standardProduct (2 * k + 1) (c j)) (Set.Iio (2 * k)) := by
  apply odd_reflected_sequence_injOn
  · exact standardProduct_critical_abs_strictMono hinter hunique
  · intro j hj
    exact standardProduct_critical_odd_values_reflect hinter hcrit hunique hj
  · intro j hj
    exact standardProduct_ne_zero_between _ _ (hinter j hj)

end CriticalSequence

/-- For every odd standard tuple, the real critical values of its generating
polynomial are pairwise distinct. -/
theorem odd_standard_real_critical_eval_inj {n : ℕ} (hn : Odd n) :
    Set.InjOn (fun x : ℝ => (realGeneratingPolynomial (standardTuple n)).eval x)
      {x | (realGeneratingPolynomial (standardTuple n)).derivative.eval x = 0} := by
  obtain ⟨k, rfl⟩ := hn
  obtain ⟨c, hinter, hcrit, hunique, hall⟩ := exists_standard_critical_sequence k
  intro x hx y hy he
  obtain ⟨i, hi, hix⟩ := hall x hx
  obtain ⟨j, hj, hjy⟩ := hall y hy
  have hv : standardProduct (2 * k + 1) (c i) = standardProduct (2 * k + 1) (c j) := by
    rw [hix, hjy]
    simpa only [realGeneratingPolynomial_standard_eval] using he
  have hij := standardProduct_critical_sequence_injOn hinter hcrit hunique hi hj hv
  rw [← hix, ← hjy, hij]

/-- The standard tuple has exactly `n - 1` distinct critical values whenever `n` is odd.
This includes `n = 1`, when the derivative has no zeros. -/
theorem standardTuple_hasDistinctCriticalValues_of_odd {n : ℕ} (hn : Odd n) :
    HasDistinctCriticalValues (standardTuple n) := by
  apply hasDistinctCriticalValues_of_real_critical_eval_inj
    (standardTuple_strictMono_real n).injective
  · obtain ⟨k, rfl⟩ := hn
    omega
  · exact odd_standard_real_critical_eval_inj hn

end
end PermutohedronCover
