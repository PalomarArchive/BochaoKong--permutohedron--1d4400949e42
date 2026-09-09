import PermutohedronCover.Basic

namespace PermutohedronCover
noncomputable section
open scoped BigOperators
open Polynomial

def realGeneratingPolynomial {n : ℕ} (a : Point n) : Polynomial ℝ :=
  ∏ i, (X - C (a i))

@[simp] theorem realGeneratingPolynomial_map {n : ℕ} (a : Point n) :
    (realGeneratingPolynomial a).map Complex.ofRealHom = generatingPolynomial a := by
  simp [realGeneratingPolynomial, generatingPolynomial, Polynomial.map_prod]

@[simp] theorem realGeneratingPolynomial_eval {n : ℕ} (a : Point n) (x : ℝ) :
    (realGeneratingPolynomial a).eval x = ∏ i, (x - a i) := by
  simp [realGeneratingPolynomial, Polynomial.eval_prod]

theorem realGeneratingPolynomial_monic {n : ℕ} (a : Point n) :
    (realGeneratingPolynomial a).Monic :=
  Polynomial.monic_prod_X_sub_C a Finset.univ

@[simp] theorem realGeneratingPolynomial_natDegree {n : ℕ} (a : Point n) :
    (realGeneratingPolynomial a).natDegree = n := by
  simp [realGeneratingPolynomial]

theorem realGeneratingPolynomial_ne_zero {n : ℕ} (a : Point n) :
    realGeneratingPolynomial a ≠ 0 := (realGeneratingPolynomial_monic a).ne_zero

@[simp] theorem realGeneratingPolynomial_roots {n : ℕ} (a : Point n) :
    (realGeneratingPolynomial a).roots = Finset.univ.val.map a := by
  rw [realGeneratingPolynomial, Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  · exact realGeneratingPolynomial_ne_zero a

@[simp] theorem realGeneratingPolynomial_roots_card {n : ℕ} (a : Point n) :
    (realGeneratingPolynomial a).roots.card = n := by simp

theorem realGeneratingPolynomial_roots_nodup {n : ℕ} {a : Point n}
    (ha : Function.Injective a) : (realGeneratingPolynomial a).roots.Nodup := by
  rw [realGeneratingPolynomial_roots]
  exact Multiset.Nodup.map ha Finset.univ.nodup

@[simp] theorem realGeneratingPolynomial_eval_tuple {n : ℕ} (a : Point n) (i : Fin n) :
    (realGeneratingPolynomial a).eval (a i) = 0 := by
  rw [realGeneratingPolynomial_eval]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

/-- Rolle's theorem and the degree bound account for every derivative root. -/
theorem realGeneratingPolynomial_derivative_roots_card {n : ℕ} {a : Point n}
    (ha : Function.Injective a) : (realGeneratingPolynomial a).derivative.roots.card = n - 1 := by
  have hlo := (realGeneratingPolynomial a).card_roots_toFinset_le_derivative
  rw [Multiset.toFinset_card_of_nodup (realGeneratingPolynomial_roots_nodup ha),
    realGeneratingPolynomial_roots_card] at hlo
  have h₁ := (realGeneratingPolynomial a).derivative.roots.toFinset_card_le
  have h₂ := (realGeneratingPolynomial a).derivative.card_roots'
  rw [Polynomial.natDegree_derivative, realGeneratingPolynomial_natDegree] at h₂
  omega

theorem realGeneratingPolynomial_derivative_roots_nodup {n : ℕ} {a : Point n}
    (ha : Function.Injective a) : (realGeneratingPolynomial a).derivative.roots.Nodup := by
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  have hlo := (realGeneratingPolynomial a).card_roots_toFinset_le_derivative
  rw [Multiset.toFinset_card_of_nodup (realGeneratingPolynomial_roots_nodup ha),
    realGeneratingPolynomial_roots_card] at hlo
  have h₁ := (realGeneratingPolynomial a).derivative.roots.toFinset_card_le
  rw [realGeneratingPolynomial_derivative_roots_card ha] at h₁ ⊢
  omega

theorem realGeneratingPolynomial_derivative_splits {n : ℕ} {a : Point n}
    (ha : Function.Injective a) : (realGeneratingPolynomial a).derivative.Splits := by
  rw [Polynomial.splits_iff_card_roots, realGeneratingPolynomial_derivative_roots_card ha,
    Polynomial.natDegree_derivative, realGeneratingPolynomial_natDegree]

@[simp] theorem realGeneratingPolynomial_derivative_ne_zero {n : ℕ} {a : Point n}
    (hn : 1 ≤ n) : (realGeneratingPolynomial a).derivative ≠ 0 := by
  rw [Polynomial.derivative_ne_zero, realGeneratingPolynomial_natDegree]
  omega

/-- Between any two distinct generating numbers lies a real critical point. -/
theorem exists_real_critical_between {n : ℕ} (a : Point n) {i j : Fin n}
    (hij : a i < a j) :
    ∃ x ∈ Set.Ioo (a i) (a j), (realGeneratingPolynomial a).derivative.eval x = 0 := by
  obtain ⟨x, hx, hdx⟩ := exists_deriv_eq_zero hij
    (realGeneratingPolynomial a).continuousOn
    ((realGeneratingPolynomial_eval_tuple a i).trans (realGeneratingPolynomial_eval_tuple a j).symm)
  exact ⟨x, hx, by simpa only [Polynomial.deriv] using hdx⟩


/-- Every critical point is simple, without a distinct-critical-values hypothesis. -/
theorem real_critical_point_simple {n : ℕ} {a : Point n} (ha : Function.Injective a)
    (hn : 1 ≤ n) {x : ℝ} (hx : (realGeneratingPolynomial a).derivative.eval x = 0) :
    (realGeneratingPolynomial a).derivative.derivative.eval x ≠ 0 := by
  intro hxx
  have hp := realGeneratingPolynomial_derivative_ne_zero (a := a) hn
  have hm := (Polynomial.mem_roots hp).2 hx
  have hc := Multiset.count_eq_one_of_mem (realGeneratingPolynomial_derivative_roots_nodup ha) hm
  rw [Polynomial.count_roots] at hc
  have := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp).2 ⟨hx, hxx⟩
  omega

/-- Compatibility of the real and complex derivative polynomials. -/
theorem realGeneratingPolynomial_derivative_map {n : ℕ} (a : Point n) :
    (realGeneratingPolynomial a).derivative.map Complex.ofRealHom =
      (familyPolynomial a).derivative := by
  rw [← Polynomial.derivative_map, realGeneratingPolynomial_map]
  simp [familyPolynomial]

/-- The complex derivative has precisely the real roots already supplied by Rolle. -/
theorem familyPolynomial_derivative_roots_real {n : ℕ} {a : Point n}
    (ha : Function.Injective a) :
    (familyPolynomial a).derivative.roots =
      (realGeneratingPolynomial a).derivative.roots.map Complex.ofRealHom := by
  rw [← realGeneratingPolynomial_derivative_map]
  exact (realGeneratingPolynomial_derivative_splits ha).roots_map_of_injective
    Complex.ofReal_injective

theorem familyPolynomial_derivative_roots_card_real {n : ℕ} {a : Point n}
    (ha : Function.Injective a) : (familyPolynomial a).derivative.roots.card = n - 1 := by
  rw [familyPolynomial_derivative_roots_real ha, Multiset.card_map,
    realGeneratingPolynomial_derivative_roots_card ha]

theorem familyPolynomial_derivative_roots_nodup {n : ℕ} {a : Point n}
    (ha : Function.Injective a) : (familyPolynomial a).derivative.roots.Nodup := by
  rw [familyPolynomial_derivative_roots_real ha]
  exact (realGeneratingPolynomial_derivative_roots_nodup ha).map Complex.ofReal_injective

/-- In particular every complex critical point lies on the real axis. -/
theorem critical_point_is_real {n : ℕ} {a : Point n} (ha : Function.Injective a)
    (hn : 1 ≤ n) {z : ℂ} (hz : (familyPolynomial a).derivative.eval z = 0) :
    ∃ x : ℝ, (x : ℂ) = z ∧ (realGeneratingPolynomial a).derivative.eval x = 0 := by
  have hp : (familyPolynomial a).derivative ≠ 0 := by
    rw [← realGeneratingPolynomial_derivative_map]
    exact Polynomial.map_ne_zero (realGeneratingPolynomial_derivative_ne_zero hn)
  have hm := (Polynomial.mem_roots hp).2 hz
  rw [familyPolynomial_derivative_roots_real ha, Multiset.mem_map] at hm
  obtain ⟨x, hx, hxe⟩ := hm
  exact ⟨x, hxe, (Polynomial.mem_roots
    (realGeneratingPolynomial_derivative_ne_zero hn)).1 hx⟩

/-- Simplicity is also valid in the complex polynomial family used in the main theorem. -/
theorem critical_point_simple {n : ℕ} {a : Point n} (ha : Function.Injective a)
    (hn : 1 ≤ n) {z : ℂ} (hz : (familyPolynomial a).derivative.eval z = 0) :
    (familyPolynomial a).derivative.derivative.eval z ≠ 0 := by
  intro hzz
  have hp : (familyPolynomial a).derivative ≠ 0 := by
    rw [← realGeneratingPolynomial_derivative_map]
    exact Polynomial.map_ne_zero (realGeneratingPolynomial_derivative_ne_zero hn)
  have hm := (Polynomial.mem_roots hp).2 hz
  have hc := Multiset.count_eq_one_of_mem (familyPolynomial_derivative_roots_nodup ha) hm
  rw [Polynomial.count_roots] at hc
  have := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp).2 ⟨hz, hzz⟩
  omega

/-- For increasing roots, Rolle's points enumerate the critical set in interval order. -/
theorem exists_interlacing_critical_tuple {n : ℕ} (a : Point (n+1)) (ha : StrictMono a) :
    ∃ c : Fin n → ℝ, StrictMono c ∧
      (∀ i, a i.castSucc < c i ∧ c i < a i.succ ∧
        (realGeneratingPolynomial a).derivative.eval (c i) = 0) ∧
      (∀ x, (realGeneratingPolynomial a).derivative.eval x = 0 ↔ ∃ i, c i = x) := by
  classical
  have hex (i : Fin n) := exists_real_critical_between a (ha i.castSucc_lt_succ)
  choose c hc using hex
  have hmono : StrictMono c := by
    intro i j hij
    have hij' : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact hij
    exact (hc i).1.2.trans_le (ha.monotone hij') |>.trans (hc j).1.1
  have hsub : Finset.univ.image c ⊆ (realGeneratingPolynomial a).derivative.roots.toFinset := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots
      (realGeneratingPolynomial_derivative_ne_zero (by omega))).2 (hc i).2)
  have hcard : (Finset.univ.image c).card =
      (realGeneratingPolynomial a).derivative.roots.toFinset.card := by
    rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ,
      Fintype.card_fin, Multiset.toFinset_card_of_nodup
        (realGeneratingPolynomial_derivative_roots_nodup ha.injective),
      realGeneratingPolynomial_derivative_roots_card ha.injective]
    omega
  have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
  refine ⟨c, hmono, fun i => ⟨(hc i).1.1, (hc i).1.2, (hc i).2⟩, fun x => ?_⟩
  change (realGeneratingPolynomial a).derivative.IsRoot x ↔ _
  rw [← Polynomial.mem_roots (realGeneratingPolynomial_derivative_ne_zero (by omega)),
    ← Multiset.mem_toFinset, ← heq]
  simp


/-- There is exactly one critical point in each consecutive-root interval. -/
theorem existsUnique_real_critical_between_consecutive {n : ℕ} (a : Point (n+1))
    (ha : StrictMono a) (i : Fin n) :
    ∃! x : ℝ, x ∈ Set.Ioo (a i.castSucc) (a i.succ) ∧
      (realGeneratingPolynomial a).derivative.eval x = 0 := by
  obtain ⟨c, hmono, hc, hall⟩ := exists_interlacing_critical_tuple a ha
  refine ⟨c i, ⟨⟨(hc i).1, (hc i).2.1⟩, (hc i).2.2⟩, ?_⟩
  rintro x ⟨hx, hdx⟩
  obtain ⟨j, rfl⟩ := (hall x).1 hdx
  rcases lt_trichotomy j i with hji | rfl | hij
  · have horder : j.succ ≤ i.castSucc := hji
    have hlt := (hc j).2.1.trans_le (ha.monotone horder)
    exact False.elim (not_lt_of_ge hx.1.le hlt)
  · rfl
  · have horder : i.succ ≤ j.castSucc := hij
    have hlt := (ha.monotone horder).trans_lt (hc j).1
    exact False.elim (not_lt_of_ge hx.2.le hlt)


@[simp] theorem generatingPolynomial_eval_ofReal {n : ℕ} (a : Point n) (x : ℝ) :
    (generatingPolynomial a).eval (x : ℂ) = ↑((realGeneratingPolynomial a).eval x) := by
  rw [← realGeneratingPolynomial_map]
  exact Polynomial.eval_map_apply Complex.ofRealHom x

/-- Distinct real critical heights imply the paper's signed critical-value cardinality. -/
theorem hasDistinctCriticalValues_of_real_critical_eval_inj {n : ℕ} {a : Point n}
    (ha : Function.Injective a) (hn : 1 ≤ n)
    (hval : Set.InjOn (fun x : ℝ => (realGeneratingPolynomial a).eval x)
      {x : ℝ | (realGeneratingPolynomial a).derivative.eval x = 0}) :
    HasDistinctCriticalValues a := by
  classical
  let R := (realGeneratingPolynomial a).derivative.roots.toFinset
  let f : ℝ → ℂ := fun x => -(familyPolynomial a).eval (x : ℂ) / (-1 : ℂ)^n
  have hs : (-1 : ℂ)^n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hroot (x : ℝ) : x ∈ R ↔ (realGeneratingPolynomial a).derivative.eval x = 0 := by
    simp only [R, Multiset.mem_toFinset,
      Polynomial.mem_roots (realGeneratingPolynomial_derivative_ne_zero hn), Polynomial.IsRoot]
  have hf : Set.InjOn f R := by
    intro x hx y hy hxy
    apply hval ((hroot x).1 hx) ((hroot y).1 hy)
    apply Complex.ofReal_injective
    rw [← generatingPolynomial_eval_ofReal, ← generatingPolynomial_eval_ofReal]
    have heq : (familyPolynomial a).eval (x : ℂ) = (familyPolynomial a).eval (y : ℂ) :=
      neg_injective ((div_left_inj' hs).1 hxy)
    simpa only [familyPolynomial, Polynomial.eval_sub, Polynomial.eval_C, sub_left_inj] using heq
  refine ⟨R.image f, ?_, ?_⟩
  · ext v
    constructor
    · intro hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      refine ⟨(x : ℂ), ?_, ?_⟩
      · rw [← realGeneratingPolynomial_derivative_map]
        change ((realGeneratingPolynomial a).derivative.map Complex.ofRealHom).eval
          (Complex.ofRealHom x) = 0
        rw [Polynomial.eval_map_apply, (hroot x).1 hx, map_zero]
      · change (familyPolynomial a).eval (x : ℂ) + (-1 : ℂ)^n *
          (-(familyPolynomial a).eval (x : ℂ) / (-1 : ℂ)^n) = 0
        field_simp
        ring
    · rintro ⟨z, hz, hv⟩
      obtain ⟨x, rfl, hx⟩ := critical_point_is_real ha hn hz
      refine Finset.mem_image.mpr ⟨x, (hroot x).2 hx, ?_⟩
      apply (div_eq_iff hs).2
      change -(familyPolynomial a).eval (x : ℂ) = v * (-1 : ℂ)^n
      linear_combination -hv
  · rw [Finset.card_image_of_injOn hf, Multiset.toFinset_card_of_nodup
      (realGeneratingPolynomial_derivative_roots_nodup ha),
      realGeneratingPolynomial_derivative_roots_card ha]


/-- A critical point cannot coincide with one of the distinct generating roots. -/
theorem real_critical_point_not_generating_root {n : ℕ} {a : Point n}
    (ha : Function.Injective a) {x : ℝ}
    (hx : (realGeneratingPolynomial a).derivative.eval x = 0) :
    (realGeneratingPolynomial a).eval x ≠ 0 := by
  intro hxx
  have hp := realGeneratingPolynomial_ne_zero a
  have hm := (Polynomial.mem_roots hp).2 hxx
  have hc := Multiset.count_eq_one_of_mem (realGeneratingPolynomial_roots_nodup ha) hm
  rw [Polynomial.count_roots] at hc
  have := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp).2 ⟨hxx, hx⟩
  omega

/-- At a critical parameter the ramified root has multiplicity exactly two. -/
theorem critical_fiber_rootMultiplicity_eq_two {n : ℕ} {a : Point n}
    (ha : Function.Injective a) (hn : 1 ≤ n) {z v : ℂ}
    (hz : (familyPolynomial a).derivative.eval z = 0)
    (hv : (familyPolynomial a).eval z + (-1 : ℂ)^n * v = 0) :
    (fiberPolynomial a v).rootMultiplicity z = 2 := by
  have hp : (familyPolynomial a).derivative ≠ 0 := by
    rw [← realGeneratingPolynomial_derivative_map]
    exact Polynomial.map_ne_zero (realGeneratingPolynomial_derivative_ne_zero hn)
  have hm := (Polynomial.mem_roots hp).2 hz
  have hc := Multiset.count_eq_one_of_mem (familyPolynomial_derivative_roots_nodup ha) hm
  rw [Polynomial.count_roots] at hc
  have hroot : (fiberPolynomial a v).IsRoot z := by
    simpa [Polynomial.IsRoot, fiberPolynomial] using hv
  have hr := Polynomial.derivative_rootMultiplicity_of_root hroot
  have hderiv : (fiberPolynomial a v).derivative = (familyPolynomial a).derivative := by
    simp [fiberPolynomial]
  rw [hderiv, hc] at hr
  omega


theorem standardTuple_strictMono_real (n : ℕ) : StrictMono (standardTuple n) := by
  intro i j hij
  simp only [standardTuple]
  have hnat : i.val < j.val := hij
  have hreal : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hnat
  linarith

theorem exists_standard_critical_sequence (k : ℕ) :
    ∃ c : ℕ → ℝ,
      (∀ j, j < 2*k → c j ∈ Set.Ioo ((j:ℝ)+1) ((j:ℝ)+2)) ∧
      (∀ j, j < 2*k → (realGeneratingPolynomial (standardTuple (2*k+1))).derivative.eval (c j)=0) ∧
      (∀ j, j < 2*k → ∀ x ∈ Set.Ioo ((j:ℝ)+1) ((j:ℝ)+2),
        (realGeneratingPolynomial (standardTuple (2*k+1))).derivative.eval x=0 → x=c j) ∧
      (∀ x, (realGeneratingPolynomial (standardTuple (2*k+1))).derivative.eval x=0 →
        ∃ j, j < 2*k ∧ c j=x) := by
  obtain ⟨d, hmono, hd, hall⟩ := exists_interlacing_critical_tuple
    (standardTuple (2*k+1)) (standardTuple_strictMono_real _)
  let c : ℕ → ℝ := fun j => if hj : j < 2*k then d ⟨j, hj⟩ else 0
  have hcd (j : ℕ) (hj : j < 2*k) : c j = d ⟨j, hj⟩ := dif_pos hj
  have hinterval (j : ℕ) (hj : j < 2*k) :
      c j ∈ Set.Ioo ((j:ℝ)+1) ((j:ℝ)+2) := by
    rw [hcd j hj]
    have hlo := (hd ⟨j, hj⟩).1
    have hhi := (hd ⟨j, hj⟩).2.1
    simp only [standardTuple, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at hlo hhi
    exact ⟨hlo, by linarith⟩
  have hcritical (j : ℕ) (hj : j < 2*k) :
      (realGeneratingPolynomial (standardTuple (2*k+1))).derivative.eval (c j)=0 := by
    rw [hcd j hj]
    exact (hd ⟨j, hj⟩).2.2
  refine ⟨c, hinterval, hcritical, ?_, ?_⟩
  · intro j hj x hx hdx
    obtain ⟨y, hy, hunique⟩ := existsUnique_real_critical_between_consecutive
      (standardTuple (2*k+1)) (standardTuple_strictMono_real _) ⟨j, hj⟩
    have hx' : x ∈ Set.Ioo (standardTuple (2*k+1) (Fin.castSucc ⟨j,hj⟩))
        (standardTuple (2*k+1) (Fin.succ ⟨j,hj⟩)) := by
      simpa only [standardTuple, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
        Nat.cast_one, add_assoc, one_add_one_eq_two] using hx
    have hc' : c j ∈ Set.Ioo (standardTuple (2*k+1) (Fin.castSucc ⟨j,hj⟩))
        (standardTuple (2*k+1) (Fin.succ ⟨j,hj⟩)) := by
      simpa only [standardTuple, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
        Nat.cast_one, add_assoc, one_add_one_eq_two] using hinterval j hj
    exact (hunique x ⟨hx', hdx⟩).trans (hunique (c j) ⟨hc', hcritical j hj⟩).symm
  · intro x hx
    obtain ⟨i, hi⟩ := (hall x).1 hx
    exact ⟨i.val, i.isLt, (hcd i.val i.isLt).trans hi⟩


end
end PermutohedronCover
