import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Finite real branch values and separating real corridors

The branch values are enumerated in decreasing order. Adjacent midpoint
separators and the two outer endpoints divide the real axis into cells, each
containing exactly one branch value. The inequalities are strict, leaving room
for arbitrarily small meridian radii supplied by the local analytic argument.
-/

namespace PermutohedronCover

noncomputable section
open scoped BigOperators

/-- The decreasing enumeration of a finite real branch set. -/
def descendingBranch (B : Finset ℝ) : Fin B.card → ℝ :=
  fun i => B.orderEmbOfFin rfl i.rev

theorem descendingBranch_strictAnti (B : Finset ℝ) : StrictAnti (descendingBranch B) :=
  (B.orderEmbOfFin rfl).strictMono.comp_strictAnti Fin.rev_strictAnti

theorem descendingBranch_mem (B : Finset ℝ) (i : Fin B.card) : descendingBranch B i ∈ B :=
  B.orderEmbOfFin_mem rfl i.rev

theorem descendingBranch_range (B : Finset ℝ) : Set.range (descendingBranch B) = B := by
  ext b
  constructor
  · rintro ⟨i, rfl⟩
    exact descendingBranch_mem B i
  · intro hb
    have hb' : b ∈ Set.range (B.orderEmbOfFin rfl) := by
      rw [B.range_orderEmbOfFin rfl]
      exact hb
    obtain ⟨i, rfl⟩ := hb'
    exact ⟨i.rev, by simp [descendingBranch]⟩

/-- A concrete outer radius exceeding a requested lower bound and every branch norm. -/
def outerBranchRadius (B : Finset ℝ) (Rmin : ℝ) : ℝ :=
  |Rmin| + ∑ b ∈ B, |b| + 1

theorem outerBranchRadius_pos (B : Finset ℝ) (Rmin : ℝ) :
    0 < outerBranchRadius B Rmin := by
  have hs : 0 ≤ ∑ b ∈ B, |b| := Finset.sum_nonneg (fun b _ => abs_nonneg b)
  unfold outerBranchRadius
  positivity

theorem lt_outerBranchRadius (B : Finset ℝ) (Rmin : ℝ) :
    Rmin < outerBranchRadius B Rmin := by
  have hs : 0 ≤ ∑ b ∈ B, |b| := Finset.sum_nonneg (fun b _ => abs_nonneg b)
  have ha := le_abs_self Rmin
  unfold outerBranchRadius
  linarith

theorem abs_lt_outerBranchRadius {B : Finset ℝ} (Rmin : ℝ) {b : ℝ} (hb : b ∈ B) :
    |b| < outerBranchRadius B Rmin := by
  have hs : |b| ≤ ∑ b ∈ B, |b| :=
    Finset.single_le_sum (fun b _ => abs_nonneg b) hb
  have ha := abs_nonneg Rmin
  unfold outerBranchRadius
  linarith

/-- Separators are outer endpoints or midpoints of consecutive centers.
The definition is total; the geometric theorems use `0 < n`. -/
def branchSeparator {n : ℕ} (c : Fin n → ℝ) (R : ℝ) (p : Fin (n + 1)) : ℝ :=
  if h0 : p.val = 0 then R
  else if hn : p.val = n then -R
  else (c ⟨p.val - 1, by omega⟩ + c ⟨p.val, by omega⟩) / 2

@[simp] theorem branchSeparator_zero {n : ℕ} (c : Fin n → ℝ) (R : ℝ) :
    branchSeparator c R 0 = R := by simp [branchSeparator]

@[simp] theorem branchSeparator_last {n : ℕ} (hn : 0 < n) (c : Fin n → ℝ) (R : ℝ) :
    branchSeparator c R (Fin.last n) = -R := by
  simp [branchSeparator, hn.ne']

/-- Every center with index at or beyond a separator lies strictly to its left. -/
theorem center_lt_branchSeparator {n : ℕ} {c : Fin n → ℝ} {R : ℝ}
    (hc : StrictAnti c) (hR : ∀ i, |c i| < R) (i : Fin n) (p : Fin (n + 1))
    (hpi : p.val ≤ i.val) : c i < branchSeparator c R p := by
  unfold branchSeparator
  split_ifs with h0 hn
  · exact (abs_lt.mp (hR i)).2
  · omega
  · have hi : c i ≤ c ⟨p.val, by omega⟩ :=
      hc.antitone (show (⟨p.val, by omega⟩ : Fin n) ≤ i from hpi)
    have hp : c ⟨p.val, by omega⟩ < c ⟨p.val - 1, by omega⟩ :=
      hc (show (⟨p.val - 1, by omega⟩ : Fin n) < ⟨p.val, by omega⟩ by
        change p.val - 1 < p.val
        omega)
    linarith

/-- Every center before a separator lies strictly to its right. -/
theorem branchSeparator_lt_center {n : ℕ} {c : Fin n → ℝ} {R : ℝ}
    (hc : StrictAnti c) (hR : ∀ i, |c i| < R) (i : Fin n) (p : Fin (n + 1))
    (hip : i.val < p.val) : branchSeparator c R p < c i := by
  unfold branchSeparator
  split_ifs with h0 hn
  · omega
  · exact (abs_lt.mp (hR i)).1
  · have hi : c ⟨p.val - 1, by omega⟩ ≤ c i :=
      hc.antitone (show i ≤ (⟨p.val - 1, by omega⟩ : Fin n) by
        change i.val ≤ p.val - 1
        omega)
    have hp : c ⟨p.val, by omega⟩ < c ⟨p.val - 1, by omega⟩ :=
      hc (show (⟨p.val - 1, by omega⟩ : Fin n) < ⟨p.val, by omega⟩ by
        change p.val - 1 < p.val
        omega)
    linarith

theorem branchSeparator_left_margin {n : ℕ} {c : Fin n → ℝ} {R : ℝ}
    (hc : StrictAnti c) (hR : ∀ i, |c i| < R) (i : Fin n) :
    branchSeparator c R i.succ < c i :=
  branchSeparator_lt_center hc hR i i.succ (by simp)

theorem branchSeparator_right_margin {n : ℕ} {c : Fin n → ℝ} {R : ℝ}
    (hc : StrictAnti c) (hR : ∀ i, |c i| < R) (i : Fin n) :
    c i < branchSeparator c R i.castSucc :=
  center_lt_branchSeparator hc hR i i.castSucc (by simp)

/-- No separator is a branch value. -/
theorem branchSeparator_not_mem_range {n : ℕ} {c : Fin n → ℝ} {R : ℝ}
    (hc : StrictAnti c) (hR : ∀ i, |c i| < R) (p : Fin (n + 1)) :
    branchSeparator c R p ∉ Set.range c := by
  rintro ⟨i, hi⟩
  rcases le_or_gt p.val i.val with h | h
  · exact (ne_of_lt (center_lt_branchSeparator hc hR i p h)) hi
  · exact (ne_of_lt (branchSeparator_lt_center hc hR i p h)) hi.symm

/-- The closed cell between consecutive separators contains only its own branch value. -/
theorem branchSeparator_cell_unique {n : ℕ} {c : Fin n → ℝ} {R : ℝ}
    (hc : StrictAnti c) (hR : ∀ i, |c i| < R) (i j : Fin n)
    (hl : branchSeparator c R i.succ ≤ c j)
    (hr : c j ≤ branchSeparator c R i.castSucc) : j = i := by
  apply Fin.ext
  apply le_antisymm
  · by_contra h
    have hj : i.succ.val ≤ j.val := by simp only [Fin.val_succ]; omega
    have hlt := center_lt_branchSeparator hc hR j i.succ hj
    exact (not_lt_of_ge hl) hlt
  · by_contra h
    have hj : j.val < i.castSucc.val := by simp only [Fin.val_castSucc]; omega
    have hlt := branchSeparator_lt_center hc hR j i.castSucc hj
    exact (not_lt_of_ge hr) hlt

/-- A complete separating system for any nonempty finite real branch set. -/
theorem finite_real_branch_separation (B : Finset ℝ) (hB : B.Nonempty) (Rmin : ℝ) :
    ∃ (R : ℝ) (c : Fin B.card → ℝ) (x : Fin (B.card + 1) → ℝ),
      Rmin < R ∧ 0 < R ∧ (∀ b ∈ B, |b| < R) ∧
      StrictAnti c ∧ Set.range c = B ∧
      x 0 = R ∧ x (Fin.last B.card) = -R ∧
      (∀ p, x p ∉ B) ∧
      (∀ i, x i.succ < c i ∧ c i < x i.castSucc) ∧
      (∀ i s, x i.succ ≤ s → s ≤ x i.castSucc → s ∈ B → s = c i) := by
  let R := outerBranchRadius B Rmin
  let c := descendingBranch B
  have hc : StrictAnti c := descendingBranch_strictAnti B
  have hrange : Set.range c = B := descendingBranch_range B
  have hR : ∀ i, |c i| < R :=
    fun i => abs_lt_outerBranchRadius Rmin (descendingBranch_mem B i)
  refine ⟨R, c, branchSeparator c R, lt_outerBranchRadius B Rmin,
    outerBranchRadius_pos B Rmin, fun b hb => abs_lt_outerBranchRadius Rmin hb,
    hc, hrange, branchSeparator_zero c R,
    branchSeparator_last (Finset.card_pos.mpr hB) c R, ?_, ?_, ?_⟩
  · intro p
    change branchSeparator c R p ∉ (B : Set ℝ)
    rw [← hrange]
    exact branchSeparator_not_mem_range hc hR p
  · intro i
    exact ⟨branchSeparator_left_margin hc hR i, branchSeparator_right_margin hc hR i⟩
  · intro i s hl hr hs
    change s ∈ (B : Set ℝ) at hs
    rw [← hrange] at hs
    obtain ⟨j, rfl⟩ := hs
    rw [branchSeparator_cell_unique hc hR i j hl hr]

/-- The real coordinates of a finite complex branch set. -/
def realBranchValues (B : Set ℂ) (hfinite : B.Finite) : Finset ℝ :=
  hfinite.toFinset.image Complex.re

theorem mem_realBranchValues_iff (B : Set ℂ) (hfinite : B.Finite)
    (hreal : ∀ z ∈ B, z.im = 0) {b : ℝ} :
    b ∈ realBranchValues B hfinite ↔ (b : ℂ) ∈ B := by
  classical
  constructor
  · intro hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
    have hzB := hfinite.mem_toFinset.mp hz
    have heq : (z.re : ℂ) = z := by
      apply Complex.ext
      · simp
      · simpa using (hreal z hzB).symm
    simpa [heq] using hzB
  · intro hb
    exact Finset.mem_image.mpr ⟨(b : ℂ), hfinite.mem_toFinset.mpr hb, by simp⟩

theorem realBranchValues_card (B : Set ℂ) (hfinite : B.Finite)
    (hreal : ∀ z ∈ B, z.im = 0) :
    (realBranchValues B hfinite).card = hfinite.toFinset.card := by
  classical
  apply Finset.card_image_of_injOn
  intro z hz w hw heq
  apply Complex.ext heq
  rw [hreal z (hfinite.mem_toFinset.mp hz), hreal w (hfinite.mem_toFinset.mp hw)]

theorem realBranchValues_nonempty (B : Set ℂ) (hfinite : B.Finite) (hB : B.Nonempty) :
    (realBranchValues B hfinite).Nonempty := by
  obtain ⟨z, hz⟩ := hB
  exact ⟨z.re, Finset.mem_image.mpr ⟨z, hfinite.mem_toFinset.mpr hz, rfl⟩⟩

/-- Complex branch sets known to be real inherit the same decreasing, separated cells.
The separators themselves are points in the complement, ready to serve as path endpoints. -/
theorem finite_real_complex_branch_separation
    (B : Set ℂ) (hfinite : B.Finite) (hreal : ∀ z ∈ B, z.im = 0)
    (hB : B.Nonempty) (Rmin : ℝ) :
    ∃ (n : ℕ) (R : ℝ) (c : Fin n → ℝ) (x : Fin (n + 1) → {z : ℂ // z ∉ B}),
      n = hfinite.toFinset.card ∧ 0 < n ∧
      Rmin < R ∧ 0 < R ∧ (∀ b ∈ B, ‖b‖ < R) ∧
      StrictAnti c ∧ Set.range (fun i => (c i : ℂ)) = B ∧
      (x 0).val = (R : ℂ) ∧ (x (Fin.last n)).val = (-R : ℝ) ∧
      (∀ p, (x p).val.im = 0) ∧
      (∀ i, (x i.succ).val.re < c i ∧ c i < (x i.castSucc).val.re) ∧
      (∀ i s, (x i.succ).val.re ≤ s → s ≤ (x i.castSucc).val.re →
        (s : ℂ) ∈ B → s = c i) := by
  let Br := realBranchValues B hfinite
  have hBr := realBranchValues_nonempty B hfinite hB
  obtain ⟨R, c, s, hRmin, hRpos, hR, hc, hcrange, hs0, hsn, hs, hmargin, hcell⟩ :=
    finite_real_branch_separation Br hBr Rmin
  let x : Fin (Br.card + 1) → {z : ℂ // z ∉ B} := fun p =>
    ⟨(s p : ℂ), fun hp => hs p ((mem_realBranchValues_iff B hfinite hreal).mpr hp)⟩
  refine ⟨Br.card, R, c, x, realBranchValues_card B hfinite hreal,
    Finset.card_pos.mpr hBr, hRmin, hRpos, ?_, hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    have heq : (b.re : ℂ) = b := by
      apply Complex.ext
      · simp
      · simpa using (hreal b hb).symm
    have hb' : b.re ∈ Br := (mem_realBranchValues_iff B hfinite hreal).mpr (heq.symm ▸ hb)
    have h := hR b.re hb'
    calc
      ‖b‖ = |b.re| := by
        rw [← heq]
        simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
      _ < R := h
  · ext b
    constructor
    · rintro ⟨i, rfl⟩
      apply (mem_realBranchValues_iff B hfinite hreal).mp
      change c i ∈ (Br : Set ℝ)
      rw [← hcrange]
      exact Set.mem_range_self i
    · intro hb
      have hb' : b.re ∈ Br := Finset.mem_image.mpr ⟨b, hfinite.mem_toFinset.mpr hb, rfl⟩
      change b.re ∈ (Br : Set ℝ) at hb'
      rw [← hcrange] at hb'
      obtain ⟨i, hi⟩ := hb'
      refine ⟨i, ?_⟩
      apply Complex.ext
      · simpa using hi
      · simpa using (hreal b hb).symm
  · exact congrArg Complex.ofReal hs0
  · exact congrArg Complex.ofReal hsn
  · intro p; exact Complex.ofReal_im _
  · exact hmargin
  · intro i t hl hr ht
    exact hcell i t hl hr ((mem_realBranchValues_iff B hfinite hreal).mpr ht)

end
end PermutohedronCover
