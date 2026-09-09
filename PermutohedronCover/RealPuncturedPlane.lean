import Mathlib.Analysis.Complex.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Tactic.Linarith
import PermutohedronCover.Meridians

/-!
# Paths above and below real punctures

Affine interpolation provides a relative-endpoint homotopy from a path with strictly
positive imaginary part in its interior to any path in the closed upper half-plane.
The construction takes place in the complement of an arbitrary real branch set; no
finiteness or simply-connectedness assumption is used. The lower half-plane version
uses the same interpolation.
-/

open unitInterval

namespace PermutohedronCover

private theorem halfPlane_affine_avoid
    {B : Set ℂ} (hB : ∀ z ∈ B, z.im = 0) (ε : ℝ)
    {x y : {z : ℂ // z ∉ B}} (p q : Path x y)
    (hp : ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < ε * (p t).val.im)
    (hq : ∀ t : I, 0 ≤ ε * (q t).val.im)
    (s t : I) :
    (1 - (s : ℝ)) • (p t).val + (s : ℝ) • (q t).val ∉ B := by
  by_cases hs : s = 1
  · simpa [hs] using (q t).property
  by_cases ht0 : t = 0
  · simpa [ht0, sub_smul] using x.property
  by_cases ht1 : t = 1
  · simpa [ht1, sub_smul] using y.property
  have hslt : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 (by intro h; apply hs; exact Subtype.ext h)
  have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (by
    intro heq
    apply ht0
    apply Subtype.ext
    simpa using heq.symm)
  have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (by intro h; apply ht1; exact Subtype.ext h)
  intro hb
  have hh := congrArg (fun u : ℝ => ε * u) (hB _ hb)
  simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, mul_add, mul_zero,
    mul_left_comm ε] at hh
  have hpos := mul_pos (sub_pos.mpr hslt) (hp t htpos htlt)
  have hnonneg := mul_nonneg s.property.1 (hq t)
  linarith

/-- An explicit affine homotopy in the complement of a real branch set.
The real multiplier `ε` permits either orientation of the imaginary coordinate. -/
noncomputable def halfPlanePathHomotopy
    {B : Set ℂ} (hB : ∀ z ∈ B, z.im = 0) (ε : ℝ)
    {x y : {z : ℂ // z ∉ B}} (p q : Path x y)
    (hp : ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < ε * (p t).val.im)
    (hq : ∀ t : I, 0 ≤ ε * (q t).val.im) : p.Homotopy q where
  toFun st := ⟨(1 - (st.1 : ℝ)) • (p st.2).val + (st.1 : ℝ) • (q st.2).val,
    halfPlane_affine_avoid hB ε p q hp hq st.1 st.2⟩
  continuous_toFun := by fun_prop
  map_zero_left := by intro t; apply Subtype.ext; simp
  map_one_left := by intro t; apply Subtype.ext; simp
  prop' := by
    intro s t ht
    rcases ht with rfl | rfl
    · apply Subtype.ext
      simp [sub_smul]
    · apply Subtype.ext
      simp [sub_smul]

/-- Paths strictly above the real axis in their interior can be deformed to any path
with the same endpoints weakly above it, while avoiding the real branch set. -/
noncomputable def upperHalfPlanePathHomotopy
    {B : Set ℂ} (hB : ∀ z ∈ B, z.im = 0)
    {x y : {z : ℂ // z ∉ B}} (p q : Path x y)
    (hp : ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < (p t).val.im)
    (hq : ∀ t : I, 0 ≤ (q t).val.im) : p.Homotopy q :=
  halfPlanePathHomotopy hB 1 p q (by simpa using hp) (by simpa using hq)

/-- The lower half-plane version of `upperHalfPlanePathHomotopy`. -/
noncomputable def lowerHalfPlanePathHomotopy
    {B : Set ℂ} (hB : ∀ z ∈ B, z.im = 0)
    {x y : {z : ℂ // z ∉ B}} (p q : Path x y)
    (hp : ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → (p t).val.im < 0)
    (hq : ∀ t : I, (q t).val.im ≤ 0) : p.Homotopy q :=
  halfPlanePathHomotopy hB (-1) p q (by simpa using hp) (by simpa using hq)

/-- The upper half-plane affine homotopy, expressed as the path homotopy relation. -/
theorem homotopic_of_im_pos_of_im_nonneg
    {B : Set ℂ} (hB : ∀ z ∈ B, z.im = 0)
    {x y : {z : ℂ // z ∉ B}} (p q : Path x y)
    (hp : ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < (p t).val.im)
    (hq : ∀ t : I, 0 ≤ (q t).val.im) : p.Homotopic q :=
  ⟨upperHalfPlanePathHomotopy hB p q hp hq⟩

/-- The lower half-plane affine homotopy, expressed as the path homotopy relation. -/
theorem homotopic_of_im_neg_of_im_nonpos
    {B : Set ℂ} (hB : ∀ z ∈ B, z.im = 0)
    {x y : {z : ℂ // z ∉ B}} (p q : Path x y)
    (hp : ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → (p t).val.im < 0)
    (hq : ∀ t : I, (q t).val.im ≤ 0) : p.Homotopic q :=
  ⟨lowerHalfPlanePathHomotopy hB p q hp hq⟩

section PathProducts

variable {X : Type*} [TopologicalSpace X]

/-- The elementary cancellation identity behind compatible based-meridian products.
The second local difference is transported along the lower path `L`. -/
theorem homotopic_path_difference_concat {a b c : X}
    (U L : Path a b) (u l : Path b c) :
    ((U.trans u).trans (L.trans l).symm).Homotopic
      ((U.trans L.symm).trans ((L.trans (u.trans l.symm)).trans L.symm)) := by
  apply Path.Homotopic.Quotient.eq.mp
  simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc
    (Path.Homotopic.Quotient.mk L).symm (Path.Homotopic.Quotient.mk L)]
  simp

/-- Concatenate the first `n` segments of a route. -/
noncomputable def routePrefix {x : ℕ → X} (p : ∀ k, Path (x k) (x (k + 1))) :
    ∀ n, Path (x 0) (x n)
  | 0 => Path.refl (x 0)
  | n + 1 => (routePrefix p n).trans (p n)

/-- Concatenate the first `n` based loops, in increasing index order. -/
noncomputable def basedLoopProduct {x : X} (γ : ℕ → Path x x) : ℕ → Path x x
  | 0 => Path.refl x
  | n + 1 => (basedLoopProduct γ n).trans (γ n)

/-- The local upper-versus-lower loop, transported along the lower route prefix.
Using these particular prefixes makes the finite product telescope. -/
noncomputable def compatiblePathDifference {x : ℕ → X}
    (u l : ∀ k, Path (x k) (x (k + 1))) (k : ℕ) : Path (x 0) (x 0) :=
  ((routePrefix l k).trans ((u k).trans (l k).symm)).trans (routePrefix l k).symm

/-- The loop going along an upper route and back along a lower route equals the
ordered product of the compatible transported local differences, up to based homotopy. -/
theorem homotopic_route_difference_product {x : ℕ → X}
    (u l : ∀ k, Path (x k) (x (k + 1))) (n : ℕ) :
    ((routePrefix u n).trans (routePrefix l n).symm).Homotopic
      (basedLoopProduct (compatiblePathDifference u l) n) := by
  induction n with
  | zero =>
      simpa [routePrefix, basedLoopProduct] using Path.Homotopic.trans_refl (Path.refl (x 0))
  | succ n ih =>
      exact (homotopic_path_difference_concat (routePrefix u n) (routePrefix l n)
        (u n) (l n)).trans (ih.hcomp (.refl _))

/-- Chronological path concatenation corresponds to a reversed list product in
Mathlib's fundamental group: its multiplication satisfies `p * q = q.trans p`. -/
theorem basedLoopProduct_fundamentalGroup {x : X} (γ : ℕ → Path x x) (n : ℕ) :
    FundamentalGroup.fromPath (.mk (basedLoopProduct γ n)) =
      ((List.range n).reverse.map
        (fun k => FundamentalGroup.fromPath (.mk (γ k)))).prod := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [basedLoopProduct, Path.Homotopic.Quotient.mk_trans, List.range_succ,
        List.reverse_append, List.reverse_singleton, List.map_append, List.map_cons,
        List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
      change FundamentalGroup.fromPath (.mk (γ n)) *
        FundamentalGroup.fromPath (.mk (basedLoopProduct γ n)) = _
      rw [ih]

end PathProducts


section Semicircles

/-- The upper semicircle, from its right endpoint to its left endpoint. -/
noncomputable def upperSemicirclePath (c z : ℂ) : Path (c + z) (c - z) where
  toFun t := c + z * Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Complex.exp_pi_mul_I, sub_eq_add_neg]

/-- The lower semicircle, again from right to left. Its reverse closes a positive circle. -/
noncomputable def lowerSemicirclePath (c z : ℂ) : Path (c + z) (c - z) where
  toFun t := c + z * Complex.exp (((-Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, sub_eq_add_neg]

@[simp] theorem upperSemicirclePath_dist (c z : ℂ) (t : I) :
    dist (upperSemicirclePath c z t) c = ‖z‖ := by
  rw [dist_eq_norm]
  change ‖c + z * Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) - c‖ = ‖z‖
  rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

@[simp] theorem lowerSemicirclePath_dist (c z : ℂ) (t : I) :
    dist (lowerSemicirclePath c z t) c = ‖z‖ := by
  rw [dist_eq_norm]
  change ‖c + z * Complex.exp (((-Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) - c‖ = ‖z‖
  rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

@[simp] theorem upperSemicirclePath_im (c r : ℝ) (t : I) :
    (upperSemicirclePath c r t).im = r * Real.sin (Real.pi * (t : ℝ)) := by
  change ((c : ℂ) + r * Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)).im = _
  rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im]

@[simp] theorem lowerSemicirclePath_im (c r : ℝ) (t : I) :
    (lowerSemicirclePath c r t).im = -(r * Real.sin (Real.pi * (t : ℝ))) := by
  change ((c : ℂ) + r * Complex.exp (((-Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)).im = _
  rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im]
  simp [neg_mul]

theorem upperSemicirclePath_im_pos (c : ℝ) {r : ℝ} (hr : 0 < r) (t : I)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    0 < (upperSemicirclePath c r t).im := by
  rw [upperSemicirclePath_im]
  exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0)
    (by nlinarith [Real.pi_pos]))

theorem upperSemicirclePath_im_nonneg (c : ℝ) {r : ℝ} (hr : 0 ≤ r) (t : I) :
    0 ≤ (upperSemicirclePath c r t).im := by
  rw [upperSemicirclePath_im]
  exact mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le t.property.1) (by nlinarith [Real.pi_pos, t.property.2]))

theorem lowerSemicirclePath_im_neg (c : ℝ) {r : ℝ} (hr : 0 < r) (t : I)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    (lowerSemicirclePath c r t).im < 0 := by
  simpa only [upperSemicirclePath_im, lowerSemicirclePath_im, neg_lt_zero] using
    upperSemicirclePath_im_pos c hr t ht0 ht1

theorem lowerSemicirclePath_im_nonpos (c : ℝ) {r : ℝ} (hr : 0 ≤ r) (t : I) :
    (lowerSemicirclePath c r t).im ≤ 0 := by
  simpa only [upperSemicirclePath_im, lowerSemicirclePath_im, neg_nonpos] using
    upperSemicirclePath_im_nonneg c hr t

/-- The upper semicircle followed by the reversed lower semicircle is exactly
one positive traversal of the circle, with Mathlib's half-interval concatenation. -/
theorem upper_trans_lower_symm_eq_circleLoop (c z : ℂ) :
    (upperSemicirclePath c z).trans (lowerSemicirclePath c z).symm = circleLoop c z := by
  ext t
  rw [Path.trans_apply]
  split_ifs with ht
  · change c + z * Complex.exp (((Real.pi * (2 * (t : ℝ)) : ℝ) : ℂ) * Complex.I) = _
    simp only [circleLoop_apply]
    congr 3
    push_cast
    ring
  · change c + z * Complex.exp (((-Real.pi * (1 - (2 * (t : ℝ) - 1)) : ℝ) : ℂ)
      * Complex.I) = _
    have he : (((-Real.pi * (1 - (2 * (t : ℝ) - 1)) : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I - 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [he, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    simp [circleLoop]

theorem point_on_small_circle_avoids {B : Set ℂ} {c z w : ℂ} (hz : z ≠ 0)
    (hsmall : ∀ b ∈ B, b ≠ c → ‖z‖ < dist b c) (hw : dist w c = ‖z‖) : w ∉ B := by
  intro hb
  have hne : w ≠ c := by
    intro he
    subst w
    have := norm_pos_iff.mpr hz
    simp only [dist_self] at hw
    linarith
  have hlt := hsmall w hb hne
  rw [hw] at hlt
  exact (lt_irrefl _) hlt

noncomputable def smallCircleRight (B : Set ℂ) (c z : ℂ) (hz : z ≠ 0)
    (hsmall : ∀ b ∈ B, b ≠ c → ‖z‖ < dist b c) : {w : ℂ // w ∉ B} :=
  ⟨c + z, by simpa using circleLoop_avoids c hz hsmall 0⟩

noncomputable def smallCircleLeft (B : Set ℂ) (c z : ℂ) (hz : z ≠ 0)
    (hsmall : ∀ b ∈ B, b ≠ c → ‖z‖ < dist b c) : {w : ℂ // w ∉ B} :=
  ⟨c - z, by
    simpa using point_on_small_circle_avoids hz hsmall (upperSemicirclePath_dist c z 1)⟩

/-- A genuine upper semicircle in the complement of the branch set. -/
noncomputable def upperSmallSemicircle (B : Set ℂ) (c z : ℂ) (hz : z ≠ 0)
    (hsmall : ∀ b ∈ B, b ≠ c → ‖z‖ < dist b c) :
    Path (smallCircleRight B c z hz hsmall) (smallCircleLeft B c z hz hsmall) where
  toFun t := ⟨upperSemicirclePath c z t,
    point_on_small_circle_avoids hz hsmall (upperSemicirclePath_dist c z t)⟩
  continuous_toFun := (upperSemicirclePath c z).continuous.subtype_mk _
  source' := Subtype.ext (Path.source _)
  target' := Subtype.ext (Path.target _)

/-- A genuine lower semicircle in the complement, also traversed right to left. -/
noncomputable def lowerSmallSemicircle (B : Set ℂ) (c z : ℂ) (hz : z ≠ 0)
    (hsmall : ∀ b ∈ B, b ≠ c → ‖z‖ < dist b c) :
    Path (smallCircleRight B c z hz hsmall) (smallCircleLeft B c z hz hsmall) where
  toFun t := ⟨lowerSemicirclePath c z t,
    point_on_small_circle_avoids hz hsmall (lowerSemicirclePath_dist c z t)⟩
  continuous_toFun := (lowerSemicirclePath c z).continuous.subtype_mk _
  source' := Subtype.ext (Path.source _)
  target' := Subtype.ext (Path.target _)

@[simp] theorem upperSmallSemicircle_map (B : Set ℂ) (c z : ℂ) (hz : z ≠ 0)
    (hsmall : ∀ b ∈ B, b ≠ c → ‖z‖ < dist b c) :
    (upperSmallSemicircle B c z hz hsmall).map continuous_subtype_val =
      upperSemicirclePath c z := by ext t; rfl

@[simp] theorem lowerSmallSemicircle_map (B : Set ℂ) (c z : ℂ) (hz : z ≠ 0)
    (hsmall : ∀ b ∈ B, b ≠ c → ‖z‖ < dist b c) :
    (lowerSmallSemicircle B c z hz hsmall).map continuous_subtype_val =
      lowerSemicirclePath c z := by ext t; rfl

/-- The two semicircles assemble to the actual once-traversed small meridian. -/
theorem upperSmall_trans_lowerSmall_symm (B : Set ℂ) (c z : ℂ) (hz : z ≠ 0)
    (hsmall : ∀ b ∈ B, b ≠ c → ‖z‖ < dist b c) :
    (upperSmallSemicircle B c z hz hsmall).trans (lowerSmallSemicircle B c z hz hsmall).symm =
      smallMeridianLoop B c z hz hsmall := by
  have hmap : ((upperSmallSemicircle B c z hz hsmall).trans
      (lowerSmallSemicircle B c z hz hsmall).symm).map continuous_subtype_val =
      circleLoop c z := by
    rw [Path.map_trans, ← Path.map_symm, upperSmallSemicircle_map,
      lowerSmallSemicircle_map]
    exact upper_trans_lower_symm_eq_circleLoop c z
  ext t
  exact congrArg (fun p : Path (c + z) (c + z) => p t) hmap

end Semicircles


section RealSegments

private theorem affine_mem_uIcc (a b : ℝ) (t : I) :
    (1 - (t : ℝ)) * a + (t : ℝ) * b ∈ Set.uIcc a b := by
  constructor
  · calc
      min a b = (1 - (t : ℝ)) * min a b + (t : ℝ) * min a b := by ring
      _ ≤ (1 - (t : ℝ)) * a + (t : ℝ) * b :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr t.property.2))
          (mul_le_mul_of_nonneg_left (min_le_right _ _) t.property.1)
  · calc
      (1 - (t : ℝ)) * a + (t : ℝ) * b ≤
          (1 - (t : ℝ)) * max a b + (t : ℝ) * max a b :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr t.property.2))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) t.property.1)
      _ = max a b := by ring

/-- The real segment between two real points in the complement. Its entire real interval
is explicitly required to contain no branch point. -/
noncomputable def realSegmentInComplement {B : Set ℂ} {a b : {z : ℂ // z ∉ B}}
    (ha : a.val.im = 0) (hb : b.val.im = 0)
    (hseg : ∀ s ∈ Set.uIcc a.val.re b.val.re, (s : ℂ) ∉ B) : Path a b where
  toFun t := ⟨(((1 - (t : ℝ)) * a.val.re + (t : ℝ) * b.val.re : ℝ) : ℂ),
    hseg _ (affine_mem_uIcc _ _ t)⟩
  continuous_toFun := by fun_prop
  source' := by apply Subtype.ext; apply Complex.ext <;> simp [ha]
  target' := by apply Subtype.ext; apply Complex.ext <;> simp [hb]

@[simp] theorem realSegmentInComplement_im {B : Set ℂ} {a b : {z : ℂ // z ∉ B}}
    (ha : a.val.im = 0) (hb : b.val.im = 0)
    (hseg : ∀ s ∈ Set.uIcc a.val.re b.val.re, (s : ℂ) ∉ B) (t : I) :
    ((realSegmentInComplement ha hb hseg t).val).im = 0 := by
  simp [realSegmentInComplement]

/-- Shared connectors cancel from the difference of two detours; the right connector
is precisely the whisker transporting the local loop. -/
theorem homotopic_detour_difference {X : Type*} [TopologicalSpace X] {a b c d : X}
    (right : Path a b) (left : Path c d) (upper lower : Path b c) :
    (((right.trans upper).trans left).trans ((right.trans lower).trans left).symm).Homotopic
      (transportedLoop right (upper.trans lower.symm)) := by
  apply Path.Homotopic.Quotient.eq.mp
  simp only [transportedLoop, Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc
    (Path.Homotopic.Quotient.mk left) (Path.Homotopic.Quotient.mk left).symm]
  simp

/-- The actual upper semicircle detour with a real segment at each end. -/
noncomputable def upperMeridianDetour {B : Set ℂ} (c r : ℝ) (hr : (r : ℂ) ≠ 0)
    (hsmall : ∀ b ∈ B, b ≠ (c : ℂ) → ‖(r : ℂ)‖ < dist b c)
    {a b : {z : ℂ // z ∉ B}} (ha : a.val.im = 0) (hb : b.val.im = 0)
    (hR : ∀ s ∈ Set.uIcc a.val.re (c + r), (s : ℂ) ∉ B)
    (hL : ∀ s ∈ Set.uIcc (c - r) b.val.re, (s : ℂ) ∉ B) : Path a b :=
  ((realSegmentInComplement ha (by simp [smallCircleRight])
    (by simpa [smallCircleRight] using hR)).trans (upperSmallSemicircle B c r hr hsmall)).trans
      (realSegmentInComplement (by simp [smallCircleLeft]) hb
        (by simpa [smallCircleLeft] using hL))

/-- The matching lower semicircle detour uses exactly the same real connectors. -/
noncomputable def lowerMeridianDetour {B : Set ℂ} (c r : ℝ) (hr : (r : ℂ) ≠ 0)
    (hsmall : ∀ b ∈ B, b ≠ (c : ℂ) → ‖(r : ℂ)‖ < dist b c)
    {a b : {z : ℂ // z ∉ B}} (ha : a.val.im = 0) (hb : b.val.im = 0)
    (hR : ∀ s ∈ Set.uIcc a.val.re (c + r), (s : ℂ) ∉ B)
    (hL : ∀ s ∈ Set.uIcc (c - r) b.val.re, (s : ℂ) ∉ B) : Path a b :=
  ((realSegmentInComplement ha (by simp [smallCircleRight])
    (by simpa [smallCircleRight] using hR)).trans (lowerSmallSemicircle B c r hr hsmall)).trans
      (realSegmentInComplement (by simp [smallCircleLeft]) hb
        (by simpa [smallCircleLeft] using hL))

/-- A small real semicircle detour induces exactly a transported once-traversed meridian.
This is a based homotopy in the branch complement, with an explicitly specified real whisker. -/
theorem homotopic_meridian_detour {B : Set ℂ} (c r : ℝ) (hr : (r : ℂ) ≠ 0)
    (hsmall : ∀ b ∈ B, b ≠ (c : ℂ) → ‖(r : ℂ)‖ < dist b c)
    {a b : {z : ℂ // z ∉ B}} (ha : a.val.im = 0) (hb : b.val.im = 0)
    (hR : ∀ s ∈ Set.uIcc a.val.re (c + r), (s : ℂ) ∉ B)
    (hL : ∀ s ∈ Set.uIcc (c - r) b.val.re, (s : ℂ) ∉ B) :
    ((upperMeridianDetour c r hr hsmall ha hb hR hL).trans
      (lowerMeridianDetour c r hr hsmall ha hb hR hL).symm).Homotopic
      (transportedLoop
        (realSegmentInComplement ha (by simp)
          (by simpa [smallCircleRight] using hR))
        (smallMeridianLoop B c r hr hsmall)) := by
  have hh := homotopic_detour_difference
    (realSegmentInComplement ha (show (smallCircleRight B c r hr hsmall).val.im = 0 by
      simp [smallCircleRight]) (by simpa [smallCircleRight] using hR))
    (realSegmentInComplement (show (smallCircleLeft B c r hr hsmall).val.im = 0 by
      simp [smallCircleLeft]) hb (by simpa [smallCircleLeft] using hL))
    (upperSmallSemicircle B c r hr hsmall) (lowerSmallSemicircle B c r hr hsmall)
  rw [upperSmall_trans_lowerSmall_symm] at hh
  exact hh

/-- If a separator interval contains only the indicated branch point, the real
segments to the two sides of a positive small circle avoid every branch point. -/
theorem real_detour_segments_avoid {B : Set ℂ} {a b c r : ℝ} (hr : 0 < r)
    (hleft : b ≤ c - r) (hright : c + r ≤ a)
    (hcell : ∀ s : ℝ, b ≤ s → s ≤ a → (s : ℂ) ∈ B → s = c) :
    (∀ s ∈ Set.uIcc a (c + r), (s : ℂ) ∉ B) ∧
      (∀ s ∈ Set.uIcc (c - r) b, (s : ℂ) ∉ B) := by
  constructor
  · intro s hs hmem
    rw [Set.uIcc_of_ge hright] at hs
    have hc := hcell s (by linarith [hs.1]) hs.2 hmem
    linarith [hs.1]
  · intro s hs hmem
    rw [Set.uIcc_of_ge hleft] at hs
    have hc := hcell s hs.1 (by linarith [hs.2]) hmem
    linarith [hs.2]

private theorem pathProperty_trans {X : Type*} [TopologicalSpace X] {a b c : X}
    {p : Path a b} {q : Path b c} {P : X → Prop}
    (hp : ∀ t, P (p t)) (hq : ∀ t, P (q t)) : ∀ t, P ((p.trans q) t) := by
  intro t
  rw [Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

/-- The entire explicit upper detour lies in the closed upper half-plane. -/
theorem upperMeridianDetour_im_nonneg {B : Set ℂ} (c r : ℝ) (hr : (r : ℂ) ≠ 0)
    (hrpos : 0 ≤ r) (hsmall : ∀ b ∈ B, b ≠ (c : ℂ) → ‖(r : ℂ)‖ < dist b c)
    {a b : {z : ℂ // z ∉ B}} (ha : a.val.im = 0) (hb : b.val.im = 0)
    (hR : ∀ s ∈ Set.uIcc a.val.re (c + r), (s : ℂ) ∉ B)
    (hL : ∀ s ∈ Set.uIcc (c - r) b.val.re, (s : ℂ) ∉ B) :
    ∀ t, 0 ≤ ((upperMeridianDetour c r hr hsmall ha hb hR hL t).val).im := by
  unfold upperMeridianDetour
  apply pathProperty_trans (P := fun z : {z : ℂ // z ∉ B} => 0 ≤ z.val.im)
  · apply pathProperty_trans (P := fun z : {z : ℂ // z ∉ B} => 0 ≤ z.val.im)
    · intro t; simp
    · exact upperSemicirclePath_im_nonneg c hrpos
  · intro t; simp

/-- The entire matching lower detour lies in the closed lower half-plane. -/
theorem lowerMeridianDetour_im_nonpos {B : Set ℂ} (c r : ℝ) (hr : (r : ℂ) ≠ 0)
    (hrpos : 0 ≤ r) (hsmall : ∀ b ∈ B, b ≠ (c : ℂ) → ‖(r : ℂ)‖ < dist b c)
    {a b : {z : ℂ // z ∉ B}} (ha : a.val.im = 0) (hb : b.val.im = 0)
    (hR : ∀ s ∈ Set.uIcc a.val.re (c + r), (s : ℂ) ∉ B)
    (hL : ∀ s ∈ Set.uIcc (c - r) b.val.re, (s : ℂ) ∉ B) :
    ∀ t, ((lowerMeridianDetour c r hr hsmall ha hb hR hL t).val).im ≤ 0 := by
  unfold lowerMeridianDetour
  apply pathProperty_trans (P := fun z : {z : ℂ // z ∉ B} => z.val.im ≤ 0)
  · apply pathProperty_trans (P := fun z : {z : ℂ // z ∉ B} => z.val.im ≤ 0)
    · intro t; simp
    · exact lowerSemicirclePath_im_nonpos c hrpos
  · intro t; simp

end RealSegments


section RouteAssembly

variable {X : Type*} [TopologicalSpace X]

theorem routePrefix_property {x : ℕ → X} (p : ∀ k, Path (x k) (x (k + 1)))
    {P : X → Prop} (h0 : P (x 0)) (n : ℕ) (hp : ∀ k < n, ∀ t, P (p k t)) :
    ∀ t, P (routePrefix p n t) := by
  induction n with
  | zero => intro t; exact h0
  | succ n ih =>
      exact pathProperty_trans (ih (fun k hk => hp k (Nat.lt_succ_of_lt hk))) (hp n (Nat.lt_succ_self n))

theorem homotopic_basedLoopProduct_congr {x : X} (γ δ : ℕ → Path x x) (n : ℕ)
    (h : ∀ k < n, (γ k).Homotopic (δ k)) :
    (basedLoopProduct γ n).Homotopic (basedLoopProduct δ n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))).hcomp (h n (Nat.lt_succ_self n))

theorem transportedLoop_homotopic {x y : X} (p : Path x y) {γ δ : Path y y}
    (h : γ.Homotopic δ) : (transportedLoop p γ).Homotopic (transportedLoop p δ) :=
  ((Path.Homotopic.refl p).hcomp h).hcomp (.refl p.symm)

theorem transportedLoop_transportedLoop {x y z : X}
    (p : Path x y) (q : Path y z) (γ : Path z z) :
    (transportedLoop p (transportedLoop q γ)).Homotopic
      (transportedLoop (p.trans q) γ) := by
  apply Path.Homotopic.Quotient.eq.mp
  simp only [transportedLoop, Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]

/-- A top arc and a bottom arc enclosing real punctures are homotopic to the
compatible difference product of any matching upper and lower finite routes. -/
theorem homotopic_outer_route_product {B : Set ℂ} (hB : ∀ z ∈ B, z.im = 0)
    {x : ℕ → {z : ℂ // z ∉ B}} (u l : ∀ k, Path (x k) (x (k + 1)))
    (hx : (x 0).val.im = 0) (n : ℕ) (p q : Path (x 0) (x n))
    (hp : ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < (p t).val.im)
    (hq : ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → (q t).val.im < 0)
    (hu : ∀ k < n, ∀ t, 0 ≤ (u k t).val.im)
    (hl : ∀ k < n, ∀ t, (l k t).val.im ≤ 0) :
    (p.trans q.symm).Homotopic (basedLoopProduct (compatiblePathDifference u l) n) := by
  have hU := homotopic_of_im_pos_of_im_nonneg hB p (routePrefix u n) hp
    (routePrefix_property u (P := fun z => 0 ≤ z.val.im) (by simp [hx]) n hu)
  have hL := homotopic_of_im_neg_of_im_nonpos hB q (routePrefix l n) hq
    (routePrefix_property l (P := fun z => z.val.im ≤ 0) (by simp [hx]) n hl)
  exact (hU.hcomp hL.symm₂).trans (homotopic_route_difference_product u l n)

end RouteAssembly


section FiniteRoutes

variable {X : Type*}

/-- Extend a finite row of endpoints constantly after its final endpoint. -/
def finitePointExtension {n : ℕ} (x : Fin (n + 1) → X) (k : ℕ) : X :=
  x ⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right k n)⟩

@[simp] theorem finitePointExtension_of_le {n : ℕ} (x : Fin (n + 1) → X) {k : ℕ}
    (hk : k ≤ n) : finitePointExtension x k = x ⟨k, Nat.lt_succ_of_le hk⟩ := by
  unfold finitePointExtension
  apply congrArg x
  apply Fin.ext
  exact min_eq_left hk

@[simp] theorem finitePointExtension_of_ge {n : ℕ} (x : Fin (n + 1) → X) {k : ℕ}
    (hk : n ≤ k) : finitePointExtension x k = x (Fin.last n) := by
  unfold finitePointExtension
  apply congrArg x
  apply Fin.ext
  exact min_eq_right hk

variable [TopologicalSpace X]

/-- Extend a finite route by constant paths beyond its last segment. -/
noncomputable def finitePathExtension {n : ℕ} (x : Fin (n + 1) → X)
    (p : ∀ i : Fin n, Path (x i.castSucc) (x i.succ)) (k : ℕ) :
    Path (finitePointExtension x k) (finitePointExtension x (k + 1)) := by
  classical
  exact if hk : k < n then (p ⟨k, hk⟩).cast
    (by exact finitePointExtension_of_le x hk.le)
    (by exact finitePointExtension_of_le x (Nat.succ_le_of_lt hk))
  else (Path.refl (x (Fin.last n))).cast
    (finitePointExtension_of_ge x (Nat.le_of_not_gt hk))
    (finitePointExtension_of_ge x (Nat.le_trans (Nat.le_of_not_gt hk) (Nat.le_succ k)))

@[simp] theorem finitePathExtension_apply_of_lt {n : ℕ} (x : Fin (n + 1) → X)
    (p : ∀ i : Fin n, Path (x i.castSucc) (x i.succ)) {k : ℕ} (hk : k < n) (t : I) :
    finitePathExtension x p k t = p ⟨k, hk⟩ t := by
  simp [finitePathExtension, hk]
  rfl

/-- A finite family of based loops, extended by the constant loop. -/
noncomputable def finiteLoopExtension {n : ℕ} {x : X} (γ : Fin n → Path x x) (k : ℕ) :
    Path x x := if hk : k < n then γ ⟨k, hk⟩ else Path.refl x

@[simp] theorem finiteLoopExtension_of_lt {n : ℕ} {x : X} (γ : Fin n → Path x x)
    {k : ℕ} (hk : k < n) : finiteLoopExtension γ k = γ ⟨k, hk⟩ := by
  simp [finiteLoopExtension, hk]

end FiniteRoutes


/-- A point of norm `R` misses every puncture strictly inside that radius. -/
theorem outerCircle_point_avoids {B : Set ℂ} {R : ℝ}
    (hlarge : ∀ b ∈ B, ‖b‖ < R) {w : ℂ} (hw : ‖w‖ = R) : w ∉ B := by
  intro hb
  have hlt := hlarge w hb
  rw [hw] at hlt
  exact (lt_irrefl _) hlt

/-- The right endpoint of the outer circle. -/
noncomputable def outerCircleRight (B : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hlarge : ∀ b ∈ B, ‖b‖ < R) : {z : ℂ // z ∉ B} :=
  ⟨0 + (R : ℂ), outerCircle_point_avoids hlarge (by simp [abs_of_pos hR])⟩

/-- The left endpoint of the outer circle. -/
noncomputable def outerCircleLeft (B : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hlarge : ∀ b ∈ B, ‖b‖ < R) : {z : ℂ // z ∉ B} :=
  ⟨0 - (R : ℂ), outerCircle_point_avoids hlarge (by simp [abs_of_pos hR])⟩

@[simp] theorem outerCircleRight_val (B : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hlarge : ∀ b ∈ B, ‖b‖ < R) : (outerCircleRight B R hR hlarge).val = (R : ℂ) := by
  simp [outerCircleRight]

@[simp] theorem outerCircleLeft_val (B : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hlarge : ∀ b ∈ B, ‖b‖ < R) : (outerCircleLeft B R hR hlarge).val = -(R : ℂ) := by
  simp [outerCircleLeft]

/-- The upper outer semicircle, from `+R` to `-R`, in the punctured plane. -/
noncomputable def outerCircleUpper (B : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hlarge : ∀ b ∈ B, ‖b‖ < R) :
    Path (outerCircleRight B R hR hlarge) (outerCircleLeft B R hR hlarge) where
  toFun t := ⟨upperSemicirclePath 0 R t, outerCircle_point_avoids hlarge (by
    simpa [abs_of_pos hR] using upperSemicirclePath_dist 0 R t)⟩
  continuous_toFun := (upperSemicirclePath 0 R).continuous.subtype_mk _
  source' := Subtype.ext (Path.source _)
  target' := Subtype.ext (Path.target _)

/-- The lower outer semicircle is also oriented from `+R` to `-R`. -/
noncomputable def outerCircleLower (B : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hlarge : ∀ b ∈ B, ‖b‖ < R) :
    Path (outerCircleRight B R hR hlarge) (outerCircleLeft B R hR hlarge) where
  toFun t := ⟨lowerSemicirclePath 0 R t, outerCircle_point_avoids hlarge (by
    simpa [abs_of_pos hR] using lowerSemicirclePath_dist 0 R t)⟩
  continuous_toFun := (lowerSemicirclePath 0 R).continuous.subtype_mk _
  source' := Subtype.ext (Path.source _)
  target' := Subtype.ext (Path.target _)

/-- A genuine once-traversed positive outer circle in the punctured plane. -/
noncomputable def outerCircleLoop (B : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hlarge : ∀ b ∈ B, ‖b‖ < R) :
    Path (outerCircleRight B R hR hlarge) (outerCircleRight B R hR hlarge) where
  toFun t := ⟨circleLoop 0 R t, outerCircle_point_avoids hlarge (by
    simpa [abs_of_pos hR] using circleLoop_dist_center 0 R t)⟩
  continuous_toFun := (circleLoop 0 R).continuous.subtype_mk _
  source' := Subtype.ext (Path.source _)
  target' := Subtype.ext (Path.target _)

@[simp] theorem outerCircleUpper_map (B : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hlarge : ∀ b ∈ B, ‖b‖ < R) :
    (outerCircleUpper B R hR hlarge).map continuous_subtype_val = upperSemicirclePath 0 R := by
  ext t; rfl

@[simp] theorem outerCircleLower_map (B : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hlarge : ∀ b ∈ B, ‖b‖ < R) :
    (outerCircleLower B R hR hlarge).map continuous_subtype_val = lowerSemicirclePath 0 R := by
  ext t; rfl

@[simp] theorem outerCircleLoop_map (B : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hlarge : ∀ b ∈ B, ‖b‖ < R) :
    (outerCircleLoop B R hR hlarge).map continuous_subtype_val = circleLoop 0 R := by
  ext t; rfl

/-- Exact concatenation, rather than merely equality of circle images. -/
theorem outerCircleUpper_trans_lower_symm (B : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hlarge : ∀ b ∈ B, ‖b‖ < R) :
    (outerCircleUpper B R hR hlarge).trans (outerCircleLower B R hR hlarge).symm =
      outerCircleLoop B R hR hlarge := by
  have hmap : ((outerCircleUpper B R hR hlarge).trans
      (outerCircleLower B R hR hlarge).symm).map continuous_subtype_val =
      circleLoop 0 R := by
    rw [Path.map_trans, ← Path.map_symm, outerCircleUpper_map, outerCircleLower_map]
    exact upper_trans_lower_symm_eq_circleLoop 0 R
  ext t
  exact congrArg (fun p : Path (0 + (R : ℂ)) (0 + (R : ℂ)) => p t) hmap

theorem outerCircleUpper_im_pos (B : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hlarge : ∀ b ∈ B, ‖b‖ < R) (t : I)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    0 < (outerCircleUpper B R hR hlarge t).val.im :=
  upperSemicirclePath_im_pos 0 hR t ht0 ht1

theorem outerCircleUpper_im_nonneg (B : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hlarge : ∀ b ∈ B, ‖b‖ < R) (t : I) :
    0 ≤ (outerCircleUpper B R hR hlarge t).val.im :=
  upperSemicirclePath_im_nonneg 0 hR.le t

theorem outerCircleLower_im_neg (B : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hlarge : ∀ b ∈ B, ‖b‖ < R) (t : I)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    (outerCircleLower B R hR hlarge t).val.im < 0 :=
  lowerSemicirclePath_im_neg 0 hR t ht0 ht1

theorem outerCircleLower_im_nonpos (B : Set ℂ) (R : ℝ) (hR : 0 < R)
    (hlarge : ∀ b ∈ B, ‖b‖ < R) (t : I) :
    (outerCircleLower B R hR hlarge t).val.im ≤ 0 :=
  lowerSemicirclePath_im_nonpos 0 hR.le t

/-- Any matching upper and lower routes have outer-circle difference, provided
their images lie in the indicated half-planes and all punctures are real. -/
theorem outerCircleLoop_homotopic_difference {B : Set ℂ}
    (hB : ∀ b ∈ B, b.im = 0) (R : ℝ) (hR : 0 < R)
    (hlarge : ∀ b ∈ B, ‖b‖ < R)
    (u l : Path (outerCircleRight B R hR hlarge) (outerCircleLeft B R hR hlarge))
    (hu : ∀ t : I, 0 ≤ (u t).val.im) (hl : ∀ t : I, (l t).val.im ≤ 0) :
    (outerCircleLoop B R hR hlarge).Homotopic (u.trans l.symm) := by
  rw [← outerCircleUpper_trans_lower_symm]
  exact (homotopic_of_im_pos_of_im_nonneg hB _ u
    (outerCircleUpper_im_pos B R hR hlarge) hu).hcomp
      (homotopic_of_im_neg_of_im_nonpos hB _ l
        (outerCircleLower_im_neg B R hR hlarge) hl).symm₂



@[simp] theorem transportedLoop_cast_source {X : Type*} [TopologicalSpace X]
    {x x' y : X} (p : Path x y) (γ : Path y y) (h : x' = x) :
    (transportedLoop p γ).cast h h = transportedLoop (p.cast h rfl) γ := by
  cases h
  rfl

/-- A once-traversed outer circle is a product of compatible transported small meridians.
The branch set is real, and the finite real separators give branch-free connecting intervals.
The connectors are constructed from common lower-route prefixes, not chosen independently. -/
theorem exists_outerCircle_meridian_product {B : Set ℂ} {n : ℕ}
    (hB : ∀ z ∈ B, z.im = 0) (c r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hsmall : ∀ i, ∀ b ∈ B, b ≠ (c i : ℂ) → ‖(r i : ℂ)‖ < dist b (c i))
    (x : Fin (n + 1) → {z : ℂ // z ∉ B}) (hx : ∀ i, (x i).val.im = 0)
    (hR : ∀ i : Fin n, ∀ s ∈ Set.uIcc (x i.castSucc).val.re (c i + r i), (s : ℂ) ∉ B)
    (hL : ∀ i : Fin n, ∀ s ∈ Set.uIcc (c i - r i) (x i.succ).val.re, (s : ℂ) ∉ B)
    (R : ℝ) (hposR : 0 < R) (hlarge : ∀ b ∈ B, ‖b‖ < R)
    (hbase : finitePointExtension x 0 = outerCircleRight B R hposR hlarge)
    (hend : finitePointExtension x n = outerCircleLeft B R hposR hlarge) :
    ∃ connector : ∀ i : Fin n, Path (finitePointExtension x 0)
      (smallCircleRight B (c i) (r i) (by exact_mod_cast (hr i).ne') (hsmall i)),
      ((outerCircleLoop B R hposR hlarge).cast hbase hbase).Homotopic
        (basedLoopProduct (finiteLoopExtension (fun i => transportedLoop (connector i)
          (smallMeridianLoop B (c i) (r i) (by exact_mod_cast (hr i).ne') (hsmall i)))) n) := by
  let hr0 : ∀ i, (r i : ℂ) ≠ 0 := fun i => by exact_mod_cast (hr i).ne'
  let us : ∀ i : Fin n, Path (x i.castSucc) (x i.succ) := fun i =>
    upperMeridianDetour (c i) (r i) (hr0 i) (hsmall i) (hx i.castSucc) (hx i.succ) (hR i) (hL i)
  let ls : ∀ i : Fin n, Path (x i.castSucc) (x i.succ) := fun i =>
    lowerMeridianDetour (c i) (r i) (hr0 i) (hsmall i) (hx i.castSucc) (hx i.succ) (hR i) (hL i)
  let u := finitePathExtension x us
  let l := finitePathExtension x ls
  let right : ∀ i : Fin n, Path (x i.castSucc) (smallCircleRight B (c i) (r i) (hr0 i) (hsmall i)) :=
    fun i => realSegmentInComplement (hx i.castSucc) (by simp [smallCircleRight])
      (by simpa [smallCircleRight] using hR i)
  let connector : ∀ i : Fin n, Path (finitePointExtension x 0)
      (smallCircleRight B (c i) (r i) (hr0 i) (hsmall i)) :=
    fun i => (routePrefix l i.val).trans
      ((right i).cast (finitePointExtension_of_le x i.isLt.le) rfl)
  refine ⟨connector, ?_⟩
  let p := (outerCircleUpper B R hposR hlarge).cast hbase hend
  let q := (outerCircleLower B R hposR hlarge).cast hbase hend
  have hprefix : (p.trans q.symm).Homotopic
      (basedLoopProduct (compatiblePathDifference u l) n) := by
    apply homotopic_outer_route_product hB u l (by simpa [finitePointExtension] using hx (0 : Fin (n + 1))) n p q
    · exact outerCircleUpper_im_pos B R hposR hlarge
    · exact outerCircleLower_im_neg B R hposR hlarge
    · intro k hk t
      rw [show u k t = us ⟨k, hk⟩ t from finitePathExtension_apply_of_lt x us hk t]
      exact upperMeridianDetour_im_nonneg _ _ _ (hr ⟨k, hk⟩).le _ _ _ _ _ t
    · intro k hk t
      rw [show l k t = ls ⟨k, hk⟩ t from finitePathExtension_apply_of_lt x ls hk t]
      exact lowerMeridianDetour_im_nonpos _ _ _ (hr ⟨k, hk⟩).le _ _ _ _ _ t
  have houter : p.trans q.symm = (outerCircleLoop B R hposR hlarge).cast hbase hbase := by
    simp only [p, q, ← Path.cast_symm, ← Path.cast_trans, outerCircleUpper_trans_lower_symm]
  rw [houter] at hprefix
  apply hprefix.trans
  apply homotopic_basedLoopProduct_congr
  intro k hk
  let i : Fin n := ⟨k, hk⟩
  have hloc := homotopic_meridian_detour (c i) (r i) (hr0 i) (hsmall i)
    (hx i.castSucc) (hx i.succ) (hR i) (hL i)
  have hsrc : finitePointExtension x k = x i.castSucc := finitePointExtension_of_le x hk.le
  have htgt : finitePointExtension x (k + 1) = x i.succ :=
    finitePointExtension_of_le x (Nat.succ_le_of_lt hk)
  change ((us i).trans (ls i).symm).Homotopic
    (transportedLoop (right i) (smallMeridianLoop B (c i) (r i) (hr0 i) (hsmall i))) at hloc
  have huCast : u k = (us i).cast hsrc htgt := by
    unfold u finitePathExtension
    rw [dif_pos hk]
  have hlCast : l k = (ls i).cast hsrc htgt := by
    unfold l finitePathExtension
    rw [dif_pos hk]
  have hloc' : ((u k).trans (l k).symm).Homotopic
      (transportedLoop ((right i).cast hsrc rfl)
        (smallMeridianLoop B (c i) (r i) (hr0 i) (hsmall i))) := by
    rw [huCast, hlCast, ← Path.cast_symm, ← Path.cast_trans]
    exact (hloc.pathCast hsrc hsrc).trans (by rw [transportedLoop_cast_source])
  change (transportedLoop (routePrefix l k) ((u k).trans (l k).symm)).Homotopic _
  rw [finiteLoopExtension_of_lt _ hk]
  exact (transportedLoop_homotopic (routePrefix l k) hloc').trans
    (transportedLoop_transportedLoop (routePrefix l k) ((right i).cast hsrc rfl) _)



/-- With no punctures, affine interpolation provides a based homotopy between any two paths. -/
theorem homotopic_empty_complement {x y : {z : ℂ // z ∉ (∅ : Set ℂ)}} (p q : Path x y) :
    p.Homotopic q := by
  refine ⟨{
    toFun := fun st => ⟨(1 - (st.1 : ℝ)) • (p st.2).val + (st.1 : ℝ) • (q st.2).val, by simp⟩
    continuous_toFun := by fun_prop
    map_zero_left := by intro t; apply Subtype.ext; simp
    map_one_left := by intro t; apply Subtype.ext; simp
    prop' := by
      intro s t ht
      rcases ht with rfl | rfl
      · apply Subtype.ext; simp [sub_smul]
      · apply Subtype.ext; simp [sub_smul]
  }⟩

/-- An outer circle with an empty branch set is nullhomotopic at its actual basepoint. -/
theorem outerCircleLoop_empty_homotopic_refl (R : ℝ) (hR : 0 < R) :
    (outerCircleLoop ∅ R hR (by simp)).Homotopic
      (Path.refl (outerCircleRight ∅ R hR (by simp))) :=
  homotopic_empty_complement _ _


section FiniteLoopGroup

variable {X : Type*} [TopologicalSpace X] {x : X} {n : ℕ}

/-- Extending a finite family by constant loops does not change its finite list. -/
theorem finiteLoopExtension_list (γ : Fin n → Path x x) :
    (List.range n).map (finiteLoopExtension γ) = List.ofFn γ := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hin : i < n := by simpa using hi
    simp [finiteLoopExtension, hin]

/-- Chronological concatenation has reverse order when expressed by multiplication
in Mathlib's fundamental group. -/
theorem finiteLoopProduct_fundamentalGroup (γ : Fin n → Path x x) :
    FundamentalGroup.fromPath (.mk (basedLoopProduct (finiteLoopExtension γ) n)) =
      (List.ofFn (fun i => FundamentalGroup.fromPath (.mk (γ i)))).reverse.prod := by
  rw [basedLoopProduct_fundamentalGroup, List.map_reverse]
  have hlist : (List.range n).map
      (fun k => FundamentalGroup.fromPath (.mk (finiteLoopExtension γ k))) =
      List.ofFn (fun i => FundamentalGroup.fromPath (.mk (γ i))) := by
    simpa only [List.map_map, List.map_ofFn, Function.comp_def] using
      congrArg (List.map (fun p : Path x x => FundamentalGroup.fromPath (.mk p)))
        (finiteLoopExtension_list γ)
  rw [hlist]

/-- Reversing the list preserves exactly the finite family of based-loop classes. -/
theorem mem_finiteLoop_fundamentalGroup_list (γ : Fin n → Path x x)
    (g : FundamentalGroup X x) :
    g ∈ (List.ofFn (fun i => FundamentalGroup.fromPath (.mk (γ i)))).reverse ↔
      ∃ i : Fin n, FundamentalGroup.fromPath (.mk (γ i)) = g := by
  simp

/-- Pointwise properties of loop classes hold for every factor of the group product. -/
theorem finiteLoop_fundamentalGroup_list_forall (γ : Fin n → Path x x)
    (P : FundamentalGroup X x → Prop)
    (hP : ∀ i, P (FundamentalGroup.fromPath (.mk (γ i)))) :
    ∀ g ∈ (List.ofFn (fun i => FundamentalGroup.fromPath (.mk (γ i)))).reverse, P g := by
  intro g hg
  obtain ⟨i, rfl⟩ := (mem_finiteLoop_fundamentalGroup_list γ g).mp hg
  exact hP i

end FiniteLoopGroup


@[simp] theorem basedLoopProduct_cast {X : Type*} [TopologicalSpace X] {x x' : X}
    (γ : ℕ → Path x x) (h : x' = x) (n : ℕ) :
    (basedLoopProduct γ n).cast h h = basedLoopProduct (fun k => (γ k).cast h h) n := by
  cases h
  rfl

@[simp] theorem finiteLoopExtension_cast {X : Type*} [TopologicalSpace X] {x x' : X}
    {n : ℕ} (γ : Fin n → Path x x) (h : x' = x) (k : ℕ) :
    (finiteLoopExtension γ k).cast h h = finiteLoopExtension (fun i => (γ i).cast h h) k := by
  cases h
  rfl

/-- The compatible-meridian product based at the actual right point of the outer circle.
This version eliminates all endpoint casts from the resulting loop and connectors. -/
theorem exists_outerCircle_meridian_product_based {B : Set ℂ} {n : ℕ}
    (hB : ∀ z ∈ B, z.im = 0) (c r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hsmall : ∀ i, ∀ b ∈ B, b ≠ (c i : ℂ) → ‖(r i : ℂ)‖ < dist b (c i))
    (x : Fin (n + 1) → {z : ℂ // z ∉ B}) (hx : ∀ i, (x i).val.im = 0)
    (hR : ∀ i : Fin n, ∀ s ∈ Set.uIcc (x i.castSucc).val.re (c i + r i), (s : ℂ) ∉ B)
    (hL : ∀ i : Fin n, ∀ s ∈ Set.uIcc (c i - r i) (x i.succ).val.re, (s : ℂ) ∉ B)
    (R : ℝ) (hposR : 0 < R) (hlarge : ∀ b ∈ B, ‖b‖ < R)
    (hbase : finitePointExtension x 0 = outerCircleRight B R hposR hlarge)
    (hend : finitePointExtension x n = outerCircleLeft B R hposR hlarge) :
    ∃ connector : ∀ i : Fin n, Path (outerCircleRight B R hposR hlarge)
      (smallCircleRight B (c i) (r i) (by exact_mod_cast (hr i).ne') (hsmall i)),
      (outerCircleLoop B R hposR hlarge).Homotopic
        (basedLoopProduct (finiteLoopExtension (fun i => transportedLoop (connector i)
          (smallMeridianLoop B (c i) (r i) (by exact_mod_cast (hr i).ne') (hsmall i)))) n) := by
  obtain ⟨connector, h⟩ := exists_outerCircle_meridian_product hB c r hr hsmall x hx hR hL
    R hposR hlarge hbase hend
  refine ⟨fun i => (connector i).cast hbase.symm rfl, ?_⟩
  have hc := h.pathCast hbase.symm hbase.symm
  have hback : ((outerCircleLoop B R hposR hlarge).cast hbase hbase).cast hbase.symm hbase.symm =
      outerCircleLoop B R hposR hlarge := by ext t; rfl
  rw [hback, basedLoopProduct_cast] at hc
  simpa only [finiteLoopExtension_cast, transportedLoop_cast_source] using hc


end PermutohedronCover
