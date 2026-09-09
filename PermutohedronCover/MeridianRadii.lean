import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith

namespace PermutohedronCover

/-- A finite family of positive real bounds admits one strictly smaller positive number. -/
theorem realMeridian_exists_pos_lt_finite {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) : ∃ r : ℝ, 0 < r ∧ ∀ i ∈ s, r < f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨r, hr, hrf⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hfa : 0 < f a := hf a (Finset.mem_insert_self a s)
      have hm : 0 < min (f a) r := lt_min hfa hr
      refine ⟨min (f a) r / 2, by linarith, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · have := min_le_left (f i) r
        linarith
      · have := min_le_right (f a) r
        have := hrf i hi
        linarith

/-- A radius can be chosen below an arbitrary positive threshold and every nonzero
distance from its center to a point of the finite branch set. The center need not lie in it. -/
theorem realMeridian_exists_radius_lt (B : Finset ℝ) (c ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ ∀ b ∈ B, b ≠ c → r < |b - c| := by
  classical
  obtain ⟨d, hd, hdist⟩ := realMeridian_exists_pos_lt_finite (B.erase c)
    (fun b => |b - c|) (by
      intro b hb
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hb).1))
  have hm : 0 < min ε d := lt_min hε hd
  refine ⟨min ε d / 2, by linarith, ?_, ?_⟩
  · have := min_le_left ε d
    linarith
  · intro b hb hbc
    have hbd := hdist b (Finset.mem_erase.mpr ⟨hbc, hb⟩)
    have := min_le_right ε d
    linarith

/-- Simultaneously enforce a local size threshold, two separator clearances, and isolation
from all other branch points. -/
theorem realMeridian_exists_radius_lt_margins (B : Finset ℝ) (c ε rightMargin leftMargin : ℝ)
    (hε : 0 < ε) (hRight : 0 < rightMargin) (hLeft : 0 < leftMargin) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ r < rightMargin ∧ r < leftMargin ∧
      ∀ b ∈ B, b ≠ c → r < |b - c| := by
  have hm : 0 < min ε (min rightMargin leftMargin) := lt_min hε (lt_min hRight hLeft)
  obtain ⟨r, hr, hbound, hdist⟩ :=
    realMeridian_exists_radius_lt B c (min ε (min rightMargin leftMargin)) hm
  exact ⟨r, hr, hbound.trans_le (min_le_left _ _),
    hbound.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
    hbound.trans_le ((min_le_right _ _).trans (min_le_right _ _)), hdist⟩

/-- A sufficiently small isolated circle fits strictly inside its separator cell. -/
theorem realMeridian_exists_radius_in_cell (B : Finset ℝ) (c ε lo hi : ℝ)
    (hε : 0 < ε) (hlo : lo < c) (hhi : c < hi) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ lo < c - r ∧ c + r < hi ∧
      ∀ b ∈ B, b ≠ c → r < |b - c| := by
  obtain ⟨r, hr, hrε, hright, hleft, hdist⟩ :=
    realMeridian_exists_radius_lt_margins B c ε (hi - c) (c - lo) hε
      (sub_pos.mpr hhi) (sub_pos.mpr hlo)
  exact ⟨r, hr, hrε, by linarith, by linarith, hdist⟩

/-- Choose all local radii together. Each radius respects its own arbitrary positive threshold. -/
theorem realMeridian_exists_radii_in_cells {ι : Type*} (B : Finset ℝ)
    (c ε lo hi : ι → ℝ) (hε : ∀ i, 0 < ε i)
    (hlo : ∀ i, lo i < c i) (hhi : ∀ i, c i < hi i) :
    ∃ r : ι → ℝ, ∀ i, 0 < r i ∧ r i < ε i ∧
      lo i < c i - r i ∧ c i + r i < hi i ∧
      ∀ b ∈ B, b ≠ c i → r i < |b - c i| := by
  choose r hr using fun i =>
    realMeridian_exists_radius_in_cell B (c i) (ε i) (lo i) (hi i) (hε i) (hlo i) (hhi i)
  exact ⟨r, hr⟩

end PermutohedronCover
