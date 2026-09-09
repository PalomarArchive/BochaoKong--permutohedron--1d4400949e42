import PermutohedronCover.RootCover
import Mathlib.Analysis.Normed.Module.Connected

namespace PermutohedronCover
noncomputable section
open scoped Topology

/-- The plane with the paper's finite signed branch set removed is path connected. -/
theorem regularParameter_isPathConnected {n : ℕ} (a : Point n) (hn : 1 ≤ n) :
    IsPathConnected (criticalValueSet a)ᶜ := by
  apply Set.Countable.isPathConnected_compl_of_one_lt_rank
  · rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  · exact (criticalValueSet_finite a hn).countable

/-- The actual regular parameter subtype inherits path connectedness. -/
theorem regularParameter_pathConnectedSpace {n : ℕ} (a : Point n) (hn : 1 ≤ n) :
    PathConnectedSpace (RegularParameter a) :=
  isPathConnected_iff_pathConnectedSpace.mp (regularParameter_isPathConnected a hn)

/-- A path connects any two admissible basepoints. -/
theorem regularParameter_nonempty_path {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (x y : RegularParameter a) : Nonempty (Path x y) := by
  letI := regularParameter_pathConnectedSpace a hn
  exact ⟨PathConnectedSpace.somePath x y⟩

/-- Full root monodromy transports along any path. The permutations here are the
 endpoints of the actual covering lifts, as defined in `RootCover`. -/
theorem rootMonodromy_surjective_transport {n : ℕ} (a : Point n)
    {x y : RegularParameter a} (γ : Path.Homotopic.Quotient x y)
    (hx : Function.Surjective (rootMonodromy a x)) :
    Function.Surjective (rootMonodromy a y) := by
  let e := rootTransport a γ
  intro σ
  obtain ⟨α, hα⟩ := hx ((e.trans σ).trans e.symm)
  refine ⟨(γ.symm.trans α).trans γ, ?_⟩
  have ht : rootTransport a α = (e.trans σ).trans e.symm := by
    apply Equiv.ext
    intro r
    simpa only [rootMonodromy_apply] using Equiv.congr_fun hα r
  apply Equiv.ext
  intro z
  rw [rootMonodromy_apply, rootTransport_trans, rootTransport_trans, rootTransport_symm, ht]
  simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply]

/-- Surjectivity of the genuine root monodromy representation is independent
 of the regular basepoint. -/
theorem rootMonodromy_surjective_basepoint_iff {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (x y : RegularParameter a) :
    Function.Surjective (rootMonodromy a x) ↔ Function.Surjective (rootMonodromy a y) := by
  obtain ⟨γ⟩ := regularParameter_nonempty_path a hn x y
  exact ⟨rootMonodromy_surjective_transport a (.mk γ),
    rootMonodromy_surjective_transport a (.mk γ.symm)⟩

/-- In particular, a geometric monodromy computation at any convenient regular
 basepoint supplies full monodromy at the original permutation-vertex fiber. -/
theorem rootMonodromy_surjective_at_product {n : ℕ} {a : Point n}
    (hn : 1 ≤ n) (ha : Function.Injective a) (y : RegularParameter a)
    (hy : Function.Surjective (rootMonodromy a y)) :
    Function.Surjective (rootMonodromy a
      ⟨∏ i, (a i : ℂ), product_not_mem_criticalValueSet ha⟩) :=
  (rootMonodromy_surjective_basepoint_iff a hn y _).mp hy

end
end PermutohedronCover
