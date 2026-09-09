import PermutohedronCover.RootCover
import PermutohedronCover.SymmetricMonodromy
import PermutohedronCover.EuclideanLocalMonodromy
import PermutohedronCover.RealCriticalPoints
import PermutohedronCover.FiniteMeridianSystem
import PermutohedronCover.InfinityMonodromy
import PermutohedronCover.MonodromyBasepoint

namespace PermutohedronCover
noncomputable section
open Classical

/-- Real generating tuples have only real signed branch values. -/
theorem critical_values_im_eq_zero {n : ℕ} {a : Point n}
    (hn : 1 ≤ n) (ha : Function.Injective a) :
    ∀ v ∈ criticalValueSet a, v.im = 0 := by
  rintro v ⟨p, hp, hv⟩
  obtain ⟨x, rfl, _⟩ := critical_point_is_real ha hn hp
  have hreal : ((familyPolynomial a).eval (x : ℂ)).im = 0 := by
    simp only [familyPolynomial, Polynomial.eval_sub, Polynomial.eval_C,
      generatingPolynomial_eval, zero_sub]
    simp only [← Complex.ofReal_sub, ← Complex.ofReal_neg, ← Complex.ofReal_prod,
      Complex.ofReal_im]
  have hi : ((-1 : ℂ) ^ n).im = 0 := by norm_cast
  have hsign : ((-1 : ℂ) ^ n).re ≠ 0 := by
    intro h
    apply (pow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0))
    exact Complex.ext h hi
  have him := congrArg Complex.im hv
  simp only [Complex.add_im, Complex.mul_im, Complex.zero_im, hreal] at him
  rw [hi, zero_mul, add_zero, zero_add] at him
  exact (mul_eq_zero.mp him).resolve_left hsign

/-- Every branch value under the critical-separation criterion has literal
small Euclidean meridians acting as transpositions on the entire root fiber. -/
theorem critical_value_small_meridian_isSwap {n : ℕ} (a : Point n)
    (hn : 1 ≤ n) (hB : HasDistinctCriticalValues a)
    (v : ℂ) (hv : v ∈ criticalValueSet a) :
    ∃ R : ℝ, 0 < R ∧ ∀ (z : ℂ) (hz : z ≠ 0), ‖z‖ < R →
      ∃ hsmall : ∀ b ∈ criticalValueSet a, b ≠ v → ‖z‖ < dist b v,
        (rootMonodromy a
          ⟨v + z, by simpa using circleLoop_avoids v hz hsmall 0⟩
          (.mk (smallMeridianLoop (criticalValueSet a) v z hz hsmall))).IsSwap := by
  obtain ⟨p, hpcrit, hpv⟩ := hv
  apply exists_euclidean_meridian_root_monodromy_isSwap a hn p v
    (by simpa [fiberPolynomial] using hpv) hpcrit
    (critical_point_simple_of_distinct_criticalValues a hn hB hpcrit)
  intro q hq hqp hqcrit
  apply hqp
  exact critical_point_unique_of_distinct_criticalValues a hn hB hqcrit hpcrit
    (by simpa [fiberPolynomial] using hq) hpv

/-- The finite-group step applied to the actual path-lifting representation.
The list product here is the FundamentalGroup group operation, whose convention
is fixed by Mathlib. Geometric construction of the loops is a separate obligation. -/
theorem rootMonodromy_surjective_of_meridian_product {n : ℕ} (a : Point n)
    (y : RegularParameter a) (loops : List (FundamentalGroup (RegularParameter a) y))
    (hswap : ∀ γ ∈ loops, (rootMonodromy a y γ).IsSwap)
    (hcycle : (rootMonodromy a y loops.prod).IsCycle)
    (hfixed : ∀ r, rootMonodromy a y loops.prod r ≠ r) :
    Function.Surjective (rootMonodromy a y) := by
  letI := regularPolynomialRoot_finite a y.1 y.2
  let S : Set (Equiv.Perm (RootFiber a y)) :=
    {τ | ∃ γ ∈ loops, rootMonodromy a y γ = τ}
  have hS : ∀ τ ∈ S, τ.IsSwap := by
    rintro τ ⟨γ, hγ, rfl⟩
    exact hswap γ hγ
  have hprod : rootMonodromy a y loops.prod ∈ Subgroup.closure S := by
    rw [map_list_prod]
    apply (Subgroup.closure S).list_prod_mem
    intro τ hτ
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hτ
    exact Subgroup.subset_closure ⟨γ, hγ, rfl⟩
  have htop := transpositions_generate_symmetric_of_cycle_without_fixed_points
    S hS hprod hcycle hfixed
  have hle : Subgroup.closure S ≤ (rootMonodromy a y).range := by
    apply (Subgroup.closure_le ((rootMonodromy a y).range)).mpr
    rintro τ ⟨γ, _, rfl⟩
    exact ⟨γ, rfl⟩
  intro τ
  exact hle (by rw [htop]; trivial)

/-- Full genuine root monodromy yields transitivity on the full ordered fiber. -/
theorem orderedRootMonodromy_transitive_of_root_surjective {n : ℕ} (a : Point n)
    (y : RegularParameter a) (h : Function.Surjective (rootMonodromy a y))
    (e f : OrderedPolynomialRoots n (fiberPolynomial a y.1)) :
    ∃ γ : FundamentalGroup (RegularParameter a) y, orderedRootMonodromy a y γ e = f := by
  obtain ⟨τ, hτ⟩ := orderedRootAction_transitive e f
  obtain ⟨γ, rfl⟩ := h τ
  exact ⟨γ, hτ⟩

/-- Distinct signed critical values force the full symmetric group as the actual
root-monodromy image. The meridians and their compatible connectors are constructed
in the punctured plane, with product equal to a positive once-traversed large circle. -/
theorem rootMonodromy_surjective_of_distinct_values {n : ℕ} (hn : 2 ≤ n)
    (a : Point n) (ha : Function.Injective a) (hB : HasDistinctCriticalValues a)
    (y : RegularParameter a) : Function.Surjective (rootMonodromy a y) := by
  have hn1 : 1 ≤ n := by omega
  have hnonempty : (criticalValueSet a).Nonempty := by
    obtain ⟨B, hBset, hcard⟩ := hB
    have hp : 0 < B.card := by omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hp
    exact ⟨v, hBset ▸ hv⟩
  have hlocal := fun b : criticalValueSet a =>
    critical_value_small_meridian_isSwap a hn1 hB b.1 b.2
  choose ε hε hsmallSwap using hlocal
  obtain ⟨Rmin, _, _, hinfinity⟩ := large_circle_root_monodromy_is_nCycle a hn
  obtain ⟨R, hR, hRmin, hlarge, L, hprod, hmeridians⟩ :=
    exists_finite_meridian_system (criticalValueSet a) (criticalValueSet_finite a hn1)
      (critical_values_im_eq_zero hn1 ha) hnonempty ε hε Rmin
  let x : RegularParameter a := outerCircleRight (criticalValueSet a) R hR hlarge
  have hxnorm : ‖x.1‖ = R := by
    simp [x, Complex.norm_real, abs_of_pos hR]
  obtain ⟨havoid, hcycle, _, hfixed, _⟩ := hinfinity x (by rwa [hxnorm])
  have houter : regularCircleLoop a x havoid =
      outerCircleLoop (criticalValueSet a) R hR hlarge := by
    ext t
    change circleLoop 0 (0 + (R : ℂ)) t = circleLoop 0 (R : ℂ) t
    simp [circleLoop]
  rw [houter] at hcycle hfixed
  have hfull : Function.Surjective (rootMonodromy a x) := by
    apply rootMonodromy_surjective_of_meridian_product a x L
    · intro γ hγ
      obtain ⟨b, r, hr, hrε, hsmall, δ, rfl⟩ := hmeridians γ hγ
      obtain ⟨hsmall', hswap⟩ := hsmallSwap b (r : ℂ) (by exact_mod_cast hr.ne')
        (by simpa [Complex.norm_real, abs_of_pos hr] using hrε)
      exact rootMonodromy_transported_isSwap a δ _ hswap
    · simpa only [hprod] using hcycle
    · simpa only [hprod] using hfixed
  exact (rootMonodromy_surjective_basepoint_iff a hn1 x y).mp hfull

end
end PermutohedronCover
