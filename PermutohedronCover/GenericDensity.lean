import Mathlib

/-!
# Euclidean density of polynomial nonvanishing loci

A nonzero multivariate polynomial over an integral domain cannot vanish on an
entire product of infinite coordinate sets. Over the real numbers, applying
this observation to every small open box gives Euclidean density.
-/

namespace PermutohedronCover
noncomputable section

/-- Every product of infinite coordinate sets contains a point at which a
nonzero polynomial does not vanish. The index type need not be finite. -/
theorem mvPolynomial_exists_eval_ne_zero_mem_pi
    {σ R : Type*} [CommRing R] [IsDomain R] {p : MvPolynomial σ R} (hp : p ≠ 0)
    (s : σ → Set R) (hs : ∀ i, (s i).Infinite) :
    ∃ a ∈ Set.pi Set.univ s, MvPolynomial.eval a p ≠ 0 := by
  classical
  by_contra h
  push Not at h
  apply hp
  apply MvPolynomial.funext_set s hs
  intro a ha
  simpa using h a ha

/-- Polynomial nonvanishing is an open condition in the product topology. -/
theorem isOpen_mvPolynomial_nonvanishing {σ : Type*} (p : MvPolynomial σ ℝ) :
    IsOpen {a : σ → ℝ | MvPolynomial.eval a p ≠ 0} :=
  isOpen_ne_fun p.continuous_eval continuous_const

/-- The nonvanishing locus of a nonzero real polynomial in finitely many
coordinates is dense in the ordinary Euclidean topology. -/
theorem dense_mvPolynomial_nonvanishing {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p ≠ 0) : Dense {a : Fin n → ℝ | MvPolynomial.eval a p ≠ 0} := by
  rw [Metric.dense_iff]
  intro a ε hε
  obtain ⟨b, hb, hpb⟩ := mvPolynomial_exists_eval_ne_zero_mem_pi hp
    (fun i => Set.Ioo (a i - ε) (a i + ε))
    (fun i => Set.Ioo_infinite (by linarith))
  refine ⟨b, ?_, hpb⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  rw [Real.dist_eq, abs_lt]
  have hi := hb i (Set.mem_univ i)
  constructor <;> linarith [hi.1, hi.2]

/-- Equivalently, the real zero locus of a nonzero polynomial contains no open set. -/
theorem mvPolynomial_zero_locus_interior_empty {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p ≠ 0) : interior {a : Fin n → ℝ | MvPolynomial.eval a p = 0} = ∅ := by
  apply interior_eq_empty_iff_dense_compl.mpr
  exact dense_mvPolynomial_nonvanishing hp

end
end PermutohedronCover
