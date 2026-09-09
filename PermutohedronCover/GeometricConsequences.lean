import PermutohedronCover.CurveConnectedness
import PermutohedronCover.FullMonodromy

/-! Geometric consequences of the paper's actual distinct-critical-values hypothesis.
The basepoint is the unramified original product parameter, and monodromy is
proved from the analytic and topological construction in `FullMonodromy`. -/
namespace PermutohedronCover
noncomputable section

/-- Under the paper's criterion, the exact unramified ordered-root space is path connected. -/
theorem orderedRootSpace_pathConnected_of_distinct_values {n : ℕ} (hn : 2 ≤ n)
    (a : Point n) (ha : Function.Injective a) (hB : HasDistinctCriticalValues a) :
    PathConnectedSpace (OrderedRootSpace a) :=
  orderedRootSpace_pathConnected_of_rootMonodromy_surjective a (by omega)
    (originalRootParameter a ha)
    (rootMonodromy_surjective_of_distinct_values hn a ha hB (originalRootParameter a ha))

/-- The same assertion as an ordinary subset of complex affine space. -/
theorem symmetricCurveUnramified_isPathConnected_of_distinct_values {n : ℕ} (hn : 2 ≤ n)
    (a : Point n) (ha : Function.Injective a) (hB : HasDistinctCriticalValues a) :
    IsPathConnected (symmetricCurveUnramified a) :=
  symmetricCurveUnramified_isPathConnected_of_rootMonodromy_surjective a (by omega)
    (originalRootParameter a ha)
    (rootMonodromy_surjective_of_distinct_values hn a ha hB (originalRootParameter a ha))

/-- The actual vanishing ideal of the entire symmetric curve is prime. -/
theorem symmetricCurve_vanishingIdeal_prime_of_distinct_values {n : ℕ} (hn : 2 ≤ n)
    (a : Point n) (ha : Function.Injective a) (hB : HasDistinctCriticalValues a) :
    (MvPolynomial.vanishingIdeal ℂ (symmetricCurve a)).IsPrime :=
  symmetricCurve_vanishingIdeal_prime_of_rootMonodromy_surjective a (by omega)
    (originalRootParameter a ha)
    (rootMonodromy_surjective_of_distinct_values hn a ha hB (originalRootParameter a ha))

/-- The radical of the source's explicit symmetric-equation ideal is prime. -/
theorem symmetricCurveIdeal_radical_prime_of_distinct_values {n : ℕ} (hn : 2 ≤ n)
    (a : Point n) (ha : Function.Injective a) (hB : HasDistinctCriticalValues a) :
    (symmetricCurveIdeal a).radical.IsPrime :=
  symmetricCurveIdeal_radical_prime_of_rootMonodromy_surjective a (by omega)
    (originalRootParameter a ha)
    (rootMonodromy_surjective_of_distinct_values hn a ha hB (originalRootParameter a ha))

/-- The algebraic curve cut out by the first `n - 1` symmetric equations is irreducible. -/
theorem symmetricCurveIdeal_irreducible_zeroLocus_of_distinct_values {n : ℕ} (hn : 2 ≤ n)
    (a : Point n) (ha : Function.Injective a) (hB : HasDistinctCriticalValues a) :
    IsIrreducible (PrimeSpectrum.zeroLocus (symmetricCurveIdeal a) :
      Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ))) :=
  symmetricCurveIdeal_irreducible_zeroLocus_of_rootMonodromy_surjective a (by omega)
    (originalRootParameter a ha)
    (rootMonodromy_surjective_of_distinct_values hn a ha hB (originalRootParameter a ha))

end
end PermutohedronCover
