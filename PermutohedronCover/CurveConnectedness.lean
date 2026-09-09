import PermutohedronCover.MonodromyBasepoint
import PermutohedronCover.OrderedCoverTopology
import PermutohedronCover.CurveGeometry

/-! Full genuine root monodromy connects the exact ordered-root space.
The algebraic irreducibility conclusions use the checked analytic-chart and
minimal-prime density bridge from `CurveGeometry`. -/
namespace PermutohedronCover
noncomputable section

/-- Every point of the symmetric-coordinate space is its own ordered root enumeration. -/
def orderedRootEnumeration {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (x : OrderedRootSpace a) :
    OrderedPolynomialRoots n (fiberPolynomial a (orderedRootProjection a x).val) :=
  orderedRootsEquivTuple.symm
    (symmetricRootFiberEquivTuple a hn (orderedRootProjection a x).val
      (orderedRootProjection a x).property
      ⟨x.val, x.property.1, rfl⟩)

@[simp] theorem orderedRootPoint_enumeration {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (x : OrderedRootSpace a) :
    orderedRootPoint a hn (orderedRootProjection a x) (orderedRootEnumeration a hn x) = x := by
  apply Subtype.ext
  rfl

/-- Surjectivity of the actual root representation connects every two orderings
in its base fiber by genuine lifted loops. -/
theorem orderedRootPoint_joined_of_rootMonodromy_surjective {n : ℕ}
    (a : Point n) (hn : 1 ≤ n) (y : RegularParameter a)
    (hmon : Function.Surjective (rootMonodromy a y))
    (e f : OrderedPolynomialRoots n (fiberPolynomial a y.val)) :
    Joined (orderedRootPoint a hn y e) (orderedRootPoint a hn y f) := by
  obtain ⟨τ, hτ⟩ := orderedRootAction_transitive e f
  obtain ⟨γ, hγ⟩ := hmon τ
  apply orderedRootPath_of_monodromy a hn y e f
  refine ⟨γ, ?_⟩
  change orderedRootAction (rootMonodromy a y γ) e = f
  rwa [hγ]

/-- Full root monodromy at one regular parameter makes the entire actual
ordered-root space path connected. A base path first transports the roots to
the target fiber, and a lifted loop then matches the target ordering. -/
theorem orderedRootSpace_pathConnected_of_rootMonodromy_surjective {n : ℕ}
    (a : Point n) (hn : 1 ≤ n) (y₀ : RegularParameter a)
    (hmon : Function.Surjective (rootMonodromy a y₀)) :
    PathConnectedSpace (OrderedRootSpace a) := by
  refine ⟨orderedRootSpace_nonempty_of_pos a hn, ?_⟩
  intro x z
  let yx := orderedRootProjection a x
  let yz := orderedRootProjection a z
  let ex := orderedRootEnumeration a hn x
  let ez := orderedRootEnumeration a hn z
  obtain ⟨γ⟩ := regularParameter_nonempty_path a hn yx yz
  have hzmon : Function.Surjective (rootMonodromy a yz) :=
    (rootMonodromy_surjective_basepoint_iff a hn y₀ yz).mp hmon
  have hjoin := orderedRootPoint_joined_of_rootMonodromy_surjective a hn yz hzmon
    (ex.trans (rootPathTransport a γ)) ez
  have hfirst : Joined (orderedRootPoint a hn yx ex)
      (orderedRootPoint a hn yz (ex.trans (rootPathTransport a γ))) :=
    ⟨orderedRootPathLift a hn γ ex⟩
  simpa only [yx, yz, ex, ez, orderedRootPoint_enumeration] using hfirst.trans hjoin

/-- The same connectedness assertion expressed as an ordinary subset of complex affine space. -/
theorem symmetricCurveUnramified_isPathConnected_of_rootMonodromy_surjective {n : ℕ}
    (a : Point n) (hn : 1 ≤ n) (y₀ : RegularParameter a)
    (hmon : Function.Surjective (rootMonodromy a y₀)) :
    IsPathConnected (symmetricCurveUnramified a) := by
  apply isPathConnected_iff_pathConnectedSpace.mpr
  exact orderedRootSpace_pathConnected_of_rootMonodromy_surjective a hn y₀ hmon

/-- Full genuine root monodromy forces the curve's actual vanishing ideal to be prime. -/
theorem symmetricCurve_vanishingIdeal_prime_of_rootMonodromy_surjective {n : ℕ}
    (a : Point n) (hn : 1 ≤ n) (y₀ : RegularParameter a)
    (hmon : Function.Surjective (rootMonodromy a y₀)) :
    (MvPolynomial.vanishingIdeal ℂ (symmetricCurve a)).IsPrime := by
  letI := orderedRootSpace_pathConnected_of_rootMonodromy_surjective a hn y₀ hmon
  exact symmetricCurve_vanishingIdeal_prime_of_preconnected a hn

/-- Equivalently, the radical of the source's explicitly generated ideal is prime. -/
theorem symmetricCurveIdeal_radical_prime_of_rootMonodromy_surjective {n : ℕ}
    (a : Point n) (hn : 1 ≤ n) (y₀ : RegularParameter a)
    (hmon : Function.Surjective (rootMonodromy a y₀)) :
    (symmetricCurveIdeal a).radical.IsPrime := by
  rw [← symmetricCurve_vanishingIdeal]
  exact symmetricCurve_vanishingIdeal_prime_of_rootMonodromy_surjective a hn y₀ hmon

/-- The source's algebraic curve is irreducible under full genuine root monodromy. -/
theorem symmetricCurveIdeal_irreducible_zeroLocus_of_rootMonodromy_surjective {n : ℕ}
    (a : Point n) (hn : 1 ≤ n) (y₀ : RegularParameter a)
    (hmon : Function.Surjective (rootMonodromy a y₀)) :
    IsIrreducible (PrimeSpectrum.zeroLocus (symmetricCurveIdeal a) :
      Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ))) := by
  letI := orderedRootSpace_pathConnected_of_rootMonodromy_surjective a hn y₀ hmon
  exact symmetricCurveIdeal_irreducible_zeroLocus_of_preconnected a hn

end
end PermutohedronCover
