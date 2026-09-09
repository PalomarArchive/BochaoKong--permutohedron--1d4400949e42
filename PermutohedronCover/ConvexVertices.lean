import PermutohedronCover.Basic

/-! The permutation orbit consists exactly of the vertices of its convex hull. -/

namespace PermutohedronCover

noncomputable section

open scoped BigOperators

private theorem equal_norm_extremePoints_convexHull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    {S : Set E} {r : ℝ} (hS : ∀ x ∈ S, ‖x‖ = r) :
    (convexHull ℝ S).extremePoints ℝ = S := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  intro x hx
  have hball : convexHull ℝ S ⊆ Metric.closedBall 0 r :=
    convexHull_min (fun y hy => by simp [Metric.mem_closedBall, dist_zero_right, hS y hy])
      (convex_closedBall (0 : E) r)
  have hxball : x ∈ (Metric.closedBall (0 : E) r).extremePoints ℝ := by
    by_cases hr : r = 0
    · have hxzero : x = 0 := norm_eq_zero.mp (by simpa [hr] using hS x hx)
      simp [hr, hxzero]
    · apply StrictConvexSpace.sphere_subset_extremePoints_closedBall (0 : E) hr
      simpa [Metric.mem_sphere, dist_zero_right] using hS x hx
  exact inter_extremePoints_subset_extremePoints_of_subset hball
    ⟨subset_convexHull ℝ S hx, hxball⟩

/-- Every tuple obtained by permuting the coordinates of `a` is an extreme point,
and there are no other extreme points. Distinct coordinates are not needed for this bridge. -/
theorem extremePoints_convexHull_vertexSet {n : ℕ} (a : Point n) :
    (convexHull ℝ (vertexSet a)).extremePoints ℝ = vertexSet a := by
  let e : Point n ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv
  have hnorm : ∀ x ∈ e '' vertexSet a, ‖x‖ = ‖e a‖ := by
    rintro x ⟨y, ⟨σ, rfl⟩, rfl⟩
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.real_norm_sq_eq]
    change (∑ i : Fin n, (a (σ i)) ^ 2) = ∑ i : Fin n, (a i) ^ 2
    exact Equiv.sum_comp σ (fun i => (a i) ^ 2)
  have heq := equal_norm_extremePoints_convexHull hnorm
  have himage : e '' convexHull ℝ (vertexSet a) = convexHull ℝ (e '' vertexSet a) :=
    e.toLinearMap.image_convexHull (vertexSet a)
  rw [← himage, ← image_extremePoints e] at heq
  exact Set.image_injective.mpr e.injective heq

end

end PermutohedronCover
