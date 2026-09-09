import PermutohedronCover.AnalyticNorm
import PermutohedronCover.IntersectionBound

namespace PermutohedronCover
noncomputable section

/-- The complete norm argument, with only the actual full root-monodromy
property left to be supplied by the local and infinity computations. -/
theorem hyperplane_vertex_bound_of_full_rootMonodromy {n : ℕ} (hn : 1 ≤ n)
    (a : Point n) (ha : Function.Injective a) (H : AffineHyperplane n)
    (hH : IsAdmissible a H)
    (hmono : Function.Surjective (rootMonodromy a (originalRootParameter a ha))) :
    intersectionCount a H ≤ (n - 1).factorial := by
  cases n with
  | zero => omega
  | succ k =>
    exact intersectionCount_le_of_nonzero_norm ha H
      (hyperplaneNorm_ne_zero_of_full_rootMonodromy ha H hH hmono)

end
end PermutohedronCover
