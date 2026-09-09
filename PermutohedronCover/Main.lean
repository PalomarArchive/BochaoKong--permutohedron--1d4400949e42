import PermutohedronCover.HyperplaneBound
import PermutohedronCover.FullMonodromy
import PermutohedronCover.OddCriticalValues
import PermutohedronCover.CoveringNumbers
import PermutohedronCover.EvenReduction

/-! The paper's principal counting and covering theorems, assembled from the
analytic monodromy argument and the checked polynomial norm bound. -/
namespace PermutohedronCover
noncomputable section

/-- **Theorem 3.** Distinct signed critical values give the sharp hyperplane bound. -/
theorem distinct_critical_values_hyperplane_bound {n : ℕ} (hn : 2 ≤ n)
    (a : Point n) (ha : Function.Injective a) (hcrit : HasDistinctCriticalValues a)
    (H : AffineHyperplane n) (hH : IsAdmissible a H) :
    intersectionCount a H ≤ (n - 1).factorial := by
  apply hyperplane_vertex_bound_of_full_rootMonodromy (by omega) a ha H hH
  exact rootMonodromy_surjective_of_distinct_values hn a ha hcrit (originalRootParameter a ha)

/-- The vertex-cover conclusion of **Theorem 3**. -/
theorem distinct_critical_values_cover_lower_bound {n m : ℕ} (hn : 2 ≤ n)
    (a : Point n) (ha : Function.Injective a) (hcrit : HasDistinctCriticalValues a)
    (H : Fin m → AffineHyperplane n) (hcover : IsVertexCover a H) : n ≤ m := by
  apply cover_lower_bound_of_intersection_bound (by omega) ha hcover
  intro j
  exact distinct_critical_values_hyperplane_bound hn a ha hcrit (H j) (hcover.1 j)

/-- **Theorem 1.** The standard odd-dimensional permutation vertices meet every
admissible real affine hyperplane in at most `(n - 1)!` points. -/
theorem odd_hyperplane_vertex_bound {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (H : AffineHyperplane n) (hH : IsAdmissible (standardTuple n) H) :
    intersectionCount (standardTuple n) H ≤ (n - 1).factorial := by
  exact distinct_critical_values_hyperplane_bound (by omega) (standardTuple n)
    (standardTuple_injective n) (standardTuple_hasDistinctCriticalValues_of_odd hodd) H hH

/-- **Corollary 2, odd case.** Every admissible finite cover has at least `n` members. -/
theorem odd_vertex_cover_lower_bound {n m : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (H : Fin m → AffineHyperplane n) (hcover : IsVertexCover (standardTuple n) H) :
    n ≤ m := by
  exact distinct_critical_values_cover_lower_bound (by omega) (standardTuple n)
    (standardTuple_injective n) (standardTuple_hasDistinctCriticalValues_of_odd hodd) H hcover

/-- **Corollary 2, even case.** The checked facet restriction applies the odd
cover bound one dimension lower. -/
theorem even_vertex_cover_lower_bound {n m : ℕ} (hn : 4 ≤ n) (heven : Even n)
    (H : Fin m → AffineHyperplane n) (hcover : IsVertexCover (standardTuple n) H) :
    n - 1 ≤ m := by
  apply even_cover_lower_bound_of_odd_lower_bound ?_ hn heven hcover
  intro d m hd hodd K hK
  exact odd_vertex_cover_lower_bound hd hodd K hK

end
end PermutohedronCover
