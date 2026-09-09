import PermutohedronCover.Main
import PermutohedronCover.GenericCriticalValues
import PermutohedronCover.FourElement
import PermutohedronCover.ConvexVertices
import PermutohedronCover.DimensionOne

/-! The generic and four-generator consequences. The imported modules also
supply the exact convex-vertex, affine-span, hyperplane, and dimension-one bridges. -/
namespace PermutohedronCover
noncomputable section

/-- The source's generic-A consequence, with a nonzero polynomial exceptional set
and both Euclidean and Zariski openness and density. -/
theorem generic_vertex_cover_lower_bound {n : ℕ} (hn : 2 ≤ n) :
    ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧
      {a : Point n | MvPolynomial.eval a p ≠ 0}.Nonempty ∧
      IsOpen {a : Point n | MvPolynomial.eval a p ≠ 0} ∧
      Dense {a : Point n | MvPolynomial.eval a p ≠ 0} ∧
      @IsOpen (Point n) (tupleZariskiTopology n) {a | MvPolynomial.eval a p ≠ 0} ∧
      @Dense (Point n) (tupleZariskiTopology n) {a | MvPolynomial.eval a p ≠ 0} ∧
      ∀ a : Point n, MvPolynomial.eval a p ≠ 0 → Function.Injective a ∧
        ∀ {m : ℕ} (H : Fin m → AffineHyperplane n), IsVertexCover a H → n ≤ m := by
  refine ⟨genericCriticalValuesPolynomial n, genericCriticalValuesPolynomial_ne_zero hn,
    genericCriticalValuesLocus_nonempty hn, genericCriticalValuesLocus_isOpen n,
    genericCriticalValuesLocus_dense hn, genericCriticalValuesLocus_isZariskiOpen n,
    genericCriticalValuesLocus_zariskiDense hn, ?_⟩
  intro a ha
  have hinj : Function.Injective a := genericCriticalValuesLocus_injective ha
  refine ⟨hinj, ?_⟩
  intro m H hcover
  exact distinct_critical_values_cover_lower_bound hn a hinj
    (genericCriticalValuesLocus_hasDistinctCriticalValues (by omega) ha) H hcover

/-- Three admissible hyperplanes can cover four-generator permutation vertices
only when the outer and inner generating pairs have the same sum. -/
theorem four_element_three_cover_pair_sums (a : Point 4) (ha : StrictMono a)
    (H : Fin 3 → AffineHyperplane 4) (hcover : IsVertexCover a H) :
    a 0 + a 3 = a 1 + a 2 := by
  apply four_pair_sums_of_not_distinct_criticalValues ha
  intro hcrit
  have h := distinct_critical_values_cover_lower_bound (by decide) a ha.injective hcrit H hcover
  omega

end
end PermutohedronCover
