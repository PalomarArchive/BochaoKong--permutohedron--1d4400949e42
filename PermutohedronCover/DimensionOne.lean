import PermutohedronCover.CoveringNumbers

namespace PermutohedronCover
noncomputable section
open Classical

theorem vertexSet_dimension_one (a : Point 1) : vertexSet a = {a} := by
  ext x
  constructor
  · rintro ⟨σ, rfl⟩
    apply Set.mem_singleton_iff.mpr
    ext i
    exact congrArg a (Subsingleton.elim _ _)
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact self_mem_vertexSet a

theorem singleton_vertex_not_mem_admissible (a : Point 1) (H : AffineHyperplane 1)
    (hH : IsAdmissible a H) : a ∉ H.carrier := by
  intro haH
  apply hH
  apply hyperplane_eq_ambient_of_vertexSet_subset (by decide)
    (fun _ _ _ => Subsingleton.elim _ _) H
  rw [vertexSet_dimension_one]
  exact Set.singleton_subset_iff.mpr haH

/-- The source's n=1 intersection case is vacuous: every admissible point
hyperplane misses the single vertex. -/
theorem dimension_one_intersectionCount_eq_zero (a : Point 1) (H : AffineHyperplane 1)
    (hH : IsAdmissible a H) : intersectionCount a H = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hxV, hxH⟩ := Finset.mem_filter.mp hx
  have hx' : x = a := by simpa [vertexSet_dimension_one] using mem_vertices.mp hxV
  subst x
  exact singleton_vertex_not_mem_admissible a H hH hxH

/-- There is no admissible finite cover of the lone vertex in dimension one. -/
theorem dimension_one_vertex_cover_impossible {m : ℕ} (a : Point 1)
    (H : Fin m → AffineHyperplane 1) : ¬ IsVertexCover a H := by
  intro h
  obtain ⟨j, hj⟩ := h.2 a (self_mem_vertexSet a)
  exact singleton_vertex_not_mem_admissible a (H j) (h.1 j) hj

end
end PermutohedronCover
