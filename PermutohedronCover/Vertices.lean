import PermutohedronCover.Basic

namespace PermutohedronCover
noncomputable section
open scoped BigOperators

@[simp] theorem mem_vertices {n : ℕ} {a x : Point n} :
    x ∈ vertices a ↔ x ∈ vertexSet a := by
  simp [vertices, vertexSet]

@[simp] theorem coe_vertices {n : ℕ} (a : Point n) :
    (vertices a : Set (Point n)) = vertexSet a := by
  ext x
  exact mem_vertices

@[simp] theorem permute_mem_vertexSet {n : ℕ} (a : Point n) (σ : Equiv.Perm (Fin n)) :
    permute a σ ∈ vertexSet a := ⟨σ, rfl⟩

@[simp] theorem self_mem_vertexSet {n : ℕ} (a : Point n) : a ∈ vertexSet a :=
  ⟨Equiv.refl _, rfl⟩

theorem permute_injective {n : ℕ} {a : Point n} (ha : Function.Injective a) :
    Function.Injective (permute a) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  exact ha (congrFun h i)

@[simp] theorem card_vertices {n : ℕ} {a : Point n} (ha : Function.Injective a) :
    (vertices a).card = n.factorial := by
  rw [vertices, Finset.card_image_of_injective _ (permute_injective ha)]
  simp [Fintype.card_perm]

theorem standardTuple_injective (n : ℕ) : Function.Injective (standardTuple n) := by
  intro i j h
  apply Fin.ext
  simpa [standardTuple] using h

@[simp] theorem card_standard_vertices (n : ℕ) :
    (vertices (standardTuple n)).card = n.factorial :=
  card_vertices (standardTuple_injective n)

@[simp] theorem sum_permute {n : ℕ} (a : Point n) (σ : Equiv.Perm (Fin n)) :
    ∑ i, permute a σ i = ∑ i, a i :=
  Equiv.sum_comp σ a

theorem vertexSet_subset_ambientHyperplane {n : ℕ} (a : Point n) :
    vertexSet a ⊆ ambientHyperplane a := by
  rintro x ⟨σ, rfl⟩
  exact sum_permute a σ

end
end PermutohedronCover
