import PermutohedronCover.Hyperplanes

namespace PermutohedronCover
noncomputable section
open scoped BigOperators
open Classical

/-- The finite union bound for genuine vertex covers. -/
theorem card_vertices_le_sum_intersectionCount {n m : ℕ} {a : Point n}
    {H : Fin m → AffineHyperplane n} (hcover : IsVertexCover a H) :
    (vertices a).card ≤ ∑ j, intersectionCount a (H j) := by
  let pieces : Fin m → Finset (Point n) := fun j =>
    (vertices a).filter (· ∈ (H j).carrier)
  have hsub : vertices a ⊆ Finset.univ.biUnion pieces := by
    intro x hx
    obtain ⟨j, hj⟩ := hcover.2 x (mem_vertices.mp hx)
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, hj⟩⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)

/-- The counting implication used after the geometric bound is established. -/
theorem cover_lower_bound_of_intersection_bound {n m : ℕ} (hn : 0 < n)
    {a : Point n} (ha : Function.Injective a) {H : Fin m → AffineHyperplane n}
    (hcover : IsVertexCover a H)
    (hbound : ∀ j, intersectionCount a (H j) ≤ (n - 1).factorial) : n ≤ m := by
  have h := card_vertices_le_sum_intersectionCount hcover
  rw [card_vertices ha] at h
  have hsum : (∑ j, intersectionCount a (H j)) ≤ m * (n - 1).factorial := by
    calc
      _ ≤ ∑ _j : Fin m, (n - 1).factorial := Finset.sum_le_sum (fun j _ => hbound j)
      _ = _ := by simp
  have hf : n.factorial = n * (n - 1).factorial := by
    have hn' : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn', Nat.factorial_succ]
    rw [← hn']
  rw [hf] at h
  exact Nat.le_of_mul_le_mul_right (h.trans hsum) (Nat.factorial_pos _)

/-- A coordinate equation is a genuine affine hyperplane. -/
def coordinateHyperplane {n : ℕ} (i : Fin n) (c : ℝ) : AffineHyperplane n where
  normal := Pi.single i 1
  constant := c
  normal_ne_zero := by
    intro h
    have hi := congrFun h i
    simpa using hi

@[simp] theorem mem_coordinateHyperplane {n : ℕ} (i : Fin n) (c : ℝ) (x : Point n) :
    x ∈ (coordinateHyperplane i c).carrier ↔ x i = c := by
  simp [coordinateHyperplane, AffineHyperplane.carrier, hyperplaneCarrier,
    Pi.single_apply, ite_mul]

theorem coordinateHyperplane_admissible {n : ℕ} (hn : 2 ≤ n)
    {a : Point n} (ha : Function.Injective a) (i : Fin n) (c : ℝ) :
    IsAdmissible a (coordinateHyperplane i c) := by
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j, hji⟩ := exists_ne i
  intro h
  have hc := normal_constant_of_vertexSet_subset ha
    (show vertexSet a ⊆ (coordinateHyperplane i c).carrier by
      rw [h]
      exact vertexSet_subset_ambientHyperplane a) i j
  simpa [coordinateHyperplane, Pi.single_apply, hji] using hc

/-- The n coordinate hyperplanes give the elementary upper bound for every tuple. -/
theorem coordinate_vertex_cover {n : ℕ} (hn : 2 ≤ n)
    {a : Point n} (ha : Function.Injective a) (i : Fin n) :
    IsVertexCover a (fun j => coordinateHyperplane i (a j)) := by
  refine ⟨fun j => coordinateHyperplane_admissible hn ha i (a j), ?_⟩
  rintro x ⟨σ, rfl⟩
  exact ⟨σ i, (mem_coordinateHyperplane i (a (σ i)) _).mpr rfl⟩

theorem coordinate_vertex_cover_exists {n : ℕ} (hn : 2 ≤ n)
    (a : Point n) (ha : Function.Injective a) :
    ∃ H : Fin n → AffineHyperplane n, IsVertexCover a H := by
  exact ⟨fun j => coordinateHyperplane ⟨0, by omega⟩ (a j),
    coordinate_vertex_cover hn ha _⟩

/-- The two-coordinate equations used for the even construction. -/
def pairHyperplane {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℝ) : AffineHyperplane n where
  normal := Pi.single i 1 + Pi.single j 1
  constant := c
  normal_ne_zero := by
    intro h
    have hi := congrFun h i
    simp [Pi.single_apply, hij] at hi

@[simp] theorem mem_pairHyperplane {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℝ)
    (x : Point n) : x ∈ (pairHyperplane i j hij c).carrier ↔ x i + x j = c := by
  simp [pairHyperplane, AffineHyperplane.carrier, hyperplaneCarrier,
    Pi.single_apply, add_mul, ite_mul, Finset.sum_add_distrib]

theorem pairHyperplane_admissible {n : ℕ} {a : Point n} (ha : Function.Injective a)
    (i j k : Fin n) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (c : ℝ) :
    IsAdmissible a (pairHyperplane i j hij c) := by
  intro h
  have hc := normal_constant_of_vertexSet_subset ha
    (show vertexSet a ⊆ (pairHyperplane i j hij c).carrier by
      rw [h]
      exact vertexSet_subset_ambientHyperplane a) i k
  simp [pairHyperplane, Pi.single_apply, hij, hki, hkj] at hc

theorem standardTuple_add_rev {n : ℕ} (i : Fin n) :
    standardTuple n i + standardTuple n i.rev = (n : ℝ) + 1 := by
  have h : i.val + i.rev.val + 1 = n := by rw [Fin.val_rev]; omega
  have hc : (i.val : ℝ) + (i.rev.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h
  simp only [standardTuple]
  linarith

theorem rev_ne_self_of_even {n : ℕ} (heven : Even n) (i : Fin n) : i.rev ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_rev] at hv
  obtain ⟨k, hk⟩ := heven
  omega

theorem exists_third_coordinate {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  by_contra! h
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ {i, j} := by
    intro k _
    by_cases hki : k = i
    · simp [hki]
    · simp [h k hki]
  have hcard := Finset.card_le_card hsub
  have hp : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- The source's even construction, indexed by the coordinates other than zero. -/
theorem even_standard_vertex_cover_succ {n : ℕ} (hn : 3 ≤ n + 1) (heven : Even (n + 1)) :
    IsVertexCover (standardTuple (n + 1))
      (fun j : Fin n => pairHyperplane 0 j.succ (Fin.succ_ne_zero j).symm (n + 2)) := by
  refine ⟨?_, ?_⟩
  · intro j
    obtain ⟨k, hk0, hkj⟩ := exists_third_coordinate hn (0 : Fin (n + 1)) j.succ
    exact pairHyperplane_admissible (standardTuple_injective _) _ _ k
      (Fin.succ_ne_zero j).symm hk0 hkj _
  · rintro x ⟨σ, rfl⟩
    let k : Fin (n + 1) := σ.symm (σ 0).rev
    have hk : k ≠ 0 := by
      intro h
      have heq := congrArg σ h
      simp only [k, Equiv.apply_symm_apply] at heq
      exact rev_ne_self_of_even heven (σ 0) heq
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hk
    have hj' : j.succ = k := by simpa using hj
    refine ⟨j, (mem_pairHyperplane _ _ _ _ _).mpr ?_⟩
    change standardTuple (n + 1) (σ 0) + standardTuple (n + 1) (σ j.succ) = _
    rw [hj']
    simp only [k, Equiv.apply_symm_apply]
    convert standardTuple_add_rev (σ 0) using 1 <;> push_cast <;> ring

theorem even_standard_vertex_cover_exists {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    ∃ H : Fin (n - 1) → AffineHyperplane n, IsVertexCover (standardTuple n) H := by
  cases n with
  | zero => omega
  | succ n =>
    exact ⟨fun j => pairHyperplane 0 j.succ (Fin.succ_ne_zero j).symm (n + 2),
      even_standard_vertex_cover_succ (by omega) heven⟩

end
end PermutohedronCover
