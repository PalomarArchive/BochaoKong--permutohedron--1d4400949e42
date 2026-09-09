import PermutohedronCover.CoveringNumbers

/-! The facet restriction in Hegedüs–Károlyi, arXiv:2305.06202v3,
page 4 after Conjecture 6. The lower-dimensional cover bound is an explicit
input to the reduction theorem, rather than an assumed final even bound. -/
namespace PermutohedronCover
noncomputable section
open scoped BigOperators
open Classical

/-- Insert the maximum standard coordinate at the chosen facet position. -/
def facetInsert {n : ℕ} (j : Fin (n + 1)) (x : Point n) : Point (n + 1) :=
  j.insertNth ((n : ℝ) + 1) x

@[simp] theorem facetInsert_same {n : ℕ} (j : Fin (n + 1)) (x : Point n) :
    facetInsert j x j = (n : ℝ) + 1 := by simp [facetInsert]

@[simp] theorem facetInsert_succAbove {n : ℕ} (j : Fin (n + 1))
    (x : Point n) (i : Fin n) : facetInsert j x (j.succAbove i) = x i := by
  simp [facetInsert]

/-- Inserting the maximum coordinate sends every smaller permutation vertex
into the larger permutation orbit. -/
theorem facetInsert_mem_vertexSet {n : ℕ} (j : Fin (n + 1)) {x : Point n}
    (hx : x ∈ vertexSet (standardTuple n)) :
    facetInsert j x ∈ vertexSet (standardTuple (n + 1)) := by
  obtain ⟨σ, rfl⟩ := hx
  let τ := (finSuccEquiv' j).trans ((Equiv.optionCongr σ).trans finSuccEquivLast.symm)
  refine ⟨τ, ?_⟩
  ext k
  induction k using j.succAboveCases with
  | x => simp [permute, τ, standardTuple]
  | p i => simp [permute, τ, standardTuple]

/-- Every larger permutation vertex with the maximum at `j` comes from
exactly the smaller permutation orbit by coordinate insertion. -/
theorem exists_vertex_facetInsert_eq {n : ℕ} (j : Fin (n + 1))
    {x : Point (n + 1)} (hx : x ∈ vertexSet (standardTuple (n + 1)))
    (hj : x j = (n : ℝ) + 1) :
    ∃ z ∈ vertexSet (standardTuple n), facetInsert j z = x := by
  obtain ⟨σ, rfl⟩ := hx
  have hσj : σ j = Fin.last n := by
    apply standardTuple_injective (n + 1)
    simpa [permute, standardTuple] using hj
  let f : Fin n → Fin n := fun i => ⟨(σ (j.succAbove i)).val, by
    have hne : σ (j.succAbove i) ≠ Fin.last n := by
      rw [← hσj]
      exact σ.injective.ne (j.succAbove_ne i)
    have hlt := (σ (j.succAbove i)).isLt
    have hv : (σ (j.succAbove i)).val ≠ n := by
      intro h
      apply hne
      exact Fin.ext h
    omega⟩
  have hf : Function.Injective f := by
    intro i k h
    apply j.succAbove_right_injective
    apply σ.injective
    apply Fin.ext
    exact congrArg (fun a : Fin n => a.val) h
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective f
    ⟨hf, Finite.surjective_of_injective hf⟩
  refine ⟨permute (standardTuple n) τ, permute_mem_vertexSet _ _, ?_⟩
  ext k
  induction k using j.succAboveCases with
  | x => simpa using hj.symm
  | p i => simp [permute, standardTuple, τ, f]

/-- Exact facet identification; in particular, insertion does not replace a
whole facet by a smaller convenient subset. -/
theorem image_facetInsert_vertexSet {n : ℕ} (j : Fin (n + 1)) :
    facetInsert j '' vertexSet (standardTuple n) =
      {x ∈ vertexSet (standardTuple (n + 1)) | x j = (n : ℝ) + 1} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨facetInsert_mem_vertexSet j hz, facetInsert_same j z⟩
  · rintro ⟨hx, hj⟩
    exact exists_vertex_facetInsert_eq j hx hj

/-- Each standard permutation vertex belongs to exactly one maximum-coordinate
facet. Together with the previous identification, this is the facet partition. -/
theorem existsUnique_max_coordinate {n : ℕ} {x : Point (n + 1)}
    (hx : x ∈ vertexSet (standardTuple (n + 1))) :
    ∃! j : Fin (n + 1), x j = (n : ℝ) + 1 := by
  obtain ⟨σ, rfl⟩ := hx
  refine ⟨σ.symm (Fin.last n), ?_, ?_⟩
  · simp [permute, standardTuple]
  · intro j hj
    apply σ.injective
    rw [σ.apply_symm_apply]
    apply standardTuple_injective (n + 1)
    simpa [permute, standardTuple] using hj

/-- Restricting a hyperplane equation to a maximum-coordinate facet. -/
theorem facetInsert_mem_carrier_iff {n : ℕ} (j : Fin (n + 1))
    (H : AffineHyperplane (n + 1)) (x : Point n) :
    facetInsert j x ∈ H.carrier ↔
      x ∈ hyperplaneCarrier (fun i => H.normal (j.succAbove i))
        (H.constant - H.normal j * ((n : ℝ) + 1)) := by
  change (∑ k, H.normal k * facetInsert j x k = H.constant) ↔ _
  rw [Fin.sum_univ_succAbove _ j]
  simp only [facetInsert_same, facetInsert_succAbove, hyperplaneCarrier, Set.mem_setOf_eq]
  constructor <;> intro h <;> linarith

/-- Containment of a full facet forces all normal coefficients away from its
fixed coordinate to be equal. -/
theorem normal_constant_off_facet {n : ℕ} (j : Fin (n + 1))
    (H : AffineHyperplane (n + 1))
    (h : ∀ x ∈ vertexSet (standardTuple n), facetInsert j x ∈ H.carrier)
    {p q : Fin (n + 1)} (hp : p ≠ j) (hq : q ≠ j) :
    H.normal p = H.normal q := by
  obtain ⟨p', rfl⟩ := Fin.exists_succAbove_eq hp
  obtain ⟨q', rfl⟩ := Fin.exists_succAbove_eq hq
  exact normal_constant_of_vertexSet_subset (standardTuple_injective n)
    (fun x hx => (facetInsert_mem_carrier_iff j H x).mp (h x hx)) p' q'

/-- Two different maximum-coordinate facets cannot lie in one admissible
hyperplane. This supplies the required pigeonhole injectivity. -/
theorem facet_containment_unique {n : ℕ} (hn : 2 ≤ n)
    (H : AffineHyperplane (n + 1)) (hH : IsAdmissible (standardTuple (n + 1)) H)
    {j k : Fin (n + 1)}
    (hj : ∀ x ∈ vertexSet (standardTuple n), facetInsert j x ∈ H.carrier)
    (hk : ∀ x ∈ vertexSet (standardTuple n), facetInsert k x ∈ H.carrier) : j = k := by
  by_contra hjk
  obtain ⟨l, hlj, hlk⟩ := Fin.exists_ne_and_ne_of_two_lt j k (by omega)
  have hb : ∀ p, H.normal p = H.normal l := by
    intro p
    by_cases hp : p = j
    · subst p
      exact normal_constant_off_facet k H hk hjk hlk
    · exact normal_constant_off_facet j H hj hp hlj
  have hbase := hj (standardTuple n) (self_mem_vertexSet _)
  have hsum := vertexSet_subset_ambientHyperplane (standardTuple (n + 1))
    (facetInsert_mem_vertexSet j (self_mem_vertexSet (standardTuple n)))
  have hc : H.normal l * (∑ p, standardTuple (n + 1) p) = H.constant := by
    change ∑ p, H.normal p * facetInsert j (standardTuple n) p = H.constant at hbase
    simp_rw [hb] at hbase
    rw [← Finset.mul_sum] at hbase
    change ∑ p, facetInsert j (standardTuple n) p = _ at hsum
    rwa [hsum] at hbase
  apply hH
  apply hyperplane_eq_ambient_of_vertexSet_subset (by omega) (standardTuple_injective _) H
  intro x hx
  have hxsum := vertexSet_subset_ambientHyperplane (standardTuple (n + 1)) hx
  change ∑ p, H.normal p * x p = H.constant
  simp_rw [hb]
  rw [← Finset.mul_sum]
  change ∑ p, x p = _ at hxsum
  rw [hxsum, hc]

/-- A cover with fewer members than maximum-coordinate facets leaves some
facet contained in none of the covering hyperplanes. -/
theorem exists_facet_not_contained {n m : ℕ} (hn : 2 ≤ n) (hm : m < n + 1)
    (H : Fin m → AffineHyperplane (n + 1))
    (hH : ∀ i, IsAdmissible (standardTuple (n + 1)) (H i)) :
    ∃ j : Fin (n + 1), ∀ i, ¬ ∀ x ∈ vertexSet (standardTuple n),
      facetInsert j x ∈ (H i).carrier := by
  by_contra! h
  choose f hf using h
  have hfinj : Function.Injective f := by
    intro j k hfk
    exact facet_containment_unique hn (H (f j)) (hH (f j))
      (hf j) (by simpa [hfk] using hf k)
  have hcard := Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- Each proper facet restriction can be replaced by a genuine admissible
lower-dimensional hyperplane containing its vertices. Empty restrictions
are handled by an arbitrary admissible coordinate hyperplane. -/
theorem exists_admissible_facet_restriction {n : ℕ} (hn : 2 ≤ n)
    (j : Fin (n + 1)) (H : AffineHyperplane (n + 1))
    (hnot : ¬ ∀ x ∈ vertexSet (standardTuple n), facetInsert j x ∈ H.carrier) :
    ∃ K : AffineHyperplane n, IsAdmissible (standardTuple n) K ∧
      ∀ x ∈ vertexSet (standardTuple n), facetInsert j x ∈ H.carrier → x ∈ K.carrier := by
  let b : Point n := fun i => H.normal (j.succAbove i)
  let c := H.constant - H.normal j * ((n : ℝ) + 1)
  by_cases hb : b = 0
  · let i : Fin n := ⟨0, by omega⟩
    refine ⟨coordinateHyperplane i 0,
      coordinateHyperplane_admissible hn (standardTuple_injective n) i 0, ?_⟩
    intro x hx hxin
    have hc : c = 0 := by
      have hh := (facetInsert_mem_carrier_iff j H x).mp hxin
      change ∑ i, b i * x i = c at hh
      simpa [hb] using hh.symm
    exfalso
    apply hnot
    intro z hz
    apply (facetInsert_mem_carrier_iff j H z).mpr
    change ∑ i, b i * z i = c
    simp [hb, hc]
  · let K : AffineHyperplane n := ⟨b, c, hb⟩
    refine ⟨K, ?_, ?_⟩
    · intro hKeq
      apply hnot
      intro x hx
      apply (facetInsert_mem_carrier_iff j H x).mpr
      have hmem : x ∈ K.carrier := by
        rw [hKeq]
        exact vertexSet_subset_ambientHyperplane _ hx
      exact hmem
    · intro x hx hxin
      exact (facetInsert_mem_carrier_iff j H x).mp hxin

/-- The source's facet reduction: a small admissible cover in order `n+1`
induces an admissible cover with the same number of members in order `n`. -/
theorem vertex_cover_restrict_dimension {n m : ℕ} (hn : 2 ≤ n) (hm : m < n + 1)
    {H : Fin m → AffineHyperplane (n + 1)}
    (hcover : IsVertexCover (standardTuple (n + 1)) H) :
    ∃ K : Fin m → AffineHyperplane n, IsVertexCover (standardTuple n) K := by
  obtain ⟨j, hj⟩ := exists_facet_not_contained hn hm H hcover.1
  choose K hK hres using fun i => exists_admissible_facet_restriction hn j (H i) (hj i)
  refine ⟨K, hK, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := hcover.2 (facetInsert j x) (facetInsert_mem_vertexSet j hx)
  exact ⟨i, hres i x hx hi⟩

/-- Explicit reduction theorem used for the even part of Corollary 2.
Its hypothesis is the lower-dimensional cover theorem; no bound in the
larger dimension is assumed. -/
theorem cover_lower_bound_succ_of_lower_dimension {n : ℕ} (hn : 2 ≤ n)
    (hlower : ∀ {m : ℕ} {K : Fin m → AffineHyperplane n},
      IsVertexCover (standardTuple n) K → n ≤ m)
    {m : ℕ} {H : Fin m → AffineHyperplane (n + 1)}
    (hcover : IsVertexCover (standardTuple (n + 1)) H) : n ≤ m := by
  by_cases hm : m < n + 1
  · obtain ⟨K, hK⟩ := vertex_cover_restrict_dimension hn hm hcover
    exact hlower hK
  · omega

/-- Parity-specialized form of the source reduction. Once the odd-dimensional
cover theorem is supplied, the even lower bound follows with no additional
geometric assumptions. -/
theorem even_cover_lower_bound_of_odd_lower_bound
    (hoddBound : ∀ {d m : ℕ}, 3 ≤ d → Odd d →
      ∀ {K : Fin m → AffineHyperplane d}, IsVertexCover (standardTuple d) K → d ≤ m)
    {n m : ℕ} (hn : 4 ≤ n) (heven : Even n)
    {H : Fin m → AffineHyperplane n} (hcover : IsVertexCover (standardTuple n) H) :
    n - 1 ≤ m := by
  cases n with
  | zero => omega
  | succ d =>
    have hd : 2 ≤ d := by omega
    have hodd : Odd d := by
      obtain ⟨r, hr⟩ := heven
      refine ⟨r - 1, ?_⟩
      omega
    simpa only [Nat.succ_sub_one] using
      cover_lower_bound_succ_of_lower_dimension hd
        (fun hK => hoddBound (by omega) hodd hK) hcover

end
end PermutohedronCover
