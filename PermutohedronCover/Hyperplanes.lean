import PermutohedronCover.Vertices

namespace PermutohedronCover
noncomputable section
open scoped BigOperators

/-- The change in a tuple caused by one transposition is a scalar multiple of a
coordinate difference. -/
theorem permute_swap_sub {n : ℕ} (a : Point n) (i j : Fin n) :
    permute a (Equiv.swap i j) - a =
      (a j - a i) • (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)) := by
  classical
  ext k
  by_cases hij : i = j
  · subst j
    simp [permute]
  · by_cases hki : k = i
    · subst k
      simp [permute, hij]
    · by_cases hkj : k = j
      · subst k
        simp [permute, Ne.symm hij]
      · simp [permute, Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]

/-- A linear functional constant on the permutation orbit has constant coefficients. -/
theorem normal_constant_of_vertexSet_subset {n : ℕ} {a b : Point n} {c : ℝ}
    (ha : Function.Injective a) (h : vertexSet a ⊆ hyperplaneCarrier b c) :
    ∀ i j, b i = b j := by
  classical
  intro i j
  by_cases hij : i = j
  · exact congrArg b hij
  have hid : ∑ k, b k * a k = c := h (self_mem_vertexSet a)
  have hsw : ∑ k, b k * permute a (Equiv.swap i j) k = c :=
    h (permute_mem_vertexSet a _)
  have hd : ∑ k, b k * (permute a (Equiv.swap i j) k - a k) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hsw, hid, sub_self]
  have hswap := permute_swap_sub a i j
  have hd' : (a j - a i) * (b i - b j) = 0 := by
    change (∑ k, b k * (permute a (Equiv.swap i j) - a) k) = 0 at hd
    rw [hswap] at hd
    simp [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, Pi.single_apply, mul_ite] at hd
    nlinarith [hd]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hd').resolve_left (sub_ne_zero.mpr (ha.ne (Ne.symm hij))))

/-- A genuine hyperplane containing all permutation vertices is exactly the
sum hyperplane. Parallel disjoint hyperplanes are not ruled out by this statement. -/
theorem hyperplane_eq_ambient_of_vertexSet_subset {n : ℕ} (hn : 0 < n)
    {a : Point n} (ha : Function.Injective a) (H : AffineHyperplane n)
    (h : vertexSet a ⊆ H.carrier) : H.carrier = ambientHyperplane a := by
  let i : Fin n := ⟨0, hn⟩
  have hb : ∀ j, H.normal j = H.normal i :=
    fun j => normal_constant_of_vertexSet_subset ha h j i
  have hbi : H.normal i ≠ 0 := by
    intro hi
    apply H.normal_ne_zero
    ext j
    exact (hb j).trans hi
  have hc : H.constant = H.normal i * ∑ j, a j := by
    have hh := h (self_mem_vertexSet a)
    change ∑ j, H.normal j * a j = H.constant at hh
    simpa [hb, ← Finset.mul_sum] using hh.symm
  ext x
  simp only [AffineHyperplane.carrier, hyperplaneCarrier, ambientHyperplane,
    Set.mem_setOf_eq, hb, ← Finset.mul_sum, hc]
  exact ⟨mul_left_cancel₀ hbi, congrArg _⟩

/-- Admissibility forces at least one vertex outside the hyperplane. -/
theorem exists_vertex_not_mem_of_admissible {n : ℕ} (hn : 0 < n)
    {a : Point n} (ha : Function.Injective a) {H : AffineHyperplane n}
    (hH : IsAdmissible a H) : ∃ x ∈ vertexSet a, x ∉ H.carrier := by
  by_contra! h
  exact hH (hyperplane_eq_ambient_of_vertexSet_subset hn ha H h)
 
/-- Every linear functional on the coordinate space is represented by its
values on the coordinate vectors. -/
theorem linearMap_eq_sum_coordinates {n : ℕ} (f : Point n →ₗ[ℝ] ℝ) (x : Point n) :
    f x = ∑ i, f (Pi.single i 1) * x i := by
  classical
  have hx : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm]

/-- The sum constraint, regarded as an ordinary affine subspace. -/
def ambientAffineSubspace {n : ℕ} (a : Point n) : AffineSubspace ℝ (Point n) where
  carrier := ambientHyperplane a
  smul_vsub_vadd_mem' := by
    intro r x y z hx hy hz
    change ∑ i : Fin n, (r * (x i - y i) + z i) = ∑ i, a i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    change ∑ i, x i = ∑ i, a i at hx
    change ∑ i, y i = ∑ i, a i at hy
    change ∑ i, z i = ∑ i, a i at hz
    rw [hx, hy, hz, sub_self, mul_zero, zero_add]

@[simp] theorem coe_ambientAffineSubspace {n : ℕ} (a : Point n) :
    (ambientAffineSubspace a : Set (Point n)) = ambientHyperplane a := rfl

/-- Distinct coordinates make the permutation vertices affinely span their
entire sum hyperplane. -/
theorem affineSpan_vertexSet {n : ℕ} (hn : 0 < n) {a : Point n}
    (ha : Function.Injective a) :
    affineSpan ℝ (vertexSet a) = ambientAffineSubspace a := by
  apply le_antisymm
  · exact affineSpan_le.mpr (vertexSet_subset_ambientHyperplane a)
  · intro x hx
    let S := affineSpan ℝ (vertexSet a)
    have haS : a ∈ S := mem_affineSpan ℝ (self_mem_vertexSet a)
    by_contra hxS
    have hd : x - a ∉ S.direction := by
      intro h
      exact hxS ((AffineSubspace.vsub_right_mem_direction_iff_mem haS x).mp h)
    obtain ⟨f, hf, hfS⟩ := S.direction.exists_dual_map_eq_bot_of_notMem hd inferInstance
    have hzero : ∀ v ∈ S.direction, f v = 0 := by
      intro v hv
      have hh : f v ∈ S.direction.map f := ⟨v, hv, rfl⟩
      rwa [hfS, Submodule.mem_bot] at hh
    let b : Point n := fun i => f (Pi.single i 1)
    have hvertices : vertexSet a ⊆ hyperplaneCarrier b (f a) := by
      intro y hy
      have hyS : y ∈ S := mem_affineSpan ℝ hy
      have hh := hzero (y - a) (AffineSubspace.vsub_mem_direction hyS haS)
      rw [map_sub, sub_eq_zero] at hh
      change ∑ i, b i * y i = f a
      rw [← linearMap_eq_sum_coordinates]
      exact hh
    let i : Fin n := ⟨0, hn⟩
    have hb : ∀ j, b j = b i :=
      fun j => normal_constant_of_vertexSet_subset ha hvertices j i
    apply hf
    rw [linearMap_eq_sum_coordinates]
    change ∑ j, b j * (x j - a j) = 0
    simp_rw [hb]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    change ∑ j, x j = ∑ j, a j at hx
    rw [hx, sub_self, mul_zero]

/-- Set-valued formulation of affine spanning. -/
theorem coe_affineSpan_vertexSet {n : ℕ} (hn : 0 < n) {a : Point n}
    (ha : Function.Injective a) :
    (affineSpan ℝ (vertexSet a) : Set (Point n)) = ambientHyperplane a := by
  rw [affineSpan_vertexSet hn ha]
  rfl
 
/-- A level set of a linear functional, as an affine subspace. -/
def linearLevelAffineSubspace {n : ℕ} (f : Point n →ₗ[ℝ] ℝ) (c : ℝ) :
    AffineSubspace ℝ (Point n) where
  carrier := {x | f x = c}
  smul_vsub_vadd_mem' := by
    intro r x y z hx hy hz
    change f (r • (x - y) + z) = c
    rw [map_add, map_smul, map_sub, hx, hy, hz, sub_self, smul_zero, zero_add]

theorem linearLevelAffineSubspace_ne_top {n : ℕ} {f : Point n →ₗ[ℝ] ℝ}
    (hf : f ≠ 0) (c : ℝ) : linearLevelAffineSubspace f c ≠ ⊤ := by
  intro h
  have hall : ∀ x, f x = c := by
    intro x
    have hx : x ∈ linearLevelAffineSubspace f c := by rw [h]; trivial
    exact hx
  have hc : c = 0 := (hall 0).symm.trans f.map_zero
  apply hf
  apply LinearMap.ext
  intro x
  exact (hall x).trans hc

/-- Our normal-vector representation includes every nonempty affine hyperplane,
where an arbitrary affine hyperplane means a maximal proper affine subspace. -/
theorem exists_affineHyperplane_of_isCoatom {n : ℕ}
    (S : AffineSubspace ℝ (Point n)) (hS : IsCoatom S)
    (hne : (S : Set (Point n)).Nonempty) :
    ∃ H : AffineHyperplane n, H.carrier = (S : Set (Point n)) := by
  classical
  obtain ⟨p, hp⟩ := hne
  have hd : S.direction < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro hd
    exact hS.ne_top ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨p, hp⟩).mp hd)
  obtain ⟨f, hf, hfS⟩ := S.direction.exists_dual_map_eq_bot_of_lt_top hd inferInstance
  let b : Point n := fun i => f (Pi.single i 1)
  have hb : b ≠ 0 := by
    intro hb
    apply hf
    apply LinearMap.ext
    intro x
    rw [linearMap_eq_sum_coordinates]
    change ∑ i, b i * x i = 0
    rw [hb]
    simp
  let H : AffineHyperplane n := ⟨b, f p, hb⟩
  have hST : S ≤ linearLevelAffineSubspace f (f p) := by
    intro x hx
    have hv := AffineSubspace.vsub_mem_direction hx hp
    have hh : f (x - p) ∈ S.direction.map f := ⟨x - p, hv, rfl⟩
    rw [hfS, Submodule.mem_bot, map_sub, sub_eq_zero] at hh
    exact hh
  have heq : linearLevelAffineSubspace f (f p) = S :=
    (hS.le_iff_eq (linearLevelAffineSubspace_ne_top hf (f p))).mp hST
  refine ⟨H, ?_⟩
  rw [← heq]
  ext x
  change (∑ i, f (Pi.single i 1) * x i = f p) ↔ f x = f p
  rw [← linearMap_eq_sum_coordinates f x]
 
theorem direction_linearLevelAffineSubspace {n : ℕ} (f : Point n →ₗ[ℝ] ℝ)
    {c : ℝ} {p : Point n} (hp : f p = c) :
    (linearLevelAffineSubspace f c).direction = LinearMap.ker f := by
  ext v
  constructor
  · intro hv
    have h := AffineSubspace.vadd_mem_of_mem_direction hv
      (show p ∈ linearLevelAffineSubspace f c from hp)
    change f (v + p) = c at h
    rw [map_add, hp] at h
    exact LinearMap.mem_ker.mpr (by linarith [h])
  · intro hv
    have h : v + p ∈ linearLevelAffineSubspace f c := by
      change f (v + p) = c
      rw [map_add, LinearMap.mem_ker.mp hv, zero_add, hp]
    simpa using AffineSubspace.vsub_mem_direction h
      (show p ∈ linearLevelAffineSubspace f c from hp)

theorem linearLevelAffineSubspace_isCoatom {n : ℕ} {f : Point n →ₗ[ℝ] ℝ}
    (hf : f ≠ 0) (c : ℝ) : IsCoatom (linearLevelAffineSubspace f c) := by
  have hsurj : Function.Surjective f :=
    LinearMap.surjective_of_ne_zero hf
  obtain ⟨p, hp⟩ := hsurj c
  have hne : (linearLevelAffineSubspace f c : Set (Point n)).Nonempty := ⟨p, hp⟩
  have hdir := direction_linearLevelAffineSubspace f hp
  have hker := LinearMap.isCoatom_ker_of_surjective hsurj
  refine ⟨linearLevelAffineSubspace_ne_top hf c, fun S hS => ?_⟩
  have hlt : (linearLevelAffineSubspace f c).direction < S.direction := by
    refine lt_of_le_of_ne (AffineSubspace.direction_le hS.le) ?_
    intro heq
    exact hS.ne (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le heq hne hS.le)
  rw [hdir] at hlt
  exact (AffineSubspace.direction_eq_top_iff_of_nonempty
    (hne.mono hS.le)).mp (hker.lt_iff.mp hlt)

/-- The linear functional with a prescribed normal vector. -/
def normalLinearMap {n : ℕ} (b : Point n) : Point n →ₗ[ℝ] ℝ where
  toFun x := ∑ i, b i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [mul_left_comm, Finset.mul_sum]

theorem normalLinearMap_ne_zero {n : ℕ} {b : Point n} (hb : b ≠ 0) :
    normalLinearMap b ≠ 0 := by
  classical
  intro h
  apply hb
  ext i
  have hi := congrArg (fun f : Point n →ₗ[ℝ] ℝ => f (Pi.single i 1)) h
  simpa [normalLinearMap, Pi.single_apply, mul_ite] using hi

/-- Every genuine normal-vector hyperplane is a nonempty maximal proper affine
subspace. Together with `exists_affineHyperplane_of_isCoatom`, this certifies
that the representation covers precisely the usual affine hyperplanes. -/
theorem AffineHyperplane.exists_isCoatom {n : ℕ} (H : AffineHyperplane n) :
    ∃ S : AffineSubspace ℝ (Point n), IsCoatom S ∧
      (S : Set (Point n)).Nonempty ∧ (S : Set (Point n)) = H.carrier := by
  let f := normalLinearMap H.normal
  have hf : f ≠ 0 := normalLinearMap_ne_zero H.normal_ne_zero
  refine ⟨linearLevelAffineSubspace f H.constant, linearLevelAffineSubspace_isCoatom hf _, ?_, rfl⟩
  obtain ⟨p, hp⟩ :=
    LinearMap.surjective_of_ne_zero hf H.constant
  exact ⟨p, hp⟩

end
end PermutohedronCover
