import PermutohedronCover.CriticalValues

/-! Ordered roots are bijective enumerations of a polynomial's distinct roots.
The action on orderings is induced from the action on roots; these are different
permutation representations. -/
namespace PermutohedronCover

noncomputable section
open Classical

/-- A root, with its equation retained. -/
abbrev PolynomialRoot (P : Polynomial ℂ) := {z : ℂ // P.eval z = 0}

/-- All bijective orderings of the roots of `P`. -/
abbrev OrderedPolynomialRoots (n : ℕ) (P : Polynomial ℂ) :=
  Fin n ≃ PolynomialRoot P

/-- The equation subtype agrees with Mathlib's finite root set for nonzero polynomials. -/
def polynomialRootEquivRootSet (P : Polynomial ℂ) (hP : P ≠ 0) :
    PolynomialRoot P ≃ P.rootSet ℂ :=
  Equiv.subtypeEquivRight fun z => by
    simpa using (Polynomial.mem_rootSet_of_ne (S := ℂ) hP (a := z)).symm

/-- Every regular fiber has a complete enumeration of its `n` distinct roots.
This uses algebraic closedness and separability, with no cardinality hypothesis. -/
def fiberRootEnumeration {n : ℕ} (a : Point n) (y : ℂ)
    (hy : y ∉ criticalValueSet a) : OrderedPolynomialRoots n (fiberPolynomial a y) := by
  have hsep := (fiberPolynomial_separable_iff a y).mpr hy
  have hcard : Fintype.card ((fiberPolynomial a y).rootSet ℂ) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)]
    exact fiberPolynomial_natDegree a y
  exact (Fintype.equivFinOfCardEq hcard).symm.trans
    (polynomialRootEquivRootSet (fiberPolynomial a y) hsep.ne_zero).symm

/-- The regular root equation has a finite solution type. -/
theorem regularPolynomialRoot_finite {n : ℕ} (a : Point n) (y : ℂ)
    (hy : y ∉ criticalValueSet a) : Finite (PolynomialRoot (fiberPolynomial a y)) :=
  Finite.of_equiv (Fin n) (fiberRootEnumeration a y hy)

/-- The ordinary root fiber contains `n` roots. -/
theorem regularPolynomialRoot_card {n : ℕ} (a : Point n) (y : ℂ)
    (hy : y ∉ criticalValueSet a) : Nat.card (PolynomialRoot (fiberPolynomial a y)) = n := by
  rw [← Nat.card_congr (fiberRootEnumeration a y hy)]
  simp

/-- Root orderings as actual tuples, with distinctness and completeness. -/
def OrderedRootTuple (n : ℕ) (P : Polynomial ℂ) :=
  {x : Fin n → ℂ // Function.Injective x ∧
    ∀ z, P.eval z = 0 ↔ ∃ i, x i = z}

/-- The tuple underlying a root ordering. -/
def orderedRootTuple {n : ℕ} {P : Polynomial ℂ}
    (e : OrderedPolynomialRoots n P) : Fin n → ℂ :=
  fun i => (e i).val

theorem orderedRootTuple_injective {n : ℕ} {P : Polynomial ℂ}
    (e : OrderedPolynomialRoots n P) : Function.Injective (orderedRootTuple e) := by
  intro i j hij
  exact e.injective (Subtype.ext hij)

theorem orderedRootTuple_complete {n : ℕ} {P : Polynomial ℂ}
    (e : OrderedPolynomialRoots n P) (z : ℂ) :
    P.eval z = 0 ↔ ∃ i, orderedRootTuple e i = z := by
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  · rintro ⟨i, rfl⟩
    exact (e i).property

/-- The tuple realization forgets no information about an ordering. -/
theorem orderedRootTuple_embedding {n : ℕ} {P : Polynomial ℂ} :
    Function.Injective (@orderedRootTuple n P) := by
  intro e f h
  apply Equiv.ext
  intro i
  exact Subtype.ext (congrFun h i)

/-- Equivalence between abstract root orderings and complete, distinct root tuples. -/
def orderedRootsEquivTuple {n : ℕ} {P : Polynomial ℂ} :
    OrderedPolynomialRoots n P ≃ OrderedRootTuple n P where
  toFun e := ⟨orderedRootTuple e, orderedRootTuple_injective e,
    orderedRootTuple_complete e⟩
  invFun x := Equiv.ofBijective
    (fun i => (⟨x.val i, (x.property.2 (x.val i)).mpr ⟨i, rfl⟩⟩ : PolynomialRoot P))
    ⟨fun i j h => x.property.1 (congrArg Subtype.val h), by
      intro z
      obtain ⟨i, hi⟩ := (x.property.2 z.val).mp z.property
      exact ⟨i, Subtype.ext hi⟩⟩
  left_inv e := by
    apply Equiv.ext
    intro i
    rfl
  right_inv x := by
    apply Subtype.ext
    rfl

/-- A chosen ordering identifies all orderings with the permutation group. -/
def orderedRootsEquivPerm {n : ℕ} {P : Polynomial ℂ}
    (e : OrderedPolynomialRoots n P) :
    OrderedPolynomialRoots n P ≃ Equiv.Perm (Fin n) where
  toFun f := f.trans e.symm
  invFun σ := σ.trans e
  left_inv f := by ext i; simp
  right_inv σ := by ext i; simp

/-- Existence of a complete enumeration proves finiteness, before cardinality is used. -/
theorem orderedPolynomialRoots_finite {n : ℕ} {P : Polynomial ℂ}
    (e : OrderedPolynomialRoots n P) : Finite (OrderedPolynomialRoots n P) :=
  Finite.of_equiv (Equiv.Perm (Fin n)) (orderedRootsEquivPerm e).symm

/-- A polynomial with `n` distinct, completely enumerated roots has `n!` orderings. -/
theorem orderedPolynomialRoots_card {n : ℕ} {P : Polynomial ℂ}
    (e : OrderedPolynomialRoots n P) :
    Nat.card (OrderedPolynomialRoots n P) = n.factorial := by
  rw [Nat.card_congr (orderedRootsEquivPerm e), Nat.card_perm]
  simp

theorem orderedRootTuple_finite {n : ℕ} {P : Polynomial ℂ}
    (e : OrderedPolynomialRoots n P) : Finite (OrderedRootTuple n P) := by
  letI := orderedPolynomialRoots_finite e
  exact Finite.of_equiv (OrderedPolynomialRoots n P) orderedRootsEquivTuple

theorem orderedRootTuple_card {n : ℕ} {P : Polynomial ℂ}
    (e : OrderedPolynomialRoots n P) :
    Nat.card (OrderedRootTuple n P) = n.factorial := by
  rw [← Nat.card_congr (@orderedRootsEquivTuple n P)]
  exact orderedPolynomialRoots_card e

/-- A root permutation acts on an ordering by applying it to every root. -/
def orderedRootAction {n : ℕ} {P : Polynomial ℂ}
    (τ : Equiv.Perm (PolynomialRoot P)) :
    Equiv.Perm (OrderedPolynomialRoots n P) where
  toFun e := e.trans τ
  invFun e := e.trans τ.symm
  left_inv e := by ext i; simp
  right_inv e := by ext i; simp

@[simp] theorem orderedRootAction_apply {n : ℕ} {P : Polynomial ℂ}
    (τ : Equiv.Perm (PolynomialRoot P)) (e : OrderedPolynomialRoots n P) (i : Fin n) :
    orderedRootAction τ e i = τ (e i) := rfl

@[simp] theorem orderedRootAction_one {n : ℕ} {P : Polynomial ℂ} :
    orderedRootAction (n := n) (1 : Equiv.Perm (PolynomialRoot P)) = 1 := by
  ext e i
  rfl

@[simp] theorem orderedRootAction_mul {n : ℕ} {P : Polynomial ℂ}
    (σ τ : Equiv.Perm (PolynomialRoot P)) :
    orderedRootAction (n := n) (σ * τ) = orderedRootAction σ * orderedRootAction τ := by
  ext e i
  rfl

/-- The induced permutation representation of root permutations. -/
def orderedRootActionHom {n : ℕ} {P : Polynomial ℂ} :
    Equiv.Perm (PolynomialRoot P) →* Equiv.Perm (OrderedPolynomialRoots n P) where
  toFun := orderedRootAction
  map_one' := orderedRootAction_one
  map_mul' := orderedRootAction_mul

/-- Any fixed ordering forces a root permutation to be the identity. -/
theorem orderedRootAction_fixed_iff {n : ℕ} {P : Polynomial ℂ}
    (τ : Equiv.Perm (PolynomialRoot P)) (e : OrderedPolynomialRoots n P) :
    orderedRootAction τ e = e ↔ τ = 1 := by
  constructor
  · intro h
    apply Equiv.ext
    intro z
    obtain ⟨i, rfl⟩ := e.surjective z
    exact Equiv.congr_fun h i
  · rintro rfl
    rfl

/-- A nonidentity root permutation moves every ordered tuple. -/
theorem orderedRootAction_no_fixed_points {n : ℕ} {P : Polynomial ℂ}
    (τ : Equiv.Perm (PolynomialRoot P)) (hτ : τ ≠ 1)
    (e : OrderedPolynomialRoots n P) : orderedRootAction τ e ≠ e := by
  exact fun h => hτ ((orderedRootAction_fixed_iff τ e).mp h)

/-- In particular, a swap of two roots moves all `n!` orderings. -/
theorem orderedRootAction_swap_no_fixed_points {n : ℕ} {P : Polynomial ℂ}
    (r s : PolynomialRoot P) (hrs : r ≠ s)
    (e : OrderedPolynomialRoots n P) :
    orderedRootAction (Equiv.swap r s) e ≠ e := by
  apply orderedRootAction_no_fixed_points
  intro h
  have hs : s = r := by simpa using Equiv.congr_fun h r
  exact hrs hs.symm

/-- The induced action is transitive on orderings: an ordering determines exactly
which root permutation carries it to any other ordering. -/
theorem orderedRootAction_existsUnique {n : ℕ} {P : Polynomial ℂ}
    (e f : OrderedPolynomialRoots n P) :
    ∃! τ : Equiv.Perm (PolynomialRoot P), orderedRootAction τ e = f := by
  refine ⟨e.symm.trans f, ?_, ?_⟩
  · ext i
    simp
  · intro τ hτ
    apply Equiv.ext
    intro z
    obtain ⟨i, rfl⟩ := e.surjective z
    simpa using Equiv.congr_fun hτ i

theorem orderedRootAction_transitive {n : ℕ} {P : Polynomial ℂ}
    (e f : OrderedPolynomialRoots n P) :
    ∃ τ : Equiv.Perm (PolynomialRoot P), orderedRootAction τ e = f :=
  (orderedRootAction_existsUnique e f).exists

/-- Root permutations are faithfully represented on the ordered fiber. -/
theorem orderedRootAction_injective {n : ℕ} {P : Polynomial ℂ}
    (e : OrderedPolynomialRoots n P) :
    Function.Injective (@orderedRootAction n P) := by
  intro σ τ h
  apply Equiv.ext
  intro z
  obtain ⟨i, rfl⟩ := e.surjective z
  exact Equiv.congr_fun (Equiv.congr_fun h e) i

/-- The ordered fiber of the actual polynomial family has `n!` elements. -/
theorem regularOrderedPolynomialRoots_card {n : ℕ} (a : Point n) (y : ℂ)
    (hy : y ∉ criticalValueSet a) :
    Nat.card (OrderedPolynomialRoots n (fiberPolynomial a y)) = n.factorial :=
  orderedPolynomialRoots_card (fiberRootEnumeration a y hy)

/-- The same count holds for actual distinct, complete root tuples. -/
theorem regularOrderedRootTuple_card {n : ℕ} (a : Point n) (y : ℂ)
    (hy : y ∉ criticalValueSet a) :
    Nat.card (OrderedRootTuple n (fiberPolynomial a y)) = n.factorial :=
  orderedRootTuple_card (fiberRootEnumeration a y hy)

/-- For a monic separable degree-`n` polynomial, complete distinct root tuples are
exactly the tuples giving its factorization into linear factors. -/
theorem orderedRootTuple_iff_prod_eq {n : ℕ} {P : Polynomial ℂ}
    (hmonic : P.Monic) (hsep : P.Separable) (hdegree : P.natDegree = n)
    (x : Fin n → ℂ) :
    (Function.Injective x ∧ (∀ z, P.eval z = 0 ↔ ∃ i, x i = z)) ↔
      (∏ i, (Polynomial.X - Polynomial.C (x i))) = P := by
  constructor
  · rintro ⟨hinj, hroot⟩
    have hdvd : (∏ i, (Polynomial.X - Polynomial.C (x i))) ∣ P := by
      apply Finset.prod_dvd_of_coprime
      · intro i _ j _ hij
        exact Polynomial.pairwise_coprime_X_sub_C hinj hij
      · intro i _
        exact Polynomial.dvd_iff_isRoot.mpr ((hroot (x i)).mpr ⟨i, rfl⟩)
    apply (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (Polynomial.monic_prod_X_sub_C x Finset.univ) hmonic hdvd ?_).symm
    rw [hdegree, Polynomial.natDegree_prod_of_monic _ _
      (fun i _ => Polynomial.monic_X_sub_C (x i))]
    simp
  · intro hprod
    constructor
    · have hsep' : (∏ i, (Polynomial.X - Polynomial.C (x i))).Separable := by
        simpa [hprod] using hsep
      exact hsep'.injective_of_prod_X_sub_C
    · intro z
      rw [← hprod]
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
        sub_eq_zero]
      exact exists_congr fun _ => eq_comm

/-- The fiber in the paper's elementary-symmetric coordinates. -/
def SymmetricRootFiber {n : ℕ} (a : Point n) (y : ℂ) :=
  {x : Fin n → ℂ //
    (∀ k, 1 ≤ k → k < n → elementarySymmetric x k =
      elementarySymmetric (fun i => (a i : ℂ)) k) ∧ elementarySymmetric x n = y}

/-- Away from critical values, Vieta's identities identify the symmetric fiber
with the tuples consisting of all distinct roots. -/
def symmetricRootFiberEquivTuple {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (y : ℂ) (hy : y ∉ criticalValueSet a) :
    SymmetricRootFiber a y ≃ OrderedRootTuple n (fiberPolynomial a y) :=
  Equiv.subtypeEquivRight fun x =>
    (prod_X_sub_C_eq_fiberPolynomial_iff a y x).symm.trans
      (orderedRootTuple_iff_prod_eq (fiberPolynomial_monic a hn y)
        ((fiberPolynomial_separable_iff a y).mpr hy) (fiberPolynomial_natDegree a y) x).symm

/-- In particular the symmetric-coordinate fiber is finite. -/
theorem symmetricRootFiber_finite {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (y : ℂ) (hy : y ∉ criticalValueSet a) : Finite (SymmetricRootFiber a y) := by
  letI := orderedRootTuple_finite (fiberRootEnumeration a y hy)
  exact Finite.of_equiv (OrderedRootTuple n (fiberPolynomial a y))
    (symmetricRootFiberEquivTuple a hn y hy).symm

/-- Every regular symmetric-coordinate fiber contains precisely `n!` points. -/
theorem symmetricRootFiber_card {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (y : ℂ) (hy : y ∉ criticalValueSet a) :
    Nat.card (SymmetricRootFiber a y) = n.factorial := by
  rw [Nat.card_congr (symmetricRootFiberEquivTuple a hn y hy)]
  exact regularOrderedRootTuple_card a y hy

/-- The ordered-root space `U_a` in the paper, expressed in symmetric coordinates. -/
abbrev OrderedRootSpace {n : ℕ} (a : Point n) :=
  {x : Fin n → ℂ //
    (∀ k, 1 ≤ k → k < n → elementarySymmetric x k =
      elementarySymmetric (fun i => (a i : ℂ)) k) ∧
    elementarySymmetric x n ∉ criticalValueSet a}

/-- Every elementary symmetric coordinate is a continuous polynomial function. -/
theorem continuous_elementarySymmetric {n : ℕ} (k : ℕ) :
    Continuous (fun x : Fin n → ℂ => elementarySymmetric x k) := by
  unfold elementarySymmetric
  fun_prop

/-- The projection of the ordered-root space is its final elementary symmetric coordinate. -/
def orderedRootProjection {n : ℕ} (a : Point n) (x : OrderedRootSpace a) :
    {y : ℂ // y ∉ criticalValueSet a} :=
  ⟨elementarySymmetric x.val n, x.property.2⟩

theorem continuous_orderedRootProjection {n : ℕ} (a : Point n) :
    Continuous (orderedRootProjection a) := by
  exact ((continuous_elementarySymmetric n).comp continuous_subtype_val).subtype_mk _

/-- The set-theoretic fiber of the ordered-root projection is the symmetric fiber. -/
def orderedRootProjectionFiberEquiv {n : ℕ} (a : Point n)
    (y : {y : ℂ // y ∉ criticalValueSet a}) :
    {x : OrderedRootSpace a // orderedRootProjection a x = y} ≃
      SymmetricRootFiber a y.val where
  toFun x := ⟨x.val.val, x.val.property.1, congrArg Subtype.val x.property⟩
  invFun x := ⟨⟨x.val, x.property.1, by rw [x.property.2]; exact y.property⟩,
    Subtype.ext x.property.2⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv x := by rfl

/-- Every fiber of `U_a → Ω_a` is finite. -/
theorem orderedRootProjection_finite_fiber {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (y : {y : ℂ // y ∉ criticalValueSet a}) :
    Finite {x : OrderedRootSpace a // orderedRootProjection a x = y} := by
  letI := symmetricRootFiber_finite a hn y.val y.property
  exact Finite.of_equiv (SymmetricRootFiber a y.val)
    (orderedRootProjectionFiberEquiv a y).symm

/-- The ordered-root projection has `n!` elements in every fiber. -/
theorem orderedRootProjection_card_fiber {n : ℕ} (a : Point n) (hn : 1 ≤ n)
    (y : {y : ℂ // y ∉ criticalValueSet a}) :
    Nat.card {x : OrderedRootSpace a // orderedRootProjection a x = y} = n.factorial := by
  rw [Nat.card_congr (orderedRootProjectionFiberEquiv a y)]
  exact symmetricRootFiber_card a hn y.val y.property

/-- A nonidentity root permutation moves `n!` ordered roots. -/
theorem orderedRootAction_moved_card {n : ℕ} {P : Polynomial ℂ}
    (e : OrderedPolynomialRoots n P) (τ : Equiv.Perm (PolynomialRoot P)) (hτ : τ ≠ 1) :
    Nat.card {f : OrderedPolynomialRoots n P // orderedRootAction τ f ≠ f} = n.factorial := by
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (orderedRootAction_no_fixed_points τ hτ))]
  exact orderedPolynomialRoots_card e

/-- For at least three roots, the action of any nonidentity root permutation on
orderings cannot be a transposition of two ordered tuples. -/
theorem orderedRootAction_not_isSwap {n : ℕ} {P : Polynomial ℂ} (hn : 3 ≤ n)
    (e : OrderedPolynomialRoots n P) (τ : Equiv.Perm (PolynomialRoot P)) (hτ : τ ≠ 1) :
    ¬ (orderedRootAction (n := n) τ).IsSwap := by
  letI := orderedPolynomialRoots_finite e
  letI := Fintype.ofFinite (OrderedPolynomialRoots n P)
  have hsupport : (orderedRootAction (n := n) τ).support = Finset.univ := by
    ext f
    simp [Equiv.Perm.mem_support, orderedRootAction_no_fixed_points τ hτ f]
  intro hswap
  have htwo := Equiv.Perm.card_support_eq_two.mpr hswap
  rw [hsupport, Finset.card_univ, ← Nat.card_eq_fintype_card,
    orderedPolynomialRoots_card e] at htwo
  have hlower := Nat.factorial_le hn
  norm_num at hlower
  omega

/-- Transport between root sets induces transport between complete orderings. -/
def orderedRootTransport {n : ℕ} {P Q : Polynomial ℂ}
    (ρ : PolynomialRoot P ≃ PolynomialRoot Q) :
    OrderedPolynomialRoots n P ≃ OrderedPolynomialRoots n Q where
  toFun e := e.trans ρ
  invFun e := e.trans ρ.symm
  left_inv e := by ext i; simp
  right_inv e := by ext i; simp

@[simp] theorem orderedRootTransport_apply {n : ℕ} {P Q : Polynomial ℂ}
    (ρ : PolynomialRoot P ≃ PolynomialRoot Q) (e : OrderedPolynomialRoots n P) (i : Fin n) :
    orderedRootTransport ρ e i = ρ (e i) := rfl

/-- Composition of root transport agrees with composition of ordered-root transport. -/
theorem orderedRootTransport_trans {n : ℕ} {P Q R : Polynomial ℂ}
    (ρ : PolynomialRoot P ≃ PolynomialRoot Q) (σ : PolynomialRoot Q ≃ PolynomialRoot R) :
    orderedRootTransport (n := n) (ρ.trans σ) =
      (orderedRootTransport ρ).trans (orderedRootTransport σ) := by
  ext e i
  rfl

end
end PermutohedronCover
