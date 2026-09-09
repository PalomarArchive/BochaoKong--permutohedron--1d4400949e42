import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The root permutation of a power-map circle

Multiplication by a primitive `n`-th root of unity is a full cycle on the actual
solutions of `z ^ n = u`, when `u ≠ 0` and `n ≥ 2`. The multiplier in the final
corollaries is exactly the endpoint multiplier of `Meridians.powerCircleLift`.
-/

namespace PermutohedronCover

noncomputable section
open Equiv

/-- The actual complex roots in a fiber of the power map. -/
abbrev PowerFiber (n : ℕ) (u : ℂ) := {z : ℂ // z ^ n = u}

instance powerFiberFintype (n : ℕ) [NeZero n] (u : ℂ) : Fintype (PowerFiber n u) := by
  classical
  exact Fintype.ofFinset (Polynomial.nthRootsFinset n u)
    (fun _ => Polynomial.mem_nthRootsFinset (NeZero.pos n) u)

theorem powerFiber_ne_zero {n : ℕ} [NeZero n] {u : ℂ} (hu : u ≠ 0)
    (z : PowerFiber n u) : (z : ℂ) ≠ 0 := by
  intro hz
  apply hu
  rw [← z.property, hz, zero_pow (NeZero.ne n)]

/-- Rotation of the entire root fiber by a root of unity. -/
def powerFiberRotation {n : ℕ} [NeZero n] (u : ℂ) {ω : ℂ} (hω : ω ^ n = 1) :
    Perm (PowerFiber n u) where
  toFun z := ⟨(z : ℂ) * ω, by rw [mul_pow, z.property, hω, mul_one]⟩
  invFun z := ⟨(z : ℂ) * ω⁻¹, by rw [mul_pow, inv_pow, z.property, hω, inv_one, mul_one]⟩
  left_inv z := by
    have hω0 : ω ≠ 0 := by
      intro h
      rw [h, zero_pow (NeZero.ne n)] at hω
      exact zero_ne_one hω
    apply Subtype.ext
    simp [hω0]
  right_inv z := by
    have hω0 : ω ≠ 0 := by
      intro h
      rw [h, zero_pow (NeZero.ne n)] at hω
      exact zero_ne_one hω
    apply Subtype.ext
    simp [hω0]

@[simp] theorem powerFiberRotation_apply {n : ℕ} [NeZero n] (u : ℂ)
    {ω : ℂ} (hω : ω ^ n = 1) (z : PowerFiber n u) :
    (powerFiberRotation u hω z : ℂ) = (z : ℂ) * ω := rfl

@[simp] theorem powerFiberRotation_inv_apply {n : ℕ} [NeZero n] (u : ℂ)
    {ω : ℂ} (hω : ω ^ n = 1) (z : PowerFiber n u) :
    ((powerFiberRotation u hω)⁻¹ z : ℂ) = (z : ℂ) * ω⁻¹ := rfl

@[simp] theorem powerFiberRotation_pow_apply {n : ℕ} [NeZero n] (u : ℂ)
    {ω : ℂ} (hω : ω ^ n = 1) (k : ℕ) (z : PowerFiber n u) :
    (((powerFiberRotation u hω) ^ k) z : ℂ) = (z : ℂ) * ω ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', Perm.mul_apply, powerFiberRotation_apply, ih, pow_succ, mul_assoc]

/-- The ratio of two roots is a root of unity, so primitive rotation reaches
every root in fewer than `n` steps. -/
theorem powerFiberRotation_exists_pow {n : ℕ} [NeZero n] {u ω : ℂ}
    (hu : u ≠ 0) (hω : IsPrimitiveRoot ω n) (z w : PowerFiber n u) :
    ∃ k < n, ((powerFiberRotation u hω.pow_eq_one) ^ k) z = w := by
  have hz0 := powerFiber_ne_zero hu z
  have hratio : ((w : ℂ) / (z : ℂ)) ^ n = 1 := by
    rw [div_pow, w.property, z.property, div_self hu]
  obtain ⟨k, hkn, hk⟩ := hω.eq_pow_of_pow_eq_one hratio
  refine ⟨k, hkn, Subtype.ext ?_⟩
  rw [powerFiberRotation_pow_apply, hk]
  exact mul_div_cancel₀ (w : ℂ) hz0

/-- Powers of a primitive root enumerate each fiber exactly once. -/
def powerFiberEnumeration {n : ℕ} [NeZero n] {u ω : ℂ}
    (hu : u ≠ 0) (hω : IsPrimitiveRoot ω n) (z : PowerFiber n u) :
    Fin n ≃ PowerFiber n u :=
  Equiv.ofBijective (fun i : Fin n => ((powerFiberRotation u hω.pow_eq_one) ^ i.val) z) <| by
    constructor
    · intro i j hij
      apply Fin.ext
      apply hω.pow_inj i.isLt j.isLt
      apply mul_left_cancel₀ (powerFiber_ne_zero hu z)
      simpa only [powerFiberRotation_pow_apply] using congrArg Subtype.val hij
    · intro w
      obtain ⟨k, hkn, hk⟩ := powerFiberRotation_exists_pow hu hω z w
      exact ⟨⟨k, hkn⟩, hk⟩

theorem powerFiber_card_of_primitive_root {n : ℕ} [NeZero n] {u ω : ℂ}
    (hu : u ≠ 0) (hω : IsPrimitiveRoot ω n) :
    Fintype.card (PowerFiber n u) = n := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq u (NeZero.pos n)
  simpa using (Fintype.card_congr (powerFiberEnumeration hu hω ⟨z, hz⟩)).symm

theorem powerFiberRotation_has_no_fixed_points {n : ℕ} [NeZero n] {u ω : ℂ}
    (hn : 2 ≤ n) (hu : u ≠ 0) (hω : IsPrimitiveRoot ω n) (z : PowerFiber n u) :
    powerFiberRotation u hω.pow_eq_one z ≠ z := by
  intro h
  have heq : (z : ℂ) * ω = (z : ℂ) * 1 := by
    simpa using congrArg Subtype.val h
  exact hω.ne_one (by omega) (mul_left_cancel₀ (powerFiber_ne_zero hu z) heq)

/-- Primitive rotation is a full cycle on the actual power fiber. -/
theorem powerFiberRotation_isCycle {n : ℕ} [NeZero n] {u ω : ℂ}
    (hn : 2 ≤ n) (hu : u ≠ 0) (hω : IsPrimitiveRoot ω n) :
    (powerFiberRotation u hω.pow_eq_one).IsCycle := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq u (NeZero.pos n)
  let z₀ : PowerFiber n u := ⟨z, hz⟩
  refine ⟨z₀, powerFiberRotation_has_no_fixed_points hn hu hω z₀, ?_⟩
  intro w _
  obtain ⟨k, _, hk⟩ := powerFiberRotation_exists_pow hu hω z₀ w
  exact ⟨(k : ℤ), by simpa using hk⟩

theorem powerFiberRotation_support {n : ℕ} [NeZero n] {u ω : ℂ}
    (hn : 2 ≤ n) (hu : u ≠ 0) (hω : IsPrimitiveRoot ω n) :
    (powerFiberRotation u hω.pow_eq_one).support = Finset.univ := by
  classical
  ext z
  simp only [Perm.mem_support, Finset.mem_univ, iff_true]
  exact powerFiberRotation_has_no_fixed_points hn hu hω z

/-- Reversing the circle reverses the cycle and still gives a full cycle. -/
theorem powerFiberRotation_inv_isCycle {n : ℕ} [NeZero n] {u ω : ℂ}
    (hn : 2 ≤ n) (hu : u ≠ 0) (hω : IsPrimitiveRoot ω n) :
    ((powerFiberRotation u hω.pow_eq_one)⁻¹).IsCycle :=
  (powerFiberRotation_isCycle hn hu hω).inv

theorem powerFiberRotation_inv_support {n : ℕ} [NeZero n] {u ω : ℂ}
    (hn : 2 ≤ n) (hu : u ≠ 0) (hω : IsPrimitiveRoot ω n) :
    ((powerFiberRotation u hω.pow_eq_one)⁻¹).support = Finset.univ := by
  classical
  simpa using powerFiberRotation_support hn hu hω

/-- The cycle length is exactly `n`, not merely an unspecified cycle length. -/
theorem powerFiberRotation_orderOf {n : ℕ} [NeZero n] {u ω : ℂ}
    (hn : 2 ≤ n) (hu : u ≠ 0) (hω : IsPrimitiveRoot ω n) :
    orderOf (powerFiberRotation u hω.pow_eq_one) = n := by
  classical
  rw [(powerFiberRotation_isCycle hn hu hω).orderOf,
    powerFiberRotation_support hn hu hω, Finset.card_univ,
    powerFiber_card_of_primitive_root hu hω]

/-- The multiplier of a positive, once-traversed power-map circle. -/
def powerCircleMultiplier (n : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I)

theorem powerCircleMultiplier_isPrimitiveRoot {n : ℕ} (hn : n ≠ 0) :
    IsPrimitiveRoot (powerCircleMultiplier n) n := by
  convert Complex.isPrimitiveRoot_exp n hn using 1
  unfold powerCircleMultiplier
  congr 1
  push_cast
  ring

theorem powerFiber_card {n : ℕ} [NeZero n] {u : ℂ} (hu : u ≠ 0) :
    Fintype.card (PowerFiber n u) = n :=
  powerFiber_card_of_primitive_root hu (powerCircleMultiplier_isPrimitiveRoot (NeZero.ne n))

theorem powerCircleRotation_isCycle {n : ℕ} [NeZero n] {u : ℂ}
    (hn : 2 ≤ n) (hu : u ≠ 0) :
    (powerFiberRotation u (powerCircleMultiplier_isPrimitiveRoot (NeZero.ne n)).pow_eq_one).IsCycle :=
  powerFiberRotation_isCycle hn hu (powerCircleMultiplier_isPrimitiveRoot (NeZero.ne n))

theorem powerCircleRotation_support {n : ℕ} [NeZero n] {u : ℂ}
    (hn : 2 ≤ n) (hu : u ≠ 0) :
    (powerFiberRotation u (powerCircleMultiplier_isPrimitiveRoot (NeZero.ne n)).pow_eq_one).support =
      Finset.univ :=
  powerFiberRotation_support hn hu (powerCircleMultiplier_isPrimitiveRoot (NeZero.ne n))

theorem powerCircleRotation_inv_isCycle {n : ℕ} [NeZero n] {u : ℂ}
    (hn : 2 ≤ n) (hu : u ≠ 0) :
    ((powerFiberRotation u
      (powerCircleMultiplier_isPrimitiveRoot (NeZero.ne n)).pow_eq_one)⁻¹).IsCycle :=
  powerFiberRotation_inv_isCycle hn hu (powerCircleMultiplier_isPrimitiveRoot (NeZero.ne n))

/-- A bijective change of fiber coordinates transports a cycle to a cycle. -/
theorem isCycle_equiv_transport {α β : Type*} (e : α ≃ β) (σ : Perm β)
    (hσ : σ.IsCycle) : Perm.IsCycle ((e.trans σ).trans e.symm) := by
  obtain ⟨b, hb, hreach⟩ := hσ
  refine ⟨e.symm b, ?_, ?_⟩
  · intro h
    apply hb
    simpa using congrArg e h
  · intro a ha
    have hσa : σ (e a) ≠ e a := by
      intro h
      apply ha
      change e.symm (σ (e a)) = a
      rw [h, e.symm_apply_apply]
    obtain ⟨k, hk⟩ := hreach hσa
    refine ⟨k, ?_⟩
    change ((e.symm.permCongrHom σ) ^ k) (e.symm b) = a
    rw [← map_zpow]
    change e.symm ((σ ^ k) (e (e.symm b))) = a
    simpa using congrArg e.symm hk

/-- A change of fiber coordinates also preserves the absence of fixed points. -/
theorem equiv_transport_has_no_fixed_points {α β : Type*} (e : α ≃ β)
    (σ : Perm β) (hσ : ∀ b, σ b ≠ b) (a : α) :
    ((e.trans σ).trans e.symm) a ≠ a := by
  intro h
  apply hσ (e a)
  simpa using congrArg e h

end
end PermutohedronCover
