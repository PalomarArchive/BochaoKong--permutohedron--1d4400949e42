import PermutohedronCover.NormPolynomial
import PermutohedronCover.Vertices
import PermutohedronCover.RootCover
import Mathlib.Analysis.Analytic.Order

noncomputable section
open scoped BigOperators Topology
open Filter Classical
namespace PermutohedronCover

lemma polynomial_analyticOrderAt_eq_rootMultiplicity (p : Polynomial ℂ) (hp : p ≠ 0) (z : ℂ) :
    analyticOrderAt (fun w => p.eval w) z = (p.rootMultiplicity z : ℕ∞) := by
  rw [AnalyticAt.analyticOrderAt_eq_natCast (analyticAt_id.aeval_polynomial p)]
  refine ⟨fun w => (p /ₘ (Polynomial.X - Polynomial.C z) ^ p.rootMultiplicity z).eval w,
    analyticAt_id.aeval_polynomial _, Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero z hp, ?_⟩
  apply Filter.Eventually.of_forall
  intro w
  have h := congrArg (fun q : Polynomial ℂ => q.eval w)
    (Polynomial.pow_mul_divByMonic_rootMultiplicity_eq p z)
  simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, smul_eq_mul] using h.symm

lemma polynomial_analyticOrderAt_le_natDegree (p : Polynomial ℂ) (hp : p ≠ 0) (z : ℂ) :
    analyticOrderAt (fun w => p.eval w) z ≤ (p.natDegree : ℕ∞) := by
  rw [polynomial_analyticOrderAt_eq_rootMultiplicity p hp z]
  exact_mod_cast (by simpa [Polynomial.natDegree_pow] using
    (Polynomial.natDegree_le_of_dvd (Polynomial.pow_rootMultiplicity_dvd p z) hp) :
      p.rootMultiplicity z ≤ p.natDegree)

lemma analyticOrderAt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z : ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z) :
    analyticOrderAt (fun w => ∏ i ∈ s, f i w) z = ∑ i ∈ s, analyticOrderAt (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [analyticOrderAt_eq_zero]
  | @insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, AnalyticAt ℂ (f j) z := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [show (fun w => f i w * ∏ j ∈ s, f j w) = f i * (fun w => ∏ j ∈ s, f j w) from rfl,
      analyticOrderAt_mul hfi (by fun_prop), ih hfs]

/-- Each analytic factor vanishing at the basepoint contributes at least one unit
 of order, including when several factors lie over that same parameter value. -/
lemma vanishing_factors_card_le_analyticOrderAt {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (z : ℂ) (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z) :
    ((s.filter fun i => f i z = 0).card : ℕ∞) ≤
      analyticOrderAt (fun w => ∏ i ∈ s, f i w) z := by
  classical
  rw [analyticOrderAt_finset_prod s f z hf, Finset.card_eq_sum_ones, Nat.cast_sum]
  calc
    _ ≤ ∑ i ∈ s.filter (fun i => f i z = 0), analyticOrderAt (f i) z := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_filter.mp hi
      exact Order.one_le_iff_ne_zero.mpr ((hf i hi'.1).analyticOrderAt_ne_zero.mpr hi'.2)
    _ ≤ ∑ i ∈ s, analyticOrderAt (f i) z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => zero_le)

/-- A polynomial represented locally by a finite product of analytic functions
 bounds the number of those functions vanishing at a point by its degree. -/
theorem vanishing_factors_card_le_polynomial_natDegree {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (z : ℂ) (p : Polynomial ℂ) (hp : p ≠ 0)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z)
    (hprod : (fun w => p.eval w) =ᶠ[𝓝 z] (fun w => ∏ i ∈ s, f i w)) :
    (s.filter fun i => f i z = 0).card ≤ p.natDegree := by
  have h := (vanishing_factors_card_le_analyticOrderAt s f z hf).trans
    ((analyticOrderAt_congr hprod).symm.le.trans (polynomial_analyticOrderAt_le_natDegree p hp z))
  exact_mod_cast h


lemma intersectionCount_eq_permutation_filter_card {n : ℕ} {a : Point n}
    (ha : Function.Injective a) (H : AffineHyperplane n) :
    intersectionCount a H =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => permute a σ ∈ H.carrier).card := by
  classical
  simp only [intersectionCount, vertices, Finset.filter_image,
    Finset.card_image_of_injective _ (permute_injective ha)]

/-- Local root branches and nonvanishing of the norm imply the sharp intersection
 count. The nonvanishing hypothesis is supplied by the global monodromy argument. -/
theorem intersectionCount_le_of_nonzero_norm_and_branches {n : ℕ} {a : Point (n + 1)}
    (ha : Function.Injective a) (H : AffineHyperplane (n + 1))
    (hq : hyperplaneNorm a H ≠ 0)
    (g : Fin (n + 1) → ℂ → ℂ)
    (hg : ∀ i, AnalyticAt ℂ (g i) (∏ j, (a j : ℂ)))
    (hg0 : ∀ i, g i (∏ j, (a j : ℂ)) = (a i : ℂ))
    (hfactor : ∀ᶠ y in 𝓝 (∏ j, (a j : ℂ)),
      (∏ i, (Polynomial.X - Polynomial.C (g i y))) = fiberPolynomial a y) :
    intersectionCount a H ≤ n.factorial := by
  classical
  let f : Equiv.Perm (Fin (n + 1)) → ℂ → ℂ :=
    fun σ y => (∑ i, (H.normal i : ℂ) * g (σ i) y) - (H.constant : ℂ)
  have hf : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))),
      AnalyticAt ℂ (f σ) (∏ j, (a j : ℂ)) := by
    intro σ _
    dsimp [f]
    fun_prop
  have he : (fun y => (hyperplaneNorm a H).eval y) =ᶠ[𝓝 (∏ j, (a j : ℂ))]
      (fun y => ∏ σ, f σ y) := hfactor.mono fun y hy =>
    hyperplaneNorm_eval_eq_product a H (fun i => g i y) y hy
  have hb := (vanishing_factors_card_le_polynomial_natDegree Finset.univ f
    (∏ j, (a j : ℂ)) (hyperplaneNorm a H) hq hf he).trans (hyperplaneNorm_natDegree_le a H)
  rw [intersectionCount_eq_permutation_filter_card ha H]
  have hs : (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => permute a σ ∈ H.carrier) =
      (Finset.univ.filter fun σ => f σ (∏ j, (a j : ℂ)) = 0) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp [f, AffineHyperplane.carrier, hyperplaneCarrier, permute]
    simp only [hg0]
    norm_cast
    exact sub_eq_zero.symm
  rw [hs]
  exact hb


/-- All local analytic and multiplicity obligations are discharged by the actual
 polynomial root cover. The only global input is nonvanishing of the concrete norm. -/
theorem intersectionCount_le_of_nonzero_norm {n : ℕ} {a : Point (n + 1)}
    (ha : Function.Injective a) (H : AffineHyperplane (n + 1))
    (hq : hyperplaneNorm a H ≠ 0) : intersectionCount a H ≤ n.factorial := by
  let y : RegularParameter a := ⟨∏ i, (a i : ℂ), product_not_mem_criticalValueSet ha⟩
  have hx : Function.Injective (fun i => (a i : ℂ)) := Complex.ofReal_injective.comp ha
  have hroot : ∀ i, (fiberPolynomial a y.val).eval (a i : ℂ) = 0 := by
    intro i
    change (fiberPolynomial a (∏ j, (a j : ℂ))).eval (a i : ℂ) = 0
    rw [fiberPolynomial_at_product, generatingPolynomial_eval]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  obtain ⟨g, hg, hfactor⟩ := exists_analytic_root_tuple_through a (Nat.succ_pos n) y
    (fun i => (a i : ℂ)) hx hroot
  exact intersectionCount_le_of_nonzero_norm_and_branches ha H hq g
    (fun i => (hg i).1) (fun i => (hg i).2) hfactor

end PermutohedronCover
