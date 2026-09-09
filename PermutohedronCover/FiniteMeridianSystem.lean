import PermutohedronCover.BranchSeparators
import PermutohedronCover.MeridianRadii
import PermutohedronCover.RealPuncturedPlane

noncomputable section
open Set
namespace PermutohedronCover

/-- Finite real punctures admit a compatible system of arbitrarily small based
meridians whose actual fundamental-group product is a once-positive outer circle.
The connecting paths are constructed together from common lower-route prefixes. -/
theorem exists_finite_meridian_system (B : Set ℂ) (hfinite : B.Finite)
    (hreal : ∀ b ∈ B, b.im = 0) (hB : B.Nonempty)
    (ε : B → ℝ) (hε : ∀ b, 0 < ε b) (Rmin : ℝ) :
    ∃ (R : ℝ) (hR : 0 < R), Rmin < R ∧
      ∃ (hlarge : ∀ b ∈ B, ‖b‖ < R)
        (L : List (FundamentalGroup {z : ℂ // z ∉ B} (outerCircleRight B R hR hlarge))),
        L.prod = FundamentalGroup.fromPath (.mk (outerCircleLoop B R hR hlarge)) ∧
        ∀ γ ∈ L, ∃ (b : B) (r : ℝ) (hr : 0 < r), r < ε b ∧
          ∃ (hsmall : ∀ w ∈ B, w ≠ b.1 → ‖(r : ℂ)‖ < dist w b.1)
            (δ : Path (outerCircleRight B R hR hlarge)
              (⟨b.1 + (r : ℂ), by
                simpa using circleLoop_avoids b.1 (by exact_mod_cast hr.ne') hsmall 0⟩ :
                {z : ℂ // z ∉ B})),
            γ = FundamentalGroup.fromPath (.mk (transportedLoop δ
              (smallMeridianLoop B b.1 (r : ℂ) (by exact_mod_cast hr.ne') hsmall))) := by
  classical
  obtain ⟨n, R, c, x, hncard, hn, hRmin, hR, hlarge, hc, hcrange,
    hx0, hxlast, hxreal, hmargins, hcell⟩ :=
    finite_real_complex_branch_separation B hfinite hreal hB Rmin
  have hcB : ∀ i : Fin n, (c i : ℂ) ∈ B := fun i ↦
    hcrange ▸ Set.mem_range_self i
  let b : Fin n → B := fun i ↦ ⟨(c i : ℂ), hcB i⟩
  obtain ⟨r, hr⟩ := realMeridian_exists_radii_in_cells (realBranchValues B hfinite)
    c (fun i ↦ ε (b i)) (fun i ↦ (x i.succ).val.re) (fun i ↦ (x i.castSucc).val.re)
    (fun i ↦ hε (b i)) (fun i ↦ (hmargins i).1) (fun i ↦ (hmargins i).2)
  have hsmall : ∀ i : Fin n, ∀ w ∈ B, w ≠ (c i : ℂ) → ‖(r i : ℂ)‖ < dist w (c i) := by
    intro i w hw hwc
    have hwreal : (w.re : ℂ) = w := by
      apply Complex.ext
      · simp
      · simpa using (hreal w hw).symm
    have hwr : w.re ∈ realBranchValues B hfinite :=
      (mem_realBranchValues_iff B hfinite hreal).mpr (hwreal ▸ hw)
    have hwre : w.re ≠ c i := by
      intro heq
      apply hwc
      rw [← hwreal, heq]
    have hd := (hr i).2.2.2.2 w.re hwr hwre
    have heq : dist w (c i : ℂ) = |w.re - c i| := by
      calc
        dist w (c i : ℂ) = dist (w.re : ℂ) (c i : ℂ) := by conv_lhs => rw [← hwreal]
        _ = |w.re - c i| := by rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simpa only [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr i).1] using hd
  have hseg : ∀ i : Fin n,
      (∀ s ∈ Set.uIcc (x i.castSucc).val.re (c i + r i), (s : ℂ) ∉ B) ∧
      (∀ s ∈ Set.uIcc (c i - r i) (x i.succ).val.re, (s : ℂ) ∉ B) := by
    intro i
    exact real_detour_segments_avoid (hr i).1 (hr i).2.2.1.le (hr i).2.2.2.1.le (hcell i)
  have hbase : finitePointExtension x 0 = outerCircleRight B R hR hlarge := by
    apply Subtype.ext
    simpa [finitePointExtension, outerCircleRight] using hx0
  have hend : finitePointExtension x n = outerCircleLeft B R hR hlarge := by
    apply Subtype.ext
    rw [finitePointExtension_of_ge x le_rfl]
    simpa [outerCircleLeft] using hxlast
  obtain ⟨connector, hproduct⟩ := exists_outerCircle_meridian_product_based hreal c r
    (fun i ↦ (hr i).1) hsmall x hxreal (fun i ↦ (hseg i).1) (fun i ↦ (hseg i).2)
    R hR hlarge hbase hend
  let γ : Fin n → Path (outerCircleRight B R hR hlarge) (outerCircleRight B R hR hlarge) := fun i ↦
    transportedLoop (connector i)
      (smallMeridianLoop B (c i) (r i) (by exact_mod_cast (hr i).1.ne') (hsmall i))
  let L : List (FundamentalGroup {z : ℂ // z ∉ B} (outerCircleRight B R hR hlarge)) :=
    (List.ofFn (fun i ↦ FundamentalGroup.fromPath (.mk (γ i)))).reverse
  refine ⟨R, hR, hRmin, hlarge, L, ?_, ?_⟩
  · have hh := congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr hproduct)
    rw [finiteLoopProduct_fundamentalGroup] at hh
    exact hh.symm
  · intro g hg
    obtain ⟨i, hgi⟩ := (mem_finiteLoop_fundamentalGroup_list γ g).mp hg
    refine ⟨b i, r i, (hr i).1, (hr i).2.1, hsmall i, connector i, ?_⟩
    exact hgi.symm

end PermutohedronCover
