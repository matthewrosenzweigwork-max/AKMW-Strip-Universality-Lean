module

public import AKMW.Lib.Dbar.APriori
public import AKMW.Lib.Dbar.Mollify

/-!
# The dual inequality (1404)

For `Φ` locally bounded with `Δ₀Φ ≥ 0` on `ℂ` and `Δ₀Φ ≥ c` near the compact set `K`,
`(c/4) ∫_K |φ|² e^Φ ≤ ∫ |∂̄φ|² e^Φ` for all test functions `φ`. For smooth `Φ` this is the
a priori identity; in general it follows for `Φ * ρ_j` and passes to the limit for each fixed `φ`
by dominated convergence. This replaces the limit of the solutions `u_j` (1419-1429).
-/

open MeasureTheory Filter Topology Set Metric Complex InnerProductSpace
open scoped ComplexConjugate ContDiff

public section

namespace AKMW.Dbar

variable {Φ P : ℂ → ℝ} {φ g : ℂ → ℂ} {c : ℝ} {K U : Set ℂ}

theorem LocBdd.neg (h : LocBdd Φ) : LocBdd fun z ↦ -Φ z :=
  ⟨h.meas.neg, fun K hK ↦ by simpa using h.bdd K hK⟩

theorem LocBdd.of_continuous (h : Continuous Φ) : LocBdd Φ :=
  ⟨h.measurable, fun _ hK ↦ by
    simpa only [← Real.norm_eq_abs] using hK.exists_bound_of_continuousOn h.continuousOn⟩

theorem hasCompactSupport_normSq (hc : HasCompactSupport g) :
    HasCompactSupport fun z ↦ ‖g z‖ ^ 2 :=
  hc.mono fun z hz hz' ↦ hz (by simp [hz'])

theorem integrable_normSq_mul_exp (h : LocBdd Φ) (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (Φ z) := by
  obtain ⟨C, hC⟩ := h.bdd _ hc
  have hi : Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp C :=
    ((hg.norm.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_normSq hc)).mul_const _
  refine hi.mono' ((hg.norm.pow 2).measurable.mul
    (Real.measurable_exp.comp h.meas)).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases hz : z ∈ tsupport g
  · gcongr; exact (abs_le.1 (hC z hz)).2
  · simp [image_eq_zero_of_notMem_tsupport hz]

/-- The dual inequality for a smooth weight. -/
theorem dual_smooth (hP : ContDiff ℝ 2 P) (h0 : ∀ z, 0 ≤ (Laplacian.laplacian P : ℂ → ℝ) z)
    (hK : MeasurableSet K) (hc : ∀ z ∈ K, c ≤ (Laplacian.laplacian P : ℂ → ℝ) z)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    c / 4 * ∫ z in K, ‖φ z‖ ^ 2 * Real.exp (P z) ≤ ∫ z, ‖dbar φ z‖ ^ 2 * Real.exp (P z) := by
  have cE : Continuous fun z ↦ Real.exp (P z) := Real.continuous_exp.comp hP.continuous
  have i2 : Integrable fun z ↦ ‖φ z‖ ^ 2 * (Laplacian.laplacian P : ℂ → ℝ) z * Real.exp (P z) :=
    (((hφ.continuous.norm.pow 2).mul (continuous_laplacian_real hP)).mul
      cE).integrable_of_hasCompactSupport (hasCompactSupport_normSq hφc).mul_right.mul_right
  have i1 := integrable_normSq_mul_exp (.of_continuous hP.continuous) hφ.continuous hφc
  rw [integral_normSq_dbar_mul_exp hP hφ hφc]
  have h1 : 0 ≤ ∫ z, ‖dz φ z + φ z * dz (fun w ↦ (P w : ℂ)) z‖ ^ 2 * Real.exp (P z) :=
    integral_nonneg fun z ↦ by positivity
  have h2 : c * ∫ z in K, ‖φ z‖ ^ 2 * Real.exp (P z) ≤
      ∫ z, ‖φ z‖ ^ 2 * (Laplacian.laplacian P : ℂ → ℝ) z * Real.exp (P z) := by
    calc c * ∫ z in K, ‖φ z‖ ^ 2 * Real.exp (P z)
        = ∫ z in K, c * (‖φ z‖ ^ 2 * Real.exp (P z)) := (integral_const_mul _ _).symm
      _ ≤ ∫ z in K, ‖φ z‖ ^ 2 * (Laplacian.laplacian P : ℂ → ℝ) z * Real.exp (P z) := by
          refine setIntegral_mono_on (i1.const_mul c).integrableOn i2.integrableOn hK fun z hz ↦ ?_
          calc c * (‖φ z‖ ^ 2 * Real.exp (P z)) ≤
              (Laplacian.laplacian P : ℂ → ℝ) z * (‖φ z‖ ^ 2 * Real.exp (P z)) :=
                mul_le_mul_of_nonneg_right (hc z hz) (by positivity)
            _ = _ := by ring
      _ ≤ _ := setIntegral_le_integral i2 (.of_forall fun z ↦ by
          have := h0 z
          simp only [Pi.zero_apply]; positivity)
  linarith

theorem tendsto_integral_moll (h : LocBdd Φ) (hg : Continuous g) (hc : HasCompactSupport g)
    (K : Set ℂ) :
    Tendsto (fun j ↦ ∫ z in K, ‖g z‖ ^ 2 * Real.exp (moll Φ j z)) atTop
      (𝓝 (∫ z in K, ‖g z‖ ^ 2 * Real.exp (Φ z))) := by
  obtain ⟨C, hC⟩ := h.bdd _ (IsCompact.cthickening (r := 1) hc)
  have hi : Integrable (fun z ↦ ‖g z‖ ^ 2 * Real.exp C) (volume.restrict K) :=
    (((hg.norm.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_normSq hc)).mul_const _).integrableOn
  refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖g z‖ ^ 2 * Real.exp C)
    (fun j ↦ ((hg.norm.pow 2).mul (Real.continuous_exp.comp
      (contDiff_moll h j).continuous)).aestronglyMeasurable)
    hi (fun j ↦ .of_forall fun z ↦ ?_) ?_
  · rw [Real.norm_of_nonneg (by positivity)]
    by_cases hz : z ∈ tsupport g
    · gcongr
      refine (abs_le.1 (abs_moll_le fun w hw ↦ hC w ?_)).2
      exact closedBall_subset_cthickening hz 1 hw
    · simp [image_eq_zero_of_notMem_tsupport hz]
  · refine ae_restrict_of_ae ?_
    filter_upwards [ae_tendsto_moll h] with z hz
    exact ((Real.continuous_exp.tendsto _).comp hz).const_mul _

/-- The dual inequality for a locally bounded weight. -/
theorem dual_of_laplacianGE (h : LocBdd Φ)
    (h0 : ∀ j z, 0 ≤ (Laplacian.laplacian (moll Φ j) : ℂ → ℝ) z)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hc : LaplacianGE Φ (fun _ ↦ c) U)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    c / 4 * ∫ z in K, ‖φ z‖ ^ 2 * Real.exp (Φ z) ≤ ∫ z, ‖dbar φ z‖ ^ 2 * Real.exp (Φ z) := by
  have hb : Continuous (dbar φ) := (contDiff_dbar (m := 1) hφ (by norm_num)).continuous
  have h2 := tendsto_integral_moll h hb (hasCompactSupport_dbar hφc) univ
  rw [Measure.restrict_univ] at h2
  refine le_of_tendsto_of_tendsto ((tendsto_integral_moll h hφ.continuous hφc K).const_mul _) h2 ?_
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  filter_upwards [tendsto_bump_rOut.eventually_le_const hδ] with j hj
  exact dual_smooth ((contDiff_moll h j).of_le (by simp)) (h0 j) hK.measurableSet
    (fun z hz ↦ le_laplacian_moll h hc
      ((closedBall_subset_closedBall hj).trans ((closedBall_subset_cthickening hz δ).trans hδU)))
    hφ hφc

end AKMW.Dbar

end
