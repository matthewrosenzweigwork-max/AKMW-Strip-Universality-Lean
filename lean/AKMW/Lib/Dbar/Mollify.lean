module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
public import TauCeti.Analysis.InnerProductSpace.Laplacian.MeanValueInequality
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import AKMW.Defs.LaplacianGE
public import AKMW.Defs.IsSubharmonic

/-!
# Mollification of locally bounded weights (1414-1418)

`moll Φ j` is the convolution of `Φ` with a smooth probability density supported in the
disc of radius `1 / (j + 1)`. It is smooth, bounded on compact sets uniformly in `j`, tends to `Φ`
almost everywhere, and inherits lower bounds of the Laplacian and the submean inequality.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal ContDiff Convolution

public section

namespace AKMW.Dbar

variable {Φ : ℂ → ℝ} {c C r : ℝ} {U : Set ℂ} {z : ℂ}

/-- The bump function of radius `1 / (j + 1)`. -/
@[expose] noncomputable def bump (j : ℕ) : ContDiffBump (0 : ℂ) where
  rIn := (2 * (j + 1 : ℝ))⁻¹
  rOut := (j + 1 : ℝ)⁻¹
  rIn_pos := by positivity
  rIn_lt_rOut := by
    rw [mul_inv]
    have : 0 < (j + 1 : ℝ)⁻¹ := by positivity
    linarith

/-- `Φ * ρ_j`. -/
@[expose] noncomputable def moll (Φ : ℂ → ℝ) (j : ℕ) : ℂ → ℝ :=
  (bump j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ

theorem bump_rOut (j : ℕ) : (bump j).rOut = (j + 1 : ℝ)⁻¹ := rfl

theorem bump_rOut_le (j : ℕ) : (bump j).rOut ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])

theorem tendsto_bump_rOut : Tendsto (fun j ↦ (bump j).rOut) atTop (𝓝 0) := by
  simpa [bump_rOut, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- `Φ` is measurable and locally bounded. -/
structure LocBdd (Φ : ℂ → ℝ) : Prop where
  meas : Measurable Φ
  bdd : ∀ K : Set ℂ, IsCompact K → ∃ C, ∀ z ∈ K, |Φ z| ≤ C

theorem LocBdd.locallyIntegrable (h : LocBdd Φ) : LocallyIntegrable Φ volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨C, hC⟩ := h.bdd K hK
  exact Measure.integrableOn_of_bounded hK.measure_lt_top.ne h.meas.aestronglyMeasurable
    ((ae_restrict_iff' hK.measurableSet).2 (.of_forall hC))

theorem _root_.AKMW.IsSubharmonic.locBdd (h : IsSubharmonic Φ) : LocBdd Φ :=
  ⟨h.usc.measurable, h.bdd⟩

theorem moll_apply (Φ : ℂ → ℝ) (j : ℕ) (z : ℂ) :
    moll Φ j z = ∫ t, (bump j).normed volume t * Φ (z - t) := by
  simp [moll, convolution_def]

theorem contDiff_moll (h : LocBdd Φ) (j : ℕ) : ContDiff ℝ ∞ (moll Φ j) :=
  (bump j).hasCompactSupport_normed.contDiff_convolution_left _ (bump j).contDiff_normed
    h.locallyIntegrable

theorem abs_moll_le {j : ℕ} (hC : ∀ w ∈ closedBall z 1, |Φ w| ≤ C) : |moll Φ j z| ≤ C := by
  have hb : ∀ t, ‖(bump j).normed volume t * Φ (z - t)‖ ≤ (bump j).normed volume t * C := by
    intro t
    have h0 := (bump j).nonneg_normed (μ := volume) t
    rw [norm_mul, Real.norm_of_nonneg h0]
    by_cases ht : t ∈ ball (0 : ℂ) (bump j).rOut
    · refine mul_le_mul_of_nonneg_left (hC _ ?_) h0
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact (mem_ball_zero_iff.1 ht).le.trans (bump_rOut_le j)
    · have : (bump j).normed volume t = 0 := by
        by_contra h
        exact ht ((bump j).support_normed_eq (μ := volume) ▸ Function.mem_support.2 h)
      simp [this]
  rw [moll_apply]
  refine (norm_integral_le_of_norm_le ((bump j).integrable_normed.mul_const C)
    (.of_forall hb)).trans ?_
  rw [integral_mul_const, (bump j).integral_normed, one_mul]

theorem ae_tendsto_moll (h : LocBdd Φ) :
    ∀ᵐ z, Tendsto (fun j ↦ moll Φ j z) atTop (𝓝 (Φ z)) :=
  ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) tendsto_bump_rOut
    (.of_forall fun j ↦ by
      change (j + 1 : ℝ)⁻¹ ≤ 2 * (2 * (j + 1 : ℝ))⁻¹
      rw [mul_inv, ← mul_assoc]; norm_num) h.locallyIntegrable

theorem integral_area_real (f : ℂ → ℝ) : ∫ z, f z ∂area = Real.pi⁻¹ * ∫ z, f z := by
  rw [area, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- The lower bound `Δ₀Φ ≥ c` in `U` holds pointwise for the mollified function at points whose
distance to the complement of `U` exceeds the radius (1417-1418). -/
theorem le_laplacian_moll (h : LocBdd Φ) (hU : LaplacianGE Φ (fun _ ↦ c) U) {j : ℕ}
    (hz : closedBall z (bump j).rOut ⊆ U) : c ≤ (Laplacian.laplacian (moll Φ j) : ℂ → ℝ) z := by
  set η : ℂ → ℝ := (bump j).normed volume with hη
  have hηs : ContDiff ℝ ∞ η := (bump j).contDiff_normed
  have hηc : HasCompactSupport η := (bump j).hasCompactSupport_normed
  set ψ : ℂ → ℝ := fun y ↦ η (z - y) with hψ
  have hψs : ContDiff ℝ ∞ ψ := hηs.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hηc.comp_homeomorph (Homeomorph.subLeft z)
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y ↦ (bump j).nonneg_normed _
  have hψt : tsupport ψ ⊆ U := by
    refine (closure_minimal (fun y hy ↦ ?_) isClosed_closedBall).trans hz
    have : z - y ∈ Function.support ((bump j).normed volume) := hy
    rw [(bump j).support_normed_eq, mem_ball_zero_iff] at this
    rw [mem_closedBall, dist_comm, dist_eq_norm]; exact this.le
  have h1 : (Laplacian.laplacian (moll Φ j) : ℂ → ℝ) z =
      ∫ y, Φ y * (Laplacian.laplacian ψ : ℂ → ℝ) y := by
    rw [moll, ← convolution_flip, HasCompactSupport.laplacian_convolution_right _ hηc
      h.locallyIntegrable (hηs.of_le (by simp)), convolution_def]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have h2 := congrFun (TauCeti.laplacian_comp_sub_left η z) y
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [mul_comm]
    exact congrArg (Φ y * ·) h2.symm
  have h2 := hU ψ hψs hψc hψt hψ0
  rw [integral_area_real, integral_area_real, integral_const_mul,
    mul_le_mul_iff_of_pos_left (by positivity)] at h2
  have h3 : ∫ y, ψ y = 1 := (integral_sub_left_eq_self η volume z).trans (bump j).integral_normed
  rw [h1]; simpa [h3] using h2

theorem laplacian_moll_nonneg (h : LocBdd Φ) (hU : LaplacianGE Φ (fun _ ↦ 0) univ) (j : ℕ)
    (z : ℂ) : 0 ≤ (Laplacian.laplacian (moll Φ j) : ℂ → ℝ) z :=
  le_laplacian_moll h hU (subset_univ _)

/-- The mollified function inherits the submean inequality. -/
theorem moll_submean (h : LocBdd Φ) (hs : ∀ z, volume.real (ball (0 : ℂ) r) * Φ z ≤
    ∫ s in ball (0 : ℂ) r, Φ (z - s)) (j : ℕ) (z : ℂ) :
    volume.real (ball (0 : ℂ) r) * moll Φ j z ≤ ∫ s in ball (0 : ℂ) r, moll Φ j (z - s) := by
  set η : ℂ → ℝ := (bump j).normed volume with hη
  obtain ⟨C, hC⟩ := h.bdd (closedBall z (|r| + 1)) (isCompact_closedBall _ _)
  have hη0 : ∀ t, 0 ≤ η t := fun t ↦ (bump j).nonneg_normed t
  have hηt : ∀ t, η t ≠ 0 → ‖t‖ ≤ 1 := fun t ht ↦ by
    have : t ∈ Function.support ((bump j).normed volume) := ht
    rw [(bump j).support_normed_eq, mem_ball_zero_iff] at this
    exact this.le.trans (bump_rOut_le j)
  have hηm : Measurable η := (bump j).contDiff_normed.continuous (n := 0) |>.measurable
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC z (mem_closedBall_self (by positivity)))
  have hint : Integrable (fun q : ℂ × ℂ ↦ η q.1 * Φ (z - q.1 - q.2))
      (volume.prod (volume.restrict (ball (0 : ℂ) r))) := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) r)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have hi : Integrable (fun q : ℂ × ℂ ↦ η q.1 * C)
        (volume.prod (volume.restrict (ball (0 : ℂ) r))) :=
      ((bump j).integrable_normed.comp_fst _).mul_const C
    refine hi.mono' ((hηm.comp measurable_fst).mul
      (h.meas.comp ((measurable_const.sub measurable_fst).sub measurable_snd))).aestronglyMeasurable ?_
    have hae : ∀ᵐ q ∂(volume : Measure ℂ).prod (volume.restrict (ball (0 : ℂ) r)),
        q.2 ∈ ball (0 : ℂ) r :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_ball)
    filter_upwards [hae] with q hq
    rw [norm_mul, Real.norm_of_nonneg (hη0 _)]
    by_cases h0 : η q.1 = 0
    · simp [h0]
    refine mul_le_mul_of_nonneg_left (hC _ ?_) (hη0 _)
    have h1 := hηt _ h0
    have h2 := mem_ball_zero_iff.1 hq
    rw [mem_closedBall, dist_eq_norm]
    calc ‖z - q.1 - q.2 - z‖ = ‖q.1 + q.2‖ := by rw [← norm_neg]; congr 1; ring
      _ ≤ ‖q.1‖ + ‖q.2‖ := norm_add_le _ _
      _ ≤ |r| + 1 := by linarith [le_abs_self r]
  calc volume.real (ball (0 : ℂ) r) * moll Φ j z
      = ∫ t, η t * (volume.real (ball (0 : ℂ) r) * Φ (z - t)) := by
        rw [moll_apply, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun t ↦ by ring)
    _ ≤ ∫ t, ∫ s in ball (0 : ℂ) r, η t * Φ (z - t - s) := by
        refine integral_mono_ae ?_ hint.integral_prod_left (.of_forall fun t ↦ ?_)
        · have : Integrable fun t ↦ η t * Φ (z - t) := by
            have := ((bump j).hasCompactSupport_normed (μ := volume)).convolutionExists_left
              (ContinuousLinearMap.lsmul ℝ ℝ) (bump j).continuous_normed h.locallyIntegrable z
            simpa [ConvolutionExistsAt] using this
          refine (this.const_mul (volume.real (ball (0 : ℂ) r))).congr (.of_forall fun t ↦ by ring)
        · simp only
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hs (z - t)) (hη0 t)
    _ = ∫ s in ball (0 : ℂ) r, ∫ t, η t * Φ (z - t - s) := integral_integral_swap hint
    _ = _ := by
        refine integral_congr_ae (.of_forall fun s ↦ ?_)
        simp only [moll_apply]
        exact integral_congr_ae (.of_forall fun t ↦ by simp only [sub_right_comm]; rfl)

/-- A `C²` function with the submean inequality on all discs about `z` has nonnegative Laplacian
at `z`. -/
theorem laplacian_nonneg_of_submean {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (hL : Continuous (Laplacian.laplacian u : ℂ → ℝ)) (z : ℂ)
    (hs : ∀ r > 0, volume.real (ball z r) * u z ≤ ∫ w in ball z r, u w) :
    0 ≤ (Laplacian.laplacian u : ℂ → ℝ) z := by
  by_contra hneg
  push Not at hneg
  set m := -(Laplacian.laplacian u : ℂ → ℝ) z / 2 with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  have hev : ∀ᶠ w in 𝓝 z, (Laplacian.laplacian u : ℂ → ℝ) w < -m :=
    hL.continuousAt.eventually_lt_const (by rw [hm]; linarith)
  obtain ⟨r, hr, hrz⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have h1 := TauCeti.mul_le_setIntegral_ball_add_of_neg_le_laplacian (μ := volume) (x₀ := z)
    (R := r) (K := -m) (w := -u) hu.neg.contDiffOn hu.neg.continuous.continuousOn
    fun x hx ↦ by
      have : (Laplacian.laplacian (-u) : ℂ → ℝ) x = -(Laplacian.laplacian u : ℂ → ℝ) x := by
        have := InnerProductSpace.laplacian_smul (-1 : ℝ) (hu.contDiffAt (x := x))
        simpa using this
      rw [this]; linarith [hrz x hx]
  have hV : 0 < volume.real (ball z r) :=
    ENNReal.toReal_pos (measure_ball_pos volume z hr).ne' measure_ball_lt_top.ne
  rw [Complex.finrank_real_complex] at h1
  simp only [Pi.neg_apply, integral_neg] at h1
  have h2 := hs r hr
  have h3 : 0 < m * r ^ 2 / (2 * ((2 : ℕ) + 2)) * volume.real (ball z r) := by positivity
  have h4 : -m * r ^ 2 / (2 * ((2 : ℕ) + 2)) * volume.real (ball z r) =
    -(m * r ^ 2 / (2 * ((2 : ℕ) + 2)) * volume.real (ball z r)) := by ring
  rw [h4] at h1
  linarith

end AKMW.Dbar

end
