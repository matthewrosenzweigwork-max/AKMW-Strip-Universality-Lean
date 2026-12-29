module

public import AKMW.Lib.Limit.Rescaled
public import AKMW.Lib.Limit.Quadratic
public import AKMW.Defs.PsiN

/-!
# `Ψ_N` is the subtracted potential plus a harmonic polynomial (995-1001)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D U : Set ℂ} {c s ρ θ : ℝ} {N : ℕ} {a : ℂ}

/-- For a finite measure carried by a disc, `∫ corr z w dμ(w)` is a harmonic quadratic in `z`. -/
theorem exists_integral_corr {μ : Measure ℂ} [IsFiniteMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hμ : ∀ᵐ w ∂μ, ‖w‖ ≤ R) :
    (∀ z, Integrable (corr z) μ) ∧
      ∃ q : ℝ × ℂ × ℂ, ∀ z, ∫ w, corr z w ∂μ = hq q z := by
  set T := {w : ℂ | 1 ≤ ‖w‖}
  have hT : MeasurableSet T := measurableSet_one_le_norm
  let l : ℂ → ℝ := T.indicator fun w ↦ Real.log ‖w‖
  let b : ℂ → ℂ := T.indicator fun w ↦ w⁻¹
  let d : ℂ → ℂ := T.indicator fun w ↦ 2⁻¹ * w⁻¹ ^ 2
  have hl : Integrable l μ := by
    refine Integrable.of_bound (C := R)
      ((Real.measurable_log.comp measurable_norm).indicator hT).aestronglyMeasurable ?_
    filter_upwards [hμ] with w hw
    by_cases h : w ∈ T
    · have h1 : (1 : ℝ) ≤ ‖w‖ := h
      simp only [l, indicator_of_mem h]
      rw [Real.norm_of_nonneg (Real.log_nonneg h1)]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < ‖w‖)]
    · simpa only [l, indicator_of_notMem h, norm_zero] using hR
  have hinv : ∀ w ∈ T, ‖w⁻¹‖ ≤ 1 := fun w hw ↦ by
    rw [norm_inv]; exact inv_le_one_of_one_le₀ hw
  have hb : Integrable b μ := by
    refine Integrable.of_bound (C := 1) (measurable_inv.indicator hT).aestronglyMeasurable
      (Eventually.of_forall fun w ↦ ?_)
    by_cases h : w ∈ T
    · simpa only [b, indicator_of_mem h] using hinv w h
    · simp only [b, indicator_of_notMem h, norm_zero]; norm_num
  have hd : Integrable d μ := by
    refine Integrable.of_bound (C := 1)
      ((by fun_prop : Measurable fun w : ℂ ↦ 2⁻¹ * w⁻¹ ^ 2).indicator hT).aestronglyMeasurable
      (Eventually.of_forall fun w ↦ ?_)
    by_cases h : w ∈ T
    · simp only [d, indicator_of_mem h]
      rw [norm_mul, norm_pow]
      have h5 : ‖(2⁻¹ : ℂ)‖ ≤ 1 := by rw [norm_inv]; norm_num
      have h6 : ‖w⁻¹‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hinv w h)
      calc _ ≤ (1 : ℝ) * 1 := by gcongr
        _ = 1 := one_mul 1
    · simp only [d, indicator_of_notMem h, norm_zero]; norm_num
  have e : ∀ z w, corr z w = l w - (z * b w + z ^ 2 * d w).re := fun z w ↦ by
    by_cases h : w ∈ T
    · simp only [corr, l, b, d, indicator_of_mem h, T] at *
    · simp only [corr, l, b, d, T] at *
      rw [indicator_of_notMem h, indicator_of_notMem h, indicator_of_notMem h,
        indicator_of_notMem h]
      simp
  have hi : ∀ z, Integrable (fun w ↦ z * b w + z ^ 2 * d w) μ := fun z ↦
    (hb.const_mul z).add (hd.const_mul (z ^ 2))
  refine ⟨fun z ↦ ?_, (∫ w, l w ∂μ, -∫ w, b w ∂μ, -∫ w, d w ∂μ), fun z ↦ ?_⟩
  · rw [show corr z = fun w ↦ l w - (z * b w + z ^ 2 * d w).re from funext (e z)]
    exact hl.sub (hi z).re
  · simp_rw [e z]
    have h1 : ∫ w, (z * b w + z ^ 2 * d w).re ∂μ =
        (z * ∫ w, b w ∂μ + z ^ 2 * ∫ w, d w ∂μ).re := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hb.const_mul z) (hd.const_mul (z ^ 2))]
      exact integral_re (hi z)
    have h0 : ∫ w, (l w - (z * b w + z ^ 2 * d w).re) ∂μ =
        (∫ w, l w ∂μ) - ∫ w, (z * b w + z ^ 2 * d w).re ∂μ := integral_sub hl (hi z).re
    rw [h0, h1, hq]
    have : (-∫ w, b w ∂μ) * z + (-∫ w, d w ∂μ) * z ^ 2 =
        -(z * ∫ w, b w ∂μ + z ^ 2 * ∫ w, d w ∂μ) := by ring
    rw [this, neg_re]; ring

instance [IsFiniteMeasure σ] : IsFiniteMeasure (resc σ N a s θ) := by
  unfold resc
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- `2 Re H_N` is a harmonic quadratic. -/
theorem exists_two_re_HN (Q : ℂ → EReal) (N : ℕ) (a : ℂ) (s θ : ℝ) :
    ∃ q : ℝ × ℂ × ℂ, ∀ z, 2 * (HN Q N a s θ z).re = hq q z := by
  refine ⟨((2 * (N * (fieldC Q a / 2))).re, 2 * (N * (dz (fieldC Q) a * (s * exp (θ * I)))),
    2 * (N * (dz (dz (fieldC Q)) a * (s * exp (θ * I)) ^ 2 / 2))), fun z ↦ ?_⟩
  rw [hq, HN, ← add_re]
  have : ∀ w : ℂ, 2 * w.re = (2 * w).re := fun w ↦ by simp
  rw [this]; congr 1; ring

theorem hq_add (q q' : ℝ × ℂ × ℂ) (z : ℂ) : hq (q + q') z = hq q z + hq q' z := by
  simp only [hq, Prod.fst_add, Prod.snd_add, add_mul, add_re]; ring

theorem hq_const (r : ℝ) (z : ℂ) : hq (r, 0, 0) z = r := by simp [hq]

/-- (995-1001): on the preimage of `U`, `Ψ_N = ∫ subKer z w dμ_N(w) + Re(quadratic)`. -/
theorem exists_PsiN_eq (H : Near Q σ D c U) (hN : 0 < N) (a : ℂ) (θ : ℝ) :
    ∃ q : ℝ × ℂ × ℂ, ∀ z, chart a (scale c N) θ z ∈ U →
      PsiN Q σ N a (scale c N) θ z = subPot (resc σ N a (scale c N) θ) z + hq q z := by
  have := H.prob
  have hs := scale_pos H.c_pos hN
  set s := scale c N with hsd
  set μ := resc σ N a s θ with hμ
  obtain ⟨R, hR, hae⟩ := Potential.exists_ae_norm_le H.compact
  have hN0 : (0 : ℝ) ≤ 2 * N := by positivity
  -- the rescaled measure has bounded support
  have hμae : ∀ᵐ w ∂μ, ‖w‖ ≤ (R + ‖a‖) / s := by
    refine Measure.ae_smul_measure ?_ _
    refine (ae_map_iff measurable_chartInv.aemeasurable
      (measurableSet_le measurable_norm measurable_const)).2 ?_
    filter_upwards [hae] with W hW
    have h1 := norm_chart_sub_center a hs.le θ (chartInv a s θ W)
    rw [chart_chartInv hs.ne'] at h1
    rw [le_div_iff₀ hs, mul_comm, ← h1]
    exact (norm_sub_le _ _).trans (by linarith)
  obtain ⟨hci, q₁, hq₁⟩ := exists_integral_corr (μ := μ) (by positivity) hμae
  obtain ⟨q₂, hq₂⟩ := exists_two_re_HN Q N a s θ
  obtain ⟨l, hl⟩ := H.hatQ_eq
  refine ⟨(N * l + 2 * N * Real.log s, 0, 0) + q₁ - q₂, fun z hz ↦ ?_⟩
  have hlog := H.integrable_log hz
  have hne : ∀ᵐ W ∂σ, W ≠ chart a s θ z := by
    rw [ae_iff]; simpa using H.singleton hz
  have hpt : ∀ᵐ W ∂σ, Real.log ‖z - chartInv a s θ W‖ =
      Real.log ‖chart a s θ z - W‖ - Real.log s := by
    filter_upwards [hne] with W hW
    have h1 := norm_chart_sub a hs.le θ z (chartInv a s θ W)
    rw [chart_chartInv hs.ne'] at h1
    have h2 : ‖z - chartInv a s θ W‖ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h1
      exact hW (sub_eq_zero.1 (norm_eq_zero.1 h1)).symm
    rw [h1, Real.log_mul hs.ne' h2]; ring
  have hlm : AEStronglyMeasurable (fun w ↦ Real.log ‖z - w‖) (σ.map (chartInv a s θ)) :=
    (Real.measurable_log.comp (by fun_prop)).aestronglyMeasurable
  have hi1 : Integrable (fun w ↦ Real.log ‖z - w‖) (σ.map (chartInv a s θ)) := by
    rw [integrable_map_measure hlm measurable_chartInv.aemeasurable]
    exact (hlog.sub (integrable_const (Real.log s))).congr (hpt.mono fun W hW ↦ hW.symm)
  have hi2 : Integrable (fun w ↦ Real.log ‖z - w‖) μ := hi1.smul_measure ENNReal.ofReal_ne_top
  have e1 : ∫ w, Real.log ‖z - w‖ ∂μ =
      2 * N * (∫ W, Real.log ‖chart a s θ z - W‖ ∂σ - Real.log s) := by
    rw [hμ, resc, integral_smul_measure, ENNReal.toReal_ofReal hN0,
      integral_map measurable_chartInv.aemeasurable hlm, integral_congr_ae hpt,
      integral_sub hlog (integrable_const _)]
    simp
  have e2 : subPot μ z = ∫ w, Real.log ‖z - w‖ ∂μ - hq q₁ z := by
    rw [subPot, ← hq₁ z, ← integral_sub hi2 (hci z)]; rfl
  rw [PsiN, hq₂ z, hl _ hz, EReal.toReal_coe, e2, e1, hq_sub, hq_add, hq_const]
  ring

end AKMW.Limit

end
