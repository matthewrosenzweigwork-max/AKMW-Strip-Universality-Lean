module

public import AKMW.Lib.Limit.Support
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.SpecialFunctions.Integrability.Log

/-!
# The subtracted logarithmic kernel (997-1006)

`subKer z w = log |z - w| - 1_{|w| ≥ 1} (log |w| - Re (z / w + z² / (2 w²)))`, its bound
`O(|w|⁻³)` at infinity, and its uniform integrability on discs.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Limit

/-- The harmonic correction, zero for `|w| < 1`. -/
@[expose] noncomputable def corr (z w : ℂ) : ℝ :=
  {w : ℂ | 1 ≤ ‖w‖}.indicator
    (fun w ↦ Real.log ‖w‖ - (z * w⁻¹ + z ^ 2 * (2⁻¹ * w⁻¹ ^ 2)).re) w

/-- The kernel of (997-1001). -/
@[expose] noncomputable def subKer (z w : ℂ) : ℝ := Real.log ‖z - w‖ - corr z w

theorem measurableSet_one_le_norm : MeasurableSet {w : ℂ | 1 ≤ ‖w‖} :=
  measurableSet_le measurable_const measurable_norm

theorem measurable_corr (z : ℂ) : Measurable (corr z) := by
  unfold corr
  refine Measurable.indicator ?_ measurableSet_one_le_norm
  exact (Real.measurable_log.comp measurable_norm).sub (Complex.measurable_re.comp (by fun_prop))

theorem measurable_subKer (z : ℂ) : Measurable (subKer z) := by
  unfold subKer
  exact (Real.measurable_log.comp (by fun_prop)).sub (measurable_corr z)

theorem abs_corr_le {z w : ℂ} {r R : ℝ} (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ R) (hR : 0 ≤ R) :
    |corr z w| ≤ R + r + r ^ 2 := by
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  unfold corr
  by_cases h : w ∈ {w : ℂ | 1 ≤ ‖w‖}
  · rw [indicator_of_mem h]
    have h1 : (1 : ℝ) ≤ ‖w‖ := h
    have h2 : ‖w⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h1
    have h3 : |Real.log ‖w‖| ≤ R := by
      rw [abs_of_nonneg (Real.log_nonneg h1)]
      exact ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)).trans hw
    have h4 : |(z * w⁻¹ + z ^ 2 * (2⁻¹ * w⁻¹ ^ 2)).re| ≤ r + r ^ 2 := by
      refine (abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
      have h5 : ‖(2⁻¹ : ℂ)‖ ≤ 1 := by rw [norm_inv]; norm_num
      have h6 : ‖w⁻¹‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h2
      have h7 : ‖z‖ * ‖w⁻¹‖ ≤ r * 1 := by gcongr
      have h8 : ‖(2⁻¹ : ℂ)‖ * ‖w⁻¹‖ ^ 2 ≤ 1 * 1 := by gcongr
      have h9 : ‖z‖ ^ 2 * (‖(2⁻¹ : ℂ)‖ * ‖w⁻¹‖ ^ 2) ≤ r ^ 2 * (1 * 1) := by gcongr
      linarith
    exact (abs_sub _ _).trans (by linarith)
  · rw [indicator_of_notMem h, abs_zero]; positivity

/-- The bound at infinity (1006). -/
theorem abs_subKer_le {z w : ℂ} (h1 : 1 ≤ ‖w‖) (h2 : 2 * ‖z‖ ≤ ‖w‖) :
    |subKer z w| ≤ ‖z‖ ^ 3 * (‖w‖ ^ 3)⁻¹ := by
  have hw : w ≠ 0 := norm_pos_iff.1 (by linarith)
  have hw0 : 0 < ‖w‖ := by linarith
  set u := z * w⁻¹ with hu
  have hun : ‖u‖ = ‖z‖ / ‖w‖ := by rw [hu, norm_mul, norm_inv]; rfl
  have hu2 : ‖u‖ ≤ 1 / 2 := by rw [hun, div_le_iff₀ hw0]; linarith
  have hT := norm_log_sub_logTaylor_le 2 (z := -u) (by rw [norm_neg]; linarith)
  have hne : 1 + -u ≠ 0 := by
    intro h
    have : u = 1 := by linear_combination -h
    rw [this, norm_one] at hu2; norm_num at hu2
  have e1 : Real.log ‖z - w‖ = Real.log ‖w‖ + (log (1 + -u)).re := by
    rw [log_re, ← Real.log_mul hw0.ne' (norm_ne_zero_iff.2 hne), ← norm_mul, ← norm_neg (z - w)]
    congr 2
    rw [hu]; field_simp; ring
  have e2 : logTaylor (2 + 1) (-u) = -(z * w⁻¹ + z ^ 2 * (2⁻¹ * w⁻¹ ^ 2)) := by
    simp only [logTaylor_succ, logTaylor_zero, hu]; norm_num; ring
  have e3 : subKer z w = (log (1 + -u) - logTaylor (2 + 1) (-u)).re := by
    have : w ∈ {w : ℂ | 1 ≤ ‖w‖} := h1
    rw [subKer, corr, indicator_of_mem this, e1, e2, sub_re, neg_re]; ring
  rw [e3]
  refine (abs_re_le_norm _).trans (hT.trans ?_)
  rw [norm_neg]
  have h3 : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h4 : ‖u‖ ^ 3 = ‖z‖ ^ 3 * (‖w‖ ^ 3)⁻¹ := by rw [hun, div_pow]; rfl
  rw [← h4]
  have h5 : 0 ≤ ‖u‖ ^ 3 := by positivity
  have h6 := mul_le_mul_of_nonneg_left h3 h5
  norm_num
  linarith

/-! ### Uniform integrability of the logarithm -/

theorem lintegral_log_ne_top (R : ℝ) :
    ∫⁻ u in closedBall (0 : ℂ) R, ‖Real.log ‖u‖‖ₑ ∂area ≠ ⊤ :=
  ((TauCeti.locallyIntegrable_log_norm (E := ℂ) (μ := area)).integrableOn_isCompact
    (isCompact_closedBall 0 R)).2.ne

theorem tendsto_lintegral_log_sub (R : ℝ) :
    Tendsto (fun M : ℕ ↦ ∫⁻ u in closedBall (0 : ℂ) R, (‖Real.log ‖u‖‖ₑ - M) ∂area)
      atTop (𝓝 0) := by
  have h := tendsto_lintegral_of_dominated_convergence (μ := area.restrict (closedBall (0 : ℂ) R))
    (F := fun (M : ℕ) (u : ℂ) ↦ ‖Real.log ‖u‖‖ₑ - M) (f := fun _ ↦ 0)
    (fun u ↦ ‖Real.log ‖u‖‖ₑ) (fun M ↦ by
      exact ((Real.measurable_log.comp measurable_norm).eNorm).sub measurable_const)
    (fun M ↦ Eventually.of_forall fun u ↦ tsub_le_self) (lintegral_log_ne_top R)
    (Eventually.of_forall fun u ↦ ?_)
  · simpa using h
  · obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (r := ‖Real.log ‖u‖‖ₑ) eNorm_ne_top
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop M] with m hm
    exact (tsub_eq_zero_of_le (hM.le.trans (by exact_mod_cast hm))).symm

/-- A bounded density with small mass on a disc has a small subtracted potential there. -/
theorem exists_lintegral_subKer_le (r R : ℝ) (hR : 0 ≤ R) (C : ℝ≥0∞) (hC : C ≠ ⊤) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ δ > 0, ∀ z : ℂ, ‖z‖ ≤ r → ∀ h : ℂ → ℝ≥0∞, AEMeasurable h area →
      (∀ w ∈ ball (0 : ℂ) R, h w ≤ C) → ∫⁻ w in ball 0 R, h w ∂area ≤ δ →
      ∫⁻ w in ball 0 R, ‖subKer z w‖ₑ * h w ∂area ≤ ε := by
  have h1 : Tendsto (fun M : ℕ ↦ C * ∫⁻ u in closedBall (0 : ℂ) (r + R),
      (‖Real.log ‖u‖‖ₑ - M) ∂area) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (tendsto_lintegral_log_sub (r + R)) (Or.inr hC)
  obtain ⟨M, hM⟩ := (h1.eventually_le_const (ENNReal.half_pos hε.ne')).exists
  set A : ℝ≥0∞ := M + ENNReal.ofReal (R + r + r ^ 2) with hA
  have hAt : A ≠ ⊤ := by simp [hA]
  refine ⟨ε / 2 / (A + 1), ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' (by simp [hAt]), ?_⟩
  intro z hz h hm hb hδ
  have hp : ∀ w ∈ ball (0 : ℂ) R, ‖subKer z w‖ₑ * h w ≤
      A * h w + C * (closedBall (0 : ℂ) (r + R)).indicator (fun u ↦ ‖Real.log ‖u‖‖ₑ - M) (z - w) := by
    intro w hw
    have hwR : ‖w‖ ≤ R := (mem_ball_zero_iff.1 hw).le
    have hmem : z - w ∈ closedBall (0 : ℂ) (r + R) :=
      mem_closedBall_zero_iff.2 ((norm_sub_le _ _).trans (add_le_add hz hwR))
    rw [indicator_of_mem hmem]
    have h2 : ‖subKer z w‖ₑ ≤ A + (‖Real.log ‖z - w‖‖ₑ - M) := by
      calc ‖subKer z w‖ₑ ≤ ‖Real.log ‖z - w‖‖ₑ + ‖corr z w‖ₑ := eNorm_sub_le
        _ ≤ (M + (‖Real.log ‖z - w‖‖ₑ - M)) + ENNReal.ofReal (R + r + r ^ 2) := by
            gcongr
            · exact le_add_tsub
            · rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (abs_corr_le hz hwR hR)
        _ = _ := by rw [hA]; ring
    calc _ ≤ (A + (‖Real.log ‖z - w‖‖ₑ - M)) * h w := by gcongr
      _ = A * h w + h w * (‖Real.log ‖z - w‖‖ₑ - M) := by ring
      _ ≤ _ := by gcongr; exact hb w hw
  have hmeas : Measurable ((closedBall (0 : ℂ) (r + R)).indicator
      fun u ↦ ‖Real.log ‖u‖‖ₑ - (M : ℝ≥0∞)) :=
    (((Real.measurable_log.comp measurable_norm).eNorm).sub measurable_const).indicator
      isClosed_closedBall.measurableSet
  calc _ ≤ ∫⁻ w in ball 0 R, (A * h w + C * (closedBall (0 : ℂ) (r + R)).indicator
          (fun u ↦ ‖Real.log ‖u‖‖ₑ - M) (z - w)) ∂area := setLIntegral_mono' measurableSet_ball hp
    _ = A * ∫⁻ w in ball 0 R, h w ∂area + C * ∫⁻ w in ball 0 R,
          (closedBall (0 : ℂ) (r + R)).indicator (fun u ↦ ‖Real.log ‖u‖‖ₑ - M) (z - w) ∂area := by
        rw [lintegral_add_left' (hm.restrict.const_mul A), lintegral_const_mul' _ _ hAt,
          lintegral_const_mul' _ _ hC]
    _ ≤ A * (ε / 2 / (A + 1)) + C * ∫⁻ w,
          (closedBall (0 : ℂ) (r + R)).indicator (fun u ↦ ‖Real.log ‖u‖‖ₑ - M) (z - w) ∂area := by
        gcongr; exact Measure.restrict_le_self
    _ ≤ ε / 2 + ε / 2 := by
        gcongr
        · calc _ ≤ (A + 1) * (ε / 2 / (A + 1)) := by gcongr; exact le_self_add
            _ ≤ _ := ENNReal.mul_div_le
        · rw [lintegral_sub_left_eq_self (μ := area) (fun u ↦ (closedBall (0 : ℂ) (r + R)).indicator
              (fun u ↦ ‖Real.log ‖u‖‖ₑ - (M : ℝ≥0∞)) u) z,
            lintegral_indicator isClosed_closedBall.measurableSet]
          exact hM
    _ = ε := ENNReal.add_halves ε

end AKMW.Limit

end
