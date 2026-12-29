module

public import AKMW.Lib.Fourier.Kernel
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Values at the edge of a half plane (569-578)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Fourier

/-- The Gaussian tail `∫_t^∞ γ`. -/
@[expose] noncomputable def gtail (t : ℝ) : ℝ := ∫ u in Ioi t, rgam u

theorem gtail_eq (t : ℝ) : gtail t = gtail 0 - ∫ u in (0 : ℝ)..t, rgam u := by
  have := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := t)
    integrable_rgam.integrableOn integrable_rgam.integrableOn
  rw [gtail, gtail, ← this]
  ring

theorem setIntegral_Iic_rgam : ∫ u in Iic (0 : ℝ), rgam u = 1 / 2 := by
  have h1 := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) integrable_rgam.integrableOn
    integrable_rgam.integrableOn
  have h2 := integral_comp_neg_Ioi 0 rgam
  simp only [rgam_neg, neg_zero] at h2
  rw [integral_rgam, h2] at h1
  linarith

theorem gtail_zero : gtail 0 = 1 / 2 := by
  have h2 := integral_comp_neg_Ioi 0 rgam
  simp only [rgam_neg, neg_zero] at h2
  rw [gtail, h2, setIntegral_Iic_rgam]

theorem hasDerivAt_gtail (t : ℝ) : HasDerivAt gtail (-rgam t) t := by
  have h := (intervalIntegral.integral_hasDerivAt_right (continuous_rgam.intervalIntegrable 0 t)
    (continuous_rgam.stronglyMeasurableAtFilter _ _) continuous_rgam.continuousAt).const_sub (gtail 0)
  exact h.congr_of_eventuallyEq (Eventually.of_forall gtail_eq)

theorem continuous_gtail : Continuous gtail :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_gtail t).continuousAt

theorem half_le_gtail {t : ℝ} (ht : t ≤ 0) : 1 / 2 ≤ gtail t := by
  rw [← gtail_zero]
  exact setIntegral_mono_set integrable_rgam.integrableOn (ae_of_all _ fun u ↦ (rgam_pos u).le)
    (ae_of_all _ fun _ h ↦ Ioi_subset_Ioi ht h)

theorem tendsto_gtail_atBot : Tendsto gtail atBot (𝓝 1) := by
  have h := intervalIntegral_tendsto_integral_Iic 0 integrable_rgam.integrableOn
    (tendsto_id (α := ℝ) (x := atBot))
  have h2 : gtail = fun t ↦ gtail 0 + ∫ u in t..0, rgam u := by
    funext t
    rw [gtail_eq, intervalIntegral.integral_symm t 0]
    ring
  rw [h2, show (1 : ℝ) = gtail 0 + ∫ u in Iic (0 : ℝ), rgam u by
    rw [gtail_zero, setIntegral_Iic_rgam]; norm_num]
  exact h.const_add _

theorem integrable_rgam_div_gtail (x : ℝ) :
    IntegrableOn (fun t ↦ rgam (x - t) / gtail t) (Iic 0) := by
  have hi : Integrable fun t ↦ 2 * rgam (x - t) := (integrable_rgam.comp_sub_left x).const_mul 2
  have hm : Measurable fun t ↦ rgam (x - t) / gtail t :=
    (by fun_prop : Continuous fun t ↦ rgam (x - t)).measurable.div continuous_gtail.measurable
  refine hi.integrableOn.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  have h1 := half_le_gtail ht
  have h2 : 0 < gtail t := by linarith
  have h3 := rgam_pos (x - t)
  rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ h2]
  nlinarith

/-- (eq:edge), 575-578: `∫_{-∞}^0 γ / F = log 2`. -/
theorem integral_rgam_div_gtail : ∫ t in Iic (0 : ℝ), rgam t / gtail t = Real.log 2 := by
  have hpos : ∀ t ≤ 0, 0 < gtail t := fun t ht ↦ by linarith [half_le_gtail ht]
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := 0) (f := fun t ↦ -Real.log (gtail t))
    (f' := fun t ↦ rgam t / gtail t) (m := 0) (fun t ht ↦ by
      have := ((hasDerivAt_gtail t).log (hpos t ht).ne').fun_neg
      rwa [neg_div, neg_neg] at this) (by
      have := integrable_rgam_div_gtail 0
      simpa only [zero_sub, rgam_neg] using this) (by
      have := ((Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_gtail_atBot).neg
      simpa using this)
  rw [h, gtail_zero, one_div, Real.log_inv]
  ring

theorem J_top_halfPlane (t : ℝ) : J (Iic 0) ⊤ t = J (Iic 0) 1 t * gtail t := by
  rw [J_top_eq measurableSet_Iic, image_mul_left_Iic two_pos, mul_zero, gtail]
  congr 1
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioi,
    ← integral_sub_left_eq_self _ volume t]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton t)] with u hu
  have hu : u ≠ t := hu
  simp only [indicator, mem_Iic, mem_Ioi, sub_nonpos, sub_sub_cancel, hu.symm.le_iff_lt]

/-- The hard wall one-point function of the half plane inside the wall (569-578). -/
theorem Kker_halfPlane_top {x : ℝ} (hx : x ≤ 0) :
    Kker (Iic 0) ⊤ x x = ((∫ t in Iic (0 : ℝ), rgam (2 * x - t) / gtail t : ℝ) : ℂ) := by
  rw [Kker_top, ite_eq_left (by simpa using hx), ginibre_self, one_mul, freq_Iic, mul_zero,
    ← integral_complex_ofReal, integral_Iic_eq_integral_Iio]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only
  rw [J_top_halfPlane, div_mul_cancel_left₀ (J_one_pos _ t).ne', conj_ofReal, div_eq_mul_inv,
    ofReal_mul, ← gam_ofReal]
  push_cast
  congr 2; ring

theorem tendsto_Kker_halfPlane_top :
    Tendsto (fun x : ℝ ↦ (Kker (Iic 0) ⊤ x x).re) (𝓝[<] 0) (𝓝 (Real.log 2)) := by
  have key : Tendsto (fun x : ℝ ↦ ∫ t in Iic (0 : ℝ), rgam (2 * x - t) / gtail t) (𝓝[<] 0)
      (𝓝 (∫ t in Iic (0 : ℝ), rgam t / gtail t)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp 2 * Real.exp (-(1 / 4) * t ^ 2)))) ?_ ?_
      ?_ ?_
    · exact Eventually.of_forall fun x ↦ (integrable_rgam_div_gtail (2 * x)).aestronglyMeasurable
    · have h1 : ∀ᶠ x : ℝ in 𝓝[<] 0, -1 < x :=
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
      filter_upwards [h1, self_mem_nhdsWithin] with x hx hx0
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      have h1 := half_le_gtail ht
      have h2 : 0 < gtail t := by linarith
      have h3 := rgam_pos (2 * x - t)
      have h4 : rgam (2 * x - t) ≤
          (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp 2 * Real.exp (-(1 / 4) * t ^ 2)) := by
        rw [rgam, ← Real.exp_add]
        gcongr
        have hx0 : x < 0 := hx0
        nlinarith [sq_nonneg (4 * x - t)]
      rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ h2]
      nlinarith
    · exact ((((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _).const_mul
        _).const_mul _).integrableOn
    · refine ae_of_all _ fun t ↦ ?_
      have hc : Continuous fun x : ℝ ↦ rgam (2 * x - t) / gtail t := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))
      simpa only [mul_zero, zero_sub, rgam_neg] using this
  rw [integral_rgam_div_gtail] at key
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Kker_halfPlane_top (le_of_lt hx), ofReal_re]

theorem edge_values :
    Kker (Iic 0) 1 0 0 = 1 / 2 ∧
    ∫ t : ℝ in Iic 0, gam t / (∫ u : ℝ in Ioi t, gam u) = (Real.log 2 : ℂ) ∧
    Tendsto (fun x : ℝ ↦ (Kker (Iic 0) ⊤ x x).re) (𝓝[<] 0) (𝓝 (Real.log 2)) := by
  refine ⟨?_, ?_, tendsto_Kker_halfPlane_top⟩
  · have h (t : ℝ) : gam (0 + conj 0 - t) = (rgam t : ℂ) := by
      rw [map_zero, add_zero, ← rgam_neg, ← gam_ofReal]
      push_cast
      rw [zero_sub]
    rw [Kker_halfPlane, ginibre_self, one_mul]
    simp only [h]
    rw [integral_complex_ofReal, setIntegral_Iic_rgam]
    norm_num
  · simp only [gam_ofReal]
    rw [← integral_rgam_div_gtail, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only
    rw [integral_complex_ofReal, ← ofReal_div, gtail]

end AKMW.Fourier

end
