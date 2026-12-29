module

public import AKMW.Lib.Fourier.TestLaplace

/-!
# The unitary Fourier transform on `L²(ℝ)`

For `h ∈ L²(ℝ)` there is `β ∈ L²` of the same norm, paired with test functions as `ĥ`, and `h` is the
inverse Fourier integral of `β` if `β ∈ L¹`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate ContDiff FourierTransform SchwartzMap

public section

namespace AKMW.Fourier

variable {η h : ℝ → ℂ}

theorem sqrt_two_pi_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
  ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'

theorem sqrt_two_pi_sq : (Real.sqrt (2 * Real.pi) : ℂ) * Real.sqrt (2 * Real.pi) = 2 * Real.pi := by
  rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast; rfl

theorem integral_comp_two_pi (F : ℝ → ℂ) :
    (2 * Real.pi : ℂ) * ∫ s : ℝ, F (2 * Real.pi * s) = ∫ t, F t := by
  rw [Measure.integral_comp_mul_left, abs_of_pos (by positivity), real_smul, ← mul_assoc]
  push_cast
  rw [mul_inv_cancel₀ (by exact_mod_cast Real.two_pi_pos.ne'), one_mul]

/-- The Fourier transform `β` of `h ∈ L²(ℝ)`, with phase `e^{-iyt}` and the unitary
normalization: it has the norm of `h`, it is the distributional transform (tested with
`laplaceU η`), and if `β` is integrable, the inversion formula holds almost everywhere. -/
theorem exists_l2_fourier (hh : MemLp h 2) :
    ∃ β : ℝ → ℂ, Measurable β ∧ ∫⁻ t, ‖β t‖ₑ ^ 2 = ∫⁻ y, ‖h y‖ₑ ^ 2 ∧
      (∀ η : ℝ → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η →
        ∫ y : ℝ, h y * laplaceU η (y * I) = ∫ t, β t * η t) ∧
      (Integrable β → ∀ᵐ y : ℝ, h y =
        (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ t : ℝ, exp (t * (y * I)) * β t) := by
  have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hs := sqrt_two_pi_ne
  set v : Lp ℂ 2 (volume : Measure ℝ) := hh.toLp h with hv
  set u : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 v with hu
  have hum : Measurable (u : ℝ → ℂ) := (Lp.stronglyMeasurable u).measurable
  set β : ℝ → ℂ := fun t ↦ (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * u ((2 * Real.pi)⁻¹ * t) with hβ
  have huβ (s : ℝ) : u s = Real.sqrt (2 * Real.pi) * β (2 * Real.pi * s) := by
    simp only [hβ]
    rw [mul_inv_cancel_left₀ hs, inv_mul_cancel_left₀ hp.ne']
  refine ⟨β, by fun_prop, ?_, fun η hη hc ↦ ?_, fun hi ↦ ?_⟩
  · have h1 : ∫⁻ s, ‖u s‖ₑ ^ 2 = ∫⁻ y, ‖h y‖ₑ ^ 2 := by
      rw [← eLpNorm_two_sq hum.aestronglyMeasurable, ← eLpNorm_two_sq hh.aestronglyMeasurable, hu, Lp.eLpNorm_fourier_eq, hv, Lp.eNorm_toLp]
    have h2 := Measure.lintegral_comp_mul_add volume (fun s ↦ ‖u s‖ₑ ^ 2) (inv_ne_zero hp.ne') 0
    simp only [add_zero, inv_inv, abs_of_pos hp] at h2
    have h3 : ‖(Real.sqrt (2 * Real.pi) : ℂ)⁻¹‖ₑ ^ 2 = ENNReal.ofReal (2 * Real.pi)⁻¹ := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_inv, norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hp.le]
    simp only [hβ, eNorm_mul, mul_pow, h3]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h2, h1, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one, one_mul]
  · -- the rescaled test function
    have hψ : ContDiff ℝ ∞ fun s : ℝ ↦ (2 * Real.pi : ℂ) * η (2 * Real.pi * s) := by fun_prop
    have hψc : HasCompactSupport fun s : ℝ ↦ (2 * Real.pi : ℂ) * η (2 * Real.pi * s) :=
      (hc.comp_homeomorph (Homeomorph.mulLeft₀ (2 * Real.pi) hp.ne')).mul_left
    set ψ : 𝓢(ℝ, ℂ) := hψc.toSchwartzMap hψ with hψdef
    have hψa (s : ℝ) : ψ s = (2 * Real.pi : ℂ) * η (2 * Real.pi * s) := rfl
    have hFψ (y : ℝ) : 𝓕 ψ y = Real.sqrt (2 * Real.pi) * laplaceU η (y * I) := by
      rw [SchwartzMap.fourier_coe, fourier_eq_line, laplaceU, mul_inv_cancel_left₀ hs,
        ← integral_comp_two_pi fun t ↦ exp (-(y * I * t)) * η t, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      simp only [hψa]
      rw [mul_left_comm]
      congr 3
      push_cast; ring
    have key := congrArg (fun T ↦ T ψ) (Lp.fourier_toTemperedDistribution_eq v)
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
      smul_eq_mul] at key
    have hL : ∫ y : ℝ, h y * laplaceU η (y * I) =
        (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ y, 𝓕 ψ y * v y := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hh.coeFn_toLp] with y hy
      rw [hv, hy, hFψ, ← mul_assoc, inv_mul_cancel_left₀ hs, mul_comm]
    have hR : ∫ t, β t * η t = (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ s, ψ s * u s := by
      rw [← integral_comp_two_pi, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      simp only [hψa, huβ]
      field_simp
    rw [hL, hR]
    exact congrArg _ key
  · have hui : Integrable (u : ℝ → ℂ) := by
      refine ((hi.comp_mul_left' hp.ne').const_mul (Real.sqrt (2 * Real.pi) : ℂ)).congr
        (ae_of_all _ fun s ↦ (huβ s).symm)
    have h1 := hui.coeFn_fourierInv_toLp (Lp.memLp u)
    rw [Lp.toLp_coeFn, hu, FourierTransform.fourierInv_fourier_eq] at h1
    filter_upwards [h1, hh.coeFn_toLp] with y hy hy'
    rw [← hy', ← hv, hy, Real.fourierInv_eq_fourier_neg, fourier_eq_line,
      ← integral_comp_two_pi fun t ↦ exp (t * (y * I)) * β t,
      ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    simp only
    rw [← hu, huβ, show (2 * Real.pi : ℂ) = Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) from
      sqrt_two_pi_sq.symm]
    have : exp (s * ((-(2 * Real.pi) * -y : ℝ) * I)) =
        exp (((2 * Real.pi * s : ℝ) : ℂ) * (y * I)) := by
      congr 1; push_cast; ring
    rw [this]
    field_simp

end AKMW.Fourier

end
