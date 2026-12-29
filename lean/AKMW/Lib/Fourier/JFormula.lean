module

public import AKMW.Lib.Fourier.Weight
public import AKMW.Defs.Gam
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Formulas for `J_λ` (543-551, 561-565)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate Pointwise

public section

namespace AKMW.Fourier

variable {S : Set ℝ} {lam : ℝ≥0∞}

/-- `γ` on the real line. -/
@[expose] noncomputable def rgam (x : ℝ) : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)

theorem gam_ofReal (x : ℝ) : gam x = (rgam x : ℂ) := by
  rw [gam, rgam]
  push_cast; rfl

theorem rgam_pos (x : ℝ) : 0 < rgam x := by
  unfold rgam
  positivity

theorem rgam_neg (x : ℝ) : rgam (-x) = rgam x := by simp [rgam]

@[fun_prop]
theorem continuous_rgam : Continuous rgam := by
  unfold rgam
  fun_prop

@[fun_prop]
theorem differentiable_gam : Differentiable ℂ gam := by
  unfold gam
  fun_prop

@[fun_prop]
theorem continuous_gam : Continuous gam := differentiable_gam.continuous

theorem integrable_rgam : Integrable rgam := by
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹).congr (ae_of_all _ fun x ↦ ?_)
  simp only [rgam]
  congr 2; ring

theorem integral_rgam : ∫ x, rgam x = 1 := by
  have h := integral_gaussian (1 / 2)
  have h1 : ∫ x, rgam x = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, Real.exp (-(1 / 2) * x ^ 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [rgam]
    congr 2; ring
  rw [h1, h, show Real.pi / (1 / 2) = 2 * Real.pi by ring]
  exact inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne'

theorem gam_sub_eq (u : ℂ) (t : ℝ) : gam (u - t) =
    (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * exp (-(1 / 2) * t ^ 2 + u * t + -u ^ 2 / 2) := by
  rw [gam]
  congr 2; ring

theorem integrable_gam_sub (u : ℂ) : Integrable fun t : ℝ ↦ gam (u - t) := by
  simp only [gam_sub_eq]
  exact (integrable_cexp_quadratic' (b := -(1 / 2)) (by norm_num) u (-u ^ 2 / 2)).const_mul _

/-- `∫ γ(u - t) dt = 1` for complex `u`. -/
theorem integral_gam_sub (u : ℂ) : ∫ t : ℝ, gam (u - t) = 1 := by
  have h2 : ((Real.pi : ℂ) / -(-(1 / 2))) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
    push_cast
    congr 1; ring
  simp only [gam_sub_eq]
  rw [integral_const_mul, integral_cexp_quadratic (by norm_num), h2,
    show -u ^ 2 / 2 - u ^ 2 / (4 * -(1 / 2)) = 0 by ring, exp_zero, mul_one]
  exact inv_mul_cancel₀ (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne')

theorem J_of_ne_top (S : Set ℝ) (h : lam ≠ ⊤) (t : ℝ) : J S lam t =
    ∫ x : ℝ, Real.exp (2 * t * x - 2 * x ^ 2 + 2 * (1 - lam.toReal) * dI S x ^ 2) := by
  have := continuous_dI S
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (by fun_prop : Continuous _).aestronglyMeasurable]
  simp only [J, eJ, h, ite_false]

theorem J_top (S : Set ℝ) (t : ℝ) :
    J S ⊤ t = ∫ x in S, Real.exp (2 * t * x - 2 * x ^ 2) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (by fun_prop : Continuous _).aestronglyMeasurable]
  simp only [J, eJ, ite_true]

theorem exp_eq_rgam (t x : ℝ) : Real.exp (2 * t * x - 2 * x ^ 2) =
    Real.sqrt (2 * Real.pi) * Real.exp (t ^ 2 / 2) * rgam (t - 2 * x) := by
  have : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [rgam, mul_mul_mul_comm, mul_inv_cancel₀ this, one_mul, ← Real.exp_add]
  congr 1; ring

theorem sqrt_two_pi_half : Real.sqrt (2 * Real.pi) / 2 = Real.sqrt (Real.pi / 2) := by
  rw [show 2 * Real.pi = 2 ^ 2 * (Real.pi / 2) by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num), mul_div_cancel_left₀ _ two_ne_zero]

theorem integral_rgam_comp (t : ℝ) : ∫ x, rgam (t - 2 * x) = 1 / 2 := by
  have h := Measure.integral_comp_mul_left (fun x ↦ rgam (t - x)) 2
  rw [h, integral_sub_left_eq_self rgam volume t, integral_rgam]
  norm_num

/-- `J_1(t) = √(π/2) e^{t²/2}` (546). -/
theorem J_one (S : Set ℝ) (t : ℝ) :
    J S 1 t = Real.sqrt (Real.pi / 2) * Real.exp (t ^ 2 / 2) := by
  rw [J_of_ne_top S ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, sub_self, mul_zero, zero_mul, add_zero, exp_eq_rgam]
  rw [integral_const_mul, integral_rgam_comp, ← sqrt_two_pi_half]
  ring

theorem J_one_pos (S : Set ℝ) (t : ℝ) : 0 < J S 1 t := by
  rw [J_one]
  have := Real.pi_pos
  positivity

theorem setIntegral_comp_two_mul (hS : MeasurableSet S) (F : ℝ → ℝ) :
    ∫ x in S, F (2 * x) = (∫ u in (fun u : ℝ ↦ 2 * u) '' S, F u) / 2 := by
  have hSm : MeasurableSet ((fun u : ℝ ↦ 2 * u) '' S) :=
    (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).measurableEmbedding.measurableSet_image.2 hS
  rw [← integral_indicator hS, ← integral_indicator hSm]
  have h := Measure.integral_comp_mul_left (((fun u : ℝ ↦ 2 * u) '' S).indicator F) 2
  have h1 : ∀ x : ℝ, ((fun u : ℝ ↦ 2 * u) '' S).indicator F (2 * x) =
      S.indicator (fun x ↦ F (2 * x)) x := fun x ↦ by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem (mem_image_of_mem _ hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem]
      rintro ⟨y, hy, hxy⟩
      exact hx (by rwa [mul_left_cancel₀ two_ne_zero hxy] at hy)
  simp only [h1] at h
  rw [h]
  norm_num
  ring

/-- `J_∞(t) = J_1(t) ∫_{2I} γ(t - u) du` (547). -/
theorem J_top_eq (hS : MeasurableSet S) (t : ℝ) :
    J S ⊤ t = J S 1 t * ∫ u in (fun u : ℝ ↦ 2 * u) '' S, rgam (t - u) := by
  rw [J_top, J_one, ← sqrt_two_pi_half]
  simp only [exp_eq_rgam]
  rw [integral_const_mul, setIntegral_comp_two_mul hS fun u ↦ rgam (t - u)]
  ring

/-- `J` in the variable `u = 2x` (561-565). -/
theorem J_change (S : Set ℝ) (hlam : lam ≠ ⊤) (t : ℝ) :
    2 * Real.exp (-t ^ 2 / 2) * J S lam t =
      ∫ u : ℝ, Real.exp (-(u - t) ^ 2 / 2 +
        (1 - lam.toReal) / 2 * infDist u ((fun x ↦ 2 * x) '' S) ^ 2) := by
  have h := Measure.integral_comp_mul_left (fun u : ℝ ↦ Real.exp (-(u - t) ^ 2 / 2 +
        (1 - lam.toReal) / 2 * infDist u ((fun x ↦ 2 * x) '' S) ^ 2)) 2
  have hd (x : ℝ) : infDist (2 * x) ((fun x ↦ 2 * x) '' S) = 2 * dI S x := by
    have := infDist_smul₀ (2 : ℝ) S x
    rw [Real.norm_of_nonneg zero_le_two] at this
    exact this
  rw [J_of_ne_top S hlam, mul_assoc, ← integral_const_mul]
  have h2 : ∀ x : ℝ, Real.exp (-t ^ 2 / 2) *
      Real.exp (2 * t * x - 2 * x ^ 2 + 2 * (1 - lam.toReal) * dI S x ^ 2) =
      Real.exp (-(2 * x - t) ^ 2 / 2 +
        (1 - lam.toReal) / 2 * infDist (2 * x) ((fun x ↦ 2 * x) '' S) ^ 2) := fun x ↦ by
    rw [hd, ← Real.exp_add]
    congr 1; ring
  simp only [h2]
  rw [h, abs_of_pos (by norm_num), smul_eq_mul, mul_inv_cancel_left₀ two_ne_zero]

end AKMW.Fourier

end
