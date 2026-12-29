module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Plancherel on vertical lines

`∫ |∫ e^{iyt} h(t) dt|² dy = 2π ∫ |h|²` for `h ∈ L¹ ∩ L²`, and Tonelli in the coordinates `x + iy`.
-/

open MeasureTheory Filter Topology Set Complex
open scoped ENNReal ComplexConjugate FourierTransform

public section

namespace AKMW.Fourier

theorem eLpNorm_two_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero hf
  simpa using this

theorem memLp_two_iff {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) : MemLp f 2 μ ↔ ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ⊤ := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, ← eLpNorm_two_sq hf]
  exact ⟨fun h ↦ ENNReal.pow_lt_top h,
    fun h ↦ (ENNReal.pow_lt_top_iff.1 h).resolve_right two_ne_zero⟩

theorem fourier_eq_line (h : ℝ → ℂ) (ξ : ℝ) :
    𝓕 h ξ = ∫ t : ℝ, exp (t * ((-(2 * Real.pi) * ξ : ℝ) * I)) * h t := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [smul_eq_mul]
  congr 2
  push_cast
  ring

/-- Plancherel for the integral `∫ e^{ity} h(t) dt`, with `h` integrable and square integrable. -/
theorem lintegral_sq_line {h : ℝ → ℂ} (h1 : Integrable h) (h2 : MemLp h 2) :
    ∫⁻ y : ℝ, ‖∫ t : ℝ, exp (t * (y * I)) * h t‖ₑ ^ 2 =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ t, ‖h t‖ₑ ^ 2 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have h3 : eLpNorm (𝓕 h) 2 volume ^ 2 = eLpNorm h 2 volume ^ 2 := by
    rw [h1.eLpNorm_fourier_two_eq h2]
  rw [eLpNorm_two_sq h1.continuous_fourier.aestronglyMeasurable,
    eLpNorm_two_sq h1.aestronglyMeasurable] at h3
  rw [← h3]
  simp only [fourier_eq_line]
  have := Measure.lintegral_comp_mul_add volume
    (fun y : ℝ ↦ ‖∫ t : ℝ, exp (t * (y * I)) * h t‖ₑ ^ 2) (neg_ne_zero.2 hpi.ne') 0
  simp only [add_zero] at this
  rw [this, ← mul_assoc, ← ENNReal.ofReal_mul hpi.le, inv_neg, abs_neg, abs_of_pos (inv_pos.2 hpi),
    mul_inv_cancel₀ hpi.ne', ENNReal.ofReal_one, one_mul]

/-- Tonelli on `ℂ` in the coordinates `x + iy`. -/
theorem lintegral_complex {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z = ∫⁻ x : ℝ, ∫⁻ y : ℝ, F (x + y * I) := by
  rw [← (volume_preserving_equiv_real_prod.symm measurableEquivRealProd).lintegral_comp_emb
    measurableEquivRealProd.symm.measurableEmbedding, Measure.volume_eq_prod, lintegral_prod]
  · refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
    congr 1
    rw [measurableEquivRealProd_symm_apply]
    exact Complex.mk_eq_add_mul_I _ _
  · exact (hF.comp measurableEquivRealProd.symm.measurable).aemeasurable

end AKMW.Fourier

end
