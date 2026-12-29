module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Basic
public import TauCeti.MeasureTheory.Measure.Prod.Diagonal
public import TauCeti.Analysis.SpecialFunctions.Integrability.Log
public import AKMW.Lib.Potential.FiniteParts

/-!
# The logarithmic kernel against measures of bounded density

`∫_{B_R} |log |z - w|| dz` is bounded for `w ∈ B_R`; hence the kernel is integrable against
products of a finite measure on a ball with a measure of bounded density on that ball.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Potential

theorem measurable_log_norm_sub :
    Measurable fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖ :=
  (measurable_fst.sub measurable_snd).norm.log

/-- The local `L¹` norm of the logarithm centered in a ball is bounded uniformly in the center. -/
theorem exists_lintegral_log_le (R : ℝ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ w : ℂ, ‖w‖ ≤ R →
    ∫⁻ z in closedBall (0 : ℂ) R, ‖Real.log ‖w - z‖‖ₑ ≤ C := by
  set f : ℂ → ℝ≥0∞ := (closedBall (0 : ℂ) (2 * R)).indicator fun u ↦ ‖Real.log ‖u‖‖ₑ with hf
  refine ⟨∫⁻ u, f u, ?_, fun w hw ↦ ?_⟩
  · rw [hf, lintegral_indicator measurableSet_closedBall]
    exact ((TauCeti.locallyIntegrable_log_norm (E := ℂ) (μ := volume)).integrableOn_isCompact
      (isCompact_closedBall _ _)).2.ne
  · rw [← lintegral_indicator measurableSet_closedBall, ← lintegral_sub_right_eq_self f w]
    refine lintegral_mono fun z ↦ ?_
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · rw [indicator_of_mem hz]
      have h1 : z - w ∈ closedBall (0 : ℂ) (2 * R) := by
        rw [mem_closedBall_zero_iff] at hz ⊢
        exact (norm_sub_le z w).trans (by linarith)
      rw [hf, indicator_of_mem h1, norm_sub_rev]
    · rw [indicator_of_notMem hz]; exact zero_le

/-- The logarithm is integrable on the product of a finite measure on a ball and a measure of
bounded density on it. -/
theorem integrable_log_prod {μ ν : Measure ℂ} [IsFiniteMeasure μ] [SFinite ν] {R : ℝ} {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hν : ν ≤ c • volume.restrict (closedBall 0 R)) (hμ : ∀ᵐ w ∂μ, ‖w‖ ≤ R) :
    Integrable (fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖) (μ.prod ν) := by
  obtain ⟨C, hC, hb⟩ := exists_lintegral_log_le R
  refine ⟨measurable_log_norm_sub.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ measurable_log_norm_sub.eNorm.aemeasurable]
  have h1 : ∫⁻ w, ∫⁻ z, ‖Real.log ‖w - z‖‖ₑ ∂ν ∂μ ≤ ∫⁻ _, c * C ∂μ := by
    refine lintegral_mono_ae (hμ.mono fun w hw ↦ ?_)
    refine (lintegral_mono' hν le_rfl).trans ?_
    rw [lintegral_smul_measure, smul_eq_mul]
    gcongr; exact hb w hw
  refine h1.trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hc.lt_top hC.lt_top) (measure_lt_top _ _)

/-- The logarithm centered at any point is integrable against a measure of bounded density on a
ball. -/
theorem integrable_log_of_le {ν : Measure ℂ} {R : ℝ} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hν : ν ≤ c • volume.restrict (closedBall 0 R)) (w : ℂ) :
    Integrable (fun z ↦ Real.log ‖w - z‖) ν := by
  have h1 := (TauCeti.locallyIntegrable_log_norm_sub (μ := (volume : Measure ℂ)) w).integrableOn_isCompact
    (isCompact_closedBall (0 : ℂ) R)
  exact (h1.smul_measure hc).mono_measure hν

/-- Exchange of the variables. -/
theorem integrable_log_prod_swap {μ ν : Measure ℂ} [SFinite μ] [SFinite ν]
    (h : Integrable (fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖) (μ.prod ν)) :
    Integrable (fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖) (ν.prod μ) := by
  refine h.swap.congr (.of_forall fun x ↦ ?_)
  change Real.log ‖x.2 - x.1‖ = _
  rw [norm_sub_rev]

/-- Exchange of the variables. -/
theorem integral_log_prod_swap (μ ν : Measure ℂ) [SFinite μ] [SFinite ν] :
    ∫ x, Real.log ‖x.1 - x.2‖ ∂(ν.prod μ) = ∫ x, Real.log ‖x.1 - x.2‖ ∂(μ.prod ν) := by
  rw [← integral_prod_swap]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change Real.log ‖x.2 - x.1‖ = _
  rw [norm_sub_rev]

/-- If the second factor has no atoms, the extended logarithm is almost everywhere the real one. -/
theorem ae_elog_eq (μ : Measure ℂ) {ν : Measure ℂ} (hν : ∀ z, ν {z} = 0) :
    ∀ᵐ x ∂μ.prod ν, elog x.1 x.2 = ((Real.log ‖x.1 - x.2‖ : ℝ) : EReal) := by
  have : NullSingletonClass ν := ⟨hν⟩
  exact (Measure.ae_fst_ne_snd_prod μ ν).mono fun x hx ↦ elog_coe hx

end AKMW.Potential

end
