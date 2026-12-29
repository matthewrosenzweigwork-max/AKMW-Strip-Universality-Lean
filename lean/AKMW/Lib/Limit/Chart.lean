module

public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import AKMW.Defs.Area
public import AKMW.Defs.Chart

/-!
# The microscopic chart

`chart a s θ` is a homeomorphism of the plane for `s ≠ 0`, and it multiplies area by `s²`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Limit

theorem norm_exp_mul_I (θ : ℝ) : ‖exp (θ * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

theorem chart_sub (a : ℂ) (s θ : ℝ) (z w : ℂ) :
    chart a s θ z - chart a s θ w = s * exp (θ * I) * (z - w) := by
  simp only [chart]; ring

theorem norm_chart_sub (a : ℂ) {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) (z w : ℂ) :
    ‖chart a s θ z - chart a s θ w‖ = s * ‖z - w‖ := by
  rw [chart_sub, norm_mul, norm_mul, norm_exp_mul_I, Complex.norm_real, Real.norm_of_nonneg hs,
    mul_one]

theorem norm_chart_sub_center (a : ℂ) {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) (z : ℂ) :
    ‖chart a s θ z - a‖ = s * ‖z‖ := by
  have := norm_chart_sub a hs θ z 0
  simpa [chart] using this

theorem continuous_chart (a : ℂ) (s θ : ℝ) : Continuous (chart a s θ) := by
  unfold chart; fun_prop

/-- The chart as a homeomorphism. -/
@[expose] noncomputable def chartHomeo (a : ℂ) {s : ℝ} (hs : s ≠ 0) (θ : ℝ) : ℂ ≃ₜ ℂ where
  toFun := chart a s θ
  invFun Z := (s * exp (θ * I))⁻¹ * (Z - a)
  left_inv z := by
    have h : (s : ℂ) * exp (θ * I) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hs) (exp_ne_zero _)
    simp only [chart]; field_simp; ring
  right_inv z := by
    have h : (s : ℂ) * exp (θ * I) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hs) (exp_ne_zero _)
    simp only [chart]; field_simp; ring
  continuous_toFun := continuous_chart a s θ
  continuous_invFun := by fun_prop

@[simp] theorem chartHomeo_apply (a : ℂ) {s : ℝ} (hs : s ≠ 0) (θ : ℝ) (z : ℂ) :
    chartHomeo a hs θ z = chart a s θ z := rfl

theorem map_chart_volume (a : ℂ) {s : ℝ} (hs : s ≠ 0) (θ : ℝ) :
    (volume : Measure ℂ).map (chart a s θ) = ENNReal.ofReal ((s ^ 2)⁻¹) • volume := by
  have h : chart a s θ = (fun z ↦ a + z) ∘ (fun z : ℂ ↦ s • z) ∘ rotation (Circle.exp θ) := by
    ext z; simp [chart, rotation_apply, mul_assoc]
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    (rotation (Circle.exp θ)).measurePreserving.map_eq, Measure.map_addHaar_smul _ hs,
    Measure.map_smul _ (by fun_prop), map_add_left_eq_self, Complex.finrank_real_complex,
    abs_of_nonneg (by positivity)]

theorem map_chart_area (a : ℂ) {s : ℝ} (hs : s ≠ 0) (θ : ℝ) :
    area.map (chart a s θ) = ENNReal.ofReal ((s ^ 2)⁻¹) • area := by
  rw [area, Measure.map_smul _ (continuous_chart a s θ).aemeasurable, map_chart_volume a hs, smul_comm]

/-- Change of variables, without measurability. -/
theorem lintegral_chart (a : ℂ) {s : ℝ} (hs : s ≠ 0) (θ : ℝ) (f : ℂ → ℝ≥0∞) :
    ENNReal.ofReal (s ^ 2) * ∫⁻ z, f (chart a s θ z) ∂area = ∫⁻ Z, f Z ∂area := by
  have h := lintegral_map_equiv (μ := area) f (chartHomeo a hs θ).toMeasurableEquiv
  have h' : ⇑(chartHomeo a hs θ).toMeasurableEquiv = chart a s θ := rfl
  rw [h', map_chart_area a hs, lintegral_smul_measure, smul_eq_mul] at h
  rw [← h, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

end AKMW.Limit

end
