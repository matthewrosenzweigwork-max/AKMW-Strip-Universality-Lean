module

public import AKMW.Defs.Area
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.BallPotential
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Area of discs, their logarithmic potential, and supports of area measures
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Examples

/-- `area` restricted to a set is `π⁻¹` times Lebesgue measure restricted to it. -/
theorem area_restrict (S : Set ℂ) :
    area.restrict S = ENNReal.ofReal Real.pi⁻¹ • (volume : Measure ℂ).restrict S := by
  rw [area, Measure.restrict_smul]

/-- Integrals for the area measure on a set. -/
theorem integral_area_restrict (S : Set ℂ) (f : ℂ → ℝ) :
    ∫ z, f z ∂area.restrict S = Real.pi⁻¹ * ∫ z in S, f z := by
  rw [area_restrict, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.2 Real.pi_pos.le), smul_eq_mul]

/-- The area of a closed disc is the square of its radius. -/
theorem area_closedBall (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    area (closedBall c r) = ENNReal.ofReal (r ^ 2) := by
  rw [area, smul_apply, Complex.volume_closedBall, smul_eq_mul, ← ENNReal.ofReal_pow hr,
    show (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi by
      rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal],
    mul_comm (ENNReal.ofReal (r ^ 2)), ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.2 Real.pi_pos.le), inv_mul_cancel₀ Real.pi_ne_zero,
    ENNReal.ofReal_one, one_mul]

/-- The logarithmic potential of a disc for `area`. -/
theorem integral_log_norm_sub_closedBall (z c : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫ w, Real.log ‖z - w‖ ∂area.restrict (closedBall c r) =
      if r ≤ ‖z - c‖ then r ^ 2 * Real.log ‖z - c‖
      else r ^ 2 * Real.log r + (‖z - c‖ ^ 2 - r ^ 2) / 2 := by
  have hpi := Real.pi_ne_zero
  have h1 : ∫ w in closedBall c r, Real.log ‖z - w‖ = ∫ w in ball c r, Real.log ‖z - w‖ :=
    setIntegral_congr_set (ae_eq_set.2 ⟨by rw [closedBall_sdiff_ball]
                                           exact Measure.addHaar_sphere volume c r,
      by rw [sdiff_eq_empty.2 ball_subset_closedBall, measure_empty]⟩)
  have h2 : ∫ w in ball c r, TauCeti.planarNewtonianKernel (z - w) =
      -(2 * Real.pi)⁻¹ * ∫ w in ball c r, Real.log ‖z - w‖ := by
    simp_rw [TauCeti.planarNewtonianKernel_def]
    rw [integral_const_mul]
  have h3 : ∫ w in ball c r, Real.log ‖z - w‖ =
      -(2 * Real.pi) * ∫ w in ball c r, TauCeti.planarNewtonianKernel (z - w) := by
    rw [h2]; field_simp
  rw [integral_area_restrict, h1, h3]
  split_ifs with h
  · rw [TauCeti.setIntegral_ball_planarNewtonianKernel_sub_of_le_norm_sub h,
      Complex.volume_real_ball c hr.le, TauCeti.planarNewtonianKernel_def]
    field_simp
  · rw [TauCeti.setIntegral_ball_planarNewtonianKernel_sub_of_norm_sub_le (le_of_not_ge h)]
    field_simp
    ring

/-- A positive multiple of `area` on a closed set which is the closure of its interior has that set
as its support. -/
theorem support_smul_area_restrict {S : Set ℂ} (hS : IsClosed S) (h : S ⊆ closure (interior S))
    {a : ℝ≥0∞} (ha : a ≠ 0) : (a • area.restrict S).support = S := by
  apply subset_antisymm
  · refine Measure.support_subset_of_isClosed hS (mem_ae_iff.2 ?_)
    rw [smul_apply, Measure.restrict_apply' hS.measurableSet, compl_inter_self, measure_empty,
      smul_zero]
  · intro x hx
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨V, hVU, hVo, hxV⟩ := _root_.mem_nhds_iff.1 hU
    have hne : (V ∩ interior S).Nonempty := mem_closure_iff.1 (h hx) V hVo hxV
    have hpos : 0 < area (V ∩ interior S) := by
      rw [area, smul_apply, smul_eq_mul]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (inv_pos.2 Real.pi_pos)).ne'
        ((hVo.inter isOpen_interior).measure_pos volume hne).ne'
    have h1 : area (V ∩ interior S) ≤ area.restrict S U := by
      rw [Measure.restrict_apply' hS.measurableSet]
      exact measure_mono (inter_subset_inter hVU interior_subset)
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos ha (hpos.trans_le h1).ne'

/-- Area measures on bounded sets have bounded density. -/
theorem smul_area_restrict_le {S : Set ℂ} {R : ℝ} (h : S ⊆ closedBall 0 R) (a : ℝ≥0∞) :
    a • area.restrict S ≤
      (a * ENNReal.ofReal Real.pi⁻¹) • (volume : Measure ℂ).restrict (closedBall 0 R) := by
  rw [area_restrict, smul_smul]
  refine Measure.le_iff.2 fun s _ ↦ ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  gcongr

end AKMW.Examples

end
