module

public import AKMW.Lib.Potential.HatQGlobal
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.Analysis.SpecialFunctions.Integrability.Log
public import TauCeti.Analysis.SpecialFunctions.Integrals.PosLog

/-!
# Circle averages of `hatQ` (paper 918-923, `eq:jensen`)

The average of `hatQ` over the circle of radius `2r` centered at `z` exceeds `hatQ z` by at least
`2 log 2 σ(B_r(z))`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Potential

variable {Q : ℂ → EReal} {σ μ : Measure ℂ}

/-- The logarithm is integrable on the product of a circle and a compactly supported measure. -/
theorem integrable_log_circle_prod [IsFiniteMeasure μ] (hμ : IsCompact μ.support) (c : ℂ) {r : ℝ}
    (hr : 0 < r) : Integrable (fun x : ℝ × ℂ ↦ Real.log ‖circleMap c r x.1 - x.2‖)
      ((volume.restrict (Ioc 0 (2 * Real.pi))).prod μ) := by
  obtain ⟨R, hR0, hR⟩ := exists_ae_norm_le hμ
  set ν : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi)) with hν
  have : IsFiniteMeasure ν := by rw [hν]; infer_instance
  set K : ℝ := ‖c‖ + r + R with hK
  have hcirc : ∀ θ, ‖circleMap c r θ‖ ≤ ‖c‖ + r := fun θ ↦ by
    have h1 : ‖circleMap c r θ - c‖ = |r| := by
      rw [← dist_eq_norm]; exact circleMap_mem_sphere' c r θ
    rw [abs_of_pos hr] at h1
    linarith [norm_sub_norm_le (circleMap c r θ) c]
  have hub : ∀ θ w, ‖w‖ ≤ R → 0 ≤ K - Real.log ‖circleMap c r θ - w‖ := fun θ w hw ↦ by
    linarith [Real.log_le_self (norm_nonneg (circleMap c r θ - w)),
      norm_sub_le (circleMap c r θ) w, hcirc θ]
  have hm : Measurable fun x : ℝ × ℂ ↦ Real.log ‖circleMap c r x.1 - x.2‖ :=
    (((continuous_circleMap c r).measurable.comp measurable_fst).sub measurable_snd).norm.log
  have hub' : ∀ᵐ x ∂ν.prod μ, 0 ≤ K - Real.log ‖circleMap c r x.1 - x.2‖ :=
    (Measure.quasiMeasurePreserving_snd.ae hR).mono fun x hx ↦ hub x.1 x.2 hx
  have h1 : Integrable (fun x : ℝ × ℂ ↦ K - Real.log ‖circleMap c r x.1 - x.2‖) (ν.prod μ) := by
    have hm' : Measurable fun x : ℝ × ℂ ↦ K - Real.log ‖circleMap c r x.1 - x.2‖ :=
      measurable_const.sub hm
    refine ⟨hm'.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hub', lintegral_prod_symm _ hm'.ennreal_ofReal.aemeasurable]
    have h2 : ∀ᵐ w ∂μ, ∫⁻ θ, ENNReal.ofReal (K - Real.log ‖circleMap c r θ - w‖) ∂ν ≤
        ENNReal.ofReal (2 * Real.pi * (K - Real.log r)) := by
      refine hR.mono fun w hw ↦ ?_
      have h3 : Integrable (fun θ ↦ Real.log ‖circleMap c r θ - w‖) ν := by
        have h4 : CircleIntegrable (fun z ↦ Real.log ‖z - w‖) c r :=
          circleIntegrable_log_norm_sub_const r
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).1 h4
      have h9 := ofReal_integral_eq_lintegral_ofReal ((integrable_const K).sub h3)
        (.of_forall fun θ ↦ hub θ w hw)
      simp only [Pi.sub_apply] at h9
      rw [← h9, integral_sub (integrable_const K) h3]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 := TauCeti.circleAverage_log_norm_sub_const_eq_log_max (a := w) (c := c) (R := r)
      rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
        smul_eq_mul, abs_of_pos hr] at h5
      have h6 : ∫ θ, Real.log ‖circleMap c r θ - w‖ ∂ν =
          2 * Real.pi * Real.log (max r ‖c - w‖) := by
        rw [← h5, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
      have h7 : Real.log r ≤ Real.log (max r ‖c - w‖) := Real.log_le_log hr (le_max_left _ _)
      have h8 : ν.real univ = 2 * Real.pi := by simp [hν, Real.two_pi_pos.le]
      rw [h6, integral_const, h8, smul_eq_mul]
      nlinarith [Real.two_pi_pos]
    refine (lintegral_mono_ae h2).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  exact ((integrable_const K).sub h1).congr (.of_forall fun x ↦ sub_sub_cancel K _)

/-- `hatQ` is integrable on circles. -/
theorem IsMinimizer.circleIntegrable (h : IsMinimizer Q σ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    CircleIntegrable (realHat Q σ) c r := by
  have := h.prob
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))) := inferInstance
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).2 ?_
  exact (integrable_const _).add
    ((integrable_log_circle_prod h.compact c hr).integral_prod_left.const_mul 2)

/-- The circle average of `hatQ`. -/
theorem IsMinimizer.circleAverage_eq (h : IsMinimizer Q σ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun w ↦ Real.log (max r ‖c - w‖)) σ ∧
    Real.circleAverage (realHat Q σ) c r =
      potConst Q σ + 2 * ∫ w, Real.log (max r ‖c - w‖) ∂σ := by
  have := h.prob
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))) := inferInstance
  have hi := integrable_log_circle_prod h.compact c hr
  have h1 : ∀ w, ∫ θ in Ioc 0 (2 * Real.pi), Real.log ‖circleMap c r θ - w‖ =
      2 * Real.pi * Real.log (max r ‖c - w‖) := by
    intro w
    have h5 := TauCeti.circleAverage_log_norm_sub_const_eq_log_max (a := w) (c := c) (R := r)
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      smul_eq_mul, abs_of_pos hr] at h5
    rw [← h5, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  have h2 := hi.integral_prod_right
  simp only [h1] at h2
  have h3 : Integrable (fun w ↦ Real.log (max r ‖c - w‖)) σ :=
    (h2.const_mul (2 * Real.pi)⁻¹).congr (.of_forall fun w ↦ by
      simp only
      rw [← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul])
  refine ⟨h3, ?_⟩
  rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp only [realHat]
  rw [integral_add (integrable_const _) (hi.integral_prod_left.const_mul 2), integral_const,
    integral_const_mul, integral_integral_swap hi]
  simp only [h1]
  rw [integral_const_mul]
  have h4 : (volume.restrict (Ioc 0 (2 * Real.pi))).real univ = 2 * Real.pi := by
    simp [Real.two_pi_pos.le]
  rw [h4, smul_eq_mul, smul_eq_mul]
  have := Real.two_pi_pos.ne'
  field_simp

/-- The first inequality of `eq:jensen`. -/
theorem IsMinimizer.jensen (h : IsMinimizer Q σ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    2 * Real.log 2 * σ.real (closedBall c r) ≤
      Real.circleAverage (realHat Q σ) c (2 * r) - realHat Q σ c := by
  have := h.prob
  obtain ⟨h1, h2⟩ := h.circleAverage_eq c (r := 2 * r) (by positivity)
  have h3 : Real.log 2 * σ.real (closedBall c r) ≤
      ∫ w, (Real.log (max (2 * r) ‖c - w‖) - Real.log ‖c - w‖) ∂σ := by
    have h4 : Real.log 2 * σ.real (closedBall c r) =
        ∫ w, (closedBall c r).indicator (fun _ ↦ Real.log 2) w ∂σ := by
      rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm]
    rw [h4]
    refine integral_mono_ae ((integrable_const _).indicator measurableSet_closedBall)
      (h1.sub (h.integrable_log c)) ?_
    have h5 : ∀ᵐ w ∂σ, w ≠ c := by rw [ae_iff]; simpa using h.finiteEnergy.noAtom c
    filter_upwards [h5] with w hw
    have h6 : 0 < ‖c - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hw.symm)
    by_cases h7 : w ∈ closedBall c r
    · rw [indicator_of_mem h7]
      rw [mem_closedBall, dist_comm, dist_eq_norm] at h7
      have h8 : Real.log (2 * ‖c - w‖) ≤ Real.log (max (2 * r) ‖c - w‖) :=
        Real.log_le_log (by positivity) ((by linarith : 2 * ‖c - w‖ ≤ 2 * r).trans
          (le_max_left _ _))
      rw [Real.log_mul two_ne_zero h6.ne'] at h8
      linarith
    · rw [indicator_of_notMem h7]
      exact sub_nonneg.2 (Real.log_le_log h6 (le_max_right _ _))
  rw [integral_sub h1 (h.integrable_log c)] at h3
  rw [h2, realHat]
  linarith

end AKMW.Potential

end
