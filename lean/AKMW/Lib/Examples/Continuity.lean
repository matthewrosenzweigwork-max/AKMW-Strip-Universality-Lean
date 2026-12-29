module

public import AKMW.Lib.Potential.DensityFunction
public import AKMW.Lib.Potential.Truncation

/-!
# Continuity of the logarithmic potential of a measure of bounded density
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal

public section

namespace AKMW.Examples

open AKMW.Potential

theorem continuous_integral_log {μ : Measure ℂ} [IsFiniteMeasure μ] {R : ℝ}
    (hR : ∀ᵐ w ∂μ, ‖w‖ ≤ R) {C : ℝ≥0} (hC : μ ≤ C • volume)
    (hi : ∀ z : ℂ, Integrable (fun w ↦ Real.log ‖z - w‖) μ) :
    Continuous fun z : ℂ ↦ ∫ w, Real.log ‖z - w‖ ∂μ := by
  have h : TendstoUniformly (fun (n : ℕ) (z : ℂ) ↦ ∫ w, truncLog n (z - w) ∂μ)
      (fun z ↦ ∫ w, Real.log ‖z - w‖ ∂μ) atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
    have h1 : Tendsto (fun n : ℕ ↦ (C : ℝ≥0∞) *
        ∫⁻ u in ball (0 : ℂ) (Real.exp (-(n : ℝ))), ‖Real.log ‖u‖‖ₑ) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul tendsto_lintegral_log_ball
        (Or.inr (ENNReal.coe_ne_top (r := C)))
    filter_upwards [h1.eventually_lt_const (ENNReal.ofReal_pos.2 hε)] with n hn z
    have hC' : μ.restrict univ ≤ C • volume := by rwa [Measure.restrict_univ]
    have h2 := (truncLog_sub_integral_le hC' (z := z) (n := n) (subset_univ _) (hi z)
      (integrable_truncLog hR n z)).trans_lt hn
    rw [dist_comm, dist_eq_norm]
    rw [← ofReal_norm] at h2
    exact (ENNReal.ofReal_lt_ofReal_iff hε).1 h2
  exact h.continuous (.of_forall fun n ↦ continuous_integral_truncLog hR n)

end AKMW.Examples

end
