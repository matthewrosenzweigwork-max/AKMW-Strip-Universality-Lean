module

public import AKMW.Lib.Potential.Truncation

/-!
# Global properties of `hatQ` (paper 888-893)

For a minimizer, the logarithm is integrable at every center, `hatQ` is real everywhere, bounded
below on the plane and bounded above on compact sets.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Potential

variable {Q : ℂ → EReal} {σ μ : Measure ℂ}

/-- Off the support the logarithm is integrable. -/
theorem integrable_log_of_notMem_support [IsFiniteMeasure μ] (hμ : IsCompact μ.support) {z : ℂ}
    (hz : z ∉ μ.support) : Integrable (fun w ↦ Real.log ‖z - w‖) μ := by
  obtain ⟨R, -, hR⟩ := exists_ae_norm_le hμ
  obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.1 Measure.isClosed_support.isOpen_compl z hz
  have h1 : ∀ᵐ w ∂μ, δ ≤ ‖z - w‖ := (ae_mem_support μ).mono fun w hw ↦ by
    by_contra hcon
    have hwb : w ∈ ball z δ := by
      rw [mem_ball, dist_eq_norm, norm_sub_rev]
      exact not_le.1 hcon
    exact hd hwb hw
  refine Integrable.of_bound (measurable_const.sub measurable_id).norm.log.aestronglyMeasurable (|Real.log δ| + (‖z‖ + R)) ?_
  filter_upwards [h1, hR] with w h2 h3
  rw [Real.norm_eq_abs, abs_le]
  have h4 : Real.log δ ≤ Real.log ‖z - w‖ := Real.log_le_log hδ h2
  have h5 : Real.log ‖z - w‖ ≤ ‖z - w‖ := Real.log_le_self (norm_nonneg _)
  have h6 := norm_sub_le z w
  constructor
  · linarith [neg_abs_le (Real.log δ), norm_nonneg z, (norm_nonneg w).trans h3]
  · linarith [abs_nonneg (Real.log δ)]

/-- The logarithm centered at any point is integrable against a minimizer. -/
theorem IsMinimizer.integrable_log (h : IsMinimizer Q σ) (z : ℂ) :
    Integrable (fun w ↦ Real.log ‖z - w‖) σ := by
  have := h.prob
  by_cases hz : z ∈ σ.support
  · exact (h.contact hz).1
  · exact integrable_log_of_notMem_support h.compact hz

/-- `hatQ` is real everywhere. -/
theorem IsMinimizer.hatQ_eq (h : IsMinimizer Q σ) (z : ℂ) :
    hatQ Q σ z = (realHat Q σ z : EReal) :=
  hatQ_eq_realHat h.finiteEnergy (h.integrable_log z)

theorem IsMinimizer.toReal_hatQ (h : IsMinimizer Q σ) (z : ℂ) :
    (hatQ Q σ z).toReal = realHat Q σ z := by rw [h.hatQ_eq, EReal.toReal_coe]

/-- `Q ≤ hatQ` on the support of the minimizer. -/
theorem IsMinimizer.le_hatQ (h : IsMinimizer Q σ) {z : ℂ} (hz : z ∈ σ.support) :
    Q z ≤ hatQ Q σ z := by
  rw [h.hatQ_eq]; exact (h.contact hz).2

/-- The nearest point estimate: `hatQ(z) ≥ hatQ(z₁) - 2 log 2` (891-892). -/
theorem IsMinimizer.nearest (h : IsMinimizer Q σ) {z z₁ : ℂ}
    (hn : ∀ w ∈ σ.support, ‖z₁ - w‖ ≤ 2 * ‖z - w‖) :
    realHat Q σ z₁ - 2 * Real.log 2 ≤ realHat Q σ z := by
  have := h.prob
  have h1 : ∀ᵐ w ∂σ, Real.log ‖z₁ - w‖ ≤ Real.log 2 + Real.log ‖z - w‖ := by
    have h2 : ∀ᵐ w ∂σ, w ≠ z₁ := by rw [ae_iff]; simpa using h.finiteEnergy.noAtom z₁
    filter_upwards [ae_mem_support σ, h2] with w h3 h4
    have h5 : 0 < ‖z₁ - w‖ := norm_pos_iff.2 (sub_ne_zero.2 h4.symm)
    have h6 := hn w h3
    have h7 : ‖z - w‖ ≠ 0 := fun h0 ↦ by rw [h0] at h6; linarith
    rw [← Real.log_mul two_ne_zero h7]
    exact Real.log_le_log h5 h6
  have h8 := integral_mono_ae (h.integrable_log z₁)
    ((integrable_const (Real.log 2)).add (h.integrable_log z)) h1
  simp only [Pi.add_apply] at h8
  rw [integral_add (integrable_const _) (h.integrable_log z)] at h8
  simp only [integral_const, probReal_univ, one_smul] at h8
  rw [realHat, realHat]
  linarith

/-- `hatQ` is bounded below on the plane. -/
theorem IsMinimizer.exists_le_realHat (h : IsMinimizer Q σ) : ∃ m : ℝ, ∀ z, m ≤ realHat Q σ z := by
  have := h.prob
  obtain ⟨m, hm⟩ := exists_lower_bound h.lsc h.ne_bot h.compact
  have hne : σ.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero σ)
  refine ⟨m - 2 * Real.log 2, fun z ↦ ?_⟩
  obtain ⟨z₁, h1, h2⟩ := h.compact.exists_infDist_eq_dist hne z
  have h3 : m ≤ realHat Q σ z₁ := EReal.coe_le_coe_iff.1 ((hm z₁ h1).trans (h.contact h1).2)
  have h4 : ∀ w ∈ σ.support, ‖z₁ - w‖ ≤ 2 * ‖z - w‖ := by
    intro w hw
    have h5 : dist z z₁ ≤ dist z w := h2 ▸ infDist_le_dist_of_mem hw
    rw [← dist_eq_norm, ← dist_eq_norm]
    have h6 := dist_triangle z₁ z w
    rw [dist_comm z₁ z] at h6
    linarith
  linarith [h.nearest h4]

/-- `hatQ` grows at most linearly; in particular it is bounded above on bounded sets. -/
theorem IsMinimizer.exists_realHat_le (h : IsMinimizer Q σ) :
    ∃ C : ℝ, ∀ z, realHat Q σ z ≤ C + 2 * ‖z‖ := by
  have := h.prob
  obtain ⟨R, -, hR⟩ := exists_ae_norm_le h.compact
  refine ⟨potConst Q σ + 2 * R, fun z ↦ ?_⟩
  have h1 : ∫ w, Real.log ‖z - w‖ ∂σ ≤ ∫ _, (‖z‖ + R) ∂σ := by
    refine integral_mono_ae (h.integrable_log z) (integrable_const _) (hR.mono fun w hw ↦ ?_)
    simp only
    linarith [Real.log_le_self (norm_nonneg (z - w)), norm_sub_le z w]
  simp only [integral_const, probReal_univ, one_smul] at h1
  rw [realHat]
  linarith

theorem measurable_realHat [IsFiniteMeasure σ] : Measurable (realHat Q σ) := by
  have h1 : Measurable fun z : ℂ ↦ ∫ w, Real.log ‖z - w‖ ∂σ :=
    (measurable_log_norm_sub.stronglyMeasurable.integral_prod_right (ν := σ)).measurable
  exact measurable_const.add (h1.const_mul 2)

end AKMW.Potential

end
