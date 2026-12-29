module

public import AKMW.Lib.Examples.DoublePoint
public import AKMW.Defs.LocalDroplet

/-!
# The double point witness is also a local droplet

With `p = 0` in the support of the measure and on the boundary of the set, so the hypotheses of the
results on double points are satisfiable in both settings.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Examples

theorem fieldLap_dpField {z : ℂ} (hz1 : z ≠ 1) (hz2 : z ≠ -1) : fieldLap dpField z = 1 / 7 := by
  have h0 : z ∈ {z : ℂ | z ≠ 1 ∧ z ≠ -1} := ⟨hz1, hz2⟩
  have h1 : (fun w ↦ (dpField w).toReal) =ᶠ[𝓝 z]
      (1 / 7 : ℝ) • (fun w : ℂ ↦ ‖w‖ ^ 2) + (-(2 / 7) : ℝ) • (fun w : ℂ ↦ Real.log ‖w - 1‖) +
        (-(2 / 7) : ℝ) • (fun w : ℂ ↦ Real.log ‖w + 1‖) := by
    filter_upwards [isOpen_ne_pm_one.mem_nhds h0] with w hw
    rw [dpField_of_ne hw.1 hw.2, EReal.toReal_coe, dpReal]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hh1 : InnerProductSpace.HarmonicAt (fun w : ℂ ↦ Real.log ‖w - 1‖) z :=
    AnalyticAt.harmonicAt_log_norm (analyticAt_id.sub analyticAt_const) (sub_ne_zero.2 hz1)
  have hh2 : InnerProductSpace.HarmonicAt (fun w : ℂ ↦ Real.log ‖w + 1‖) z :=
    AnalyticAt.harmonicAt_log_norm (analyticAt_id.add analyticAt_const)
      (fun h ↦ hz2 (eq_neg_of_add_eq_zero_left h))
  have hq : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) z := (contDiff_norm_sq ℝ).contDiffAt
  have hΔq : Laplacian.laplacian (fun w : ℂ ↦ ‖w‖ ^ 2) z = 4 := by
    have h := TauCeti.laplacian_norm_sub_sq (0 : ℂ) z
    simp only [sub_zero] at h
    rw [h, Complex.finrank_real_complex]
    norm_num
  have ha : ContDiffAt ℝ 2 ((1 / 7 : ℝ) • fun w : ℂ ↦ ‖w‖ ^ 2) z := hq.const_smul (1 / 7 : ℝ)
  have hb : ContDiffAt ℝ 2 ((-(2 / 7) : ℝ) • fun w : ℂ ↦ Real.log ‖w - 1‖) z :=
    hh1.1.const_smul (-(2 / 7) : ℝ)
  have hc : ContDiffAt ℝ 2 ((-(2 / 7) : ℝ) • fun w : ℂ ↦ Real.log ‖w + 1‖) z :=
    hh2.1.const_smul (-(2 / 7) : ℝ)
  have hsum : Laplacian.laplacian ((1 / 7 : ℝ) • (fun w : ℂ ↦ ‖w‖ ^ 2) +
      (-(2 / 7) : ℝ) • (fun w : ℂ ↦ Real.log ‖w - 1‖) +
      (-(2 / 7) : ℝ) • (fun w : ℂ ↦ Real.log ‖w + 1‖)) z = 4 / 7 := by
    have sa : Laplacian.laplacian ((1 / 7 : ℝ) • fun w : ℂ ↦ ‖w‖ ^ 2) z = 4 / 7 := by
      rw [InnerProductSpace.laplacian_smul _ hq, hΔq]; norm_num
    have sb : Laplacian.laplacian ((-(2 / 7) : ℝ) • fun w : ℂ ↦ Real.log ‖w - 1‖) z = 0 := by
      have h0 : Laplacian.laplacian (fun w : ℂ ↦ Real.log ‖w - 1‖) z = 0 := hh1.2.eq_of_nhds
      rw [InnerProductSpace.laplacian_smul _ hh1.1, h0, smul_zero]
    have sc : Laplacian.laplacian ((-(2 / 7) : ℝ) • fun w : ℂ ↦ Real.log ‖w + 1‖) z = 0 := by
      have h0 : Laplacian.laplacian (fun w : ℂ ↦ Real.log ‖w + 1‖) z = 0 := hh2.2.eq_of_nhds
      rw [InnerProductSpace.laplacian_smul _ hh2.1, h0, smul_zero]
    have hab : ContDiffAt ℝ 2 ((1 / 7 : ℝ) • (fun w : ℂ ↦ ‖w‖ ^ 2) +
      (-(2 / 7) : ℝ) • (fun w : ℂ ↦ Real.log ‖w - 1‖)) z := ha.add hb
    rw [hab.laplacian_add hc, ha.laplacian_add hb, sa, sb, sc, add_zero, add_zero]
  change Laplacian.laplacian (fun w ↦ (dpField w).toReal) z / 4 = 1 / 7
  rw [(InnerProductSpace.laplacian_congr_nhds h1).eq_of_nhds, hsum]
  norm_num

theorem ne_pm_one_of_mem_dpSet {z : ℂ} (hz : z ∈ dpSet) : z ≠ 1 ∧ z ≠ -1 := by
  have h := mem_dpSet.1 hz
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · rw [h0, sub_self, norm_zero] at h; linarith [h.2.1]
  · rw [h0, neg_add_cancel, norm_zero] at h; linarith [h.2.2]

theorem localDroplet_dp :
    LocalDroplet dpField (ENNReal.ofReal (1 / 7) • area.restrict dpSet) dpSet where
  compact := (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset isClosed_dpSet sdiff_subset
  area_pos := by rw [area_dpSet]; norm_num
  smooth := ⟨_, fun _ hz ↦ ne_pm_one_of_mem_dpSet hz, isC2On_dpField⟩
  nonneg := (ae_restrict_mem measurableSet_dpSet).mono fun z hz ↦ by
    have h := ne_pm_one_of_mem_dpSet hz
    rw [fieldLap_dpField h.1 h.2]
    norm_num
  density := by
    have h : (fun z ↦ ENNReal.ofReal (fieldLap dpField z)) =ᵐ[area.restrict dpSet]
        fun _ ↦ ENNReal.ofReal (1 / 7) :=
      (ae_restrict_mem measurableSet_dpSet).mono fun z hz ↦ by
        have h := ne_pm_one_of_mem_dpSet hz
        simp only [fieldLap_dpField h.1 h.2]
    rw [withDensity_congr_ae h, withDensity_const]
  equilibrium := by
    have h := isEquilibrium_dp
    refine ⟨h.prob, h.compact, ?_, fun ν h1 h2 _ ↦ h.le ν h1 h2 (by simp)⟩
    rw [smul_apply, Measure.restrict_apply' measurableSet_dpSet, compl_inter_self, measure_empty,
      smul_zero]

/-- The hypotheses on a double point are satisfiable for local droplets. -/
theorem exists_localDroplet_doublePoint :
    ∃ (Q : ℂ → EReal) (σ : Measure ℂ) (D : Set ℂ), LocalDroplet Q σ D ∧ IsDoublePoint D 0 ∧
      (0 : ℂ) ∈ frontier D ∧ (0 : ℂ) ∈ σ.support ∧ 0 < fieldLap Q 0 ∧
      ∃ (fm fp : ℝ → ℝ) (y₀ : ℝ), HasTwoBranches D 0 1 fm fp y₀ := by
  have h0 : (0 : ℂ) ∈ dpSet := mem_dpSet.2 (by norm_num)
  refine ⟨_, _, _, localDroplet_dp, isDoublePoint_dpSet, ?_, ?_, ?_, _, _, _,
    hasTwoBranches_dpSet⟩
  · refine ⟨subset_closure h0, fun h ↦ ?_⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 isOpen_interior 0 h
    set t : ℝ := min (r / 2) (1 / 2) with ht
    have ht0 : 0 < t := lt_min (half_pos hr) (by norm_num)
    have ht1 : t ≤ 1 / 2 := min_le_right _ _
    have h1 : (t : ℂ) ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    have h2 := (mem_dpSet.1 (interior_subset (hsub h1))).2.1
    rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)] at h2
    linarith
  · rw [support_dp]; exact h0
  · rw [fieldLap_dpField_zero]; norm_num

end AKMW.Examples

end
