module

public import AKMW.Lib.Potential.VariationalAE
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Truncated logarithms and upper semicontinuity (paper 888-890)

The potentials of the truncated kernels `log max(|u|, e^{-n})` are continuous and decrease to the
logarithmic potential. This gives `Q ≤ hatQ` on the support of a minimizer, and integrability of
the logarithm centered at every point of the support.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

@[expose] public noncomputable section

namespace AKMW.Potential

variable {Q : ℂ → EReal} {σ μ : Measure ℂ}

/-- The truncated logarithm. -/
def truncLog (n : ℕ) (u : ℂ) : ℝ := Real.log (max ‖u‖ (Real.exp (-(n : ℝ))))

theorem continuous_truncLog (n : ℕ) : Continuous (truncLog n) :=
  (continuous_norm.max continuous_const).log fun _ ↦
    ((Real.exp_pos _).trans_le (le_max_right _ _)).ne'

theorem neg_le_truncLog (n : ℕ) (u : ℂ) : -(n : ℝ) ≤ truncLog n u := by
  rw [truncLog, Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (le_max_right _ _))]
  exact le_max_right _ _

theorem truncLog_le (n : ℕ) (u : ℂ) : truncLog n u ≤ ‖u‖ + 1 := by
  have h0 : 0 < max ‖u‖ (Real.exp (-(n : ℝ))) := (Real.exp_pos _).trans_le (le_max_right _ _)
  refine (Real.log_le_self h0.le).trans (max_le (by linarith) ?_)
  have : Real.exp (-(n : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
  linarith [norm_nonneg u]

theorem log_le_truncLog (n : ℕ) {u : ℂ} (hu : u ≠ 0) : Real.log ‖u‖ ≤ truncLog n u :=
  Real.log_le_log (norm_pos_iff.2 hu) (le_max_left _ _)

theorem tendsto_truncLog {u : ℂ} (hu : u ≠ 0) :
    Tendsto (fun n ↦ truncLog n u) atTop (𝓝 (Real.log ‖u‖)) := by
  have h0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  obtain ⟨N, hN⟩ := exists_nat_ge (-Real.log ‖u‖)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have h1 : Real.exp (-(n : ℝ)) ≤ ‖u‖ := by
    rw [← Real.le_log_iff_exp_le h0]
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [truncLog, max_eq_left h1]

theorem abs_truncLog_le (n : ℕ) (u : ℂ) : ‖truncLog n u‖ ≤ n + ‖u‖ + 1 := by
  rw [Real.norm_eq_abs, abs_le]
  have h1 := neg_le_truncLog n u
  have h2 := truncLog_le n u
  have h3 : (0 : ℝ) ≤ n := by positivity
  constructor <;> linarith [norm_nonneg u]

theorem integrable_truncLog [IsFiniteMeasure μ] {R : ℝ} (hR : ∀ᵐ w ∂μ, ‖w‖ ≤ R) (n : ℕ) (z : ℂ) :
    Integrable (fun w ↦ truncLog n (z - w)) μ := by
  refine Integrable.of_bound
    ((continuous_truncLog n).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (n + (‖z‖ + R) + 1) (hR.mono fun w hw ↦ (abs_truncLog_le n _).trans ?_)
  linarith [norm_sub_le z w]

/-- The potential of a truncated logarithm is continuous. -/
theorem continuous_integral_truncLog [IsFiniteMeasure μ] {R : ℝ} (hR : ∀ᵐ w ∂μ, ‖w‖ ≤ R) (n : ℕ) :
    Continuous fun z ↦ ∫ w, truncLog n (z - w) ∂μ := by
  rw [continuous_iff_continuousAt]
  intro z₀
  refine continuousAt_of_dominated (bound := fun _ ↦ n + (‖z₀‖ + 1 + R) + 1)
    (.of_forall fun z ↦ (integrable_truncLog hR n z).aestronglyMeasurable) ?_
    (integrable_const _) (.of_forall fun w ↦ ?_)
  · filter_upwards [ball_mem_nhds z₀ one_pos] with z hz
    refine hR.mono fun w hw ↦ (abs_truncLog_le n _).trans ?_
    have h1 : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have h2 := norm_sub_norm_le z z₀
      rw [mem_ball, dist_eq_norm] at hz
      linarith
    linarith [norm_sub_le z w]
  · exact ((continuous_truncLog n).comp (continuous_id.sub continuous_const)).continuousAt

/-- If the truncated potentials at `z` stay bounded below by `L`, the logarithm centered at `z` is
integrable and the potential is at least `L`. -/
theorem integrable_log_of_truncLog_ge [IsProbabilityMeasure μ] {R : ℝ} (hR : ∀ᵐ w ∂μ, ‖w‖ ≤ R)
    (hμ : ∀ z, μ {z} = 0) {z : ℂ} {L : ℝ} (hL : ∀ n, L ≤ ∫ w, truncLog n (z - w) ∂μ) :
    Integrable (fun w ↦ Real.log ‖z - w‖) μ ∧ L ≤ ∫ w, Real.log ‖z - w‖ ∂μ := by
  set K : ℝ := ‖z‖ + R + 1 with hK
  have hne : ∀ᵐ w ∂μ, z - w ≠ 0 := by
    have h1 : ∀ᵐ w ∂μ, w ≠ z := by rw [ae_iff]; simpa using hμ z
    exact h1.mono fun w hw ↦ sub_ne_zero.2 hw.symm
  have hub : ∀ n, ∀ᵐ w ∂μ, 0 ≤ K - truncLog n (z - w) := fun n ↦ hR.mono fun w hw ↦ by
    linarith [truncLog_le n (z - w), norm_sub_le z w]
  have hub' : ∀ᵐ w ∂μ, 0 ≤ K - Real.log ‖z - w‖ := by
    filter_upwards [hub 0, hne] with w h1 h2
    linarith [log_le_truncLog 0 h2]
  have hmeas : Measurable fun w : ℂ ↦ K - Real.log ‖z - w‖ :=
    measurable_const.sub (measurable_const.sub measurable_id).norm.log
  have h1 : ∫⁻ w, ENNReal.ofReal (K - Real.log ‖z - w‖) ∂μ ≤ ENNReal.ofReal (K - L) := by
    have h2 : ∀ n, ∫⁻ w, ENNReal.ofReal (K - truncLog n (z - w)) ∂μ ≤ ENNReal.ofReal (K - L) := by
      intro n
      have hi := integrable_truncLog hR n z
      have h3 := ofReal_integral_eq_lintegral_ofReal ((integrable_const K).sub hi) (hub n)
      simp only [Pi.sub_apply] at h3
      rw [← h3, integral_sub (integrable_const K) hi]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [integral_const, probReal_univ, one_smul]
      linarith [hL n]
    calc ∫⁻ w, ENNReal.ofReal (K - Real.log ‖z - w‖) ∂μ
        = ∫⁻ w, liminf (fun n ↦ ENNReal.ofReal (K - truncLog n (z - w))) atTop ∂μ := by
          refine lintegral_congr_ae (hne.mono fun w hw ↦ ?_)
          exact ((ENNReal.continuous_ofReal.tendsto _).comp
            (tendsto_const_nhds.sub (tendsto_truncLog hw))).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ w, ENNReal.ofReal (K - truncLog n (z - w)) ∂μ) atTop := by
          refine lintegral_liminf_le fun n ↦ ENNReal.measurable_ofReal.comp ?_
          exact measurable_const.sub
            ((continuous_truncLog n).comp (continuous_const.sub continuous_id)).measurable
      _ ≤ ENNReal.ofReal (K - L) := by
          exact liminf_le_of_frequently_le' (Eventually.of_forall h2).frequently
  have h3 : Integrable (fun w ↦ K - Real.log ‖z - w‖) μ := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hub']
    exact h1.trans_lt ENNReal.ofReal_lt_top
  have h4 : Integrable (fun w ↦ Real.log ‖z - w‖) μ :=
    ((integrable_const K).sub h3).congr (.of_forall fun w ↦ sub_sub_cancel K _)
  refine ⟨h4, ?_⟩
  have hKL : 0 ≤ K - L := by
    have h5 := hL 0
    have h6 : ∫ w, truncLog 0 (z - w) ∂μ ≤ ∫ _, K ∂μ :=
      integral_mono_ae (integrable_truncLog hR 0 z) (integrable_const K)
        ((hub 0).mono fun w hw ↦ sub_nonneg.1 hw)
    simp only [integral_const, probReal_univ, one_smul] at h6
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal h3 hub', ENNReal.ofReal_le_ofReal_iff hKL,
    integral_sub (integrable_const K) h4] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  linarith

/-- On the support of the minimizer the logarithm is integrable and `Q ≤ hatQ` (888-890). -/
theorem IsMinimizer.contact (h : IsMinimizer Q σ) {z : ℂ} (hz : z ∈ σ.support) :
    Integrable (fun w ↦ Real.log ‖z - w‖) σ ∧ Q z ≤ (realHat Q σ z : EReal) := by
  have := h.prob
  have hE := h.finiteEnergy
  obtain ⟨R, -, hR⟩ := exists_ae_norm_le h.compact
  have key : ∀ n, Q z ≤ ((potConst Q σ + 2 * ∫ w, truncLog n (z - w) ∂σ : ℝ) : EReal) := by
    intro n
    set g : ℂ → ℝ := fun z ↦ potConst Q σ + 2 * ∫ w, truncLog n (z - w) ∂σ with hg
    have hgc : Continuous g :=
      continuous_const.add (continuous_const.mul (continuous_integral_truncLog hR n))
    have hcl : IsClosed {z | Q z ≤ (g z : EReal)} :=
      (lowerSemicontinuous_iff_isClosed_epigraph.1 h.lsc).preimage
        (continuous_id.prodMk (continuous_coe_real_ereal.comp hgc))
    have hae : {z | Q z ≤ (g z : EReal)} ∈ ae σ := by
      filter_upwards [h.ae_eq_realHat, hE.aeQ, hE.intLog.prod_right_ae] with x h1 h2 h3
      rw [h2, h1, EReal.coe_le_coe_iff, hg, realHat]
      have h4 : ∫ w, Real.log ‖x - w‖ ∂σ ≤ ∫ w, truncLog n (x - w) ∂σ := by
        refine integral_mono_ae h3 (integrable_truncLog hR n x) ?_
        have h5 : ∀ᵐ w ∂σ, w ≠ x := by rw [ae_iff]; simpa using hE.noAtom x
        exact h5.mono fun w hw ↦ log_le_truncLog n (sub_ne_zero.2 hw.symm)
      simp only
      linarith
    exact Measure.support_subset_of_isClosed hcl hae hz
  have hfin : Q z = ((Q z).toReal : EReal) :=
    (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) (key 0)) (h.ne_bot z)).symm
  rw [hfin] at key ⊢
  simp only [EReal.coe_le_coe_iff] at key ⊢
  obtain ⟨h1, h2⟩ := integrable_log_of_truncLog_ge hR hE.noAtom (z := z)
    (L := ((Q z).toReal - potConst Q σ) / 2) fun n ↦ by linarith [key n]
  exact ⟨h1, by rw [realHat]; linarith⟩

end AKMW.Potential

end
