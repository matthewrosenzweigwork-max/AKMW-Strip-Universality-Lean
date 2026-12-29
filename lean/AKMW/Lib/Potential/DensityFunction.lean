module

public import AKMW.Lib.Potential.HatQGlobal
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Bounded densities as functions, and continuity of `hatQ` (paper 926-931)

If `σ ≤ C dz` on an open set `V`, then `σ = f dz` there with a bounded function `f`, and `hatQ` is
continuous on `V`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal

public section

namespace AKMW.Potential

variable {Q : ℂ → EReal} {σ μ : Measure ℂ}

/-- A measure of bounded density on `V` is given by a bounded measurable function supported in
`V`. -/
theorem exists_density [IsFiniteMeasure μ] {V : Set ℂ} (hV : MeasurableSet V) {C : ℝ≥0}
    (hC : μ.restrict V ≤ C • volume) : ∃ f : ℂ → ℝ, Measurable f ∧ (∀ z, 0 ≤ f z) ∧
      (∀ z, f z ≤ C) ∧ (∀ z ∉ V, f z = 0) ∧
      μ.restrict V = volume.withDensity fun z ↦ ENNReal.ofReal (f z) := by
  set ρ := μ.restrict V with hρ
  have hac : ρ ≪ volume := (Measure.absolutelyContinuous_of_le hC).trans
    Measure.smul_absolutelyContinuous
  set g : ℂ → ℝ≥0∞ := ρ.rnDeriv volume with hg
  have hgm : Measurable g := Measure.measurable_rnDeriv _ _
  have hgρ : volume.withDensity g = ρ := Measure.withDensity_rnDeriv_eq _ _ hac
  have hgC : g ≤ᵐ[volume] fun _ ↦ (C : ℝ≥0∞) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hgm fun s hs _ ↦ ?_
    rw [setLIntegral_const, ← withDensity_apply _ hs, hgρ]
    exact hC s
  set f : ℂ → ℝ := V.indicator fun z ↦ (min (g z) C).toReal with hf
  have hmin : ∀ z, min (g z) C ≠ ⊤ := fun z ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
  refine ⟨f, ((hgm.min measurable_const).ennreal_toReal).indicator hV,
    fun z ↦ indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) z, fun z ↦ ?_,
    fun z hz ↦ indicator_of_notMem hz _, ?_⟩
  · refine indicator_le' (fun z _ ↦ ?_) (fun _ _ ↦ C.2) z
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right _ _)).trans_eq
      (ENNReal.coe_toReal C)
  · have h1 : (fun z ↦ ENNReal.ofReal (f z)) =ᵐ[volume] V.indicator g := by
      filter_upwards [hgC] with z hz
      by_cases hzV : z ∈ V
      · rw [hf, indicator_of_mem hzV, indicator_of_mem hzV, ENNReal.ofReal_toReal (hmin z),
          min_eq_left hz]
      · rw [hf, indicator_of_notMem hzV, indicator_of_notMem hzV, ENNReal.ofReal_zero]
    rw [withDensity_congr_ae h1, withDensity_indicator hV, ← restrict_withDensity hV, hgρ, hρ,
      Measure.restrict_restrict hV, inter_self]

/-- Integrals of functions supported in `V` against `μ`, through the density. -/
theorem integral_eq_density {V : Set ℂ} {f φ : ℂ → ℝ} (hfm : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    (hf : μ.restrict V = volume.withDensity fun z ↦ ENNReal.ofReal (f z))
    (hφ : ∀ z ∉ V, φ z = 0) : ∫ z, φ z ∂μ = ∫ z, φ z * f z := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hφ, hf,
    integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [ENNReal.toReal_ofReal (hf0 z), smul_eq_mul]
  ring

/-- The truncated potentials approximate the potential uniformly where the density is bounded. -/
theorem truncLog_sub_integral_le [IsFiniteMeasure μ] {V : Set ℂ} {C : ℝ≥0}
    (hC : μ.restrict V ≤ C • volume) {z : ℂ} {n : ℕ} (hz : ball z (Real.exp (-(n : ℝ))) ⊆ V)
    (hi : Integrable (fun w ↦ Real.log ‖z - w‖) μ)
    (hi' : Integrable (fun w ↦ truncLog n (z - w)) μ) :
    ‖∫ w, truncLog n (z - w) ∂μ - ∫ w, Real.log ‖z - w‖ ∂μ‖ₑ ≤
      C * ∫⁻ u in ball (0 : ℂ) (Real.exp (-(n : ℝ))), ‖Real.log ‖u‖‖ₑ := by
  set ε := Real.exp (-(n : ℝ)) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hlogε : Real.log ε = -(n : ℝ) := Real.log_exp _
  rw [← integral_sub hi' hi]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have h1 : ∀ᵐ w ∂μ, ‖truncLog n (z - w) - Real.log ‖z - w‖‖ₑ ≤
      (ball z ε).indicator (fun w ↦ ‖Real.log ‖w - z‖‖ₑ) w := by
    have hz0 : μ {z} = 0 := by
      have h2 : μ.restrict V {z} = 0 := le_antisymm ((hC {z}).trans (by simp)) zero_le
      rwa [Measure.restrict_apply (measurableSet_singleton z),
        inter_eq_left.2 (singleton_subset_iff.2 (hz (mem_ball_self hε0)))] at h2
    have h3 : ∀ᵐ w ∂μ, w ≠ z := by rw [ae_iff]; simpa using hz0
    filter_upwards [h3] with w hw
    have hpos : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hw.symm)
    by_cases hwb : w ∈ ball z ε
    · rw [indicator_of_mem hwb, norm_sub_rev w z]
      rw [mem_ball, dist_comm, dist_eq_norm] at hwb
      have h4 : truncLog n (z - w) = -(n : ℝ) := by
        rw [truncLog, max_eq_right hwb.le, hlogε]
      have h5 : Real.log ‖z - w‖ ≤ -(n : ℝ) := by
        rw [← hlogε]; exact Real.log_le_log hpos hwb.le
      have h6 : (0 : ℝ) ≤ n := by positivity
      rw [h4, eNorm_le_iff_norm_le, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [indicator_of_notMem hwb]
      rw [mem_ball, dist_comm, dist_eq_norm, not_lt] at hwb
      rw [truncLog, max_eq_left hwb, sub_self, eNorm_zero]
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_indicator measurableSet_ball]
  calc ∫⁻ w in ball z ε, ‖Real.log ‖w - z‖‖ₑ ∂μ
      = ∫⁻ w in ball z ε, ‖Real.log ‖w - z‖‖ₑ ∂(μ.restrict V) := by
        rw [Measure.restrict_restrict measurableSet_ball, inter_eq_left.2 hz]
    _ ≤ ∫⁻ w in ball z ε, ‖Real.log ‖w - z‖‖ₑ ∂(C • volume) :=
        lintegral_mono' (Measure.restrict_mono le_rfl hC) le_rfl
    _ = C * ∫⁻ w in ball z ε, ‖Real.log ‖w - z‖‖ₑ := by
        rw [Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
    _ = C * ∫⁻ u in ball (0 : ℂ) ε, ‖Real.log ‖u‖‖ₑ := by
        congr 1
        rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
        refine Eq.trans (lintegral_congr fun w ↦ ?_) (lintegral_sub_right_eq_self _ z)
        by_cases hwb : w ∈ ball z ε
        · rw [indicator_of_mem hwb, indicator_of_mem]
          rwa [mem_ball_zero_iff, ← dist_eq_norm]
        · rw [indicator_of_notMem hwb, indicator_of_notMem]
          rwa [mem_ball_zero_iff, ← dist_eq_norm]

/-- The local `L¹` norm of the logarithm on small discs tends to zero. -/
theorem tendsto_lintegral_log_ball :
    Tendsto (fun n : ℕ ↦ ∫⁻ u in ball (0 : ℂ) (Real.exp (-(n : ℝ))), ‖Real.log ‖u‖‖ₑ) atTop
      (𝓝 0) := by
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h1 : ∫⁻ u in ball (0 : ℂ) 2, ‖Real.log ‖u‖‖ₑ ≠ ⊤ :=
    ((((TauCeti.locallyIntegrable_log_norm (E := ℂ) (μ := volume)).integrableOn_isCompact
      (isCompact_closedBall 0 2)).mono_set ball_subset_closedBall).2).ne
  have h2 : Tendsto (fun n : ℕ ↦ (volume.restrict (ball (0 : ℂ) 2))
      (ball (0 : ℂ) (Real.exp (-(n : ℝ))))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ ↦ volume (ball (0 : ℂ) (Real.exp (-(n : ℝ))))) atTop (𝓝 0) := by
      have h4 : (fun n : ℕ ↦ volume (ball (0 : ℂ) (Real.exp (-(n : ℝ))))) =
          fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-(n : ℝ))) ^ 2 * NNReal.pi := by
        funext n; exact Complex.volume_ball _ _
      rw [h4]
      have h5 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-(n : ℝ))) ^ 2) atTop (𝓝 0) := by
        have h6 := ENNReal.Tendsto.pow (n := 2) (ENNReal.tendsto_ofReal hexp)
        simpa using h6
      have h7 := ENNReal.Tendsto.mul_const (b := (NNReal.pi : ℝ≥0∞)) h5 (Or.inr ENNReal.coe_ne_top)
      simpa using h7
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
      (fun _ ↦ zero_le) fun _ ↦ Measure.restrict_apply_le _ _
  refine (tendsto_setLIntegral_zero h1 h2).congr fun n ↦ ?_
  rw [Measure.restrict_restrict measurableSet_ball, inter_eq_left.2]
  refine ball_subset_ball ?_
  have : Real.exp (-(n : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
  linarith

/-- `hatQ` is continuous on open sets where the minimizer has bounded density. -/
theorem IsMinimizer.continuousOn_realHat (h : IsMinimizer Q σ) {V : Set ℂ} (hV : IsOpen V)
    {C : ℝ≥0} (hC : σ.restrict V ≤ C • volume) : ContinuousOn (realHat Q σ) V := by
  have := h.prob
  obtain ⟨R, -, hR⟩ := exists_ae_norm_le h.compact
  suffices hs : ContinuousOn (fun z ↦ ∫ w, Real.log ‖z - w‖ ∂σ) V from
    continuousOn_const.add (continuousOn_const.mul hs)
  refine continuousOn_of_locally_uniform_approx_of_continuousWithinAt fun z hz u hu ↦ ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hV z hz
  have h1 : Tendsto (fun n : ℕ ↦ (C : ℝ≥0∞) *
      ∫⁻ u in ball (0 : ℂ) (Real.exp (-(n : ℝ))), ‖Real.log ‖u‖‖ₑ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul tendsto_lintegral_log_ball
      (Or.inr (ENNReal.coe_ne_top (r := C)))
  have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn1, hn2⟩ := ((h1.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).and
    (h2.eventually_lt_const (half_pos hδ))).exists
  refine ⟨ball z (δ / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z (half_pos hδ)),
    fun z ↦ ∫ w, truncLog n (z - w) ∂σ, (continuous_integral_truncLog hR n).continuousWithinAt,
    fun y hy ↦ hεu ?_⟩
  have h3 : ball y (Real.exp (-(n : ℝ))) ⊆ V := by
    refine (ball_subset_ball' ?_).trans hδV
    rw [mem_ball] at hy
    linarith
  have h4 := truncLog_sub_integral_le hC h3 (h.integrable_log y)
    (integrable_truncLog hR n y)
  have h5 := h4.trans_lt hn1
  rw [dist_comm, dist_eq_norm]
  rw [← ofReal_norm] at h5
  exact (ENNReal.ofReal_lt_ofReal_iff hε).1 h5

end AKMW.Potential

end
