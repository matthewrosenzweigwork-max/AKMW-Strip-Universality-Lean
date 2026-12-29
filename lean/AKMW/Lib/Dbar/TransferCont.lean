module

public import AKMW.Lib.Dbar.Plate

/-!
# Continuity of `b_{N,R}` (1494-1495)

"Since the integrand is locally integrable and `ρ_{N,R}` is bounded [...], `b_{N,R}` is continuous."
The kernel is truncated near its pole; the error is at most `|E|⁻¹ ∫_{|u| < r} log (1 + R²/|u|²) du`,
uniformly in the center.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Dbar

variable {R α β : ℝ} {E : Set ℂ}

/-- The integrand of `eq:transfer` is locally integrable (1494). -/
theorem locallyIntegrable_transferKer (hR : 0 < R) : LocallyIntegrable (transferKer R) volume := by
  have h1 : LocallyIntegrable (fun u : ℂ ↦ Real.log (‖u‖ ^ 2 + R ^ 2)) volume :=
    (Continuous.log (by fun_prop) fun u ↦ by positivity).locallyIntegrable
  have h2 : LocallyIntegrable (fun u : ℂ ↦ (2 : ℝ) • Real.log ‖u‖) volume :=
    (TauCeti.locallyIntegrable_log_norm (E := ℂ) (μ := volume)).smul (2 : ℝ)
  refine locallyIntegrable_iff.2 fun K hK ↦ ?_
  refine ((locallyIntegrable_iff.1 (h1.sub h2)) K hK).congr (ae_restrict_of_ae ?_)
  have h0 : ∀ᵐ u : ℂ, u ≠ 0 := by simp [ae_iff]
  filter_upwards [h0] with u hu
  simp only [Pi.sub_apply, smul_eq_mul, transferKer_eq hu]

/-- The kernel truncated at distance `r` from its pole. -/
@[expose] noncomputable def truncKer (R r : ℝ) (u : ℂ) : ℝ :=
  Real.log (1 + R ^ 2 / max ‖u‖ r ^ 2)

theorem continuous_truncKer {r : ℝ} (hr : 0 < r) : Continuous (truncKer R r) := by
  unfold truncKer
  have h : ∀ u : ℂ, 0 < max ‖u‖ r := fun u ↦ lt_max_of_lt_right hr
  refine Continuous.log (continuous_const.add (continuous_const.div (by fun_prop) fun u ↦ ?_))
    fun u ↦ ?_
  · have := h u; positivity
  · have := h u; positivity

theorem truncKer_mem {r : ℝ} (hr : 0 < r) (u : ℂ) :
    0 ≤ truncKer R r u ∧ truncKer R r u ≤ Real.log (1 + R ^ 2 / r ^ 2) := by
  have h : 0 < max ‖u‖ r := lt_max_of_lt_right hr
  constructor
  · refine Real.log_nonneg ?_
    have : 0 ≤ R ^ 2 / max ‖u‖ r ^ 2 := by positivity
    linarith
  · refine Real.log_le_log (by positivity) ?_
    gcongr
    exact le_max_right _ _

theorem abs_transferKer_sub_le {r : ℝ} (hr : 0 < r) {u : ℂ} (hu : u ≠ 0) :
    |transferKer R u - truncKer R r u| ≤ (ball (0 : ℂ) r).indicator (transferKer R) u := by
  have h0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  by_cases h : u ∈ ball (0 : ℂ) r
  · rw [indicator_of_mem h]
    have h1 : truncKer R r u ≤ transferKer R u := by
      refine Real.log_le_log ?_ ?_
      · have : 0 < max ‖u‖ r := lt_max_of_lt_right hr
        positivity
      · gcongr; exact le_max_left _ _
    rw [abs_of_nonneg (sub_nonneg.2 h1)]
    linarith [(truncKer_mem (R := R) hr u).1]
  · rw [indicator_of_notMem h]
    rw [mem_ball_zero_iff, not_lt] at h
    simp [transferKer, truncKer, max_eq_left h]

theorem tendsto_setIntegral_transferKer (hR : 0 < R) :
    Tendsto (fun n : ℕ ↦ ∫ u in ball (0 : ℂ) (n + 1 : ℝ)⁻¹, transferKer R u) atTop (𝓝 0) := by
  have hanti : Antitone fun n : ℕ ↦ ball (0 : ℂ) (n + 1 : ℝ)⁻¹ := fun n m h ↦
    ball_subset_ball (by gcongr)
  have hi : IntegrableOn (transferKer R) (ball (0 : ℂ) ((0 : ℕ) + 1 : ℝ)⁻¹) :=
    (locallyIntegrable_iff.1 (locallyIntegrable_transferKer hR) _
      (isCompact_closedBall 0 _)).mono_set ball_subset_closedBall
  have h := tendsto_setIntegral_of_antitone (μ := volume) (f := transferKer R)
    (fun n : ℕ ↦ measurableSet_ball) hanti ⟨0, hi⟩
  have he : ⋂ n : ℕ, ball (0 : ℂ) (n + 1 : ℝ)⁻¹ = {0} := by
    ext u
    simp only [mem_iInter, mem_ball_zero_iff, mem_singleton_iff]
    refine ⟨fun hu ↦ ?_, fun hu n ↦ by rw [hu, norm_zero]; positivity⟩
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hne)
    rw [one_div] at hn
    exact absurd (hu n) (not_lt.2 hn.le)
  rwa [he, setIntegral_measure_zero _ (by simp)] at h

/-- `b_{N,R}` is continuous (1494-1495). -/
theorem IsPlate.continuous_transfer (H : IsPlate R α β E) : Continuous (transfer R (unif E)) := by
  have hR := H.R_pos
  have hp := H.prob
  have hvol : 0 < volume.real E := lt_of_lt_of_le (by
    have := sub_pos.2 H.lt; positivity) H.real_le
  refine continuous_of_uniform_approx_of_continuous fun V hV ↦ ?_
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.1 hV
  have h1 := (tendsto_setIntegral_transferKer hR).const_mul (volume.real E)⁻¹
  rw [mul_zero] at h1
  obtain ⟨n, hn⟩ := (h1.eventually_lt_const hε).exists
  set r : ℝ := (n + 1 : ℝ)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hk : ∀ z : ℂ, Continuous fun w ↦ truncKer R r (z - w) := fun z ↦
    (continuous_truncKer hr0).comp (by fun_prop)
  have hb : ∀ z w : ℂ, ‖truncKer R r (z - w)‖ ≤ Real.log (1 + R ^ 2 / r ^ 2) := fun z w ↦ by
    rw [Real.norm_of_nonneg (truncKer_mem hr0 _).1]; exact (truncKer_mem hr0 _).2
  refine ⟨fun z ↦ ∫ w, truncKer R r (z - w) ∂unif E, ?_, fun z ↦ hεV ?_⟩
  · refine continuous_of_dominated (bound := fun _ ↦ Real.log (1 + R ^ 2 / r ^ 2))
      (fun z ↦ (hk z).aestronglyMeasurable) (fun z ↦ .of_forall (hb z)) (integrable_const _)
      (.of_forall fun w ↦ (continuous_truncKer hr0).comp (by fun_prop))
  have i2 : Integrable (fun w ↦ truncKer R r (z - w)) (unif E) :=
    Integrable.of_bound (hk z).aestronglyMeasurable _ (.of_forall (hb z))
  set G : ℂ → ℝ := (ball (0 : ℂ) r).indicator (transferKer R) with hG
  have hG0 : ∀ u, 0 ≤ G u := fun u ↦ indicator_nonneg (fun _ _ ↦ transferKer_nonneg _ _) u
  have iG : Integrable G := (integrable_indicator_iff measurableSet_ball).2
    ((locallyIntegrable_iff.1 (locallyIntegrable_transferKer hR) _
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall)
  have iG' : Integrable fun w ↦ G (z - w) := iG.comp_sub_left z
  have h2 : ∀ᵐ w ∂volume.restrict E, ‖transferKer R (z - w) - truncKer R r (z - w)‖ ≤ G (z - w) := by
    have h0 : ∀ᵐ w : ℂ, w ≠ z := by simp [ae_iff]
    refine ae_restrict_of_ae (h0.mono fun w hw ↦ ?_)
    exact abs_transferKer_sub_le hr0 (sub_ne_zero.2 hw.symm)
  rw [dist_eq_norm, transfer, ← integral_sub (H.integrable z) i2]
  calc ‖∫ w, (transferKer R (z - w) - truncKer R r (z - w)) ∂unif E‖
      = (volume.real E)⁻¹ * ‖∫ w in E, (transferKer R (z - w) - truncKer R r (z - w))‖ := by
        rw [unif, integral_smul_measure, norm_smul, ENNReal.toReal_inv,
          Real.norm_of_nonneg (by positivity), measureReal_def]
    _ ≤ (volume.real E)⁻¹ * ∫ w in E, G (z - w) := by
        gcongr
        exact norm_integral_le_of_norm_le iG'.integrableOn h2
    _ ≤ (volume.real E)⁻¹ * ∫ w, G (z - w) :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral iG' (.of_forall fun w ↦ hG0 _))
          (by positivity)
    _ = (volume.real E)⁻¹ * ∫ u in ball (0 : ℂ) r, transferKer R u := by
        rw [integral_sub_left_eq_self G volume z, hG, integral_indicator measurableSet_ball]
    _ < ε := hn

end AKMW.Dbar

end
