module

public import AKMW.Lib.Limit.Kernel
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Convergence of the subtracted potentials (997-1012)

If the measures `μ j` have densities which are bounded and converge in `L¹` on every disc, and
the integrals of `|w|⁻³` over the complements of large discs are small, then the potentials
`∫ subKer z w dμ_j(w)` converge uniformly on every disc; in particular they are bounded there
uniformly in `j`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Limit

/-- The potential (997-1001). -/
@[expose] noncomputable def subPot (μ : Measure ℂ) (z : ℂ) : ℝ := ∫ w, subKer z w ∂μ

/-- The tail integral of (1006-1011). -/
@[expose] noncomputable def tail (μ : Measure ℂ) (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ w in (ball 0 R)ᶜ, ENNReal.ofReal ((‖w‖ ^ 3)⁻¹) ∂μ

theorem tail_area_one_ne_top : tail area 1 ≠ ⊤ := by
  have h := finite_integral_one_add_norm (μ := area) (E := ℂ) (r := 3)
    (by rw [Complex.finrank_real_complex]; norm_num)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 8)) h.ne) ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' measurableSet_ball.compl fun w hw ↦ ?_).trans
    (lintegral_mono' Measure.restrict_le_self le_rfl)
  have h1 : 1 ≤ ‖w‖ := by simpa using hw
  rw [← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_neg (by positivity), show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc 1 * (1 + ‖w‖) ^ 3 ≤ (2 * ‖w‖) ^ 3 := by rw [one_mul]; gcongr; linarith
    _ = 8 * ‖w‖ ^ 3 := by ring

theorem tail_area {R : ℝ} (hR : 0 < R) : tail area R = ENNReal.ofReal R⁻¹ * tail area 1 := by
  have h := lintegral_chart 0 hR.ne' 0
    (((ball (0 : ℂ) R)ᶜ).indicator fun w ↦ ENNReal.ofReal ((‖w‖ ^ 3)⁻¹))
  rw [lintegral_indicator measurableSet_ball.compl] at h
  rw [tail, ← h, tail, ← lintegral_indicator measurableSet_ball.compl,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z ↦ ?_
  have hc : chart 0 R 0 z = R * z := by simp [chart]
  have hn : ‖chart 0 R 0 z‖ = R * ‖z‖ := by
    rw [hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
  by_cases hz : 1 ≤ ‖z‖
  · have h1 : z ∈ (ball (0 : ℂ) 1)ᶜ := by simpa using hz
    have h2 : chart 0 R 0 z ∈ (ball (0 : ℂ) R)ᶜ := by
      rw [mem_compl_iff, mem_ball_zero_iff, hn, not_lt]; nlinarith
    rw [indicator_of_mem h1, indicator_of_mem h2, hn, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  · have h1 : z ∉ (ball (0 : ℂ) 1)ᶜ := by simpa using hz
    have h2 : chart 0 R 0 z ∉ (ball (0 : ℂ) R)ᶜ := by
      rw [mem_compl_iff, mem_ball_zero_iff, hn, not_not]; push Not at hz; nlinarith
    rw [indicator_of_notMem h1, indicator_of_notMem h2, mul_zero, mul_zero]

theorem tendsto_tail_area : Tendsto (tail area) atTop (𝓝 0) := by
  have h : Tendsto (fun R : ℝ ↦ ENNReal.ofReal R⁻¹ * tail area 1) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (b := tail area 1)
      (ENNReal.tendsto_ofReal tendsto_inv_atTop_zero) (Or.inr tail_area_one_ne_top)
    simpa using this
  exact h.congr' ((eventually_gt_atTop 0).mono fun R hR ↦ (tail_area hR).symm)

theorem integrableOn_subKer_area (z : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (subKer z) (ball 0 R) area := by
  have h1 : IntegrableOn (fun w ↦ Real.log ‖z - w‖) (ball 0 R) area :=
    ((TauCeti.locallyIntegrable_log_norm_sub (μ := area) z).integrableOn_isCompact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have h2 : IntegrableOn (corr z) (ball 0 R) area := by
    refine Measure.integrableOn_of_bounded (M := R + ‖z‖ + ‖z‖ ^ 2) measure_ball_lt_top.ne
      (measurable_corr z).aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun w hw ↦
      abs_corr_le le_rfl (mem_ball_zero_iff.1 hw).le hR)
  exact h1.sub h2

/-- `μ` has the density `g` with respect to `area` on the disc `ball 0 R`, `0 ≤ g ≤ C` there. -/
structure HasDensityOn (μ : Measure ℂ) (g : ℂ → ℝ) (C R : ℝ) : Prop where
  meas : Measurable g
  nonneg : ∀ w ∈ ball (0 : ℂ) R, 0 ≤ g w
  le : ∀ w ∈ ball (0 : ℂ) R, g w ≤ C
  eq : μ.restrict (ball 0 R) =
    (area.restrict (ball 0 R)).withDensity fun w ↦ ENNReal.ofReal (g w)

variable {μ ν : Measure ℂ} {g h : ℂ → ℝ} {C r R : ℝ} {z : ℂ}

theorem HasDensityOn.integrableOn_mul (H : HasDensityOn μ g C R) (hR : 0 ≤ R) (z : ℂ) :
    IntegrableOn (fun w ↦ g w * subKer z w) (ball 0 R) area :=
  Integrable.bdd_mul (c := C) (integrableOn_subKer_area z hR) H.meas.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun w hw ↦ by
      rw [Real.norm_of_nonneg (H.nonneg w hw)]; exact H.le w hw))

theorem HasDensityOn.toReal_smul (H : HasDensityOn μ g C R) (f : ℂ → ℝ) :
    (fun w ↦ (ENNReal.ofReal (g w)).toReal • f w) =ᵐ[area.restrict (ball 0 R)]
      fun w ↦ g w * f w :=
  (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun w hw ↦ by
    simp only [ENNReal.toReal_ofReal (H.nonneg w hw), smul_eq_mul])

theorem HasDensityOn.integrableOn_near (H : HasDensityOn μ g C R) (hR : 0 ≤ R) (z : ℂ) :
    IntegrableOn (subKer z) (ball 0 R) μ := by
  rw [IntegrableOn, H.eq, integrable_withDensity_iff_integrable_smul' H.meas.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact (H.integrableOn_mul hR z).congr (H.toReal_smul _).symm

theorem HasDensityOn.integral_near (H : HasDensityOn μ g C R) (f : ℂ → ℝ) :
    ∫ w in ball 0 R, f w ∂μ = ∫ w in ball 0 R, g w * f w ∂area := by
  rw [H.eq, integral_withDensity_eq_integral_toReal_smul H.meas.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (H.toReal_smul f)

theorem lintegral_far_le (hz : ‖z‖ ≤ r) (h1 : 1 ≤ R) (h2 : 2 * r ≤ R) :
    ∫⁻ w in (ball 0 R)ᶜ, ‖subKer z w‖ₑ ∂μ ≤ ENNReal.ofReal (r ^ 3) * tail μ R := by
  rw [tail, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball.compl fun w hw ↦ ?_
  have hw' : R ≤ ‖w‖ := by simpa using hw
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((abs_subKer_le (h1.trans hw') (by linarith)).trans ?_)
  gcongr

theorem integrableOn_far (hz : ‖z‖ ≤ r) (h1 : 1 ≤ R) (h2 : 2 * r ≤ R) (ht : tail μ R ≠ ⊤) :
    IntegrableOn (subKer z) (ball 0 R)ᶜ μ :=
  ⟨(measurable_subKer z).aestronglyMeasurable, (lintegral_far_le hz h1 h2).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht.lt_top)⟩

theorem HasDensityOn.integrable (H : HasDensityOn μ g C R) (hz : ‖z‖ ≤ r) (h1 : 1 ≤ R)
    (h2 : 2 * r ≤ R) (ht : tail μ R ≠ ⊤) : Integrable (subKer z) μ := by
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : ℂ) R)]
  exact (H.integrableOn_near (by linarith) z).union (integrableOn_far hz h1 h2 ht)

/-- Comparison of two potentials by the difference of the densities on a disc and the tails. -/
theorem eNorm_subPot_sub_le (H : HasDensityOn μ g C R) (H' : HasDensityOn ν h C R)
    (hz : ‖z‖ ≤ r) (h1 : 1 ≤ R) (h2 : 2 * r ≤ R) (ht : tail μ R ≠ ⊤) (ht' : tail ν R ≠ ⊤) :
    ‖subPot μ z - subPot ν z‖ₑ ≤ ∫⁻ w in ball 0 R, ‖subKer z w‖ₑ * ‖g w - h w‖ₑ ∂area +
      ENNReal.ofReal (r ^ 3) * tail μ R + ENNReal.ofReal (r ^ 3) * tail ν R := by
  have hR : 0 ≤ R := by linarith
  have e1 := integral_add_compl (s := ball (0 : ℂ) R) measurableSet_ball (H.integrable hz h1 h2 ht)
  have e2 := integral_add_compl (s := ball (0 : ℂ) R) measurableSet_ball (H'.integrable hz h1 h2 ht')
  have e3 : ∫ w in ball 0 R, subKer z w ∂μ - ∫ w in ball 0 R, subKer z w ∂ν =
      ∫ w in ball 0 R, subKer z w * (g w - h w) ∂area := by
    rw [H.integral_near, H'.integral_near, ← integral_sub (H.integrableOn_mul hR z)
      (H'.integrableOn_mul hR z)]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ by ring)
  have e4 : subPot μ z - subPot ν z = ∫ w in ball 0 R, subKer z w * (g w - h w) ∂area +
      ∫ w in (ball 0 R)ᶜ, subKer z w ∂μ - ∫ w in (ball 0 R)ᶜ, subKer z w ∂ν := by
    rw [subPot, subPot, ← e1, ← e2, ← e3]; ring
  rw [e4]
  refine eNorm_sub_le.trans (add_le_add ((eNorm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun w ↦ ?_)
    rw [eNorm_mul]
  · exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_far_le hz h1 h2)
  · exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_far_le hz h1 h2)

/-- Convergence of the subtracted potentials, uniformly on discs. -/
theorem subPot_tendsto {μ : ℕ → Measure ℂ} {g : ℕ → ℂ → ℝ}
    (hμ : ∀ R, ∀ᶠ j in atTop, HasDensityOn (μ j) (g j) C R) (hν : ∀ R, HasDensityOn ν h C R)
    (htail : ∀ ε > 0, ∃ R₀, ∀ R ≥ R₀, ∀ᶠ j in atTop, tail (μ j) R ≤ ε)
    (htail' : Tendsto (tail ν) atTop (𝓝 0))
    (hL : ∀ R, Tendsto (fun j ↦ ∫⁻ w in ball 0 R, ‖g j w - h w‖ₑ ∂area) atTop (𝓝 0))
    (r : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ z, ‖z‖ ≤ r →
      Integrable (subKer z) (μ j) ∧ ‖subPot (μ j) z - subPot ν z‖ₑ ≤ ε := by
  wlog hεt : ε ≠ ⊤ generalizing ε
  · filter_upwards [this one_pos ENNReal.one_ne_top] with j hj z hz
    exact ⟨(hj z hz).1, by push Not at hεt; rw [hεt]; exact le_top⟩
  set τ : ℝ≥0∞ := ε / 2 / 2 / (ENNReal.ofReal (r ^ 3) + 1) with hτ
  have hτ0 : 0 < τ := ENNReal.div_pos
    (ENNReal.half_pos (ENNReal.half_pos hε.ne').ne').ne' (by simp)
  have hτ1 : ENNReal.ofReal (r ^ 3) * τ ≤ ε / 2 / 2 :=
    calc _ ≤ (ENNReal.ofReal (r ^ 3) + 1) * τ := by gcongr; exact le_self_add
      _ ≤ _ := ENNReal.mul_div_le
  have hτt : τ ≠ ⊤ := ENNReal.div_ne_top
    (ENNReal.div_ne_top (ENNReal.div_ne_top hεt (by simp)) (by simp)) (by simp)
  obtain ⟨R₁, hR₁⟩ := htail τ hτ0
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 (htail'.eventually_le_const hτ0)
  set R := max (max 1 (2 * r)) (max R₁ R₂)
  have h1 : 1 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : 2 * r ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : R₁ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : R₂ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨δ, hδ, hδ'⟩ := exists_lintegral_subKer_le r R hR0 (ENNReal.ofReal C)
    ENNReal.ofReal_ne_top (ENNReal.half_pos hε.ne')
  filter_upwards [hμ R, hR₁ R h3, (hL R).eventually_le_const hδ] with j H ht hd z hz
  have ht1 : tail (μ j) R ≠ ⊤ := ne_top_of_le_ne_top hτt ht
  have ht2 : tail ν R ≠ ⊤ := ne_top_of_le_ne_top hτt (hR₂ R h4)
  refine ⟨H.integrable hz h1 h2 ht1,
    (eNorm_subPot_sub_le H (hν R) hz h1 h2 ht1 ht2).trans ?_⟩
  have h5 := hδ' z hz (fun w ↦ ‖g j w - h w‖ₑ)
    ((H.meas.sub (hν R).meas).eNorm.aemeasurable) (fun w hw ↦ by
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_eq_abs, abs_le]
      have a1 := H.nonneg w hw
      have a2 := H.le w hw
      have a3 := (hν R).nonneg w hw
      have a4 := (hν R).le w hw
      constructor <;> linarith) hd
  calc _ ≤ ε / 2 + ε / 2 / 2 + ε / 2 / 2 := by
        gcongr
        · exact (mul_le_mul_right ht _).trans hτ1
        · exact (mul_le_mul_right (hR₂ R h4) _).trans hτ1
    _ = ε := by rw [add_assoc, ENNReal.add_halves, ENNReal.add_halves]

end AKMW.Limit

end
