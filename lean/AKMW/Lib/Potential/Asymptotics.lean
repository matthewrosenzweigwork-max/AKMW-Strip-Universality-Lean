module

public import AKMW.Lib.Potential.Weights
public import AKMW.Lib.Processes.Area
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The weight for `λ_N = 0` at infinity (paper 471-478)

`e^{-N Q̂(Z)} ∏ |Z - x_j|²` with `N - 1` points `x_j` is asymptotic to a constant times `|Z|^{-2}`,
so its integral over discs grows like the logarithm of the radius.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal

public section

namespace AKMW.Potential

variable {Q : ℂ → EReal} {σ : Measure ℂ}

/-- The weight `e^{-N Q̂}` as a real exponential. -/
theorem IsMinimizer.expWeight_hatQ (h : IsMinimizer Q σ) (N : ℕ) (z : ℂ) :
    expWeight (hatQ Q σ) N z = ENNReal.ofReal (Real.exp (-(N * realHat Q σ z))) := by
  rw [expWeight, h.hatQ_eq, ← EReal.coe_coe_eq_natCast, ← EReal.coe_mul, ← EReal.coe_neg,
    EReal.exp_coe]

theorem IsMinimizer.toReal_expWeight_hatQ (h : IsMinimizer Q σ) (N : ℕ) (z : ℂ) :
    (expWeight (hatQ Q σ) N z).toReal = Real.exp (-(N * realHat Q σ z)) := by
  rw [h.expWeight_hatQ, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- `Q̂(Z) = c + 2 log |Z| + o(1)`. -/
theorem IsMinimizer.tendsto_realHat_sub (h : IsMinimizer Q σ) :
    Tendsto (fun z ↦ realHat Q σ z - (potConst Q σ + 2 * Real.log ‖z‖)) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨R, hR, hb⟩ := h.exists_abs_realHat_sub_le
  have h1 : Tendsto (fun z : ℂ ↦ 4 * R / ‖z‖) (cocompact ℂ) (𝓝 0) :=
    (tendsto_norm_cocompact_atTop (E := ℂ)).const_div_atTop (4 * R)
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop (2 * R)] with z hz
  rw [Real.norm_eq_abs]
  exact hb z hz

/-- `e^{-N Q̂(Z)} |Z|^{2N} → e^{-N c}`. -/
theorem IsMinimizer.tendsto_exp_mul (h : IsMinimizer Q σ) (N : ℕ) :
    Tendsto (fun z ↦ Real.exp (-(N * realHat Q σ z)) * (‖z‖ ^ 2) ^ N) (cocompact ℂ)
      (𝓝 (Real.exp (-(N * potConst Q σ)))) := by
  have h1 : Tendsto (fun z ↦ Real.exp (-(N * potConst Q σ)) *
      Real.exp (-(N * (realHat Q σ z - (potConst Q σ + 2 * Real.log ‖z‖))))) (cocompact ℂ)
      (𝓝 (Real.exp (-(N * potConst Q σ)) * Real.exp (-(N * 0)))) :=
    ((Real.continuous_exp.tendsto _).comp ((h.tendsto_realHat_sub.const_mul _).neg)).const_mul _
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop 0] with z hz
  have h2 : (‖z‖ ^ 2) ^ N = Real.exp (N * (2 * Real.log ‖z‖)) := by
    rw [Real.exp_natCast_mul]
    congr 1
    rw [show (2 : ℝ) * Real.log ‖z‖ = ((2 : ℕ) : ℝ) * Real.log ‖z‖ by norm_num,
      Real.exp_natCast_mul, Real.exp_log hz]
  rw [h2, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- `|Z - x| / |Z| → 1`. -/
theorem tendsto_norm_sub_div (x : ℂ) :
    Tendsto (fun z : ℂ ↦ ‖z - x‖ / ‖z‖) (cocompact ℂ) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun z : ℂ ↦ ‖x‖ / ‖z‖) (cocompact ℂ) (𝓝 0) :=
    (tendsto_norm_cocompact_atTop (E := ℂ)).const_div_atTop ‖x‖
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h1
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop 0] with z hz
  rw [Real.norm_eq_abs, div_sub_one hz.ne', abs_div, abs_of_pos hz]
  gcongr
  have h2 := abs_norm_sub_norm_le (z - x) z
  rwa [sub_sub_cancel_left, norm_neg] at h2

/-- The displayed asymptotics (474-478), as a limit. -/
theorem IsMinimizer.tendsto_weight_mul (h : IsMinimizer Q σ) {N : ℕ} (hN : 1 ≤ N)
    (x : Fin (N - 1) → ℂ) :
    Tendsto (fun z ↦ ((expWeight (hatQ Q σ) N z).toReal * ∏ j, ‖z - x j‖ ^ 2) * ‖z‖ ^ 2)
      (cocompact ℂ) (𝓝 (Real.exp (-(N * potConst Q σ)))) := by
  have h1 : Tendsto (fun z : ℂ ↦ ∏ j, (‖z - x j‖ / ‖z‖) ^ 2) (cocompact ℂ) (𝓝 1) := by
    have h2 := tendsto_finsetProd (Finset.univ : Finset (Fin (N - 1))) fun j _ ↦
      (tendsto_norm_sub_div (x j)).pow 2
    simpa using h2
  have h3 := (h.tendsto_exp_mul N).mul h1
  rw [mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop 0] with z hz
  have h4 : ∏ j, (‖z - x j‖ / ‖z‖) ^ 2 = (∏ j, ‖z - x j‖ ^ 2) / (‖z‖ ^ 2) ^ (N - 1) := by
    simp only [div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h5 : (‖z‖ ^ 2) ^ N = (‖z‖ ^ 2) ^ (N - 1) * ‖z‖ ^ 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hN]
  rw [h4, h5, h.toReal_expWeight_hatQ]
  have h6 : (‖z‖ ^ 2) ^ (N - 1) ≠ 0 := by positivity
  field_simp

/-- `∫ |Z|^{-2} dA = 2 log (R / a)` over an annulus. -/
theorem integral_annulus {a R : ℝ} (ha : 0 < a) (haR : a ≤ R) :
    ∫ z in ball (0 : ℂ) R \ ball 0 a, (‖z‖ ^ 2)⁻¹ ∂area = 2 * (Real.log R - Real.log a) := by
  have hm : MeasurableSet (ball (0 : ℂ) R \ ball 0 a) := measurableSet_ball.diff measurableSet_ball
  have hR : 0 < R := ha.trans_le haR
  have h1 : (ball (0 : ℂ) R \ ball 0 a).indicator (fun z ↦ (‖z‖ ^ 2)⁻¹) =
      fun z ↦ (Ico a R).indicator (fun r : ℝ ↦ (r ^ 2)⁻¹) ‖z‖ := by
    funext z
    by_cases hz : z ∈ ball (0 : ℂ) R \ ball 0 a
    · rw [indicator_of_mem hz, indicator_of_mem]
      rw [Set.mem_sdiff, mem_ball_zero_iff, mem_ball_zero_iff, not_lt] at hz
      exact ⟨hz.2, hz.1⟩
    · rw [indicator_of_notMem hz, indicator_of_notMem]
      rw [Set.mem_sdiff, mem_ball_zero_iff, mem_ball_zero_iff, not_lt] at hz
      exact fun h2 ↦ hz ⟨h2.2, h2.1⟩
  have h2 : volume.real (ball (0 : ℂ) 1) = Real.pi := by
    rw [Measure.real, Complex.volume_ball]; simp
  have h3 : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ ℂ - 1) •
      (Ico a R).indicator (fun r : ℝ ↦ (r ^ 2)⁻¹) y = Real.log R - Real.log a := by
    rw [Complex.finrank_real_complex]
    have h4 : ∀ y : ℝ, y ^ (2 - 1) • (Ico a R).indicator (fun r : ℝ ↦ (r ^ 2)⁻¹) y =
        (Ico a R).indicator (fun r : ℝ ↦ r⁻¹) y := by
      intro y
      by_cases hy : y ∈ Ico a R
      · have hy0 : y ≠ 0 := (ha.trans_le hy.1).ne'
        rw [indicator_of_mem hy, indicator_of_mem hy, smul_eq_mul,
          show y ^ (2 - 1) = y from pow_one y]
        field_simp
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, smul_zero]
    have h5 : Ico a R ⊆ Ioi 0 := fun y hy ↦ mem_Ioi.2 (ha.trans_le hy.1)
    simp only [h4]
    rw [setIntegral_indicator measurableSet_Ico, inter_eq_right.2 h5, integral_Ico_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le haR,
      integral_inv_of_pos ha hR, Real.log_div hR.ne' ha.ne']
  rw [← integral_indicator hm, integral_area, h1,
    integral_fun_norm_addHaar volume ((Ico a R).indicator fun r : ℝ ↦ (r ^ 2)⁻¹), h3, h2,
    Complex.finrank_real_complex, smul_eq_mul, nsmul_eq_mul]
  have := Real.pi_pos.ne'
  field_simp
  push_cast
  ring

/-- `|Z|^{-2}` is integrable over annuli. -/
theorem integrableOn_annulus {a R : ℝ} (ha : 0 < a) :
    IntegrableOn (fun z : ℂ ↦ (‖z‖ ^ 2)⁻¹) (ball (0 : ℂ) R \ ball 0 a) area := by
  have hm : MeasurableSet (ball (0 : ℂ) R \ ball 0 a) := measurableSet_ball.diff measurableSet_ball
  refine Measure.integrableOn_of_bounded (M := (a ^ 2)⁻¹)
    (Processes.area_lt_top (isBounded_ball.subset sdiff_subset)).ne
    (measurable_norm.pow_const 2).inv.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hm] with z hz
  rw [Set.mem_sdiff, mem_ball_zero_iff, mem_ball_zero_iff, not_lt] at hz
  rw [Real.norm_of_nonneg (by positivity)]
  have := hz.2
  gcongr

/-- If `F(Z) |Z|² → ℓ`, then `∫_{|Z| < R} F dA` is asymptotic to `2 ℓ log R`. -/
theorem tendsto_integral_div_log {F : ℂ → ℝ} {ℓ : ℝ}
    (hF : ∀ R, IntegrableOn F (ball 0 R) area)
    (hl : Tendsto (fun z ↦ F z * ‖z‖ ^ 2) (cocompact ℂ) (𝓝 ℓ)) :
    Tendsto (fun R : ℝ ↦ (∫ z in ball (0 : ℂ) R, F z ∂area) / Real.log R) atTop (𝓝 (2 * ℓ)) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  have h1 : ∀ᶠ z in cocompact ℂ, |F z * ‖z‖ ^ 2 - ℓ| < ε / 8 := by
    have := (Metric.tendsto_nhds.1 hl) (ε / 8) (by positivity)
    simpa only [Real.dist_eq] using this
  rw [← Metric.cobounded_eq_cocompact, hasBasis_cobounded_norm.eventually_iff] at h1
  obtain ⟨r, -, hr⟩ := h1
  set a := max r 1 with ha
  have ha1 : 1 ≤ a := le_max_right _ _
  have ha0 : 0 < a := one_pos.trans_le ha1
  have hla : 0 ≤ Real.log a := Real.log_nonneg ha1
  set K := |∫ z in ball (0 : ℂ) a, F z ∂area| + 2 * |ℓ| * Real.log a with hK
  have hK0 : 0 ≤ K := by positivity
  have key : ∀ R, a ≤ R →
      |(∫ z in ball (0 : ℂ) R, F z ∂area) - 2 * ℓ * Real.log R| ≤ K + ε / 4 * Real.log R := by
    intro R hR
    have hm : MeasurableSet (ball (0 : ℂ) R \ ball 0 a) :=
      measurableSet_ball.diff measurableSet_ball
    have h2 : ∫ z in ball (0 : ℂ) R \ ball 0 a, F z ∂area =
        (∫ z in ball (0 : ℂ) R, F z ∂area) - ∫ z in ball (0 : ℂ) a, F z ∂area :=
      setIntegral_sdiff measurableSet_ball (hF R) (ball_subset_ball hR)
    have hi := integrableOn_annulus (R := R) ha0
    have hFi : IntegrableOn F (ball (0 : ℂ) R \ ball 0 a) area := (hF R).mono_set sdiff_subset
    have h3 : |∫ z in ball (0 : ℂ) R \ ball 0 a, (F z - ℓ * (‖z‖ ^ 2)⁻¹) ∂area| ≤
        ε / 8 * (2 * (Real.log R - Real.log a)) := by
      rw [← integral_annulus ha0 hR, ← integral_const_mul, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (hi.const_mul _) ?_
      filter_upwards [ae_restrict_mem hm] with z hz
      rw [Set.mem_sdiff, mem_ball_zero_iff, mem_ball_zero_iff, not_lt] at hz
      have hz0 : 0 < ‖z‖ := ha0.trans_le hz.2
      have h4 := hr (show r ≤ ‖z‖ from (le_max_left _ _).trans hz.2)
      have h5 : F z - ℓ * (‖z‖ ^ 2)⁻¹ = (F z * ‖z‖ ^ 2 - ℓ) * (‖z‖ ^ 2)⁻¹ := by field_simp
      rw [h5, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (‖z‖ ^ 2)⁻¹)]
      exact mul_le_mul_of_nonneg_right h4.le (by positivity)
    rw [integral_sub hFi (hi.const_mul _), integral_const_mul, integral_annulus ha0 hR, h2] at h3
    have h6 : (∫ z in ball (0 : ℂ) R, F z ∂area) - 2 * ℓ * Real.log R =
        ((∫ z in ball (0 : ℂ) R, F z ∂area) - (∫ z in ball (0 : ℂ) a, F z ∂area) -
          ℓ * (2 * (Real.log R - Real.log a))) + (∫ z in ball (0 : ℂ) a, F z ∂area) -
          2 * ℓ * Real.log a := by ring
    have h7 : |2 * ℓ * Real.log a| = 2 * |ℓ| * Real.log a := by
      rw [abs_mul, abs_mul, abs_of_nonneg hla, abs_two]
    rw [h6]
    refine (abs_sub _ _).trans ?_
    rw [h7]
    refine (add_le_add_left (abs_add_le _ _) _).trans ?_
    rw [hK]
    nlinarith [h3, hla, hε]
  refine ⟨max a (Real.exp (4 * K / ε + 1)), fun R hR ↦ ?_⟩
  have hRa : a ≤ R := (le_max_left _ _).trans hR.le
  have h8 : 4 * K / ε + 1 < Real.log R := by
    rw [Real.lt_log_iff_exp_lt (ha0.trans_le hRa)]
    exact (le_max_right _ _).trans_lt hR
  have h9 : 0 ≤ 4 * K / ε := by positivity
  have hlog : 0 < Real.log R := by linarith
  have h10 : K < ε / 4 * Real.log R := by
    have h11 : 4 * K / ε < Real.log R := by linarith
    rw [div_lt_iff₀ hε] at h11
    linarith
  have h12 : (∫ z in ball (0 : ℂ) R, F z ∂area) / Real.log R - 2 * ℓ =
      ((∫ z in ball (0 : ℂ) R, F z ∂area) - 2 * ℓ * Real.log R) / Real.log R := by
    field_simp
  rw [Real.dist_eq, h12, abs_div, abs_of_pos hlog, div_lt_iff₀ hlog]
  have := key R hRa
  nlinarith [mul_pos hε hlog]

/-- N15 (474-478): the displayed asymptotics and the logarithmic divergence. -/
theorem weight_zero_asymp {D : Set ℂ} (hset : FreeSetting Q σ D) {N : ℕ} (hN : 1 ≤ N)
    (x : Fin (N - 1) → ℂ) :
    (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z in cocompact ℂ,
      c * ‖Z‖ ^ (-2 : ℤ) ≤ (expWeight (hatQ Q σ) N Z).toReal * ∏ j, ‖Z - x j‖ ^ 2 ∧
      (expWeight (hatQ Q σ) N Z).toReal * ∏ j, ‖Z - x j‖ ^ 2 ≤ C * ‖Z‖ ^ (-2 : ℤ)) ∧
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun R : ℝ ↦ (∫ Z in ball (0 : ℂ) R,
      (expWeight (hatQ Q σ) N Z).toReal * ∏ j, ‖Z - x j‖ ^ 2 ∂area) / Real.log R) atTop (𝓝 L) := by
  have h := hset.isMinimizer
  have := h.prob
  set ℓ := Real.exp (-(N * potConst Q σ)) with hℓ
  have hℓ0 : 0 < ℓ := Real.exp_pos _
  have hl := h.tendsto_weight_mul hN x
  constructor
  · refine ⟨ℓ / 2, by positivity, 2 * ℓ, by positivity, ?_⟩
    filter_upwards [hl.eventually_const_lt (show ℓ / 2 < ℓ by linarith),
      hl.eventually_lt_const (show ℓ < 2 * ℓ by linarith),
      (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop 0] with z h1 h2 h3
    have h4 : ‖z‖ ^ (-2 : ℤ) = (‖z‖ ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
    have h5 : 0 < ‖z‖ ^ 2 := by positivity
    rw [h4, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀ h5, le_div_iff₀ h5]
    exact ⟨h1.le, h2.le⟩
  · refine ⟨2 * ℓ, by positivity, tendsto_integral_div_log (fun R ↦ ?_) hl⟩
    obtain ⟨m, hm⟩ := h.exists_le_realHat
    simp only [h.toReal_expWeight_hatQ]
    have hc : Continuous fun z : ℂ ↦ ∏ j, ‖z - x j‖ ^ 2 := by fun_prop
    have h1 : IntegrableOn (fun z : ℂ ↦ ∏ j, ‖z - x j‖ ^ 2) (ball 0 R) area :=
      (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
        ball_subset_closedBall
    refine Integrable.bdd_mul (c := Real.exp (-(N * m))) h1 ?_ (.of_forall fun z ↦ ?_)
    · exact (Real.measurable_exp.comp
        (measurable_const.mul measurable_realHat).neg).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (hm z) (Nat.cast_nonneg N)

end AKMW.Potential

end
