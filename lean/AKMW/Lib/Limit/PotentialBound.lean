module

public import AKMW.Lib.Limit.Seq
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The bound of the subtracted potential (992-1012)

The printed estimates, with the printed split at `|w| = 2 R`: the part `|w| ≤ 2 R` is `O_R(1)`,
the tail integral satisfies the display (1008-1011), and the potential is bounded on `B_R`
uniformly in `N`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Limit

/-- The rescaled measure has mass `2 N` (993-994). -/
theorem resc_univ {σ : Measure ℂ} [IsProbabilityMeasure σ] (N : ℕ) (a : ℂ) (s θ : ℝ) :
    resc σ N a s θ univ = ENNReal.ofReal (2 * N) := by
  rw [resc_apply MeasurableSet.univ, preimage_univ, measure_univ, mul_one]

/-- The contribution of `|w| ≤ 2 R` is `O_R(1)` (1003-1005): the constant depends only on `R` and
on the bound `C₀` of the density on a disc containing `|w| ≤ 2 R`. -/
theorem exists_near_part_le (C₀ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, ∀ (μ : Measure ℂ) (g : ℂ → ℝ) (R' : ℝ), 2 * R < R' → HasDensityOn μ g C₀ R' →
      ∀ z : ℂ, ‖z‖ ≤ R →
        ∫⁻ w in closedBall 0 (2 * R), ‖subKer z w‖ₑ ∂μ ≤ ENNReal.ofReal C := by
  set L : ℝ≥0∞ := ∫⁻ u in closedBall (0 : ℂ) (3 * R), ‖Real.log ‖u‖‖ₑ ∂area with hL
  set K : ℝ≥0∞ := ENNReal.ofReal (2 * R + R + R ^ 2) with hK
  set T : ℝ≥0∞ := ENNReal.ofReal C₀ * (L + K * area (closedBall (0 : ℂ) (2 * R))) with hT
  have hTt : T ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
    ⟨lintegral_log_ne_top _, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (isCompact_closedBall _ _).measure_lt_top.ne⟩)
  refine ⟨T.toReal, fun μ g R' hRR' H z hz ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hTt]
  have hsub : closedBall (0 : ℂ) (2 * R) ⊆ ball 0 R' := closedBall_subset_ball hRR'
  have hm : MeasurableSet (closedBall (0 : ℂ) (2 * R)) := isClosed_closedBall.measurableSet
  have hsm : Measurable fun w ↦ ‖subKer z w‖ₑ := (measurable_subKer z).eNorm
  have e : μ.restrict (closedBall 0 (2 * R)) =
      (area.restrict (closedBall 0 (2 * R))).withDensity fun w ↦ ENNReal.ofReal (g w) := by
    have := congrArg (fun ν : Measure ℂ ↦ ν.restrict (closedBall 0 (2 * R))) H.eq
    rwa [Measure.restrict_restrict hm, restrict_withDensity hm, Measure.restrict_restrict hm,
      inter_eq_left.2 hsub] at this
  rw [e, lintegral_withDensity_eq_lintegral_mul _ H.meas.ennreal_ofReal hsm]
  have hlog : Measurable fun u : ℂ ↦ ‖Real.log ‖u‖‖ₑ :=
    (Real.measurable_log.comp measurable_norm).eNorm
  have hind : Measurable ((closedBall (0 : ℂ) (3 * R)).indicator fun u ↦ ‖Real.log ‖u‖‖ₑ) :=
    hlog.indicator isClosed_closedBall.measurableSet
  calc _ ≤ ∫⁻ w in closedBall 0 (2 * R), ENNReal.ofReal C₀ *
        ((closedBall (0 : ℂ) (3 * R)).indicator (fun u ↦ ‖Real.log ‖u‖‖ₑ) (z - w) + K) ∂area := by
        refine setLIntegral_mono' hm fun w hw ↦ ?_
        have hw2 : ‖w‖ ≤ 2 * R := mem_closedBall_zero_iff.1 hw
        have hmem : z - w ∈ closedBall (0 : ℂ) (3 * R) :=
          mem_closedBall_zero_iff.2 ((norm_sub_le _ _).trans (by linarith))
        rw [indicator_of_mem hmem]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal (H.le w (hsub hw))) ?_
        refine (eNorm_sub_le (a := Real.log ‖z - w‖) (b := corr z w)).trans
          (add_le_add le_rfl ?_)
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (abs_corr_le hz hw2 (by positivity))
    _ = ENNReal.ofReal C₀ * (∫⁻ w in closedBall 0 (2 * R),
          (closedBall (0 : ℂ) (3 * R)).indicator (fun u ↦ ‖Real.log ‖u‖‖ₑ) (z - w) ∂area +
            K * area (closedBall (0 : ℂ) (2 * R))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ measurable_const,
          setLIntegral_const]
    _ ≤ T := by
        refine mul_le_mul' le_rfl (add_le_add ?_ le_rfl)
        refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
        rw [lintegral_sub_left_eq_self (μ := area) (fun u ↦ (closedBall (0 : ℂ) (3 * R)).indicator
          (fun u ↦ ‖Real.log ‖u‖‖ₑ) u) z, lintegral_indicator isClosed_closedBall.measurableSet]

/-- The integral of `|w|⁻³` over an annulus in polar form, with the constant
`∫_{|w| ≥ 1} |w|⁻³ dA`. -/
theorem lintegral_annulus {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) :
    ∫⁻ w in (ball (0 : ℂ) r)ᶜ ∩ ball 0 t, ENNReal.ofReal ((‖w‖ ^ 3)⁻¹) ∂area =
      ENNReal.ofReal ((tail area 1).toReal * ∫ x in r..t, 1 / x ^ 2) := by
  have ht : 0 < t := hr.trans_le hrt
  have hsplit := lintegral_inter_add_sdiff (μ := area)
    (fun w : ℂ ↦ ENNReal.ofReal ((‖w‖ ^ 3)⁻¹)) (ball (0 : ℂ) r)ᶜ (measurableSet_ball (x := 0) (ε := t))
  have hd : (ball (0 : ℂ) r)ᶜ \ ball 0 t = (ball 0 t)ᶜ := by
    ext w
    simp only [Set.mem_sdiff, mem_compl_iff, mem_ball_zero_iff, not_lt]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hrt.trans h, h⟩⟩
  rw [hd] at hsplit
  have h1 : ∫ x in r..t, 1 / x ^ 2 = r⁻¹ - t⁻¹ := by
    have := integral_zpow (a := r) (b := t) (n := -2) (Or.inr ⟨by norm_num, fun h ↦ by
      rw [uIcc_of_le hrt] at h; linarith [h.1]⟩)
    have e : ∀ x : ℝ, 1 / x ^ 2 = x ^ (-2 : ℤ) := fun x ↦ by
      rw [zpow_neg, one_div]; norm_cast
    simp_rw [e, this]
    norm_num
    ring
  have hT := ENNReal.ofReal_toReal tail_area_one_ne_top
  have hle : t⁻¹ ≤ r⁻¹ := inv_anti₀ hr hrt
  have hfin : tail area t ≠ ⊤ := by
    rw [tail_area ht]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top tail_area_one_ne_top
  have h2 : ENNReal.ofReal ((tail area 1).toReal * (r⁻¹ - t⁻¹)) + tail area t = tail area r := by
    rw [tail_area ht, tail_area hr]
    nth_rewrite 2 [← hT]
    nth_rewrite 3 [← hT]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 hle)) (by positivity)]
    congr 1; ring
  rw [h1]
  exact (ENNReal.add_left_inj hfin).1 (hsplit.trans h2.symm)

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D U : Set ℂ} {p : ℂ} {c : ℝ}

/-- The display (1008-1011): for `2 R < η / s_N`,
`∫_{|w| ≥ 2R} |w|⁻³ dμ_N ≤ C ∫_{2R}^{η/s_N} dr / r² + 2 N (s_N / η)³ ≤ C_R`, with `C` absolute and
`C_R = (C + 1 / (c η²)) / R`. The disc `B_η(a_N)` is assumed to lie in `U`. -/
theorem exists_tail_resc_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {Q : ℂ → EReal} {σ : Measure ℂ} {D U : Set ℂ} {c η R θ : ℝ} {N : ℕ} {a : ℂ},
      Near Q σ D c U → 0 < N → 0 < η → ball a η ⊆ U → 0 < R → 2 * R < η / scale c N →
      tail (resc σ N a (scale c N) θ) (2 * R) ≤ ENNReal.ofReal
        (C * (∫ r in (2 * R)..(η / scale c N), 1 / r ^ 2) + 2 * N * (scale c N / η) ^ 3) ∧
      C * (∫ r in (2 * R)..(η / scale c N), 1 / r ^ 2) + 2 * N * (scale c N / η) ^ 3 ≤
        (C + 1 / (c * η ^ 2)) / R := by
  refine ⟨4 * (tail area 1).toReal, by positivity,
    fun {Q σ D U c η R θ N a} H hN hη hU hR hRη ↦ ?_⟩
  have := H.prob
  have hs := scale_pos H.c_pos hN
  have hc := H.c_pos
  have hNs := mul_scale_sq H.c_pos hN
  set s := scale c N with hsd
  have hq : 0 < η / s := by positivity
  have hρ : ∀ z ∈ ball (0 : ℂ) (η / s), chart a s θ z ∈ U := fun z hz ↦ by
    refine hU ?_
    rw [mem_ball_zero_iff, lt_div_iff₀ hs] at hz
    rw [mem_ball, dist_eq_norm, norm_chart_sub_center a hs.le]; linarith
  have HD := resc_density (θ := θ) H hN hρ
  set μ := resc σ N a s θ
  set f : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal ((‖w‖ ^ 3)⁻¹)
  have hf : Measurable f := by fun_prop
  have hI : 0 ≤ ∫ r in (2 * R)..(η / s), 1 / r ^ 2 :=
    intervalIntegral.integral_nonneg hRη.le fun x _ ↦ by positivity
  constructor
  · have hsplit : tail μ (2 * R) ≤ ∫⁻ w in (ball 0 (2 * R))ᶜ ∩ ball 0 (η / s), f w ∂μ +
        ∫⁻ w in (ball 0 (η / s))ᶜ, f w ∂μ := by
      refine le_trans (lintegral_mono_set (fun w hw ↦ ?_)) (lintegral_union_le _ _ _)
      by_cases h : w ∈ ball (0 : ℂ) (η / s)
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr h
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine hsplit.trans (add_le_add ?_ ?_)
    · have e : μ.restrict ((ball 0 (2 * R))ᶜ ∩ ball 0 (η / s)) =
          (μ.restrict (ball 0 (η / s))).restrict (ball 0 (2 * R))ᶜ := by
        rw [Measure.restrict_restrict measurableSet_ball.compl]
      rw [e, HD.eq, restrict_withDensity measurableSet_ball.compl,
        lintegral_withDensity_eq_lintegral_mul _ HD.meas.ennreal_ofReal hf,
        Measure.restrict_restrict measurableSet_ball.compl, mul_assoc,
        ENNReal.ofReal_mul (by norm_num), ← lintegral_annulus (by positivity) hRη.le,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (measurableSet_ball.compl.inter measurableSet_ball) fun w hw ↦ ?_
      simp only [Pi.mul_apply]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (HD.le w hw.2)) le_rfl
    · calc _ ≤ ∫⁻ _ in (ball (0 : ℂ) (η / s))ᶜ, ENNReal.ofReal (((η / s) ^ 3)⁻¹) ∂μ := by
            refine setLIntegral_mono' measurableSet_ball.compl fun w hw ↦
              ENNReal.ofReal_le_ofReal ?_
            have : η / s ≤ ‖w‖ := by simpa using hw
            gcongr
        _ ≤ ENNReal.ofReal (((η / s) ^ 3)⁻¹) * ENNReal.ofReal (2 * N) := by
            rw [setLIntegral_const]
            exact mul_le_mul' le_rfl ((measure_mono (subset_univ _)).trans resc_univ_le)
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [← inv_pow, inv_div]; ring
  · have h1 : ∫ r in (2 * R)..(η / s), 1 / r ^ 2 ≤ 1 / R := by
      have := integral_zpow (a := 2 * R) (b := η / s) (n := -2) (Or.inr ⟨by norm_num, fun h ↦ by
        rw [uIcc_of_le hRη.le] at h; linarith [h.1]⟩)
      have e : ∀ x : ℝ, 1 / x ^ 2 = x ^ (-2 : ℤ) := fun x ↦ by
        rw [zpow_neg, one_div]; norm_cast
      simp_rw [e, this]
      have h3 : 0 < (η / s)⁻¹ := by positivity
      have h4 : (2 * R)⁻¹ ≤ 1 / R := by
        rw [one_div]; exact inv_anti₀ hR (by linarith)
      norm_num at h4 ⊢
      have h5 : 0 ≤ s / η := by positivity
      linarith
    have h2 : 2 * N * (s / η) ^ 3 ≤ 1 / (c * η ^ 2) / R := by
      have e1 : 2 * (N : ℝ) * (s / η) ^ 3 = 1 / (c * η ^ 2) * (2 * (s / η)) := by
        calc _ = N * s ^ 2 * (2 * (s / η) / η ^ 2) := by field_simp
          _ = _ := by rw [hNs]; field_simp
      have e2 : 2 * (s / η) ≤ 1 / R := by
        rw [lt_div_iff₀ hs] at hRη
        rw [le_div_iff₀ hR, ← mul_div_assoc, div_mul_eq_mul_div, div_le_one hη]
        linarith
      rw [e1, div_eq_mul_one_div (1 / (c * η ^ 2)) R]
      gcongr
    rw [add_div, div_eq_mul_one_div (4 * (tail area 1).toReal) R]
    gcongr

end AKMW.Limit

end
