module

public import AKMW.Lib.Potential.Asymptotics
public import AKMW.Defs.Interp

/-!
# Printed claims on `Q̂` in section "The equilibrium potential in microscopic coordinates"

* `upperSemicontinuous_hatQ_sub` and `dense_hatQ_eq` (888-889): in the unrestricted case `Q̂ - Q` is
  upper semicontinuous and vanishes on a dense subset of `D`.
* `interp_lower_bound` (896-898): `Q^(λ)(Z) ≥ (1 + ε λ) log |Z|² - O(1)` at infinity.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal

public section

namespace AKMW.Potential

variable {Q : ℂ → EReal} {σ μ : Measure ℂ} {D : Set ℂ}

/-! ### Semicontinuity (888-889) -/

/-- The truncated logarithm is bounded by the logarithm. -/
theorem abs_truncLog_le_abs_log (n : ℕ) {u : ℂ} (hu : u ≠ 0) :
    |truncLog n u| ≤ |Real.log ‖u‖| := by
  rw [truncLog]
  rcases le_total (Real.exp (-(n : ℝ))) ‖u‖ with h | h
  · rw [max_eq_left h]
  · have h1 := Real.log_le_log (norm_pos_iff.2 hu) h
    rw [Real.log_exp] at h1
    rw [max_eq_right h, Real.log_exp, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
    linarith [neg_le_abs (Real.log ‖u‖)]

/-- The truncated potentials converge. -/
theorem tendsto_integral_truncLog [IsFiniteMeasure μ] (hμ : ∀ z, μ {z} = 0) {z : ℂ}
    (hi : Integrable (fun w ↦ Real.log ‖z - w‖) μ) :
    Tendsto (fun n ↦ ∫ w, truncLog n (z - w) ∂μ) atTop (𝓝 (∫ w, Real.log ‖z - w‖ ∂μ)) := by
  have hne : ∀ᵐ w ∂μ, z - w ≠ 0 := by
    have h1 : ∀ᵐ w ∂μ, w ≠ z := by rw [ae_iff]; simpa using hμ z
    exact h1.mono fun w hw ↦ sub_ne_zero.2 hw.symm
  refine tendsto_integral_of_dominated_convergence (fun w ↦ |Real.log ‖z - w‖|)
    (fun n ↦ ((continuous_truncLog n).comp (by fun_prop)).aestronglyMeasurable) hi.abs
    (fun n ↦ hne.mono fun w hw ↦ abs_truncLog_le_abs_log n hw)
    (hne.mono fun w hw ↦ tendsto_truncLog hw)

/-- `Q̂` is upper semicontinuous. -/
theorem IsMinimizer.upperSemicontinuous_realHat (h : IsMinimizer Q σ) :
    UpperSemicontinuous (realHat Q σ) := by
  have := h.prob
  obtain ⟨R, -, hR⟩ := exists_ae_norm_le h.compact
  intro z y hy
  have h1 := ((tendsto_integral_truncLog h.finiteEnergy.noAtom (h.integrable_log z)).const_mul
    2).const_add (potConst Q σ)
  obtain ⟨n, hn⟩ := (h1.eventually_lt_const hy).exists
  have h2 : Continuous fun z ↦ potConst Q σ + 2 * ∫ w, truncLog n (z - w) ∂σ :=
    continuous_const.add (continuous_const.mul (continuous_integral_truncLog hR n))
  filter_upwards [h2.continuousAt.eventually_lt_const hn] with z' hz'
  refine lt_of_le_of_lt ?_ hz'
  have h3 : ∀ᵐ w ∂σ, Real.log ‖z' - w‖ ≤ truncLog n (z' - w) := by
    have h4 : ∀ᵐ w ∂σ, w ≠ z' := by rw [ae_iff]; simpa using h.finiteEnergy.noAtom z'
    exact h4.mono fun w hw ↦ log_le_truncLog n (sub_ne_zero.2 hw.symm)
  have h5 := integral_mono_ae (h.integrable_log z') (integrable_truncLog hR n z') h3
  rw [realHat]
  linarith

/-- Lines 888-889, first part: in the unrestricted case `Q̂ - Q` is upper semicontinuous. -/
theorem upperSemicontinuous_hatQ_sub (h : FreeSetting Q σ D) :
    UpperSemicontinuous fun z ↦ hatQ Q σ z - Q z := by
  have hm := h.isMinimizer
  have h1 : UpperSemicontinuous fun z ↦ (realHat Q σ z : EReal) :=
    continuous_coe_real_ereal.comp_upperSemicontinuous hm.upperSemicontinuous_realHat
      EReal.coe_strictMono.monotone
  have h2 : UpperSemicontinuous fun z ↦ -Q z :=
    continuous_neg.comp_lowerSemicontinuous_antitone hm.lsc fun _ _ h ↦ EReal.neg_le_neg_iff.2 h
  have h3 : (fun z ↦ hatQ Q σ z - Q z) = fun z ↦ (realHat Q σ z : EReal) + -Q z :=
    funext fun z ↦ by rw [hm.hatQ_eq, sub_eq_add_neg]
  rw [h3]
  exact h1.add' h2 fun z ↦
    EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))

/-- Lines 888-889, second part: in the unrestricted case `Q̂ - Q` vanishes on a dense subset
of `D`. -/
theorem dense_hatQ_eq (h : FreeSetting Q σ D) :
    ∃ S ⊆ D, D ⊆ closure S ∧ ∀ z ∈ S, hatQ Q σ z - Q z = 0 := by
  have hm := h.isMinimizer
  refine ⟨D ∩ {z | hatQ Q σ z = Q z}, inter_subset_left, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [_root_.mem_closure_iff]
    intro O hO hzO
    rw [h.droplet] at hz
    have h1 : 0 < σ O := (Measure.mem_support_iff_forall z).1 hz O (hO.mem_nhds hzO)
    have h2 : ∀ᵐ w ∂σ, w ∈ D ∩ {z | hatQ Q σ z = Q z} := by
      filter_upwards [ae_mem_support σ, hm.ae_hatQ_eq] with w hw hw'
      exact ⟨h.droplet ▸ hw, hw'⟩
    by_contra hne
    have h3 : O ⊆ (D ∩ {z | hatQ Q σ z = Q z})ᶜ := fun w hwO hwS ↦ hne ⟨w, hwO, hwS⟩
    exact h1.ne' (measure_mono_null h3 (mem_ae_iff.1 h2))
  · have h1 : hatQ Q σ z = Q z := hz.2
    rw [← h1, hm.hatQ_eq, ← EReal.coe_sub, sub_self, EReal.coe_zero]

/-! ### The potentials `Q^(λ)` at infinity (896-898) -/

/-- Lines 896-898: there is `ε > 0`, not depending on `λ`, such that for every finite `λ`,
`Q^(λ)(Z) ≥ (1 + ε λ) log |Z|² - O(1)` as `|Z| → ∞`; the constant depends on `λ`. -/
theorem interp_lower_bound (h : FreeSetting Q σ D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ lam : ℝ≥0∞, lam ≠ ⊤ → ∃ C : ℝ, ∀ᶠ z in cocompact ℂ,
      (((1 + ε * lam.toReal) * Real.log (‖z‖ ^ 2) - C : ℝ) : EReal) ≤ interp Q σ lam z := by
  have hm := h.isMinimizer
  obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 h.potential.growth
  have hc : 1 < c := by exact_mod_cast hc1
  have h1 := eventually_lt_of_lt_liminf hc2
  refine ⟨c - 1, by linarith, fun lam hlam ↦ ?_⟩
  lift lam to ℝ≥0 using hlam
  set k : ℝ := potConst Q σ with hk
  refine ⟨1 - k + lam * (k + 1), ?_⟩
  have h2 := (Metric.tendsto_nhds.1 hm.tendsto_realHat_sub) 1 one_pos
  filter_upwards [h1, h2, (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop 1]
    with z h3 h4 h5
  have hlog : 0 < Real.log (‖z‖ ^ 2) := Real.log_pos (by nlinarith)
  have hl2 : 2 * Real.log ‖z‖ = Real.log (‖z‖ ^ 2) := by rw [Real.log_pow]; norm_num
  rw [Real.dist_eq, sub_zero, hl2, abs_lt] at h4
  rw [EReal.lt_div_iff (by exact_mod_cast hlog) (EReal.coe_ne_top _), ← EReal.coe_mul] at h3
  have hl : (0 : ℝ) ≤ lam := lam.2
  set L : ℝ := Real.log (‖z‖ ^ 2) with hL
  rw [interp, hm.hatQ_eq, ENNReal.coe_toReal, EReal.coe_nnreal_eq_coe_real]
  rcases eq_or_ne (Q z) ⊤ with hz | hz
  · rcases hl.eq_or_lt with h0 | h0
    · simp only [← h0, EReal.coe_zero, zero_mul, mul_zero, add_zero, EReal.coe_le_coe_iff]
      linarith
    · rw [hz, EReal.top_sub_coe, EReal.coe_mul_top_of_pos h0, EReal.coe_add_top]
      exact le_top
  · rw [← EReal.coe_toReal hz (hm.ne_bot z)] at h3 ⊢
    rw [EReal.coe_lt_coe_iff] at h3
    rw [← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have h6 := mul_le_mul_of_nonneg_left h3.le hl
    have h7 := mul_le_mul_of_nonneg_left h4.2.le hl
    nlinarith

end AKMW.Potential

end
