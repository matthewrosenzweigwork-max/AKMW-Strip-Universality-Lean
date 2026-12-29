module

public import AKMW.Lib.Potential.BallMinimizer
public import AKMW.Lib.Potential.Minimizer
public import AKMW.Defs.IsEquilibrium
public import AKMW.Defs.IsFreePotential

/-!
# Existence of the equilibrium measure (paper 195-200)

The growth of `Q` makes `Q(z) - log (1 + |z|²)` large outside a large disc, so replacing a measure
of low energy by its normalized restriction to the disc does not increase the energy. A minimizer on
the disc is therefore a minimizer on the plane.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Potential

variable {Q : ℂ → EReal} {μ ν : Measure ℂ}

/-- The potential minus `log (1 + |z|²)`, a lower bound of the energy density. -/
@[expose] noncomputable def excess (Q : ℂ → EReal) (z : ℂ) : ℝ :=
  (Q z).toReal - Real.log (1 + ‖z‖ ^ 2)

/-- `log |z - w| ≤ (log (1 + |z|²) + log (1 + |w|²)) / 2`. -/
theorem log_norm_sub_le (z w : ℂ) :
    Real.log ‖z - w‖ ≤ (Real.log (1 + ‖z‖ ^ 2) + Real.log (1 + ‖w‖ ^ 2)) / 2 := by
  have p1 : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have p2 : 0 < 1 + ‖w‖ ^ 2 := by positivity
  rcases eq_or_ne z w with rfl | hzw
  · rw [sub_self, norm_zero, Real.log_zero]
    have := Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg ‖z‖) : (1 : ℝ) ≤ 1 + ‖z‖ ^ 2)
    linarith
  have h0 : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hzw)
  have h1 : ‖z - w‖ ^ 2 ≤ (1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
    have h2 := norm_sub_le z w
    have h3 : ‖z - w‖ ^ 2 ≤ (‖z‖ + ‖w‖) ^ 2 := pow_le_pow_left₀ h0.le h2 2
    nlinarith [sq_nonneg (1 - ‖z‖ * ‖w‖)]
  have h4 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_mul p1.ne' p2.ne'] at h4
  push_cast at h4
  linarith

/-- The growth condition: the excess is bounded below and tends to infinity. -/
theorem exists_excess_bounds (hQ : IsFreePotential Q) :
    (∃ m : ℝ, ∀ z, Q z ≠ ⊤ → m ≤ excess Q z) ∧
      ∀ T : ℝ, ∃ R : ℝ, ∀ z, R < ‖z‖ → Q z ≠ ⊤ → T ≤ excess Q z := by
  obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hQ.growth
  have hc : 1 < c := by exact_mod_cast hc1
  have h1 := eventually_lt_of_lt_liminf hc2
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap] at h1
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 h1
  set R₁ : ℝ := max R₀ 2 with hR₁
  have h2 : ∀ z, R₁ ≤ ‖z‖ → Q z ≠ ⊤ →
      (c - 1) * Real.log (‖z‖ ^ 2) - Real.log 2 ≤ excess Q z := by
    intro z hz hzt
    have hz2 : 2 ≤ ‖z‖ := (le_max_right _ _).trans hz
    have hz1 : 1 < ‖z‖ ^ 2 := by nlinarith
    have hlog : 0 < Real.log (‖z‖ ^ 2) := Real.log_pos hz1
    have h3 := hR₀ ‖z‖ ((le_max_left _ _).trans hz) z rfl
    rw [EReal.lt_div_iff (by exact_mod_cast hlog) (EReal.coe_ne_top _), ← EReal.coe_mul,
      ← EReal.coe_toReal hzt (hQ.ne_bot z), EReal.coe_lt_coe_iff] at h3
    have h4 : Real.log (1 + ‖z‖ ^ 2) ≤ Real.log 2 + Real.log (‖z‖ ^ 2) := by
      rw [← Real.log_mul two_ne_zero (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    rw [excess]
    linarith
  constructor
  · obtain ⟨m, hm⟩ := exists_lower_bound hQ.lsc hQ.ne_bot (isCompact_closedBall (0 : ℂ) R₁)
    refine ⟨min (m - Real.log (1 + R₁ ^ 2)) (-Real.log 2), fun z hz ↦ ?_⟩
    rcases le_total R₁ ‖z‖ with h | h
    · refine (min_le_right _ _).trans (le_trans ?_ (h2 z h hz))
      have hz2 : 2 ≤ ‖z‖ := (le_max_right _ _).trans h
      have hlog : 0 ≤ Real.log (‖z‖ ^ 2) := Real.log_nonneg (by nlinarith)
      nlinarith
    · refine (min_le_left _ _).trans ?_
      have h3 := hm z (mem_closedBall_zero_iff.2 h)
      rw [← EReal.coe_toReal hz (hQ.ne_bot z), EReal.coe_le_coe_iff] at h3
      have h4 : Real.log (1 + ‖z‖ ^ 2) ≤ Real.log (1 + R₁ ^ 2) :=
        Real.log_le_log (by positivity) (by gcongr)
      rw [excess]
      linarith
  · intro T
    refine ⟨max R₁ (Real.exp ((T + Real.log 2) / (c - 1))), fun z hz hzt ↦ ?_⟩
    have h3 : R₁ < ‖z‖ := (le_max_left _ _).trans_lt hz
    have hz2 : 2 ≤ ‖z‖ := (le_max_right _ _).trans h3.le
    refine le_trans ?_ (h2 z h3.le hzt)
    have h4 : (T + Real.log 2) / (c - 1) ≤ Real.log ‖z‖ :=
      (Real.le_log_iff_exp_le (by linarith)).2 ((le_max_right _ _).trans hz.le)
    have h5 : Real.log ‖z‖ ≤ Real.log (‖z‖ ^ 2) :=
      Real.log_le_log (by linarith) (by nlinarith)
    rw [div_le_iff₀ (by linarith)] at h4
    nlinarith

/-- The symmetric energy density. -/
@[expose] noncomputable def density₂ (Q : ℂ → EReal) (x : ℂ × ℂ) : ℝ :=
  ((Q x.1).toReal + (Q x.2).toReal) / 2 - Real.log ‖x.1 - x.2‖

theorem excess_le_density₂ (x : ℂ × ℂ) : (excess Q x.1 + excess Q x.2) / 2 ≤ density₂ Q x := by
  have := log_norm_sub_le x.1 x.2
  rw [density₂, excess, excess]
  linarith

/-- The integral of the energy density over `μ × μ`. -/
theorem FiniteEnergy.integral_density₂ (h : FiniteEnergy Q μ) :
    Integrable (density₂ Q) (μ.prod μ) ∧ ∫ x, density₂ Q x ∂μ.prod μ =
      μ.real univ * ∫ z, (Q z).toReal ∂μ - ∫ x, Real.log ‖x.1 - x.2‖ ∂μ.prod μ := by
  have := h.finite
  have i1 : Integrable (fun x : ℂ × ℂ ↦ (Q x.1).toReal) (μ.prod μ) := h.intQ.comp_fst μ
  have i2 : Integrable (fun x : ℂ × ℂ ↦ (Q x.2).toReal) (μ.prod μ) := h.intQ.comp_snd μ
  have i3 : Integrable (fun x : ℂ × ℂ ↦ ((Q x.1).toReal + (Q x.2).toReal) / 2) (μ.prod μ) :=
    (i1.add i2).div_const 2
  refine ⟨i3.sub h.intLog, ?_⟩
  have e1 : ∫ x : ℂ × ℂ, (Q x.1).toReal ∂μ.prod μ = μ.real univ * ∫ z, (Q z).toReal ∂μ := by
    exact (integral_fun_fst fun z ↦ (Q z).toReal).trans (smul_eq_mul _ _)
  have e2 : ∫ x : ℂ × ℂ, (Q x.2).toReal ∂μ.prod μ = μ.real univ * ∫ z, (Q z).toReal ∂μ := by
    exact (integral_fun_snd fun z ↦ (Q z).toReal).trans (smul_eq_mul _ _)
  simp only [density₂]
  rw [integral_sub i3 h.intLog, integral_div, integral_add i1 i2, e1, e2]
  ring

/-- Restriction to a disc outside of which the excess is large does not increase a low energy. -/
theorem exists_restrict_energy_le [IsProbabilityMeasure ν] (h : FiniteEnergy Q ν) {m T V R : ℝ}
    (hm : ∀ z, Q z ≠ ⊤ → m ≤ excess Q z) (hT : ∀ z, R < ‖z‖ → Q z ≠ ⊤ → T ≤ excess Q z)
    (hmT : V + 1 ≤ (m + T) / 2) (hV : energy Q ν ≤ (V : EReal)) :
    ∃ ν' : Measure ℂ, IsProbabilityMeasure ν' ∧ ν' (closedBall 0 R)ᶜ = 0 ∧ FiniteEnergy Q ν' ∧
      energy Q ν' ≤ energy Q ν := by
  set B : Set ℂ := closedBall 0 R with hB
  have hBm : MeasurableSet B := measurableSet_closedBall
  set a : ℝ := ν.real B with ha
  set E : ℝ := ∫ z, (Q z).toReal ∂ν - ∫ x, Real.log ‖x.1 - x.2‖ ∂ν.prod ν with hE
  rw [h.energy_eq, EReal.coe_le_coe_iff] at hV
  obtain ⟨iF, eF⟩ := h.integral_density₂
  rw [probReal_univ, one_mul] at eF
  have ha0 : 0 ≤ a := measureReal_nonneg
  have ha1 : a ≤ 1 := measureReal_le_one
  have hfin : ∀ᵐ z ∂ν, Q z ≠ ⊤ := h.aeQ.mono fun z hz ↦ by rw [hz]; exact EReal.coe_ne_top _
  have hBB : MeasurableSet (B ×ˢ B) := hBm.prod hBm
  have haBB : (ν.prod ν).real (B ×ˢ B) = a ^ 2 := by
    rw [measureReal_prod_prod, sq]
  -- the density is at least `V + 1` off `B × B`
  have hoff : (1 - a ^ 2) * (V + 1) ≤ ∫ x in (B ×ˢ B)ᶜ, density₂ Q x ∂ν.prod ν := by
    have h1 : ∫ _ in (B ×ˢ B)ᶜ, (V + 1) ∂ν.prod ν = (1 - a ^ 2) * (V + 1) := by
      rw [setIntegral_const, smul_eq_mul, probReal_compl_eq_one_sub hBB, haBB]
    rw [← h1]
    refine setIntegral_mono_on_ae (integrable_const _).integrableOn iF.integrableOn hBB.compl ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfin,
      Measure.quasiMeasurePreserving_snd.ae hfin] with x h1 h2 hx
    refine le_trans ?_ (excess_le_density₂ x)
    have h3 := hm x.1 h1
    have h4 := hm x.2 h2
    rw [mem_compl_iff, mem_prod, not_and_or] at hx
    rcases hx with hx | hx
    · have h5 := hT x.1 (by simpa [hB] using hx) h1
      linarith
    · have h5 := hT x.2 (by simpa [hB] using hx) h2
      linarith
  have hsplit := integral_add_compl hBB iF
  rw [eF] at hsplit
  -- the restricted measure
  have hr : FiniteEnergy Q (ν.restrict B) := h.mono Measure.restrict_le_self
  obtain ⟨-, eB⟩ := hr.integral_density₂
  rw [Measure.prod_restrict, measureReal_restrict_apply_univ] at eB
  set q : ℝ := ∫ z in B, (Q z).toReal ∂ν with hq
  set I : ℝ := ∫ x in B ×ˢ B, Real.log ‖x.1 - x.2‖ ∂ν.prod ν with hI
  have hmain : a * q - I ≤ a ^ 2 * E := by
    have h2 : 0 ≤ 1 - a ^ 2 := by nlinarith
    have h3 : (1 - a ^ 2) * E ≤ (1 - a ^ 2) * (V + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) h2
    rw [← ha] at eB
    linarith
  have hapos : 0 < a := by
    refine lt_of_le_of_ne ha0 fun h0 ↦ ?_
    have h1 : ν B = 0 := by
      have h2 : ν.real B = 0 := h0.symm
      rwa [measureReal_eq_zero_iff] at h2
    have h3 : (ν.prod ν) (B ×ˢ B) = 0 := by rw [Measure.prod_prod, h1, zero_mul]
    have h4 : ∫ x in B ×ˢ B, density₂ Q x ∂ν.prod ν = 0 := setIntegral_measure_zero _ h3
    rw [h4] at hsplit
    rw [← h0] at hoff
    linarith
  set c : ℝ≥0∞ := ENNReal.ofReal a⁻¹ with hc
  have hcr : c.toReal = a⁻¹ := ENNReal.toReal_ofReal (inv_nonneg.2 ha0)
  have hf' : FiniteEnergy Q (c • ν.restrict B) := hr.smul ENNReal.ofReal_ne_top
  refine ⟨c • ν.restrict B, ⟨?_⟩, ?_, hf', ?_⟩
  · rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, hc,
      ← ENNReal.ofReal_toReal (measure_ne_top ν B), ← ENNReal.ofReal_mul (inv_nonneg.2 ha0)]
    change ENNReal.ofReal (a⁻¹ * a) = 1
    rw [inv_mul_cancel₀ hapos.ne', ENNReal.ofReal_one]
  · rw [smul_apply, Measure.restrict_apply hBm.compl, compl_inter_self, measure_empty,
      smul_zero]
  · have hE' : a⁻¹ * q - a⁻¹ * (a⁻¹ * I) ≤ E := by
      have h1 : a⁻¹ * q - a⁻¹ * (a⁻¹ * I) = (a * q - I) / a ^ 2 := by
        field_simp
      rw [h1, div_le_iff₀ (by positivity)]
      linarith
    rw [hf'.energy_eq, h.energy_eq, EReal.coe_le_coe_iff, Measure.prod_smul_left,
      Measure.prod_smul_right, integral_smul_measure, integral_smul_measure,
      integral_smul_measure, Measure.prod_restrict, hcr]
    exact hE'

/-- **Existence of the equilibrium measure.** -/
theorem exists_isEquilibrium (hQ : IsFreePotential Q) : ∃ σ, IsEquilibrium univ Q σ := by
  obtain ⟨U, hU, hne, hf⟩ := hQ.finite_open
  obtain ⟨μ₀, hp, h0⟩ := exists_finiteEnergy hQ.ne_bot hQ.lsc
    ⟨U, (hU.measure_pos volume hne).ne', hf⟩
  obtain ⟨R₀, -, hR₀⟩ := exists_ae_norm_le h0.compact
  obtain ⟨⟨m, hm⟩, hT⟩ := exists_excess_bounds hQ
  obtain ⟨V, hV⟩ : ∃ V : ℝ, energy Q μ₀ = (V : EReal) := ⟨_, h0.energy_eq⟩
  obtain ⟨R₁, hR₁⟩ := hT (max m (2 * (V + 1) - m))
  set R : ℝ := max R₀ R₁ with hR
  have hB0 : μ₀ (closedBall 0 R)ᶜ = 0 := mem_ae_iff.1 (hR₀.mono fun z hz ↦
    mem_closedBall_zero_iff.2 (hz.trans (le_max_left _ _)))
  obtain ⟨σ, h1, h2, h3⟩ := exists_min_on_ball hQ.ne_bot hQ.lsc hp hB0 h0
  refine ⟨σ, h1, isCompact_support_of_ball h2, by simp, fun ν h4 h5 _ ↦ ?_⟩
  rcases eq_or_ne (energy Q ν) ⊤ with h6 | h6
  · rw [h6]; exact le_top
  obtain ⟨m', hm'⟩ := exists_lower_bound hQ.lsc hQ.ne_bot h5
  have h7 : FiniteEnergy Q ν := finiteEnergy_of_ne_top hQ.lsc.measurable.aemeasurable h5
    ((ae_mem_support ν).mono hm') h6
  rcases le_total (energy Q ν) (V : EReal) with h8 | h8
  · obtain ⟨ν', h9, h10, h11, h12⟩ := exists_restrict_energy_le h7 (R := R)
      (T := max m (2 * (V + 1) - m)) (V := V) hm
      (fun z hz ↦ hR₁ z ((le_max_right _ _).trans_lt hz))
      (by linarith [le_max_right m (2 * (V + 1) - m)]) h8
    exact (h3 ν' h9 h10 h11).trans h12
  · exact (h3 μ₀ hp hB0 h0).trans (hV.le.trans h8)

end AKMW.Potential

end
