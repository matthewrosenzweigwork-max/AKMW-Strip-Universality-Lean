module

public import AKMW.Lib.Potential.LogEnergy
public import AKMW.Lib.Potential.HatQGlobal
public import AKMW.Defs.IsEquilibrium
public import AKMW.Defs.IsFreePotential

/-!
# Uniqueness of the equilibrium measure (paper 195-200)

Two minimizers have the same energy, and so does their midpoint at best; strict concavity of the
logarithmic energy forces them to be equal.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Potential

variable {Q : ℂ → EReal} {σ μ : Measure ℂ}

/-- An equilibrium measure of the unrestricted problem is a minimizer. -/
theorem isMinimizer_of_isEquilibrium (hQ : IsFreePotential Q) (h : IsEquilibrium univ Q σ) :
    IsMinimizer Q σ where
  ne_bot := hQ.ne_bot
  lsc := hQ.lsc
  finite_area := by
    obtain ⟨U, hU, hne, hf⟩ := hQ.finite_open
    exact ⟨U, (hU.measure_pos volume hne).ne', hf⟩
  prob := h.prob
  compact := h.compact
  le := fun ν h1 h2 ↦ h.le ν h1 h2 (by simp)

/-- The logarithm is integrable for the product of a minimizer with any compactly supported
probability measure. -/
theorem IsMinimizer.integrable_log_prod (h : IsMinimizer Q σ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) :
    Integrable (fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖) (μ.prod σ) := by
  have := h.prob
  obtain ⟨R₁, hR₁, h1⟩ := exists_ae_norm_le hμ
  obtain ⟨R₂, hR₂, h2⟩ := exists_ae_norm_le h.compact
  obtain ⟨m, hm⟩ := h.exists_le_realHat
  set K : ℝ := R₁ + R₂ with hK
  have hub : ∀ z w : ℂ, ‖z‖ ≤ R₁ → ‖w‖ ≤ R₂ → 0 ≤ K - Real.log ‖z - w‖ := fun z w hz hw ↦ by
    linarith [Real.log_le_self (norm_nonneg (z - w)), norm_sub_le z w]
  have hm1 : Measurable fun x : ℂ × ℂ ↦ K - Real.log ‖x.1 - x.2‖ :=
    measurable_const.sub measurable_log_norm_sub
  have hub' : ∀ᵐ x ∂μ.prod σ, 0 ≤ K - Real.log ‖x.1 - x.2‖ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
      Measure.quasiMeasurePreserving_snd.ae h2] with x hx hy
    exact hub x.1 x.2 hx hy
  have h3 : Integrable (fun x : ℂ × ℂ ↦ K - Real.log ‖x.1 - x.2‖) (μ.prod σ) := by
    refine ⟨hm1.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hub', lintegral_prod _ hm1.ennreal_ofReal.aemeasurable]
    have h4 : ∀ᵐ z ∂μ, ∫⁻ w, ENNReal.ofReal (K - Real.log ‖z - w‖) ∂σ ≤
        ENNReal.ofReal (K - (m - potConst Q σ) / 2) := by
      refine h1.mono fun z hz ↦ ?_
      have h5 := h.integrable_log z
      have h6 := ofReal_integral_eq_lintegral_ofReal ((integrable_const K).sub h5)
        (h2.mono fun w hw ↦ hub z w hz hw)
      simp only [Pi.sub_apply] at h6
      rw [← h6, integral_sub (integrable_const K) h5, integral_const, probReal_univ, one_smul]
      refine ENNReal.ofReal_le_ofReal ?_
      have h7 := hm z
      rw [realHat] at h7
      linarith
    refine (lintegral_mono_ae h4).trans_lt ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  exact ((integrable_const K).sub h3).congr (.of_forall fun x ↦ sub_sub_cancel K _)

/-- **Uniqueness of the minimizer.** -/
theorem IsMinimizer.unique (h : IsMinimizer Q σ) (h' : IsMinimizer Q μ) : σ = μ := by
  have := h.prob
  have := h'.prob
  have hσ := h.finiteEnergy
  have hμ := h'.finiteEnergy
  have hx := h'.integrable_log_prod h.compact
  obtain ⟨h1, h2⟩ := energy_convex hσ hμ hx (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num)
  have hp : IsProbabilityMeasure (ENNReal.ofReal (1 / 2) • σ + ENNReal.ofReal (1 / 2) • μ) := by
    refine ⟨?_⟩
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have h3 := h.le _ hp h1.compact
  have h4 := h.le μ h'.prob h'.compact
  have h5 := h'.le σ h.prob h.compact
  rw [h2, hσ.energy_eq, EReal.coe_le_coe_iff] at h3
  rw [hσ.energy_eq, hμ.energy_eq, EReal.coe_le_coe_iff] at h4 h5
  refine eq_of_logEnergy_le hσ.noAtom hμ.noAtom hσ.intLog hμ.intLog hx ?_
  linarith

end AKMW.Potential

end
