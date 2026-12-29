module

public import AKMW.Lib.Potential.Minimizer
public import AKMW.Lib.Potential.EnergyParts
public import AKMW.Defs.FreeSetting

/-!
# Both equilibrium problems as one

For a local droplet `D` we replace `Q` by `+∞` off `D`; then `σ` minimizes the energy over all
compactly supported probability measures. The energy of measures on `D` and `hatQ` do not change.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

@[expose] public noncomputable section

namespace AKMW.Potential

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ}

/-- `area` is a positive finite multiple of Lebesgue measure. -/
theorem area_eq : area = ENNReal.ofReal Real.pi⁻¹ • (volume : Measure ℂ) := rfl

theorem ofReal_inv_pi_ne_zero : ENNReal.ofReal Real.pi⁻¹ ≠ 0 :=
  (ENNReal.ofReal_pos.2 (inv_pos.2 Real.pi_pos)).ne'

/-- `area` and Lebesgue measure have the same null sets. -/
theorem ae_area_iff {p : ℂ → Prop} : (∀ᵐ z ∂area, p z) ↔ ∀ᵐ z ∂(volume : Measure ℂ), p z := by
  rw [area_eq]; exact Measure.ae_ennreal_smul_measure_iff ofReal_inv_pi_ne_zero

theorem area_eq_zero_iff {S : Set ℂ} : area S = 0 ↔ volume S = 0 := by
  rw [area_eq, smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right ofReal_inv_pi_ne_zero]

theorem ae_area_restrict_iff {p : ℂ → Prop} {S : Set ℂ} :
    (∀ᵐ z ∂area.restrict S, p z) ↔ ∀ᵐ z ∂(volume : Measure ℂ).restrict S, p z := by
  rw [area_eq, Measure.restrict_smul]; exact Measure.ae_ennreal_smul_measure_iff ofReal_inv_pi_ne_zero

/-- The unrestricted problem. -/
theorem _root_.AKMW.FreeSetting.isMinimizer (h : FreeSetting Q σ D) : IsMinimizer Q σ where
  ne_bot := h.potential.ne_bot
  lsc := h.potential.lsc
  finite_area := by
    obtain ⟨U, hU, hne, hfin⟩ := h.potential.finite_open
    exact ⟨U, (hU.measure_pos volume hne).ne', hfin⟩
  prob := h.equilibrium.prob
  compact := h.equilibrium.compact
  le ν h1 h2 := h.equilibrium.le ν h1 h2 (by simp)

open Classical in
/-- `Q` on `D` and `+∞` off `D`. -/
def cutoff (Q : ℂ → EReal) (D : Set ℂ) (z : ℂ) : EReal := if z ∈ D then Q z else ⊤

theorem cutoff_of_mem {z : ℂ} (hz : z ∈ D) : cutoff Q D z = Q z := by
  rw [cutoff, ite_eq_left hz]

theorem cutoff_of_notMem {z : ℂ} (hz : z ∉ D) : cutoff Q D z = ⊤ := by
  rw [cutoff, ite_eq_right hz]

/-- Cutting off a function that is continuous on a closed set gives a lower semicontinuous one. -/
theorem lowerSemicontinuous_cutoff (hD : IsClosed D) (hQ : ContinuousOn Q D) :
    LowerSemicontinuous (cutoff Q D) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  rcases eq_or_ne y ⊤ with rfl | hy
  · simp
  · have h1 : cutoff Q D ⁻¹' Iic y = D ∩ Q ⁻¹' Iic y := by
      ext z
      by_cases hz : z ∈ D
      · simp [hz, cutoff_of_mem hz]
      · simp [hz, cutoff_of_notMem hz, hy]
    rw [h1]
    exact hQ.preimage_isClosed_of_isClosed hD isClosed_Iic

theorem ae_cutoff_eq {μ : Measure ℂ} (hμ : μ Dᶜ = 0) : cutoff Q D =ᵐ[μ] Q := by
  have h1 : ∀ᵐ z ∂μ, z ∈ D := mem_ae_iff.2 hμ
  exact h1.mono fun z hz ↦ cutoff_of_mem hz

theorem energy_cutoff {μ : Measure ℂ} (hμ : μ Dᶜ = 0) : energy (cutoff Q D) μ = energy Q μ := by
  rw [energy, energy, eintegral_congr_ae (ae_cutoff_eq hμ)]

theorem hatQ_cutoff (hσ : σ Dᶜ = 0) (z : ℂ) : hatQ (cutoff Q D) σ z = hatQ Q σ z := by
  rw [hatQ, hatQ, eintegral_congr_ae (ae_cutoff_eq hσ)]

/-- The local droplet problem. -/
theorem _root_.AKMW.LocalDroplet.isMinimizer (h : LocalDroplet Q σ D) :
    IsMinimizer (cutoff Q D) σ := by
  obtain ⟨U, hU, hC⟩ := h.smooth
  have hlsc : LowerSemicontinuous (cutoff Q D) :=
    lowerSemicontinuous_cutoff h.compact.isClosed ((IsC2On.continuousOn hC).mono hU)
  have hbot : ∀ z, cutoff Q D z ≠ ⊥ := by
    intro z
    by_cases hz : z ∈ D
    · rw [cutoff_of_mem hz]; exact (hC.2.1 z (hU hz)).2
    · rw [cutoff_of_notMem hz]; exact top_ne_bot
  refine ⟨hbot, hlsc, ⟨D, ?_, fun z hz ↦ ?_⟩, h.equilibrium.prob, h.equilibrium.compact,
    fun ν h1 h2 ↦ ?_⟩
  · exact fun h0 ↦ h.area_pos.ne' (area_eq_zero_iff.2 h0)
  · rw [cutoff_of_mem hz]; exact (hC.2.1 z (hU hz)).1
  · by_cases h3 : ν Dᶜ = 0
    · rw [energy_cutoff h.equilibrium.carried, energy_cutoff h3]
      exact h.equilibrium.le ν h1 h2 h3
    · obtain ⟨m, hm⟩ := exists_lower_bound hlsc hbot h2
      obtain ⟨R, -, hR⟩ := exists_ae_norm_le h2
      have h4 : ∫⁻ z, (cutoff Q D z).toENNReal ∂ν = ⊤ := by
        rw [eq_top_iff]
        calc (⊤ : ℝ≥0∞) = ∫⁻ _ in Dᶜ, ⊤ ∂ν := by
              rw [setLIntegral_const, ENNReal.top_mul h3]
          _ = ∫⁻ z in Dᶜ, (cutoff Q D z).toENNReal ∂ν := by
              refine setLIntegral_congr_fun h.compact.isClosed.measurableSet.compl fun z hz ↦ ?_
              simp only [cutoff_of_notMem hz, EReal.toENNReal_top]
          _ ≤ _ := setLIntegral_le_lintegral _ _
      have h5 : energy (cutoff Q D) ν = ⊤ := by
        by_contra hcon
        have h6 := left_ne_top_of_sub (eintegral_ne_top (elog_pos_part_ne_top hR hR)) hcon
        exact pos_part_ne_top (neg_part_ne_top_of_le ((ae_mem_support ν).mono hm)) h6 h4
      rw [h5]; exact le_top

end AKMW.Potential

end
