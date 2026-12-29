module

public import AKMW.Lib.Potential.Minimizer
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# The variational conditions (paper 863-883)

For a minimizer, `hatQ ≤ Q` almost everywhere for area and `hatQ = Q` almost everywhere for `σ`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Potential

variable {Q : ℂ → EReal} {σ : Measure ℂ}

/-- `Q = realHat` almost everywhere for the minimizing measure (879-881). -/
theorem IsMinimizer.ae_eq_realHat (h : IsMinimizer Q σ) :
    ∀ᵐ z ∂σ, (Q z).toReal = realHat Q σ z := by
  have := h.prob
  have hE := h.finiteEnergy
  have key : ∀ S : Set ℂ, Integrable (fun z ↦ (Q z).toReal - realHat Q σ z) (σ.restrict S) ∧
      0 ≤ ∫ z in S, ((Q z).toReal - realHat Q σ z) ∂σ := fun S ↦
    integral_sub_realHat_nonneg h.le hE (hE.mono Measure.restrict_le_self)
      (hE.intLog.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))
  have hi : Integrable (fun z ↦ (Q z).toReal - realHat Q σ z) σ := by
    simpa using (key univ).1
  have h0 : 0 ≤ᵐ[σ] fun z ↦ (Q z).toReal - realHat Q σ z :=
    ae_nonneg_of_forall_setIntegral_nonneg hi fun S _ _ ↦ (key S).2
  have h1 : Integrable (fun z ↦ ∫ w, Real.log ‖z - w‖ ∂σ) σ := hE.intLog.integral_prod_left
  have h2 : ∫ z, ((Q z).toReal - realHat Q σ z) ∂σ = 0 := by
    have h3 : Integrable (realHat Q σ) σ := (integrable_const _).add (h1.const_mul 2)
    rw [integral_sub hE.intQ h3]
    simp only [realHat]
    rw [integral_add (integrable_const _) (h1.const_mul 2), integral_const, integral_const_mul,
      ← integral_prod _ hE.intLog, potConst]
    simp
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae h0 hi).1 h2] with z hz
  exact sub_eq_zero.1 hz

/-- `hatQ = Q` almost everywhere for the minimizing measure. -/
theorem IsMinimizer.ae_hatQ_eq (h : IsMinimizer Q σ) : ∀ᵐ z ∂σ, hatQ Q σ z = Q z := by
  have := h.prob
  have hE := h.finiteEnergy
  filter_upwards [h.ae_eq_realHat, hE.aeQ, hE.intLog.prod_right_ae] with z h1 h2 h3
  rw [hatQ_eq_realHat hE h3, h2, h1]

/-- `hatQ` is real almost everywhere for area. -/
theorem IsMinimizer.ae_volume_hatQ (h : IsMinimizer Q σ) :
    ∀ᵐ z ∂(volume : Measure ℂ), hatQ Q σ z = (realHat Q σ z : EReal) := by
  have := h.prob
  exact (ae_integrable_log h.compact).mono fun z hz ↦ hatQ_eq_realHat h.finiteEnergy hz

/-- `hatQ ≤ Q` almost everywhere for area (881-883). -/
theorem IsMinimizer.ae_hatQ_le (h : IsMinimizer Q σ) :
    ∀ᵐ z ∂(volume : Measure ℂ), hatQ Q σ z ≤ Q z := by
  have := h.prob
  have hE := h.finiteEnergy
  have key : ∀ n : ℕ, ∀ᵐ z ∂(volume : Measure ℂ),
      z ∈ level Q n → 0 ≤ (Q z).toReal - realHat Q σ z := by
    intro n
    rw [← ae_restrict_iff' (measurableSet_level h.lsc n)]
    have hn := finiteEnergy_level h.ne_bot h.lsc n
    have := hn.finite
    obtain ⟨R, hR0, hR⟩ := exists_ae_norm_le h.compact
    have hx : Integrable (fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖)
        (σ.prod (volume.restrict (level Q n))) := by
      refine integrable_log_prod (R := max R n) ENNReal.one_ne_top ?_
        (hR.mono fun z hz ↦ hz.trans (le_max_left _ _))
      rw [one_smul]
      exact Measure.restrict_mono
        (inter_subset_right.trans (closedBall_subset_closedBall (le_max_right _ _))) le_rfl
    have key' : ∀ S : Set ℂ, Integrable (fun z ↦ (Q z).toReal - realHat Q σ z)
        ((volume.restrict (level Q n)).restrict S) ∧
        0 ≤ ∫ z in S, ((Q z).toReal - realHat Q σ z) ∂(volume.restrict (level Q n)) := fun S ↦
      integral_sub_realHat_nonneg h.le hE (hn.mono Measure.restrict_le_self)
        (hx.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))
    exact ae_nonneg_of_forall_setIntegral_nonneg (by simpa using (key' univ).1)
      fun S _ _ ↦ (key' S).2
  filter_upwards [ae_all_iff.2 key, h.ae_volume_hatQ] with z h1 h2
  rcases eq_or_ne (Q z) ⊤ with h3 | h3
  · rw [h3]; exact le_top
  · obtain ⟨n, hn⟩ := exists_mem_level h3
    rw [h2, ← EReal.coe_toReal h3 (h.ne_bot z)]
    exact EReal.coe_le_coe_iff.2 (sub_nonneg.1 (h1 n hn))

end AKMW.Potential

end
