module

public import AKMW.Lib.Potential.LogKernel
public import AKMW.Defs.Energy
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Measures of finite energy

For a compactly supported finite measure whose energy is not `+∞`, the potential and the logarithm
are integrable and the energy is a real number.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Potential

/-- Compactly supported finite measures for which both terms of the energy are finite. -/
structure FiniteEnergy (Q : ℂ → EReal) (μ : Measure ℂ) : Prop where
  finite : IsFiniteMeasure μ
  compact : IsCompact μ.support
  intQ : Integrable (fun z ↦ (Q z).toReal) μ
  aeQ : ∀ᵐ z ∂μ, Q z = ((Q z).toReal : EReal)
  intLog : Integrable (fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖) (μ.prod μ)
  noAtom : ∀ z, μ {z} = 0

variable {Q : ℂ → EReal} {μ ν : Measure ℂ}

theorem ereal_sub_ne_top {a b : EReal} (ha : a ≠ ⊤) (hb : b ≠ ⊥) : a - b ≠ ⊤ := by
  induction a <;> induction b <;> simp_all [← EReal.coe_sub]

theorem left_ne_top_of_sub {a b : EReal} (hb : b ≠ ⊤) (h : a - b ≠ ⊤) : a ≠ ⊤ := by
  rintro rfl
  exact h (EReal.top_sub hb)

theorem right_ne_bot_of_sub {a b : EReal} (ha : a ≠ ⊥) (h : a - b ≠ ⊤) : b ≠ ⊥ := by
  rintro rfl
  apply h
  rw [sub_eq_add_neg, EReal.neg_bot, EReal.add_top_of_ne_bot ha]

/-- The energy of a measure of finite energy is the real energy. -/
theorem FiniteEnergy.energy_eq (h : FiniteEnergy Q μ) :
    energy Q μ = ((∫ z, (Q z).toReal ∂μ - ∫ x, Real.log ‖x.1 - x.2‖ ∂(μ.prod μ) : ℝ) : EReal) := by
  have := h.finite
  rw [energy, eintegral_eq_integral h.intQ h.aeQ,
    eintegral_eq_integral h.intLog (ae_elog_eq μ h.noAtom), EReal.coe_sub]

/-- A compactly supported measure whose energy is not `+∞` has finite energy, if `Q` is bounded
below on its support. -/
theorem finiteEnergy_of_ne_top [IsFiniteMeasure μ] (hQm : AEMeasurable Q μ)
    (hμ : IsCompact μ.support) {m : ℝ} (hm : ∀ᵐ z ∂μ, (m : EReal) ≤ Q z)
    (h : energy Q μ ≠ ⊤) : FiniteEnergy Q μ := by
  obtain ⟨R, -, hR⟩ := exists_ae_norm_le hμ
  have h1 := neg_part_ne_top_of_le hm
  have h2 := elog_pos_part_ne_top hR hR
  have h3 : eintegral μ Q ≠ ⊤ := left_ne_top_of_sub (eintegral_ne_top h2) h
  have h4 : eintegral (μ.prod μ) (fun x ↦ elog x.1 x.2) ≠ ⊥ :=
    right_ne_bot_of_sub (eintegral_ne_bot h1) h
  obtain ⟨h5, h6⟩ := integrable_toReal_of_parts hQm (pos_part_ne_top h1 h3) h1
  obtain ⟨h7, h8⟩ := integrable_toReal_of_parts measurable_elog.aemeasurable h2
    (neg_part_ne_top h2 h4)
  refine ⟨inferInstance, hμ, h5, h6, by simpa only [toReal_elog] using h7, fun z ↦ ?_⟩
  have h9 : (μ.prod μ) ({z} ×ˢ {z}) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 h8)
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    rw [mem_singleton_iff] at ha hb
    simp only at ha hb
    subst ha
    subst hb
    simp only [mem_ofPred_eq, elog_self]
    exact (EReal.coe_ne_bot _).symm
  rw [Measure.prod_prod] at h9
  exact mul_self_eq_zero.1 h9

/-- The energy is not `+∞` for a measure of finite energy. -/
theorem FiniteEnergy.ne_top (h : FiniteEnergy Q μ) : energy Q μ ≠ ⊤ := by
  rw [h.energy_eq]; exact EReal.coe_ne_top _

/-- Finite energy passes to smaller measures. -/
theorem FiniteEnergy.mono (h : FiniteEnergy Q μ) (hν : ν ≤ μ) : FiniteEnergy Q ν := by
  have := h.finite
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hν
  refine ⟨inferInstance, h.compact.of_isClosed_subset Measure.isClosed_support
    (Measure.support_mono hν), h.intQ.mono_measure hν, ?_, ?_, fun z ↦ ?_⟩
  · exact ae_mono hν h.aeQ
  · exact h.intLog.mono_measure (Measure.prod_mono hν hν)
  · exact le_antisymm ((hν {z}).trans (h.noAtom z).le) zero_le

/-- Finite energy passes to finite multiples. -/
theorem FiniteEnergy.smul (h : FiniteEnergy Q μ) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    FiniteEnergy Q (c • μ) := by
  have := h.finite
  have : IsFiniteMeasure (c • μ) := μ.smul_finite hc
  refine ⟨inferInstance, h.compact.of_isClosed_subset Measure.isClosed_support
    (Measure.AbsolutelyContinuous.support_mono Measure.smul_absolutelyContinuous),
    h.intQ.smul_measure hc, Measure.ae_smul_measure h.aeQ c, ?_, fun z ↦ ?_⟩
  · rw [Measure.prod_smul_left, Measure.prod_smul_right]
    exact (h.intLog.smul_measure hc).smul_measure hc
  · rw [smul_apply, h.noAtom z, smul_zero]

/-- Finite energy passes to sums if the mutual logarithmic energy is finite. -/
theorem FiniteEnergy.add (h : FiniteEnergy Q μ) (h' : FiniteEnergy Q ν)
    (hx : Integrable (fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖) (μ.prod ν)) :
    FiniteEnergy Q (μ + ν) := by
  have := h.finite
  have := h'.finite
  refine ⟨inferInstance, ?_, h.intQ.add_measure h'.intQ, ae_add_measure_iff.2 ⟨h.aeQ, h'.aeQ⟩, ?_,
    fun z ↦ ?_⟩
  · rw [Measure.support_add]; exact h.compact.union h'.compact
  · rw [Measure.prod_add, Measure.add_prod, Measure.add_prod]
    exact (h.intLog.add_measure (integrable_log_prod_swap hx)).add_measure
      (hx.add_measure h'.intLog)
  · rw [add_apply, h.noAtom z, h'.noAtom z, add_zero]

end AKMW.Potential

end
