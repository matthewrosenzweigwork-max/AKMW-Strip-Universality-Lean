module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Semicontinuity.Basic
public import AKMW.Lib.Potential.Eintegral

/-!
# Finiteness of the harmless parts of the energy

For compactly supported measures, a lower semicontinuous potential is bounded below and the
logarithm is bounded above on the support, so that no `∞ - ∞` occurs in the energy (O2).
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Potential

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A function bounded below has negative part with finite integral. -/
theorem neg_part_ne_top_of_le [IsFiniteMeasure μ] {f : α → EReal} {m : ℝ}
    (h : ∀ᵐ x ∂μ, (m : EReal) ≤ f x) : ∫⁻ x, (-f x).toENNReal ∂μ ≠ ⊤ := by
  have h1 : ∫⁻ x, (-f x).toENNReal ∂μ ≤ ∫⁻ _, ENNReal.ofReal (-m) ∂μ := by
    refine lintegral_mono_ae (h.mono fun x hx ↦ ?_)
    rw [← EReal.real_coe_toENNReal, EReal.coe_neg]
    exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 hx)
  refine (h1.trans_lt ?_).ne
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- A function bounded above has positive part with finite integral. -/
theorem pos_part_ne_top_of_le [IsFiniteMeasure μ] {f : α → EReal} {m : ℝ}
    (h : ∀ᵐ x ∂μ, f x ≤ m) : ∫⁻ x, (f x).toENNReal ∂μ ≠ ⊤ := by
  have h1 : ∫⁻ x, (f x).toENNReal ∂μ ≤ ∫⁻ _, ENNReal.ofReal m ∂μ := by
    refine lintegral_mono_ae (h.mono fun x hx ↦ ?_)
    rw [← EReal.real_coe_toENNReal]
    exact EReal.toENNReal_le_toENNReal hx
  refine (h1.trans_lt ?_).ne
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- The logarithm is bounded above on a ball. -/
theorem elog_le_of_mem {z w : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    elog z w ≤ (2 * R : ℝ) := by
  refine elog_le ((norm_sub_le z w).trans ?_)
  have := Real.add_one_le_exp (2 * R)
  linarith

/-- A lower semicontinuous function without the value `-∞` is bounded below on compact sets. -/
theorem exists_lower_bound {Q : ℂ → EReal} (hQ : LowerSemicontinuous Q) (hb : ∀ z, Q z ≠ ⊥)
    {K : Set ℂ} (hK : IsCompact K) : ∃ m : ℝ, ∀ z ∈ K, (m : EReal) ≤ Q z := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun z hz ↦ hz.elim⟩
  obtain ⟨z₀, -, h0⟩ := (hQ.lowerSemicontinuousOn K).exists_isMinOn hne hK
  obtain ⟨m, hm⟩ : ∃ m : ℝ, (m : EReal) ≤ Q z₀ := by
    rcases eq_or_ne (Q z₀) ⊤ with h | h
    · exact ⟨0, by rw [h]; exact le_top⟩
    · exact ⟨(Q z₀).toReal, (EReal.coe_toReal h (hb z₀)).le⟩
  exact ⟨m, fun z hz ↦ hm.trans (h0 hz)⟩

/-- A measure on the plane is carried by its support. -/
theorem ae_mem_support (μ : Measure ℂ) : ∀ᵐ z ∂μ, z ∈ μ.support :=
  Measure.support_mem_ae

/-- A measure with compact support is carried by a ball. -/
theorem exists_ae_norm_le {μ : Measure ℂ} (hμ : IsCompact μ.support) :
    ∃ R : ℝ, 0 < R ∧ ∀ᵐ z ∂μ, ‖z‖ ≤ R := by
  obtain ⟨R, hR⟩ := hμ.isBounded.exists_pos_norm_le
  exact ⟨R, hR.1, (ae_mem_support μ).mono hR.2⟩

/-- For measures carried by a ball the positive part of the logarithm is integrable. -/
theorem elog_pos_part_ne_top {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {R : ℝ}
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ R) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ R) :
    ∫⁻ x, (elog x.1 x.2).toENNReal ∂μ.prod ν ≠ ⊤ := by
  refine pos_part_ne_top_of_le (m := 2 * R) ?_
  have h1 : ∀ᵐ x ∂μ.prod ν, ‖x.1‖ ≤ R := Measure.quasiMeasurePreserving_fst.ae hμ
  have h2 : ∀ᵐ x ∂μ.prod ν, ‖x.2‖ ≤ R := Measure.quasiMeasurePreserving_snd.ae hν
  filter_upwards [h1, h2] with x hx hy using elog_le_of_mem hx hy

end AKMW.Potential

end
