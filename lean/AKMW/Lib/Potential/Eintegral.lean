module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Instances.EReal.Lemmas
public import AKMW.Defs.Eintegral
public import AKMW.Defs.Elog

/-!
# Extended-real integrals and the extended logarithm

Conversions between `AKMW.eintegral`, `AKMW.elog` and real (Bochner) integrals.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Potential

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- `eintegral` only depends on the almost everywhere class. -/
theorem eintegral_congr_ae {f g : α → EReal} (h : f =ᵐ[μ] g) :
    eintegral μ f = eintegral μ g := by
  have h1 : ∫⁻ x, (f x).toENNReal ∂μ = ∫⁻ x, (g x).toENNReal ∂μ :=
    lintegral_congr_ae (h.mono fun x hx ↦ by simp only [hx])
  have h2 : ∫⁻ x, (-f x).toENNReal ∂μ = ∫⁻ x, (-g x).toENNReal ∂μ :=
    lintegral_congr_ae (h.mono fun x hx ↦ by simp only [hx])
  rw [eintegral, eintegral, h1, h2]

/-- The extended integral of a real integrable function is its Bochner integral. -/
theorem eintegral_coe {g : α → ℝ} (hg : Integrable g μ) :
    eintegral μ (fun x ↦ (g x : EReal)) = ((∫ x, g x ∂μ : ℝ) : EReal) := by
  have h1 : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≠ ⊤ := hg.lintegral_lt_top.ne
  have h2 : ∫⁻ x, ENNReal.ofReal (-g x) ∂μ ≠ ⊤ := hg.neg.lintegral_lt_top.ne
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg, eintegral, EReal.coe_sub]
  simp only [← EReal.coe_neg, EReal.real_coe_toENNReal]
  rw [EReal.coe_ennreal_toReal h1, EReal.coe_ennreal_toReal h2]

/-- If `f` is almost everywhere equal to a real integrable function `g`, then its extended
integral is the Bochner integral of `g`. -/
theorem eintegral_eq_integral {f : α → EReal} {g : α → ℝ} (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, f x = g x) : eintegral μ f = ((∫ x, g x ∂μ : ℝ) : EReal) := by
  rw [eintegral_congr_ae h, eintegral_coe hg]

/-- If `f` is almost everywhere measurable and both of its parts have finite integral, then `f` is
almost everywhere finite and its real part is integrable. -/
theorem integrable_toReal_of_parts {f : α → EReal} (hf : AEMeasurable f μ)
    (hp : ∫⁻ x, (f x).toENNReal ∂μ ≠ ⊤) (hn : ∫⁻ x, (-f x).toENNReal ∂μ ≠ ⊤) :
    Integrable (fun x ↦ (f x).toReal) μ ∧ ∀ᵐ x ∂μ, f x = ((f x).toReal : EReal) := by
  have h1 : ∀ᵐ x ∂μ, (f x).toENNReal < ⊤ := ae_lt_top' hf.ereal_toENNReal hp
  have h2 : ∀ᵐ x ∂μ, (-f x).toENNReal < ⊤ :=
    ae_lt_top' (continuous_neg.measurable.comp_aemeasurable hf).ereal_toENNReal hn
  have h3 : ∀ᵐ x ∂μ, f x = ((f x).toReal : EReal) := by
    filter_upwards [h1, h2] with x hx hy
    refine (EReal.coe_toReal (EReal.toENNReal_ne_top_iff.1 hx.ne) ?_).symm
    intro hb
    exact EReal.toENNReal_ne_top_iff.1 hy.ne (by rw [hb, EReal.neg_bot])
  refine ⟨⟨hf.ereal_toReal.aestronglyMeasurable, ?_⟩, h3⟩
  have h4 : ∫⁻ x, ‖(f x).toReal‖ₑ ∂μ ≤ ∫⁻ x, ((f x).toENNReal + (-f x).toENNReal) ∂μ := by
    refine lintegral_mono_ae (h3.mono fun x hx ↦ ?_)
    rw [hx, ← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal, EReal.toReal_coe]
    rcases le_total 0 (f x).toReal with h | h
    · rw [Real.eNorm_of_nonneg h]; exact le_self_add
    · rw [← eNorm_neg, Real.eNorm_of_nonneg (neg_nonneg.2 h)]; exact le_add_self
  refine h4.trans_lt ?_
  rw [lintegral_add_left' hf.ereal_toENNReal]
  exact ENNReal.add_lt_top.2 ⟨hp.lt_top, hn.lt_top⟩

/-- If the negative part is finite and the extended integral is not `⊤`, then both parts are
finite. -/
theorem pos_part_ne_top {f : α → EReal} (hn : ∫⁻ x, (-f x).toENNReal ∂μ ≠ ⊤)
    (h : eintegral μ f ≠ ⊤) : ∫⁻ x, (f x).toENNReal ∂μ ≠ ⊤ := by
  intro hp
  apply h
  rw [eintegral, hp, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hn]
  exact EReal.top_sub_coe _

/-- If the positive part is finite and the extended integral is not `⊥`, then both parts are
finite. -/
theorem neg_part_ne_top {f : α → EReal} (hp : ∫⁻ x, (f x).toENNReal ∂μ ≠ ⊤)
    (h : eintegral μ f ≠ ⊥) : ∫⁻ x, (-f x).toENNReal ∂μ ≠ ⊤ := by
  intro hn
  apply h
  rw [eintegral, hn, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hp]
  exact EReal.sub_top _

/-- The extended integral is not `⊥` if the negative part is finite. -/
theorem eintegral_ne_bot {f : α → EReal} (hn : ∫⁻ x, (-f x).toENNReal ∂μ ≠ ⊤) :
    eintegral μ f ≠ ⊥ := by
  rw [eintegral, ← EReal.coe_ennreal_toReal hn]
  rcases eq_or_ne (∫⁻ x, (f x).toENNReal ∂μ) ⊤ with h | h
  · rw [h, EReal.coe_ennreal_top, EReal.top_sub_coe]; exact top_ne_bot
  · rw [← EReal.coe_ennreal_toReal h, ← EReal.coe_sub]; exact EReal.coe_ne_bot _

/-- The extended integral is not `⊤` if the positive part is finite. -/
theorem eintegral_ne_top {f : α → EReal} (hp : ∫⁻ x, (f x).toENNReal ∂μ ≠ ⊤) :
    eintegral μ f ≠ ⊤ := by
  rw [eintegral, ← EReal.coe_ennreal_toReal hp]
  rcases eq_or_ne (∫⁻ x, (-f x).toENNReal ∂μ) ⊤ with h | h
  · rw [h, EReal.coe_ennreal_top, EReal.sub_top]; exact bot_ne_top
  · rw [← EReal.coe_ennreal_toReal h, ← EReal.coe_sub]; exact EReal.coe_ne_top _

/-- Off the diagonal the extended logarithm is the real one. -/
theorem elog_coe {z w : ℂ} (h : z ≠ w) : elog z w = (Real.log ‖z - w‖ : EReal) := by
  have h0 : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  rw [elog, ← ofReal_norm]
  exact ENNReal.log_ofReal_of_pos h0

/-- The extended logarithm on the diagonal. -/
theorem elog_self (z : ℂ) : elog z z = ⊥ := by
  rw [elog, sub_self, eNorm_zero, ENNReal.log_zero]

/-- The real part of the extended logarithm (with `log 0 = 0`). -/
theorem toReal_elog (z w : ℂ) : (elog z w).toReal = Real.log ‖z - w‖ := by
  rcases eq_or_ne z w with rfl | h
  · rw [elog_self, sub_self, norm_zero, Real.log_zero, EReal.toReal_bot]
  · rw [elog_coe h, EReal.toReal_coe]

/-- The extended logarithm is never `⊤`. -/
theorem elog_ne_top (z w : ℂ) : elog z w ≠ ⊤ := by
  rcases eq_or_ne z w with rfl | h
  · rw [elog_self]; exact bot_ne_top
  · rw [elog_coe h]; exact EReal.coe_ne_top _

/-- If `‖z - w‖ ≤ e^c`, then the extended logarithm `elog z w` is at most `c`; `z = w` is
allowed. -/
theorem elog_le {z w : ℂ} {c : ℝ} (h : ‖z - w‖ ≤ Real.exp c) : elog z w ≤ c := by
  rcases eq_or_ne z w with rfl | h1
  · rw [elog_self]; exact bot_le
  · rw [elog_coe h1]
    exact EReal.coe_le_coe_iff.2 ((Real.log_le_iff_le_exp (norm_pos_iff.2 (sub_ne_zero.2 h1))).2 h)

theorem measurable_elog : Measurable fun x : ℂ × ℂ ↦ elog x.1 x.2 := by
  unfold elog
  exact (measurable_fst.sub measurable_snd).eNorm.ennreal_log

theorem measurable_elog_right (z : ℂ) : Measurable (elog z) :=
  measurable_elog.comp (measurable_const.prodMk measurable_id)

theorem elog_comm (z w : ℂ) : elog z w = elog w z := by
  rw [elog, elog, eNorm_sub_rev]

end AKMW.Potential

end
