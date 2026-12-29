module

public import AKMW.Defs.FieldLap
public import AKMW.Defs.IsC2On
public import AKMW.Defs.IsFreePotential
public import AKMW.Defs.Gibbs
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Facts on fields: growth, `C²` regularity, and invariance of the Gibbs measure
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Examples

/-- A field dominating `2 log |z|²` at infinity satisfies the growth condition. -/
theorem one_lt_liminf_div_log (Q : ℂ → EReal)
    (h : ∀ᶠ z in cocompact ℂ, 2 * Real.log (‖z‖ ^ 2) ≤ ‖z‖ ∧ (‖z‖ : EReal) ≤ Q z) :
    1 < liminf (fun z : ℂ ↦ Q z / ((Real.log (‖z‖ ^ 2) : ℝ) : EReal)) (cocompact ℂ) := by
  have h2 : (1 : EReal) < ((2 : ℝ) : EReal) := by
    rw [← EReal.coe_one, EReal.coe_lt_coe_iff]; norm_num
  refine h2.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  have h3 : ∀ᶠ z : ℂ in cocompact ℂ, 2 ≤ ‖z‖ :=
    tendsto_norm_cocompact_atTop.eventually_ge_atTop 2
  filter_upwards [h, h3] with z hz hz2
  have hlog : 0 < Real.log (‖z‖ ^ 2) := Real.log_pos (by nlinarith)
  rw [EReal.le_div_iff_mul_le (EReal.coe_pos.2 hlog) (EReal.coe_ne_top _), ← EReal.coe_mul]
  exact (EReal.coe_le_coe_iff.2 hz.1).trans hz.2

/-- `2 log |z|² ≤ |z|` for large `|z|`. -/
theorem eventually_two_log_sq_le :
    ∀ᶠ z : ℂ in cocompact ℂ, 2 * Real.log (‖z‖ ^ 2) ≤ ‖z‖ := by
  have h1 : ∀ᶠ x : ℝ in atTop, 2 * Real.log (x ^ 2) ≤ x := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (c := 1 / 4) (by norm_num),
      eventually_ge_atTop (1 : ℝ)] with x hx h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg (Real.log_nonneg h1),
      abs_of_nonneg (by linarith : 0 ≤ x)] at hx
    rw [Real.log_pow]
    push_cast
    linarith
  exact tendsto_norm_cocompact_atTop.eventually h1

/-- A real function that is `C²` gives a `C²` field. -/
theorem isC2On_coe {q : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) (hq : ContDiffOn ℝ 2 q U) :
    IsC2On (fun z ↦ (q z : EReal)) U :=
  ⟨hU, fun _ _ ↦ ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, by simpa using hq⟩

theorem fieldLap_coe (q : ℂ → ℝ) (z : ℂ) :
    fieldLap (fun w ↦ (q w : EReal)) z = (Laplacian.laplacian q : ℂ → ℝ) z / 4 := by
  simp [fieldLap, lap]

/-- Weights that agree almost everywhere for `area` give the same Gibbs measure. -/
theorem gibbs_congr {w w' : ℂ → ℝ≥0∞} (h : w =ᵐ[area] w') (N : ℕ) : gibbs w N = gibbs w' N := by
  have : SigmaFinite area := by
    change SigmaFinite (Real.toNNReal Real.pi⁻¹ • (volume : Measure ℂ))
    infer_instance
  have h1 : gibbsDensity (ι := Fin N) w =ᵐ[Measure.pi fun _ ↦ area] gibbsDensity w' := by
    have h2 : ∀ i : Fin N, ∀ᵐ x ∂Measure.pi (fun _ : Fin N ↦ area), w (x i) = w' (x i) :=
      fun i ↦ (Measure.quasiMeasurePreserving_eval (fun _ : Fin N ↦ area) i).ae h
    filter_upwards [ae_all_iff.2 h2] with x hx
    simp only [gibbsDensity, hx]
  rw [gibbs, gibbs, partition, partition, lintegral_congr_ae h1, withDensity_congr_ae h1]

end AKMW.Examples

end
