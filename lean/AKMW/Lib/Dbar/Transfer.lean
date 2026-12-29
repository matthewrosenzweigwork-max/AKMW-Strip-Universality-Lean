module

public import AKMW.Lib.Dbar.Mollify
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The averaged kernel `b_{N,R}` (1487-1503)

`transfer R ν z = ∫ log (1 + R² / |z - w|²) dν(w)` for the uniform probability measure `ν` on a set
`E ⊆ {α ≤ Re w ≤ β}` of Lebesgue measure at least `ℓ R / 2`, `ℓ = β - α`: then
`0 ≤ b ≤ 2 ∫ log (1 + t⁻²) dt < ∞`, uniformly in `R` and `E`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Dbar

/-- The kernel `log (1 + R² / |u|²)`; its value at `u = 0` is irrelevant. -/
@[expose] noncomputable def transferKer (R : ℝ) (u : ℂ) : ℝ := Real.log (1 + R ^ 2 / ‖u‖ ^ 2)

/-- `b_{N,R}` of `eq:transfer` (1490-1493). -/
@[expose] noncomputable def transfer (R : ℝ) (ν : Measure ℂ) (z : ℂ) : ℝ :=
  ∫ w, transferKer R (z - w) ∂ν

/-- The uniform probability measure on `E` (1487-1489). -/
@[expose] noncomputable def unif (E : Set ℂ) : Measure ℂ := (volume E)⁻¹ • volume.restrict E

/-- `∫_ℝ log (1 + t⁻²) dt` (1501). -/
@[expose] noncomputable def transferConst : ℝ := ∫ t : ℝ, Real.log (1 + 1 / t ^ 2)

variable {R : ℝ} {α β : ℝ} {E : Set ℂ} {z : ℂ}

/-- `∫ log (1 + t⁻²) dt < ∞` (1501). -/
theorem integrable_log_one_add_inv_sq : Integrable fun t : ℝ ↦ Real.log (1 + 1 / t ^ 2) := by
  have hm : Measurable fun t : ℝ ↦ Real.log (1 + 1 / t ^ 2) := by fun_prop
  have h1 : IntegrableOn (fun t : ℝ ↦ Real.log (1 + t ^ 2) - 2 * Real.log t) (Icc (-1) 1) := by
    refine Integrable.sub ?_ (Integrable.const_mul ?_ 2)
    · refine ContinuousOn.integrableOn_compact isCompact_Icc (Continuous.continuousOn ?_)
      exact Continuous.log (by fun_prop) fun t ↦ by positivity
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1
        intervalIntegral.intervalIntegrable_log'
  have h2 : Integrable fun t : ℝ ↦ (Icc (-1 : ℝ) 1).indicator
      (fun t ↦ |Real.log (1 + t ^ 2) - 2 * Real.log t|) t + 2 * (1 + t ^ 2)⁻¹ :=
    ((integrable_indicator_iff measurableSet_Icc).2 h1.abs).add (integrable_inv_one_add_sq.const_mul 2)
  refine h2.mono' hm.aestronglyMeasurable ?_
  have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  filter_upwards [h0] with t ht
  have ht2 : 0 < t ^ 2 := by positivity
  have hx : 0 ≤ 1 / t ^ 2 := by positivity
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
  by_cases h : t ∈ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem h]
    have h3 : Real.log (1 + 1 / t ^ 2) = Real.log (1 + t ^ 2) - 2 * Real.log t := by
      rw [show 1 + 1 / t ^ 2 = (1 + t ^ 2) / t ^ 2 by field_simp; ring,
        Real.log_div (by positivity) ht2.ne', Real.log_pow]
      norm_num
    rw [h3]
    have : 0 ≤ 2 * (1 + t ^ 2)⁻¹ := by positivity
    linarith [le_abs_self (Real.log (1 + t ^ 2) - 2 * Real.log t)]
  · rw [indicator_of_notMem h, zero_add]
    have h4 : 1 ≤ t ^ 2 := by
      by_contra hcon
      exact h (abs_le.1 ((sq_lt_one_iff_abs_lt_one t).1 (not_le.1 hcon)).le)
    calc Real.log (1 + 1 / t ^ 2) ≤ 1 / t ^ 2 := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / t ^ 2)]
      _ ≤ 2 * (1 + t ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ ht2 (by positivity)]; linarith

theorem transferKer_nonneg (R : ℝ) (u : ℂ) : 0 ≤ transferKer R u :=
  Real.log_nonneg (by have : 0 ≤ R ^ 2 / ‖u‖ ^ 2 := by positivity
                      linarith)

theorem transfer_nonneg (R : ℝ) (ν : Measure ℂ) (z : ℂ) : 0 ≤ transfer R ν z :=
  integral_nonneg fun _ ↦ transferKer_nonneg _ _

theorem measurable_transferKer (R : ℝ) : Measurable (transferKer R) := by
  unfold transferKer; fun_prop

theorem measurable_transfer (R : ℝ) (ν : Measure ℂ) [SFinite ν] : Measurable (transfer R ν) := by
  have h : Measurable fun x : ℂ × ℂ ↦ transferKer R (x.1 - x.2) :=
    (measurable_transferKer R).comp (measurable_fst.sub measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem lintegral_unif (E : Set ℂ) (f : ℂ → ℝ≥0∞) :
    ∫⁻ w, f w ∂unif E = (volume E)⁻¹ * ∫⁻ w in E, f w := by
  rw [unif, lintegral_smul_measure, smul_eq_mul]

theorem isProbabilityMeasure_unif (h0 : volume E ≠ 0) (ht : volume E ≠ ⊤) :
    IsProbabilityMeasure (unif E) :=
  ⟨by rw [unif, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel h0 ht]⟩

/-- `|z - w| ≥ |Im z - Im w|` (1503). -/
theorem transferKer_le {w : ℂ} (h : w.im ≠ z.im) :
    transferKer R (z - w) ≤ Real.log (1 + R ^ 2 / (z.im - w.im) ^ 2) := by
  have h1 : 0 < (z.im - w.im) ^ 2 := by
    have := sub_ne_zero.2 h.symm; positivity
  have h2 : (z.im - w.im) ^ 2 ≤ ‖z - w‖ ^ 2 := by
    rw [← sub_im, ← sq_abs]
    gcongr
    exact abs_im_le_norm _
  refine Real.log_le_log (by positivity) ?_
  gcongr

/-- The change of variables `t = (v - y) / R` (1503). -/
theorem lintegral_log_scaled (hR : 0 < R) (y : ℝ) :
    ∫⁻ v : ℝ, ENNReal.ofReal (Real.log (1 + R ^ 2 / (y - v) ^ 2)) =
      ENNReal.ofReal (R * transferConst) := by
  have h0 : ∀ v : ℝ, Real.log (1 + R ^ 2 / (y - v) ^ 2) =
      (fun t : ℝ ↦ Real.log (1 + 1 / t ^ 2)) ((v - y) / R) := fun v ↦ by
    have : 1 / ((v - y) / R) ^ 2 = R ^ 2 / (y - v) ^ 2 := by
      rw [div_pow, one_div_div]; congr 1; ring
    simp only [this]
  have hi : Integrable fun v : ℝ ↦ (fun t : ℝ ↦ Real.log (1 + 1 / t ^ 2)) ((v - y) / R) :=
    (integrable_log_one_add_inv_sq.comp_div hR.ne').comp_sub_right y
  simp only [h0]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun v ↦ Real.log_nonneg (by
      have : 0 ≤ 1 / ((v - y) / R) ^ 2 := by positivity
      linarith)),
    integral_sub_right_eq_self (fun v : ℝ ↦ (fun t : ℝ ↦ Real.log (1 + 1 / t ^ 2)) (v / R)) y,
    Measure.integral_comp_div (fun t : ℝ ↦ Real.log (1 + 1 / t ^ 2)) R, abs_of_pos hR, smul_eq_mul, transferConst]

/-- The bound of (1497-1503) for the integral over the strip `α ≤ Re w ≤ β`. -/
theorem lintegral_strip_transferKer_le (hR : 0 < R) (hαβ : α ≤ β) (z : ℂ) :
    ∫⁻ w in {w : ℂ | w.re ∈ Icc α β}, ENNReal.ofReal (transferKer R (z - w)) ≤
      ENNReal.ofReal ((β - α) * R * transferConst) := by
  have hm : MeasurableSet {w : ℂ | w.re ∈ Icc α β} := measurable_re measurableSet_Icc
  set g : ℝ → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (Real.log (1 + R ^ 2 / (z.im - v) ^ 2)) with hg
  have hgm : Measurable g := by fun_prop
  set f : ℝ → ℝ≥0∞ := (Icc α β).indicator 1 with hf
  have hfm : Measurable f := measurable_one.indicator measurableSet_Icc
  have h1 : ∀ᵐ w : ℂ, w.im ≠ z.im := by
    have h2 : ∀ᵐ v : ℝ, v ≠ z.im := by simp [ae_iff]
    have h3 : ∀ᵐ p : ℝ × ℝ, p.2 ≠ z.im := Measure.quasiMeasurePreserving_snd.ae h2
    exact Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae h3
  rw [← lintegral_indicator hm]
  calc _ ≤ ∫⁻ w : ℂ, f w.re * g w.im := by
        refine lintegral_mono_ae (h1.mono fun w hw ↦ ?_)
        by_cases hwm : w ∈ {w : ℂ | w.re ∈ Icc α β}
        · rw [indicator_of_mem hwm, hf, indicator_of_mem (s := Icc α β) hwm, Pi.one_apply, one_mul]
          exact ENNReal.ofReal_le_ofReal (transferKer_le hw)
        · rw [indicator_of_notMem hwm]; exact zero_le
    _ = ∫⁻ p : ℝ × ℝ, f p.1 * g p.2 :=
        Complex.volume_preserving_equiv_real_prod.lintegral_comp
          ((hfm.comp measurable_fst).mul (hgm.comp measurable_snd))
    _ = (∫⁻ x, f x) * ∫⁻ y, g y := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_mul hfm.aemeasurable hgm.aemeasurable
    _ = _ := by
        rw [hf, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc, hg,
          lintegral_log_scaled hR, ← ENNReal.ofReal_mul (by linarith), mul_assoc]

theorem transferConst_nonneg : 0 ≤ transferConst :=
  integral_nonneg fun t ↦ Real.log_nonneg (by
    have : 0 ≤ 1 / t ^ 2 := by positivity
    linarith)

/-- The hypotheses on `E = E_{N,R}` used for the kernel. -/
structure IsPlate (R α β : ℝ) (E : Set ℂ) : Prop where
  R_pos : 0 < R
  lt : α < β
  meas : MeasurableSet E
  sub : E ⊆ {w : ℂ | w.re ∈ Icc α β}
  le : ENNReal.ofReal ((β - α) * R / 2) ≤ volume E
  fin : volume E ≠ ⊤

theorem IsPlate.ne_zero (H : IsPlate R α β E) : volume E ≠ 0 := by
  have h1 := H.R_pos
  have h2 := sub_pos.2 H.lt
  exact ((ENNReal.ofReal_pos.2 (by positivity)).trans_le H.le).ne'

theorem IsPlate.prob (H : IsPlate R α β E) : IsProbabilityMeasure (unif E) :=
  isProbabilityMeasure_unif H.ne_zero H.fin

theorem IsPlate.lintegral_le (H : IsPlate R α β E) (z : ℂ) :
    ∫⁻ w, ENNReal.ofReal (transferKer R (z - w)) ∂unif E ≤ ENNReal.ofReal (2 * transferConst) := by
  have h1 := H.R_pos
  have h2 := sub_pos.2 H.lt
  have h3 : 0 < (β - α) * R / 2 := by positivity
  rw [lintegral_unif]
  calc _ ≤ (ENNReal.ofReal ((β - α) * R / 2))⁻¹ *
        ENNReal.ofReal ((β - α) * R * transferConst) := by
        gcongr
        · exact H.le
        · exact (lintegral_mono_set H.sub).trans
            (lintegral_strip_transferKer_le H.R_pos H.lt.le z)
    _ = _ := by
        rw [← ENNReal.ofReal_inv_of_pos h3, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp

theorem IsPlate.integrable (H : IsPlate R α β E) (z : ℂ) :
    Integrable (fun w ↦ transferKer R (z - w)) (unif E) := by
  refine ⟨((measurable_transferKer R).comp (measurable_const.sub measurable_id)).aestronglyMeasurable,
    ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun w ↦ transferKer_nonneg _ _)]
  exact (H.lintegral_le z).trans_lt ENNReal.ofReal_lt_top

/-- `b_{N,R} ≤ 2 ∫ log (1 + t⁻²) dt` (1497-1503). -/
theorem IsPlate.transfer_le (H : IsPlate R α β E) (z : ℂ) :
    transfer R (unif E) z ≤ 2 * transferConst := by
  have h := H.lintegral_le z
  rw [← ofReal_integral_eq_lintegral_ofReal (H.integrable z)
    (.of_forall fun w ↦ transferKer_nonneg _ _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg two_pos.le transferConst_nonneg)).1 h

theorem IsPlate.locBdd (H : IsPlate R α β E) : LocBdd (transfer R (unif E)) := by
  have := H.prob
  exact ⟨measurable_transfer _ _, fun _ _ ↦ ⟨2 * transferConst, fun z _ ↦ by
    rw [abs_of_nonneg (transfer_nonneg _ _ _)]; exact H.transfer_le z⟩⟩

end AKMW.Dbar

end
