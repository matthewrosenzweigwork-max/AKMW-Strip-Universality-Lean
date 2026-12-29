module

public import AKMW.Lib.Potential.FiniteEnergy
public import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# Minimizers of the weighted energy on a disc (paper 195-200)

On a closed disc the energy is, up to a constant, the integral of a nonnegative lower
semicontinuous kernel against `μ × μ`. The probability measures carried by the disc form a compact
set, so a minimizer exists.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal

public section

namespace AKMW.Potential

variable {Q : ℂ → EReal} {μ : Measure ℂ}

/-- Adding a real constant is continuous on `EReal`. -/
theorem continuous_add_coe (c : ℝ) : Continuous fun x : EReal ↦ x + (c : EReal) :=
  continuous_iff_continuousAt.2 fun x ↦
    ContinuousAt.comp (g := fun p : EReal × EReal ↦ p.1 + p.2) (f := fun x ↦ (x, (c : EReal)))
      (EReal.continuousAt_add (.inr (EReal.coe_ne_bot c)) (.inr (EReal.coe_ne_top c)))
      (by fun_prop)

/-- The part of the shifted kernel that comes from the potential. -/
@[expose] noncomputable def shiftQ (Q : ℂ → EReal) (m : ℝ) (z : ℂ) : ℝ≥0∞ :=
  (Q z + ((-m : ℝ) : EReal)).toENNReal

/-- The part of the shifted kernel that comes from the logarithm. -/
@[expose] noncomputable def shiftLog (L : ℝ) (x : ℂ × ℂ) : ℝ≥0∞ :=
  (-elog x.1 x.2 + (L : EReal)).toENNReal

theorem lowerSemicontinuous_shiftQ (hQ : LowerSemicontinuous Q) (m : ℝ) :
    LowerSemicontinuous (shiftQ Q m) :=
  (EReal.continuous_toENNReal.comp (continuous_add_coe (-m))).comp_lowerSemicontinuous hQ
    fun _ _ h ↦ EReal.toENNReal_le_toENNReal (add_le_add h le_rfl)

theorem continuous_shiftLog (L : ℝ) : Continuous (shiftLog L) := by
  have h1 : Continuous fun x : ℂ × ℂ ↦ elog x.1 x.2 :=
    ENNReal.continuous_log.comp (continuous_fst.sub continuous_snd).eNorm
  exact EReal.continuous_toENNReal.comp ((continuous_add_coe L).comp h1.neg)

/-- The integral of the shifted kernel splits. -/
theorem lintegral_shift [IsProbabilityMeasure μ] (hQ : LowerSemicontinuous Q) (m L : ℝ) :
    ∫⁻ x, (shiftQ Q m x.1 + shiftLog L x) ∂μ.prod μ =
      ∫⁻ z, shiftQ Q m z ∂μ + ∫⁻ x, shiftLog L x ∂μ.prod μ := by
  rw [lintegral_add_right _ (continuous_shiftLog L).measurable]
  congr 1
  exact measurePreserving_fst.lintegral_comp (lowerSemicontinuous_shiftQ hQ m).measurable

/-- For finite energy the integral of the shifted kernel is the shifted energy. -/
theorem FiniteEnergy.lintegral_shift_eq [IsProbabilityMeasure μ] (h : FiniteEnergy Q μ)
    (hQ : LowerSemicontinuous Q) {m R : ℝ} (hm : ∀ᵐ z ∂μ, (m : EReal) ≤ Q z)
    (hR : ∀ᵐ z ∂μ, ‖z‖ ≤ R) :
    0 ≤ ∫ z, (Q z).toReal ∂μ - ∫ x, Real.log ‖x.1 - x.2‖ ∂μ.prod μ - m + 2 * R ∧
    ∫⁻ x, (shiftQ Q m x.1 + shiftLog (2 * R) x) ∂μ.prod μ = ENNReal.ofReal
      (∫ z, (Q z).toReal ∂μ - ∫ x, Real.log ‖x.1 - x.2‖ ∂μ.prod μ - m + 2 * R) := by
  have h1 : ∀ᵐ z ∂μ, 0 ≤ (Q z).toReal - m ∧ shiftQ Q m z = ENNReal.ofReal ((Q z).toReal - m) := by
    filter_upwards [h.aeQ, hm] with z hz hz'
    obtain ⟨q, hq⟩ : ∃ q : ℝ, Q z = q := ⟨_, hz⟩
    rw [hq, EReal.coe_le_coe_iff] at hz'
    refine ⟨by rw [hq, EReal.toReal_coe]; linarith, ?_⟩
    rw [shiftQ, hq, ← EReal.coe_add, EReal.real_coe_toENNReal, EReal.toReal_coe, sub_eq_add_neg]
  have h2 : ∀ᵐ x ∂μ.prod μ, 0 ≤ 2 * R - Real.log ‖x.1 - x.2‖ ∧
      shiftLog (2 * R) x = ENNReal.ofReal (2 * R - Real.log ‖x.1 - x.2‖) := by
    filter_upwards [ae_elog_eq μ h.noAtom, Measure.quasiMeasurePreserving_fst.ae hR,
      Measure.quasiMeasurePreserving_snd.ae hR] with x hx h3 h4
    refine ⟨?_, ?_⟩
    · linarith [Real.log_le_self (norm_nonneg (x.1 - x.2)), norm_sub_le x.1 x.2]
    · rw [shiftLog, hx, ← EReal.coe_neg, ← EReal.coe_add, EReal.real_coe_toENNReal, neg_add_eq_sub]
  have i1 : Integrable (fun z ↦ (Q z).toReal - m) μ := h.intQ.sub (integrable_const m)
  have i2 : Integrable (fun x : ℂ × ℂ ↦ 2 * R - Real.log ‖x.1 - x.2‖) (μ.prod μ) :=
    (integrable_const _).sub h.intLog
  have e1 : ∫ z, ((Q z).toReal - m) ∂μ = ∫ z, (Q z).toReal ∂μ - m := by
    rw [integral_sub h.intQ (integrable_const m), integral_const, probReal_univ, one_smul]
  have e2 : ∫ x : ℂ × ℂ, (2 * R - Real.log ‖x.1 - x.2‖) ∂μ.prod μ =
      2 * R - ∫ x, Real.log ‖x.1 - x.2‖ ∂μ.prod μ := by
    rw [integral_sub (integrable_const _) h.intLog, integral_const, probReal_univ, one_smul]
  have p1 := integral_nonneg_of_ae (h1.mono fun z hz ↦ hz.1)
  have p2 := integral_nonneg_of_ae (h2.mono fun z hz ↦ hz.1)
  rw [e1] at p1
  rw [e2] at p2
  refine ⟨by linarith, ?_⟩
  rw [lintegral_shift hQ, lintegral_congr_ae (h1.mono fun z hz ↦ hz.2),
    lintegral_congr_ae (h2.mono fun z hz ↦ hz.2),
    ← ofReal_integral_eq_lintegral_ofReal i1 (h1.mono fun z hz ↦ hz.1),
    ← ofReal_integral_eq_lintegral_ofReal i2 (h2.mono fun z hz ↦ hz.1), e1, e2,
    ← ENNReal.ofReal_add p1 p2]
  congr 1
  ring

/-- A finite integral of the shifted kernel gives finite energy. -/
theorem finiteEnergy_of_lintegral_shift [IsProbabilityMeasure μ] (hQ : LowerSemicontinuous Q)
    (hμ : IsCompact μ.support) {m L : ℝ} (hm : ∀ᵐ z ∂μ, (m : EReal) ≤ Q z)
    (h : ∫⁻ x, (shiftQ Q m x.1 + shiftLog L x) ∂μ.prod μ ≠ ⊤) : FiniteEnergy Q μ := by
  rw [lintegral_shift hQ, Ne, ENNReal.add_eq_top, not_or] at h
  have cancel : ∀ (x : EReal) (c : ℝ), x + (c : EReal) + ((-c : ℝ) : EReal) = x := fun x c ↦ by
    rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
  have h1 : ∫⁻ z, (Q z).toENNReal ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ z, (shiftQ Q m z + ENNReal.ofReal m) ∂μ) ?_
      (lintegral_mono fun z ↦ ?_)
    · rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      exact ENNReal.add_ne_top.2 ⟨h.1, ENNReal.ofReal_ne_top⟩
    · have h2 := EReal.toENNReal_add_le (x := Q z + ((-m : ℝ) : EReal)) (y := ((m : ℝ) : EReal))
      have h3 := cancel (Q z) (-m)
      rw [neg_neg] at h3
      rwa [h3, EReal.real_coe_toENNReal] at h2
  have h4 : ∫⁻ x, (-elog x.1 x.2).toENNReal ∂μ.prod μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ x, (shiftLog L x + ENNReal.ofReal (-L)) ∂μ.prod μ) ?_
      (lintegral_mono fun x ↦ ?_)
    · rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      exact ENNReal.add_ne_top.2 ⟨h.2, ENNReal.ofReal_ne_top⟩
    · have h2 := EReal.toENNReal_add_le (x := -elog x.1 x.2 + (L : EReal))
        (y := ((-L : ℝ) : EReal))
      rwa [cancel, EReal.real_coe_toENNReal] at h2
  exact finiteEnergy_of_ne_top hQ.measurable.aemeasurable hμ hm
    (ereal_sub_ne_top (eintegral_ne_top h1) (eintegral_ne_bot h4))

/-- A measure carried by a closed disc has compact support. -/
theorem isCompact_support_of_ball {R : ℝ} (h : μ (closedBall 0 R)ᶜ = 0) : IsCompact μ.support := by
  refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset Measure.isClosed_support ?_
  exact Measure.support_subset_of_isClosed isClosed_closedBall (mem_ae_iff.2 h)

/-- **A minimizer on a closed disc exists.** -/
theorem exists_min_on_ball (hb : ∀ z, Q z ≠ ⊥) (hQ : LowerSemicontinuous Q) {R : ℝ}
    {μ₀ : Measure ℂ} (hp : IsProbabilityMeasure μ₀) (h0 : μ₀ (closedBall 0 R)ᶜ = 0)
    (hf : FiniteEnergy Q μ₀) :
    ∃ σ : Measure ℂ, IsProbabilityMeasure σ ∧ σ (closedBall 0 R)ᶜ = 0 ∧
      ∀ ν : Measure ℂ, IsProbabilityMeasure ν → ν (closedBall 0 R)ᶜ = 0 → FiniteEnergy Q ν →
        energy Q σ ≤ energy Q ν := by
  obtain ⟨m, hm⟩ := exists_lower_bound hQ hb (isCompact_closedBall (0 : ℂ) R)
  have hae : ∀ {ν : Measure ℂ}, ν (closedBall 0 R)ᶜ = 0 → ∀ᵐ z ∂ν, z ∈ closedBall (0 : ℂ) R :=
    fun h ↦ mem_ae_iff.2 h
  have hmν : ∀ {ν : Measure ℂ}, ν (closedBall 0 R)ᶜ = 0 → ∀ᵐ z ∂ν, (m : EReal) ≤ Q z :=
    fun h ↦ (hae h).mono hm
  have hRν : ∀ {ν : Measure ℂ}, ν (closedBall 0 R)ᶜ = 0 → ∀ᵐ z ∂ν, ‖z‖ ≤ R :=
    fun h ↦ (hae h).mono fun z hz ↦ mem_closedBall_zero_iff.1 hz
  let S : Set (ProbabilityMeasure ℂ) := {P | ∀ _ : ℕ, P (closedBall 0 R)ᶜ ≤ (0 : ℝ≥0)}
  have hS : IsCompact S :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le (u := fun _ ↦ 0)
      (K := fun _ ↦ closedBall 0 R) tendsto_const_nhds (fun _ ↦ isCompact_closedBall _ _)
      (.inr monotone_const)
  have hmem : ∀ P : ProbabilityMeasure ℂ, P ∈ S ↔ (P : Measure ℂ) (closedBall 0 R)ᶜ = 0 := by
    intro P
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_eq_zero]
    exact ⟨fun h ↦ le_antisymm (h 0) zero_le, fun h _ ↦ h.le⟩
  let g : ProbabilityMeasure ℂ → ProbabilityMeasure (ℂ × ℂ) := fun P ↦ P.prod P
  have hg : Continuous g :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  have hlsc : LowerSemicontinuous fun x : ℂ × ℂ ↦ shiftQ Q m x.1 + shiftLog (2 * R) x :=
    ((lowerSemicontinuous_shiftQ hQ m).comp continuous_fst).add
      (continuous_shiftLog _).lowerSemicontinuous
  obtain ⟨-, ⟨P, hP, rfl⟩, hmin⟩ := TauCeti.exists_isMinOn_lintegral
    (K := g '' S) ⟨g ⟨μ₀, hp⟩, mem_image_of_mem g ((hmem _).2 h0)⟩ (hS.image hg) hlsc
  have hP0 := (hmem P).1 hP
  have hle : ∀ ν : Measure ℂ, IsProbabilityMeasure ν → ν (closedBall 0 R)ᶜ = 0 →
      ∫⁻ x, (shiftQ Q m x.1 + shiftLog (2 * R) x) ∂(P : Measure ℂ).prod P ≤
        ∫⁻ x, (shiftQ Q m x.1 + shiftLog (2 * R) x) ∂ν.prod ν := fun ν h1 h2 ↦
    isMinOn_iff.1 hmin (g ⟨ν, h1⟩) (mem_image_of_mem g ((hmem ⟨ν, h1⟩).2 h2))
  have hfin : FiniteEnergy Q (P : Measure ℂ) := by
    refine finiteEnergy_of_lintegral_shift hQ (isCompact_support_of_ball hP0) (hmν hP0)
      (L := 2 * R) (ne_top_of_le_ne_top ?_ (hle μ₀ hp h0))
    rw [(hf.lintegral_shift_eq hQ (hmν h0) (hRν h0)).2]
    exact ENNReal.ofReal_ne_top
  refine ⟨P, inferInstance, hP0, fun ν h1 h2 h3 ↦ ?_⟩
  obtain ⟨-, e1⟩ := hfin.lintegral_shift_eq hQ (hmν hP0) (hRν hP0)
  obtain ⟨p2, e2⟩ := h3.lintegral_shift_eq hQ (hmν h2) (hRν h2)
  have h4 := hle ν h1 h2
  rw [e1, e2, ENNReal.ofReal_le_ofReal_iff p2] at h4
  rw [hfin.energy_eq, h3.energy_eq, EReal.coe_le_coe_iff]
  linarith

end AKMW.Potential

end
