module

public import AKMW.Lib.Potential.FiniteEnergy
public import AKMW.Defs.HatQ

/-!
# The first variation of the energy (paper 869-878)

`realHat Q σ = c + 2 ∫ log |· - w| dσ(w)` is the real version of `hatQ Q σ`. If `σ` minimizes the
energy, then `∫ (Q - realHat Q σ) dτ ≥ 0` for all measures `τ` of finite energy whose mutual
energy with `σ` is finite.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

@[expose] public noncomputable section

namespace AKMW.Potential

variable {Q : ℂ → EReal} {σ τ ν : Measure ℂ}

/-- The constant `ℓ` of (450), as a real number. -/
def potConst (Q : ℂ → EReal) (σ : Measure ℂ) : ℝ :=
  ∫ z, (Q z).toReal ∂σ - 2 * ∫ x, Real.log ‖x.1 - x.2‖ ∂(σ.prod σ)

/-- The real version of `hatQ Q σ`. -/
def realHat (Q : ℂ → EReal) (σ : Measure ℂ) (z : ℂ) : ℝ :=
  potConst Q σ + 2 * ∫ w, Real.log ‖z - w‖ ∂σ

/-- `hatQ` is real and equal to `realHat` wherever the logarithm is integrable. -/
theorem hatQ_eq_realHat (h : FiniteEnergy Q σ) {z : ℂ}
    (hz : Integrable (fun w ↦ Real.log ‖z - w‖) σ) : hatQ Q σ z = (realHat Q σ z : EReal) := by
  have := h.finite
  have h1 : ∀ᵐ w ∂σ, elog z w = ((Real.log ‖z - w‖ : ℝ) : EReal) := by
    have h2 : ∀ᵐ w ∂σ, w ≠ z := by
      rw [ae_iff]; simpa using h.noAtom z
    exact h2.mono fun w hw ↦ elog_coe hw.symm
  rw [hatQ, eintegral_eq_integral h.intQ h.aeQ,
    eintegral_eq_integral h.intLog (ae_elog_eq σ h.noAtom), eintegral_eq_integral hz h1,
    realHat, potConst]
  norm_cast

/-- The energy of a convex combination, in terms of the four integrals. -/
theorem energy_convex [IsProbabilityMeasure σ] [IsProbabilityMeasure ν]
    (hσ : FiniteEnergy Q σ) (hν : FiniteEnergy Q ν)
    (hx : Integrable (fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖) (σ.prod ν)) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    FiniteEnergy Q (ENNReal.ofReal s • σ + ENNReal.ofReal t • ν) ∧
    energy Q (ENNReal.ofReal s • σ + ENNReal.ofReal t • ν) =
      ((s * ∫ z, (Q z).toReal ∂σ + t * ∫ z, (Q z).toReal ∂ν
        - (s ^ 2 * ∫ x, Real.log ‖x.1 - x.2‖ ∂(σ.prod σ)
          + 2 * s * t * ∫ x, Real.log ‖x.1 - x.2‖ ∂(σ.prod ν)
          + t ^ 2 * ∫ x, Real.log ‖x.1 - x.2‖ ∂(ν.prod ν)) : ℝ) : EReal) := by
  set a := ENNReal.ofReal s with ha
  set b := ENNReal.ofReal t with hb
  have ha' : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hb' : b ≠ ⊤ := ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (a • σ) := σ.smul_finite ha'
  have : IsFiniteMeasure (b • ν) := ν.smul_finite hb'
  have hx1 : Integrable (fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖) ((a • σ).prod (b • ν)) := by
    rw [Measure.prod_smul_left, Measure.prod_smul_right]
    exact (hx.smul_measure hb').smul_measure ha'
  have h1 := (hσ.smul ha').add (hν.smul hb') hx1
  refine ⟨h1, ?_⟩
  rw [h1.energy_eq, integral_add_measure (hσ.smul ha').intQ (hν.smul hb').intQ,
    Measure.prod_add, Measure.add_prod, Measure.add_prod,
    integral_add_measure ((hσ.smul ha').intLog.add_measure (integrable_log_prod_swap hx1))
      (hx1.add_measure (hν.smul hb').intLog),
    integral_add_measure (hσ.smul ha').intLog (integrable_log_prod_swap hx1),
    integral_add_measure hx1 (hν.smul hb').intLog, integral_log_prod_swap (a • σ) (b • ν)]
  simp only [Measure.prod_smul_left, Measure.prod_smul_right, integral_smul_measure, smul_eq_mul]
  rw [ha, hb, ENNReal.toReal_ofReal hs, ENNReal.toReal_ofReal ht]
  congr 1
  ring

/-- The scalar inequality behind the first variation. -/
theorem le_of_quadratic {X K : ℝ} (h : ∀ t : ℝ, 0 < t → t < 1 → 0 ≤ t * X + t ^ 2 * K) :
    0 ≤ X := by
  by_contra hX
  push Not at hX
  have hK : 0 < |K| + 1 := by positivity
  set t := min (1 / 2) (-X / (2 * (|K| + 1))) with ht
  have h1 : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have h2 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h3 : t * (2 * (|K| + 1)) ≤ -X := by
    rw [← le_div_iff₀ (by linarith)]; exact min_le_right _ _
  have h4 := h t h1 h2
  have h5 : t * K ≤ t * |K| := mul_le_mul_of_nonneg_left (le_abs_self K) h1.le
  have h6 : 0 ≤ t * (X + t * K) := by linarith
  have h7 : 0 ≤ X + t * K := nonneg_of_mul_nonneg_right h6 h1
  linarith

/-- The first variation at a minimizer, for probability measures (869-878). -/
theorem first_variation [IsProbabilityMeasure σ] [IsProbabilityMeasure ν]
    (hmin : ∀ ν : Measure ℂ, IsProbabilityMeasure ν → IsCompact ν.support →
      energy Q σ ≤ energy Q ν)
    (hσ : FiniteEnergy Q σ) (hν : FiniteEnergy Q ν)
    (hx : Integrable (fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖) (σ.prod ν)) :
    potConst Q σ + 2 * ∫ x, Real.log ‖x.1 - x.2‖ ∂(σ.prod ν) ≤ ∫ z, (Q z).toReal ∂ν := by
  rw [← sub_nonneg]
  refine le_of_quadratic (K := 2 * ∫ x, Real.log ‖x.1 - x.2‖ ∂(σ.prod ν)
    - ∫ x, Real.log ‖x.1 - x.2‖ ∂(σ.prod σ) - ∫ x, Real.log ‖x.1 - x.2‖ ∂(ν.prod ν))
    fun t h0 h1 ↦ ?_
  obtain ⟨h2, h3⟩ := energy_convex hσ hν hx (sub_nonneg.2 h1.le) h0.le
  have h4 : IsProbabilityMeasure (ENNReal.ofReal (1 - t) • σ + ENNReal.ofReal t • ν) := by
    refine ⟨?_⟩
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.2 h1.le) h0.le,
      sub_add_cancel, ENNReal.ofReal_one]
  have h5 := hmin _ h4 h2.compact
  rw [h3, hσ.energy_eq, EReal.coe_le_coe_iff] at h5
  rw [potConst]
  nlinarith [h5]

/-- The first variation at a minimizer: `∫ (Q - hatQ) dτ ≥ 0` for finite measures `τ` of finite
energy. -/
theorem integral_sub_realHat_nonneg [IsProbabilityMeasure σ]
    (hmin : ∀ ν : Measure ℂ, IsProbabilityMeasure ν → IsCompact ν.support →
      energy Q σ ≤ energy Q ν)
    (hσ : FiniteEnergy Q σ) (hτ : FiniteEnergy Q τ)
    (hx : Integrable (fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖) (σ.prod τ)) :
    Integrable (fun z ↦ (Q z).toReal - realHat Q σ z) τ ∧
      0 ≤ ∫ z, ((Q z).toReal - realHat Q σ z) ∂τ := by
  have := hτ.finite
  have hs := integrable_log_prod_swap hx
  have h1 : Integrable (fun z ↦ ∫ w, Real.log ‖z - w‖ ∂σ) τ := hs.integral_prod_left
  have h2 : Integrable (realHat Q σ) τ := (integrable_const _).add (h1.const_mul 2)
  refine ⟨hτ.intQ.sub h2, ?_⟩
  rcases eq_or_ne τ 0 with rfl | h0
  · simp
  have hu : τ univ ≠ 0 := by simpa using h0
  have hu' : (τ univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hu
  have : IsProbabilityMeasure ((τ univ)⁻¹ • τ) := ⟨by
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hu (measure_ne_top _ _)]⟩
  have hx' : Integrable (fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖) (σ.prod ((τ univ)⁻¹ • τ)) := by
    rw [Measure.prod_smul_right]; exact hx.smul_measure hu'
  have h3 := first_variation hmin hσ (hτ.smul hu') hx'
  have hm : (0 : ℝ) < (τ univ).toReal := ENNReal.toReal_pos hu (measure_ne_top _ _)
  rw [Measure.prod_smul_right, integral_smul_measure, integral_smul_measure, smul_eq_mul,
    smul_eq_mul, ENNReal.toReal_inv, integral_log_prod_swap τ σ, integral_prod _ hs] at h3
  rw [integral_sub hτ.intQ h2]
  have h4 : ∫ z, realHat Q σ z ∂τ =
      potConst Q σ * (τ univ).toReal + 2 * ∫ z, ∫ w, Real.log ‖z - w‖ ∂σ ∂τ := by
    simp only [realHat]
    rw [integral_add (integrable_const _) (h1.const_mul 2), integral_const, integral_const_mul,
      smul_eq_mul, Measure.real, mul_comm (τ univ).toReal]
  rw [h4]
  have h5 := mul_le_mul_of_nonneg_left h3 hm.le
  have h6 : (τ univ).toReal * ((τ univ).toReal)⁻¹ = 1 := mul_inv_cancel₀ hm.ne'
  have h7 : (τ univ).toReal * ((τ univ).toReal⁻¹ * ∫ z, (Q z).toReal ∂τ) =
    ∫ z, (Q z).toReal ∂τ := by rw [← mul_assoc, h6, one_mul]
  have h8 : (τ univ).toReal * (potConst Q σ + 2 * ((τ univ).toReal⁻¹ *
      ∫ z, ∫ w, Real.log ‖z - w‖ ∂σ ∂τ)) =
      potConst Q σ * (τ univ).toReal + 2 * ∫ z, ∫ w, Real.log ‖z - w‖ ∂σ ∂τ := by
    calc _ = potConst Q σ * (τ univ).toReal + 2 * (((τ univ).toReal * (τ univ).toReal⁻¹) *
          ∫ z, ∫ w, Real.log ‖z - w‖ ∂σ ∂τ) := by ring
      _ = _ := by rw [h6, one_mul]
  linarith

end AKMW.Potential

end
