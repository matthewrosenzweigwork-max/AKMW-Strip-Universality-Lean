module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The Gaussian kernel on `ℂ` is strictly positive definite

`∬ e^{-s |z - w|²} d(μ - ν)²` is a Gaussian integral of `|φ_μ - φ_ν|²`, hence nonnegative, and it
is zero only for `μ = ν`. Used for the uniqueness of the equilibrium measure (paper 195-200).
-/

open MeasureTheory Set Complex
open scoped ComplexConjugate InnerProductSpace

public section

namespace AKMW.Potential

variable {μ ν : Measure ℂ}

/-- The Gaussian energy of two measures. -/
@[expose] noncomputable def gaussEnergy (s : ℝ) (μ ν : Measure ℂ) : ℝ :=
  ∫ x, Real.exp (-(s * ‖x.1 - x.2‖ ^ 2)) ∂μ.prod ν

/-- The Gaussian energy through characteristic functions. -/
theorem integral_gauss_charFun [IsFiniteMeasure μ] [IsFiniteMeasure ν] {b : ℝ} (hb : 0 < b) :
    ∫ v : ℂ, cexp (-b * ‖v‖ ^ 2) * (charFun μ v * conj (charFun ν v)) =
      ((Real.pi / b * gaussEnergy (4 * b)⁻¹ μ ν : ℝ) : ℂ) := by
  have hb' : 0 < (b : ℂ).re := by simpa using hb
  let e : ℂ × ℂ → ℂ → ℂ := fun x v ↦ cexp (-b * ‖v‖ ^ 2) *
    (cexp (⟪x.1, v⟫_ℝ * I) * cexp (⟪x.2, -v⟫_ℝ * I))
  have he : ∀ x v, e x v = cexp (-b * ‖v‖ ^ 2 + I * ⟪x.1 - x.2, v⟫_ℝ) := by
    intro x v
    simp only [e]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [inner_neg_right, inner_sub_left]
    push_cast
    ring
  have hpt : ∀ x : ℂ × ℂ, ∫ v, e x v =
      ((Real.pi / b * Real.exp (-((4 * b)⁻¹ * ‖x.1 - x.2‖ ^ 2)) : ℝ) : ℂ) := by
    intro x
    simp only [he]
    rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb' I (x.1 - x.2),
      Complex.finrank_real_complex]
    push_cast
    rw [div_self two_ne_zero, Complex.cpow_one, I_sq]
    congr 2
    field_simp
  have hint : Integrable (Function.uncurry e) ((μ.prod ν).prod volume) := by
    have h1 : Integrable (fun v : ℂ ↦ ‖cexp (-b * ‖v‖ ^ 2)‖) := by
      have h2 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb' 0 (0 : ℂ)
      simp only [zero_mul, add_zero] at h2
      exact h2.norm
    have hc : Continuous (Function.uncurry e) := by
      simp only [Function.uncurry_def, e]
      fun_prop
    refine (h1.comp_snd (μ.prod ν)).mono' hc.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    simp only [Function.uncurry_def, e, norm_mul]
    rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
  calc ∫ v : ℂ, cexp (-b * ‖v‖ ^ 2) * (charFun μ v * conj (charFun ν v))
      = ∫ v : ℂ, ∫ x, e x v ∂μ.prod ν := by
        refine integral_congr_ae (.of_forall fun v ↦ ?_)
        simp only [e]
        rw [integral_const_mul, integral_prod_mul (fun x : ℂ ↦ cexp (⟪x, v⟫_ℝ * I))
          (fun y : ℂ ↦ cexp (⟪y, -v⟫_ℝ * I)), ← charFun_apply, ← charFun_apply, charFun_neg]
    _ = ∫ x, (∫ v, e x v) ∂μ.prod ν := (integral_integral_swap hint).symm
    _ = _ := by
        simp only [hpt]
        rw [integral_complex_ofReal, integral_const_mul]
        rfl

/-- The Gaussian weight times a bounded continuous function is integrable. -/
theorem integrable_gauss_mul {b : ℝ} (hb : 0 < b) {F : ℂ → ℂ} (hF : Continuous F) {C : ℝ}
    (hC : ∀ v, ‖F v‖ ≤ C) : Integrable fun v : ℂ ↦ cexp (-b * ‖v‖ ^ 2) * F v := by
  have h2 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := b) (by simpa using hb) 0
    (0 : ℂ)
  simp only [zero_mul, add_zero] at h2
  exact h2.mul_bdd (c := C) hF.aestronglyMeasurable (.of_forall hC)

/-- `∫ e^{-b|v|²} |φ_μ - φ_ν|² dv = (π/b) ∬ e^{-|z-w|²/4b} d(μ - ν)²`. -/
theorem integral_gauss_norm_sub_sq [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {b : ℝ}
    (hb : 0 < b) :
    Integrable (fun v : ℂ ↦ Real.exp (-b * ‖v‖ ^ 2) * ‖charFun μ v - charFun ν v‖ ^ 2) ∧
    ∫ v : ℂ, Real.exp (-b * ‖v‖ ^ 2) * ‖charFun μ v - charFun ν v‖ ^ 2 =
      Real.pi / b * (gaussEnergy (4 * b)⁻¹ μ μ + gaussEnergy (4 * b)⁻¹ ν ν -
        2 * gaussEnergy (4 * b)⁻¹ μ ν) := by
  have hcont : ∀ (α β : Measure ℂ) [IsProbabilityMeasure α] [IsProbabilityMeasure β],
      Integrable fun v : ℂ ↦ cexp (-b * ‖v‖ ^ 2) * (charFun α v * conj (charFun β v)) := by
    intro α β _ _
    refine integrable_gauss_mul hb (C := 1)
      (continuous_charFun.mul (continuous_conj.comp continuous_charFun)) fun v ↦ ?_
    rw [norm_mul, RCLike.norm_conj]
    have h3 := norm_charFun_le_one (μ := α) v
    have h4 := norm_charFun_le_one (μ := β) v
    nlinarith [norm_nonneg (charFun α v), norm_nonneg (charFun β v)]
  have h1 : ∀ v : ℂ, ((Real.exp (-b * ‖v‖ ^ 2) * ‖charFun μ v - charFun ν v‖ ^ 2 : ℝ) : ℂ) =
      cexp (-b * ‖v‖ ^ 2) * (charFun μ v * conj (charFun μ v)) +
        cexp (-b * ‖v‖ ^ 2) * (charFun ν v * conj (charFun ν v)) -
        (cexp (-b * ‖v‖ ^ 2) * (charFun μ v * conj (charFun ν v)) +
          cexp (-b * ‖v‖ ^ 2) * (charFun ν v * conj (charFun μ v))) := by
    intro v
    have h3 : ((‖charFun μ v - charFun ν v‖ : ℂ)) ^ 2 =
        (charFun μ v - charFun ν v) * (conj (charFun μ v) - conj (charFun ν v)) := by
      rw [← Complex.mul_conj', map_sub]
    push_cast
    rw [h3]
    ring
  have hi := ((hcont μ μ).add (hcont ν ν)).sub ((hcont μ ν).add (hcont ν μ))
  have h2 : Integrable fun v : ℂ ↦
      ((Real.exp (-b * ‖v‖ ^ 2) * ‖charFun μ v - charFun ν v‖ ^ 2 : ℝ) : ℂ) :=
    hi.congr (.of_forall fun v ↦ (h1 v).symm)
  refine ⟨h2.re, ?_⟩
  have hsymm : gaussEnergy (4 * b)⁻¹ ν μ = gaussEnergy (4 * b)⁻¹ μ ν := by
    rw [gaussEnergy, gaussEnergy, ← integral_prod_swap]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [Prod.fst_swap, Prod.snd_swap, norm_sub_rev]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [h1]
  have h4 := integral_sub ((hcont μ μ).add (hcont ν ν)) ((hcont μ ν).add (hcont ν μ))
  simp only [Pi.add_apply] at h4
  rw [h4, integral_add (hcont μ μ) (hcont ν ν), integral_add (hcont μ ν) (hcont ν μ),
    integral_gauss_charFun hb, integral_gauss_charFun hb, integral_gauss_charFun hb,
    integral_gauss_charFun hb, hsymm]
  push_cast
  ring

/-- The Gaussian energy of a difference of probability measures is nonnegative. -/
theorem gaussEnergy_nonneg [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : ℝ} (hs : 0 < s) :
    0 ≤ gaussEnergy s μ μ + gaussEnergy s ν ν - 2 * gaussEnergy s μ ν := by
  have hb : 0 < (4 * s)⁻¹ := by positivity
  have h1 := (integral_gauss_norm_sub_sq (μ := μ) (ν := ν) hb).2
  have h2 : (4 * (4 * s)⁻¹)⁻¹ = s := by field_simp
  rw [h2] at h1
  have h3 : 0 ≤ ∫ v : ℂ, Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2) * ‖charFun μ v - charFun ν v‖ ^ 2 :=
    integral_nonneg fun v ↦ by positivity
  rw [h1] at h3
  exact nonneg_of_mul_nonneg_right h3 (by positivity)

/-- The Gaussian energy of a difference vanishes only for equal measures. -/
theorem eq_of_gaussEnergy_eq_zero [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : ℝ}
    (hs : 0 < s) (h : gaussEnergy s μ μ + gaussEnergy s ν ν - 2 * gaussEnergy s μ ν = 0) :
    μ = ν := by
  have hb : 0 < (4 * s)⁻¹ := by positivity
  obtain ⟨hi, h1⟩ := integral_gauss_norm_sub_sq (μ := μ) (ν := ν) hb
  have h2 : (4 * (4 * s)⁻¹)⁻¹ = s := by field_simp
  rw [h2, h, mul_zero, integral_eq_zero_iff_of_nonneg (fun v ↦ by positivity) hi] at h1
  have h3 : charFun μ =ᵐ[volume] charFun ν := by
    filter_upwards [h1] with v hv
    have h4 : ‖charFun μ v - charFun ν v‖ ^ 2 = 0 :=
      (mul_eq_zero.1 hv).resolve_left (Real.exp_pos _).ne'
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4))
  exact Measure.ext_of_charFun ((Continuous.ae_eq_iff_eq volume continuous_charFun
    continuous_charFun).1 h3)

end AKMW.Potential

end
