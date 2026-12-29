module

public import AKMW.Lib.Fourier.Core
public import TauCeti.Analysis.Contour.VerticalLineShift
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Laplace transforms of test functions, and the contour shift

`laplaceU η z = (2π)^{-1/2} ∫ e^{-zt} η(t) dt` for `η ∈ C_c^∞(ℝ)`: on the imaginary axis it is the unitary
Fourier transform. It is entire and decays faster than any power on vertical lines.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate ContDiff

public section

namespace AKMW.Fourier

variable {η : ℝ → ℂ}

/-- `(2π)^{-1/2} ∫ e^{-zt} η(t) dt`. -/
@[expose] noncomputable def laplaceU (η : ℝ → ℂ) (z : ℂ) : ℂ :=
  (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ t : ℝ, exp (-(z * t)) * η t

theorem integrable_exp_mul_test (hη : Continuous η) (hc : HasCompactSupport η) (z : ℂ) :
    Integrable fun t : ℝ ↦ exp (-(z * t)) * η t :=
  (by fun_prop : Continuous fun t : ℝ ↦ exp (-(z * t)) * η t).integrable_of_hasCompactSupport
    hc.mul_left

theorem laplaceU_exp_mul (η : ℝ → ℂ) (x : ℂ) (z : ℂ) :
    laplaceU (fun t ↦ exp (x * t) * η t) z = laplaceU η (z - x) := by
  simp only [laplaceU, ← mul_assoc, ← exp_add]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only
  rw [show -(z * t) + x * t = -((z - x) * t) by ring]

theorem differentiable_laplaceU (hη : Continuous η) (hc : HasCompactSupport η) :
    Differentiable ℂ (laplaceU η) := by
  have hE : freq (univ : Set ℝ) = univ := by
    ext t; simp [mem_freq]
  have hU : IsStripInterval (univ : Set ℝ) := ⟨isClosed_univ, ordConnected_univ, by simp⟩
  have h := differentiable_integral_exp_mul hη.measurable (gaussSq_lt_top hU
    (bnormSq_lt_top_of_compactSupport (S := univ) MeasurableSet.univ 1 hη hc (by simp [hE])))
  rw [hE, Measure.restrict_univ] at h
  have : laplaceU η = fun z ↦ (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
      (fun z ↦ ∫ t : ℝ, exp (t * z) * η t) (-z) := by
    funext z
    simp only [laplaceU]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only
    rw [show -(z * t) = t * -z by ring]
  rw [this]
  exact (h.comp differentiable_neg).const_mul _

theorem mul_laplaceU (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (z : ℂ) :
    z * laplaceU η z = laplaceU (deriv η) z := by
  have hd : Differentiable ℝ η := hη.differentiable (by simp)
  have hcd : Continuous (deriv η) := hη.continuous_deriv (by simp)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun t : ℝ ↦ exp (-(z * t))) (v := η) (u' := fun t : ℝ ↦ exp (-(z * t)) * (-z))
    (v' := deriv η)
    (fun t _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -(z * t)) (-z) t := by
        simpa using ((ofRealCLM.hasDerivAt (x := t)).const_mul z).fun_neg
      exact h1.cexp)
    (fun t _ ↦ (hd t).hasDerivAt)
    (integrable_exp_mul_test hcd hc.deriv z)
    (by
      refine ((integrable_exp_mul_test hη.continuous hc z).const_mul (-z)).congr
        (ae_of_all _ fun t ↦ ?_)
      simp only [Pi.mul_apply]; ring)
    (integrable_exp_mul_test hη.continuous hc z)
  rw [laplaceU, laplaceU, h, mul_left_comm, ← integral_neg, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only; ring

theorem pow_mul_laplaceU (m : ℕ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (z : ℂ) :
    z ^ m * laplaceU η z = laplaceU (deriv^[m] η) z := by
  induction m generalizing η with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_assoc, mul_laplaceU hη hc, Function.iterate_succ_apply]
    exact ih (contDiff_infty_iff_deriv.1 hη).2 hc.deriv

theorem iterate_deriv_props (m : ℕ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    ContDiff ℝ ∞ (deriv^[m] η) ∧ HasCompactSupport (deriv^[m] η) ∧
      tsupport (deriv^[m] η) ⊆ tsupport η := by
  induction m generalizing η with
  | zero => exact ⟨hη, hc, subset_rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2, h3⟩ := ih (contDiff_infty_iff_deriv.1 hη).2 hc.deriv
    exact ⟨h1, h2, h3.trans (closure_minimal (support_deriv_subset) (isClosed_tsupport _))⟩

theorem norm_laplaceU_le (hη : Continuous η) (hc : HasCompactSupport η) {z : ℂ} {E : ℝ}
    (hE : ∀ t ∈ tsupport η, -(z.re * t) ≤ E) :
    ‖laplaceU η z‖ ≤ Real.exp E * ∫ t, ‖η t‖ := by
  have h1 : ‖(Real.sqrt (2 * Real.pi) : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine inv_le_one_of_one_le₀ ?_
    rw [Real.one_le_sqrt]
    linarith [Real.two_le_pi]
  have h2 : ‖∫ t : ℝ, exp (-(z * t)) * η t‖ ≤ ∫ t, Real.exp E * ‖η t‖ := by
    refine norm_integral_le_of_norm_le
      ((hη.integrable_of_hasCompactSupport hc).norm.const_mul _) (ae_of_all _ fun t ↦ ?_)
    rw [norm_mul, norm_exp]
    by_cases ht : t ∈ tsupport η
    · gcongr
      simpa using hE t ht
    · simp [image_eq_zero_of_notMem_tsupport ht]
  rw [laplaceU, norm_mul, ← integral_const_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2

/-- Decay of every order on vertical lines, with the exponential rate read off the support. -/
theorem exists_norm_laplaceU_le (m : ℕ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ℂ) (E : ℝ), (∀ t ∈ tsupport η, -(z.re * t) ≤ E) →
      (1 + |z.im|) ^ m * ‖laplaceU η z‖ ≤ C * Real.exp E := by
  obtain ⟨h1, h2, h3⟩ := iterate_deriv_props m hη hc
  refine ⟨2 ^ m * ((∫ t, ‖η t‖) + ∫ t, ‖deriv^[m] η t‖), by positivity, fun z E hE ↦ ?_⟩
  have e1 := norm_laplaceU_le hη.continuous hc hE
  have e2 := norm_laplaceU_le h1.continuous h2 fun t ht ↦ hE t (h3 ht)
  rw [← pow_mul_laplaceU m hη hc, norm_mul, norm_pow] at e2
  have e3 : (1 + |z.im|) ^ m ≤ 2 ^ m * (1 + ‖z‖ ^ m) := by
    have := add_pow_le (zero_le_one (α := ℝ)) (abs_nonneg z.im) m
    have h4 : |z.im| ^ m ≤ ‖z‖ ^ m := pow_le_pow_left₀ (abs_nonneg _) (abs_im_le_norm z) m
    have h5 : (2 : ℝ) ^ (m - 1) ≤ 2 ^ m := pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)
    calc (1 + |z.im|) ^ m ≤ 2 ^ (m - 1) * (1 ^ m + |z.im| ^ m) := this
      _ ≤ 2 ^ m * (1 + ‖z‖ ^ m) := by
        rw [one_pow]; gcongr
  calc _ ≤ 2 ^ m * (1 + ‖z‖ ^ m) * ‖laplaceU η z‖ := by gcongr
    _ = 2 ^ m * (‖laplaceU η z‖ + ‖z‖ ^ m * ‖laplaceU η z‖) := by ring
    _ ≤ 2 ^ m * (Real.exp E * (∫ t, ‖η t‖) + Real.exp E * ∫ t, ‖deriv^[m] η t‖) := by gcongr
    _ = _ := by ring

/-! ### Contour shift -/

theorem integrable_one_add_abs : Integrable fun y : ℝ ↦ ((1 + |y|) ^ 2)⁻¹ := by
  have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
  refine this.congr (ae_of_all _ fun y ↦ ?_)
  simp only [Real.norm_eq_abs]
  rw [Real.rpow_neg (by positivity)]
  norm_num

theorem integrable_vertical {Φ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ) {B x : ℝ}
    (h : ∀ y : ℝ, (1 + |y|) ^ 2 * ‖Φ (x + y * I)‖ ≤ B) :
    Integrable fun y : ℝ ↦ Φ (x + y * I) := by
  refine (integrable_one_add_abs.const_mul B).mono'
    (hΦ.continuous.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact h y

/-- Integrals of an entire function over vertical lines agree under uniform quadratic decay. -/
theorem integral_vertical_eq {Φ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ) {B a b : ℝ}
    (h : ∀ x ∈ uIcc a b, ∀ y : ℝ, (1 + |y|) ^ 2 * ‖Φ (x + y * I)‖ ≤ B) :
    ∫ y : ℝ, Φ (a + y * I) = ∫ y : ℝ, Φ (b + y * I) := by
  wlog hab : a ≤ b generalizing a b
  · exact (this (by rwa [uIcc_comm]) (le_of_not_ge hab)).symm
  have hB : 0 ≤ B := (by positivity : (0 : ℝ) ≤ _).trans (h a left_mem_uIcc 0)
  refine (TauCeti.Contour.integral_vertical_eq_of_differentiableOn hab
    hΦ.continuous.continuousOn hΦ.differentiableOn
    (integrable_vertical hΦ (h b right_mem_uIcc)) (integrable_vertical hΦ (h a left_mem_uIcc))
    ?_).symm
  have hlim : Tendsto (fun T : ℝ ↦ B * (1 + |T|)⁻¹ * |b - a|) (cocompact ℝ) (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ 1 + |T|) (cocompact ℝ) atTop :=
      tendsto_atTop_add_const_left _ _ ((tendsto_norm_cocompact_atTop (E := ℝ)).congr
        fun x ↦ Real.norm_eq_abs x)
    simpa using ((tendsto_inv_atTop_zero.comp h1).const_mul B).mul_const |b - a|
  refine squeeze_zero_norm (fun T ↦ ?_) hlim
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
  have h1 := h x (uIoc_subset_uIcc hx) T
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h2 : (1 : ℝ) ≤ 1 + |T| := by linarith [abs_nonneg T]
  calc _ = (1 + |T|) * ‖Φ (x + T * I)‖ := mul_comm _ _
    _ ≤ (1 + |T|) ^ 2 * ‖Φ (x + T * I)‖ := by
      gcongr
      exact le_self_pow₀ h2 two_ne_zero
    _ ≤ B := h1

end AKMW.Fourier

end
