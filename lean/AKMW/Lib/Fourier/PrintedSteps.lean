module

public import AKMW.Lib.Fourier.Spectrum

/-!
# Two displayed steps in the proof of the spectrum lemma (1272-1279, 1288-1290)

`gfun f` is `g(z) = e^{z²/2} f(z)`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Fourier

variable {S : Set ℝ} {lam : ℝ≥0∞} {b : ℝ → ℂ} {f : ℂ → ℂ} {C A : ℝ}

/-! ### The computation of the norm (1272-1279) -/

/-- 1276-1278, the last equality:
`π⁻¹ ∫_{2I°} |b(t)|² (∫ e^{2tx-x²} m_λ(x) dx) dt = ‖b‖_λ²`, for every `b`. -/
theorem lintegral_freq_mul_lintegral_eq (hS : MeasurableSet S) (lam : ℝ≥0∞) (b : ℝ → ℂ) :
    ENNReal.ofReal Real.pi⁻¹ * ∫⁻ t in freq S, ‖b t‖ₑ ^ 2 *
      ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (2 * t * x - x ^ 2) * mLim S lam x) = bnormSq S lam b := by
  simp only [bnormSq, eJ_eq hS]

/-- 1272-1279, the three equalities in `[0,∞]`, for `f = B b` and `g = e^{z²/2} f`:
`∫ |f|² m_λ dA = π⁻¹ ∫ e^{-x²} m_λ(x) ∫ |g(x+iy)|² dy dx`
`= π⁻¹ ∫_{2I°} |b(t)|² (∫ e^{2tx-x²} m_λ(x) dx) dt = ‖b‖_λ²`.
It is enough that `∫_{2I°} |b|² e^{t²/2} < ∞`; all the terms may be infinite. -/
theorem lintegral_transform_steps_of_gaussSq (hS : MeasurableSet S) (lam : ℝ≥0∞)
    (hb : Measurable b) (h : gaussSq S b < ⊤) :
    ∫⁻ z, ‖transform S b z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam z) ∂area =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-x ^ 2) * mLim S lam x) *
        ∫⁻ y : ℝ, ‖gfun (transform S b) (x + y * I)‖ₑ ^ 2 ∧
    ENNReal.ofReal Real.pi⁻¹ * ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-x ^ 2) * mLim S lam x) *
        ∫⁻ y : ℝ, ‖gfun (transform S b) (x + y * I)‖ₑ ^ 2 =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ t in freq S, ‖b t‖ₑ ^ 2 *
        ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (2 * t * x - x ^ 2) * mLim S lam x) ∧
    ENNReal.ofReal Real.pi⁻¹ * ∫⁻ t in freq S, ‖b t‖ₑ ^ 2 *
        ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (2 * t * x - x ^ 2) * mLim S lam x) =
      bnormSq S lam b := by
  have h1 := lintegral_eq_lines hS lam (differentiable_transform hb h).continuous
  have h2 := lintegral_freq_mul_lintegral_eq hS lam b
  exact ⟨h1, h1.symm.trans ((lintegral_transform hS lam hb h).trans h2.symm), h2⟩

/-- 1272-1279 for `‖b‖_λ < ∞`, as in the source. -/
theorem lintegral_transform_steps (hS : IsStripInterval S) (lam : ℝ≥0∞)
    (hb : Measurable b) (hfin : bnormSq S lam b < ⊤) :
    ∫⁻ z, ‖transform S b z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam z) ∂area =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-x ^ 2) * mLim S lam x) *
        ∫⁻ y : ℝ, ‖gfun (transform S b) (x + y * I)‖ₑ ^ 2 ∧
    ENNReal.ofReal Real.pi⁻¹ * ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-x ^ 2) * mLim S lam x) *
        ∫⁻ y : ℝ, ‖gfun (transform S b) (x + y * I)‖ₑ ^ 2 =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ t in freq S, ‖b t‖ₑ ^ 2 *
        ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (2 * t * x - x ^ 2) * mLim S lam x) ∧
    ENNReal.ofReal Real.pi⁻¹ * ∫⁻ t in freq S, ‖b t‖ₑ ^ 2 *
        ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (2 * t * x - x ^ 2) * mLim S lam x) =
      bnormSq S lam b :=
  lintegral_transform_steps_of_gaussSq hS.measurableSet lam hb (gaussSq_lt_top hS hfin)

/-! ### The bound for `g` (1288-1290) -/

/-- 1288-1290: `|g(x+iy)| ≤ C (2+|x|+|y|)^A e^{x²-d_I(x)²}`, with the constants `C` and `A ≥ 0` of
the growth bound for `f`. -/
theorem norm_gfun_le (S : Set ℝ) (hA : 0 ≤ A)
    (h : ∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A) (x y : ℝ) :
    ‖gfun f (x + y * I)‖ ≤ C * (2 + |x| + |y|) ^ A * Real.exp (x ^ 2 - dI S x ^ 2) := by
  have hC : 0 ≤ C := by
    have h0 : 0 ≤ C * (2 + ‖(0 : ℂ)‖) ^ A := (by positivity : (0 : ℝ) ≤ _).trans (h 0)
    exact nonneg_of_mul_nonneg_left h0 (by positivity)
  have hz : ‖(x + y * I : ℂ)‖ ≤ |x| + |y| := (norm_add_le _ _).trans (by simp)
  have h2 : ‖gfun f (x + y * I)‖ = ‖f (x + y * I)‖ * Real.exp (-PsiLim S (x + y * I) / 2) *
      Real.exp (x ^ 2 - dI S x ^ 2) := by
    rw [gfun, norm_mul, norm_exp_sq_half, mul_assoc, ← Real.exp_add, mul_comm]
    congr 2
    rw [PsiLim, norm_sq_ofReal_add, dI_ofReal_re]
    ring
  rw [h2]
  refine mul_le_mul_of_nonneg_right ((h _).trans ?_) (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by linarith) hA) hC

end AKMW.Fourier

end
