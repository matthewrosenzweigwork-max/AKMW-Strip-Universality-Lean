module

public import AKMW.Lib.Fourier.TestLaplace
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# The partial Fourier transform of `g(z) = e^{z²/2} f(z)` (1287-1299)

The identity `ĝ(x, t) = e^{tx} b(t)`, `b = ĝ(0, ·)`, tested against `C_c^∞` functions. It is a contour
shift for `z ↦ g(z) H(z - x)`, with `H` the Laplace transform of the test function.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate ContDiff

public section

namespace AKMW.Fourier

variable {S : Set ℝ} {f : ℂ → ℂ} {C A : ℝ} {η : ℝ → ℂ}

/-- `g(z) = e^{z²/2} f(z)`. -/
@[expose] noncomputable def gfun (f : ℂ → ℂ) (z : ℂ) : ℂ := exp (z ^ 2 / 2) * f z

theorem differentiable_gfun (hf : Differentiable ℂ f) : Differentiable ℂ (gfun f) := by
  unfold gfun
  fun_prop

theorem norm_exp_sq_half (x y : ℝ) :
    ‖exp ((x + y * I : ℂ) ^ 2 / 2)‖ = Real.exp ((x ^ 2 - y ^ 2) / 2) := by
  rw [norm_exp]
  congr 1
  have : (x + y * I : ℂ) ^ 2 / 2 = (((x ^ 2 - y ^ 2) / 2 : ℝ) : ℂ) + (x * y : ℝ) * I := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [this, dI_ofReal_re]

/-- The bound (1290), with a natural exponent and separated variables. -/
theorem exists_norm_gfun_le (S : Set ℝ)
    (h : ∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A) :
    ∃ (K : ℝ) (n : ℕ), 0 ≤ K ∧ ∀ x y : ℝ, ‖gfun f (x + y * I)‖ ≤
      K * ((2 + |x|) ^ n * Real.exp (x ^ 2 - dI S x ^ 2)) * (1 + |y|) ^ n := by
  obtain ⟨n, hn⟩ := exists_nat_ge A
  refine ⟨|C|, n, abs_nonneg _, fun x y ↦ ?_⟩
  set z : ℂ := x + y * I with hz
  have hz1 : (1 : ℝ) ≤ 2 + ‖z‖ := by linarith [norm_nonneg z]
  have hzn : 2 + ‖z‖ ≤ (2 + |x|) * (1 + |y|) := by
    have : ‖z‖ ≤ |x| + |y| := by
      refine (norm_add_le _ _).trans (by simp)
    nlinarith [abs_nonneg x, abs_nonneg y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  have h1 : ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ |C| * ((2 + |x|) ^ n * (1 + |y|) ^ n) := by
    refine (h z).trans ?_
    calc C * (2 + ‖z‖) ^ A ≤ |C| * (2 + ‖z‖) ^ (n : ℝ) :=
          mul_le_mul (le_abs_self C) (Real.rpow_le_rpow_of_exponent_le hz1 hn) (by positivity)
            (abs_nonneg _)
      _ ≤ _ := by
          rw [Real.rpow_natCast, ← mul_pow]
          gcongr
  have h2 : ‖gfun f z‖ = ‖f z‖ * Real.exp (-PsiLim S z / 2) * Real.exp (x ^ 2 - dI S x ^ 2) := by
    rw [gfun, norm_mul, hz, norm_exp_sq_half, mul_assoc, ← Real.exp_add, mul_comm]
    congr 2
    rw [PsiLim, norm_sq_ofReal_add, dI_ofReal_re]
    ring
  rw [h2]
  calc _ ≤ |C| * ((2 + |x|) ^ n * (1 + |y|) ^ n) * Real.exp (x ^ 2 - dI S x ^ 2) := by gcongr
    _ = _ := by ring

theorem exists_xfactor_le (S : Set ℝ) (n : ℕ) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |x| ≤ R → (2 + |x|) ^ n * Real.exp (x ^ 2 - dI S x ^ 2) ≤ B := by
  refine ⟨(2 + |R|) ^ n * Real.exp (R ^ 2), by positivity, fun x hx ↦ ?_⟩
  have hR : |x| ≤ |R| := hx.trans (le_abs_self R)
  have h2 : x ^ 2 ≤ R ^ 2 := sq_le_sq.2 hR
  gcongr
  linarith [sq_nonneg (dI S x)]

/-- `(1 + |y|)² |g(x+iy) H(x - x₁ + iy)|` is bounded, uniformly for `x` in bounded sets. -/
theorem exists_product_bound (S : Set ℝ)
    (h : ∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (x₁ R : ℝ) :
    ∃ B : ℝ, ∀ x : ℝ, |x| ≤ R → ∀ y : ℝ,
      (1 + |y|) ^ 2 * ‖gfun f (x + y * I) * laplaceU η (x + y * I - x₁)‖ ≤ B := by
  obtain ⟨K, n, hK, hg⟩ := exists_norm_gfun_le S h
  obtain ⟨B, hB, hx⟩ := exists_xfactor_le S n R
  obtain ⟨D, hD, hH⟩ := exists_norm_laplaceU_le (n + 2) hη hc
  obtain ⟨T, hT⟩ := hc.isCompact.isBounded.exists_norm_le
  refine ⟨K * B * (D * Real.exp ((R + |x₁|) * |T|)), fun x hxR y ↦ ?_⟩
  have hR : 0 ≤ R := (abs_nonneg x).trans hxR
  have h1 := hH (x + y * I - x₁) ((R + |x₁|) * |T|) fun t ht ↦ by
    have e1 : (x + y * I - x₁ : ℂ).re = x - x₁ := by simp
    rw [e1]
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    have e2 : |x - x₁| ≤ R + |x₁| := (abs_sub _ _).trans (by gcongr)
    have e3 : |t| ≤ |T| := (hT t ht).trans (le_abs_self T)
    gcongr
  have e1 : (x + y * I - x₁ : ℂ).im = y := by simp
  rw [e1] at h1
  rw [norm_mul]
  calc (1 + |y|) ^ 2 * (‖gfun f (x + y * I)‖ * ‖laplaceU η (x + y * I - x₁)‖)
      ≤ (1 + |y|) ^ 2 * ((K * ((2 + |x|) ^ n * Real.exp (x ^ 2 - dI S x ^ 2)) * (1 + |y|) ^ n) *
          ‖laplaceU η (x + y * I - x₁)‖) := by gcongr; exact hg x y
    _ = K * ((2 + |x|) ^ n * Real.exp (x ^ 2 - dI S x ^ 2)) *
          ((1 + |y|) ^ (n + 2) * ‖laplaceU η (x + y * I - x₁)‖) := by ring
    _ ≤ _ := by
        gcongr
        exact hx x hxR

theorem integrable_gfun_mul_laplaceU (S : Set ℝ) (hf : Differentiable ℂ f)
    (h : ∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (x x₁ : ℝ) :
    Integrable fun y : ℝ ↦ gfun f (x + y * I) * laplaceU η (x + y * I - x₁) := by
  obtain ⟨B, hB⟩ := exists_product_bound S h hη hc x₁ |x|
  have hd : Differentiable ℂ fun z ↦ gfun f z * laplaceU η (z - x₁) :=
    (differentiable_gfun hf).mul
      ((differentiable_laplaceU hη.continuous hc).comp (differentiable_id.sub_const _))
  exact integrable_vertical hd (hB x le_rfl)

/-- The identity (1296) tested against `η`, between any two vertical lines. -/
theorem partial_fourier_shift (S : Set ℝ) (hf : Differentiable ℂ f)
    (h : ∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (x x₀ : ℝ) :
    ∫ y : ℝ, gfun f (x + y * I) * laplaceU η (y * I) =
      ∫ y : ℝ, gfun f (x₀ + y * I) * laplaceU η (y * I - (x - x₀ : ℝ)) := by
  obtain ⟨B, hB⟩ := exists_product_bound S h hη hc x (max |x| |x₀|)
  have hd : Differentiable ℂ fun z ↦ gfun f z * laplaceU η (z - x) :=
    (differentiable_gfun hf).mul
      ((differentiable_laplaceU hη.continuous hc).comp (differentiable_id.sub_const _))
  have := integral_vertical_eq hd (B := B) (a := x) (b := x₀) fun x' hx' y ↦ by
    refine hB x' ?_ y
    rw [abs_le]
    rcases mem_uIcc.1 hx' with hh | hh <;> constructor <;>
      linarith [le_max_left |x| |x₀|, le_max_right |x| |x₀|, le_abs_self x, le_abs_self x₀,
        neg_abs_le x, neg_abs_le x₀]
  refine Eq.trans ?_ (this.trans ?_) <;> refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  · simp only [add_sub_cancel_left]
  · simp only
    congr 2
    push_cast; ring

/-- `x ↦ g(x + i·)`, tested against a Schwartz function, is continuous (1291-1292). -/
theorem continuous_gfun_schwartz (S : Set ℝ) (hf : Differentiable ℂ f)
    (h : ∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A) (φ : SchwartzMap ℝ ℂ) :
    (∀ x : ℝ, Integrable fun y : ℝ ↦ gfun f (x + y * I) * φ y) ∧
      Continuous fun x : ℝ ↦ ∫ y : ℝ, gfun f (x + y * I) * φ y := by
  obtain ⟨K, n, hK, hg⟩ := exists_norm_gfun_le S h
  have hgc := (differentiable_gfun hf).continuous
  have hφc := φ.continuous
  have hint : Integrable fun y : ℝ ↦ (1 + |y|) ^ n * ‖φ y‖ := by
    refine (((φ.integrable_pow_mul volume 0).add (φ.integrable_pow_mul volume n)).const_mul
      (2 ^ n)).mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [Pi.add_apply, Real.norm_eq_abs, pow_zero]
    rw [← add_mul, ← mul_assoc]
    gcongr
    calc (1 + |y|) ^ n ≤ 2 ^ (n - 1) * (1 ^ n + |y| ^ n) :=
          add_pow_le zero_le_one (abs_nonneg y) n
      _ ≤ 2 ^ n * (1 + |y| ^ n) := by
          rw [one_pow]
          gcongr
          · exact one_le_two
          · exact Nat.sub_le _ _
  have hbd (R : ℝ) : ∃ B : ℝ, ∀ x : ℝ, |x| ≤ R → ∀ y : ℝ,
      ‖gfun f (x + y * I) * φ y‖ ≤ B * ((1 + |y|) ^ n * ‖φ y‖) := by
    obtain ⟨B, hB, hx⟩ := exists_xfactor_le S n R
    refine ⟨K * B, fun x hxR y ↦ ?_⟩
    rw [norm_mul, ← mul_assoc]
    gcongr
    refine (hg x y).trans ?_
    gcongr
    exact hx x hxR
  refine ⟨fun x ↦ ?_, continuous_iff_continuousAt.2 fun x₀ ↦ ?_⟩
  · obtain ⟨B, hB⟩ := hbd |x|
    exact (hint.const_mul B).mono' (by fun_prop) (ae_of_all _ (hB x le_rfl))
  · obtain ⟨B, hB⟩ := hbd (|x₀| + 1)
    refine continuousAt_of_dominated (bound := fun y ↦ B * ((1 + |y|) ^ n * ‖φ y‖))
      (Eventually.of_forall fun x ↦ by fun_prop) ?_ (hint.const_mul B)
      (ae_of_all _ fun y ↦ by fun_prop)
    filter_upwards [ball_mem_nhds x₀ one_pos] with x hx
    refine ae_of_all _ (hB x ?_)
    rw [mem_ball, Real.dist_eq] at hx
    linarith [abs_sub_abs_le_abs_sub x x₀]

end AKMW.Fourier

end
