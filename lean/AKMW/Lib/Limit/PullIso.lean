module

public import AKMW.Lib.Limit.Chart
public import AKMW.Defs.HatQ
public import AKMW.Defs.MN
public import AKMW.Defs.PsiN
public import AKMW.Defs.Pull

/-!
# The change of variables `P ↦ f_N` is isometric (1076-1087)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ}

theorem norm_pull (N : ℕ) (a : ℂ) {s : ℝ} (hs : 0 < s) (θ : ℝ) (P : Polynomial ℂ) (z : ℂ) :
    ‖pull Q N a s θ P z‖ = s * ‖P.eval (chart a s θ z)‖ * Real.exp (-(HN Q N a s θ z).re) := by
  rw [pull, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hs.le,
    neg_re]

theorem pull_weight (w : ℂ → ℝ≥0∞) (N : ℕ) (a : ℂ) {s : ℝ} (hs : 0 < s) (θ : ℝ)
    (P : Polynomial ℂ) (z : ℂ) :
    ‖pull Q N a s θ P z‖ₑ ^ 2 * MN Q w N a s θ z =
      ENNReal.ofReal (s ^ 2) * (‖P.eval (chart a s θ z)‖ₑ ^ 2 * w (chart a s θ z)) := by
  have h : ‖pull Q N a s θ P z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * (HN Q N a s θ z).re)) =
      ENNReal.ofReal (s ^ 2) * ‖P.eval (chart a s θ z)‖ₑ ^ 2 := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), norm_pull N a hs, mul_pow, mul_pow, ← Real.exp_nat_mul,
      mul_assoc, ← Real.exp_add]
    congr 1
    have : ((2 : ℕ) : ℝ) * -(HN Q N a s θ z).re + 2 * (HN Q N a s θ z).re = 0 := by push_cast; ring
    rw [this, Real.exp_zero, mul_one]
  rw [MN, ← mul_assoc, h, mul_assoc]

theorem pull_isometry (w : ℂ → ℝ≥0∞) (N : ℕ) (a : ℂ) {s : ℝ} (hs : 0 < s) (θ : ℝ)
    (P : Polynomial ℂ) :
    ∫⁻ z, ‖pull Q N a s θ P z‖ₑ ^ 2 * MN Q w N a s θ z ∂area =
      ∫⁻ Z, ‖P.eval Z‖ₑ ^ 2 * w Z ∂area ∧
    ∀ z, ‖pull Q N a s θ P z‖ * Real.exp (-PsiN Q σ N a s θ z / 2) =
      s * ‖P.eval (chart a s θ z)‖ * Real.exp (-(N * (hatQ Q σ (chart a s θ z)).toReal) / 2) := by
  constructor
  · simp_rw [pull_weight w N a hs θ P]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_chart a hs.ne' θ fun Z ↦ ‖P.eval Z‖ₑ ^ 2 * w Z]
  · intro z
    rw [norm_pull N a hs, mul_assoc, ← Real.exp_add, PsiN]
    congr 2; ring

end AKMW.Limit

end
