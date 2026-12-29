module

public import AKMW.Lib.Fourier.Spectrum
public import AKMW.Defs.FourierU

/-!
# Square integrability on almost every line in the strip (1299-1303)

`gfun f` is `g(z) = e^{z²/2} f(z)`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate ContDiff

public section

namespace AKMW.Fourier

variable {S : Set ℝ} {lam : ℝ≥0∞} {f : ℂ → ℂ}

/-- 1300-1304, the identity
`∫_I e^{-2x²} ∫_ℝ |g(x + iy)|² dy dx = π ∫_{S_I} |f|² m_λ dA`. -/
theorem lintegral_lines_eq (hS : MeasurableSet S) (lam : ℝ≥0∞) (hf : Continuous f) :
    ∫⁻ x in S, ENNReal.ofReal (Real.exp (-2 * x ^ 2)) * ∫⁻ y : ℝ, ‖gfun f (x + y * I)‖ₑ ^ 2 =
      ENNReal.ofReal Real.pi *
        ∫⁻ z in strip S, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam z) ∂area := by
  have hstrip : MeasurableSet (strip S) := measurable_re hS
  have h1 : ∫⁻ z in strip S, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam z) ∂area =
      ∫⁻ z, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (mLim S ⊤ z) ∂area := by
    rw [← lintegral_indicator hstrip]
    refine lintegral_congr fun z ↦ ?_
    rw [mLim_top]
    by_cases hz : z ∈ strip S
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      by_cases h : lam = ⊤
      · rw [h, mLim_top, indicator_of_mem hz]
      · rw [mLim_of_ne_top S h, dI_of_mem (show z.re ∈ S from hz)]
        simp
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
      simp
  rw [h1, lintegral_eq_lines hS ⊤ hf, ← mul_assoc, ← ENNReal.ofReal_mul Real.pi_pos.le,
    mul_inv_cancel₀ Real.pi_pos.ne', ENNReal.ofReal_one, one_mul, ← lintegral_indicator hS]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, mLim_ofReal_of_mem _ hx, ← Real.exp_add]
    congr 3; ring
  · rw [indicator_of_notMem hx, mLim_ofReal_top_of_notMem hx]
    simp

/-- 1300-1304, the bound by `π` for `f` with norm at most one, as in the source. -/
theorem lintegral_lines_le (hS : MeasurableSet S) (lam : ℝ≥0∞) (hf : Continuous f)
    (hL2 : ∫⁻ z, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam z) ∂area ≤ 1) :
    ∫⁻ x in S, ENNReal.ofReal (Real.exp (-2 * x ^ 2)) * ∫⁻ y : ℝ, ‖gfun f (x + y * I)‖ₑ ^ 2 ≤
      ENNReal.ofReal Real.pi := by
  rw [lintegral_lines_eq hS lam hf]
  exact mul_le_of_le_one_right (zero_le) ((setLIntegral_le_lintegral _ _).trans hL2)

/-- 1305: for almost every `x ∈ I`, `ĝ(x, ·) ∈ L²(ℝ)`. That is, `g(x + i·) ∈ L²(ℝ)`, and its
Fourier transform is represented by a function `β ∈ L²(ℝ)` of the same norm. -/
theorem ae_partial_fourier_memLp (hS : MeasurableSet S) (lam : ℝ≥0∞) (hf : Differentiable ℂ f)
    (hL2 : ∫⁻ z, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam z) ∂area ≤ 1) :
    ∀ᵐ x : ℝ, x ∈ S → MemLp (fun y : ℝ ↦ gfun f (x + y * I)) 2 ∧
      ∃ β : ℝ → ℂ, Measurable β ∧ MemLp β 2 ∧
        ∫⁻ t, ‖β t‖ₑ ^ 2 = ∫⁻ y : ℝ, ‖gfun f (x + y * I)‖ₑ ^ 2 ∧
        ∀ η : ℝ → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η →
          ∫ y : ℝ, gfun f (x + y * I) * fourierU η y = ∫ t : ℝ, β t * η t := by
  have hgc := (differentiable_gfun hf).continuous
  have hj : Measurable fun x : ℝ ↦ ∫⁻ y : ℝ, ‖gfun f (x + y * I)‖ₑ ^ 2 := by
    have : Measurable fun p : ℝ × ℝ ↦ ‖gfun f (p.1 + p.2 * I)‖ₑ ^ 2 :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ gfun f (p.1 + p.2 * I)).measurable.eNorm.pow_const 2
    exact this.lintegral_prod_right'
  have h1 := ae_lt_top (μ := volume.restrict S) (by fun_prop)
    ((lintegral_lines_le hS lam hf.continuous hL2).trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [(ae_restrict_iff' hS).1 h1] with x hx hxS
  have hx1 : ∫⁻ y : ℝ, ‖gfun f (x + y * I)‖ₑ ^ 2 < ⊤ :=
    (ENNReal.mul_lt_top_iff.1 (hx hxS)).elim (·.2) fun h ↦ h.elim
      (fun h0 ↦ absurd (ENNReal.ofReal_eq_zero.1 h0) (not_le.2 (Real.exp_pos _)))
      fun h0 ↦ h0 ▸ ENNReal.zero_lt_top
  have hLx : MemLp (fun y : ℝ ↦ gfun f (x + y * I)) 2 :=
    (memLp_two_iff (by fun_prop : Continuous _).aestronglyMeasurable).2 hx1
  obtain ⟨β, hβm, hβn, hβp, -⟩ := exists_l2_fourier hLx
  refine ⟨hLx, β, hβm, by rwa [memLp_two_iff hβm.aestronglyMeasurable, hβn], hβn,
    fun η hη hc ↦ ?_⟩
  rw [← hβp η hη hc]
  simp only [fourierU, laplaceU, mul_comm I]

end AKMW.Fourier

end
