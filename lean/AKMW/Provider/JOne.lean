module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Probability.Determinantal.PointProcess
public import TauCeti.MeasureTheory.Measure.PointMeasure.Topology
public import TauCeti.MeasureTheory.Measure.PointMeasure.Tuple
public import TauCeti.MeasureTheory.Measure.PointMeasure.Restrict
public import TauCeti.MeasureTheory.Measure.PointMeasure.Translate
public import TauCeti.Topology.JordanCurve.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import AKMW.Defs.Freq
public import AKMW.Defs.Gam
public import AKMW.Defs.IsStripInterval
public import AKMW.Defs.J
public import AKMW.Lib.Fourier.JFormula

/-!
# Proof of `AKMW.J_one`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib/Fourier`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- N20 (543-551). -/
theorem J_one {S : Set ℝ} (hS : IsStripInterval S) :
    (∀ t, J S 1 t = Real.sqrt (Real.pi / 2) * Real.exp (t ^ 2 / 2)) ∧
    (∀ t, ((J S ⊤ t / J S 1 t : ℝ) : ℂ) = ∫ u : ℝ in (fun u : ℝ ↦ 2 * u) '' S, gam (t - u)) ∧
    ∃ ε > 0, ∀ t ∈ freq S, ε ≤ J S ⊤ t / J S 1 t :=
  ⟨Fourier.J_one S, fun t ↦ by
    have h1 (u : ℝ) : gam (t - u) = (Fourier.rgam (t - u) : ℂ) := by
      rw [← Fourier.gam_ofReal, ofReal_sub]
    simp only [h1]
    rw [Fourier.J_top_eq hS.measurableSet, mul_div_cancel_left₀ _ (Fourier.J_one_pos S t).ne',
      integral_complex_ofReal], by
    obtain ⟨c, hc, h⟩ := Fourier.exists_le_J hS
    have hpi : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.2 (by positivity)
    refine ⟨c / Real.sqrt (Real.pi / 2), by positivity, fun t ht ↦ ?_⟩
    rw [Fourier.J_one, ← mul_div_mul_right c _ (Real.exp_pos (t ^ 2 / 2)).ne']
    exact div_le_div_of_nonneg_right (h ⊤ t ht) (by positivity)⟩

end AKMW.Provider

end
