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
public import AKMW.Defs.IsStripInterval
public import AKMW.Defs.Kker
public import AKMW.Lib.Fourier.TailZero

/-!
# Proof of `AKMW.tail_zero`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib/Fourier`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- C2b, `λ = 0`, both endpoints (802, 805). -/
theorem tail_zero {S : Set ℝ} (hS : IsStripInterval S) :
    (BddAbove S → Tendsto (fun r : ℝ ↦
      4 * r ^ 2 * (Kker S 0 (sSup S + r : ℝ) (sSup S + r : ℝ)).re) atTop (𝓝 1)) ∧
    (BddBelow S → Tendsto (fun r : ℝ ↦
      4 * r ^ 2 * (Kker S 0 (sInf S - r : ℝ) (sInf S - r : ℝ)).re) atTop (𝓝 1)) :=
  ⟨fun hb ↦ Fourier.tail_right_zero hS (isLUB_csSup (hS.interior.mono interior_subset) hb),
    fun hb ↦ Fourier.tail_left_zero hS (isGLB_csInf (hS.interior.mono interior_subset) hb)⟩

end AKMW.Provider

end
