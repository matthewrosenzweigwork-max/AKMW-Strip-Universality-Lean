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
public import AKMW.Provider.TailZero

/-!
# `AKMW.tail_zero`

Source: `paper/tex/AKMW_Final.tex`, lines 802, 805.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- C2b, `λ = 0`, both endpoints (802, 805). -/
theorem tail_zero {S : Set ℝ} (hS : IsStripInterval S) :
    (BddAbove S → Tendsto (fun r : ℝ ↦
      4 * r ^ 2 * (Kker S 0 (sSup S + r : ℝ) (sSup S + r : ℝ)).re) atTop (𝓝 1)) ∧
    (BddBelow S → Tendsto (fun r : ℝ ↦
      4 * r ^ 2 * (Kker S 0 (sInf S - r : ℝ) (sInf S - r : ℝ)).re) atTop (𝓝 1)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.tail_zero hS
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
