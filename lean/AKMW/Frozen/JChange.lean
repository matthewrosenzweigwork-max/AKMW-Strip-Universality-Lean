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
public import AKMW.Defs.J
public import AKMW.Provider.JChange

/-!
# `AKMW.J_change`

Source: `paper/tex/AKMW_Final.tex`, lines 561-565.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- N38 (561-565): the change of variables `u = 2x` in `J_λ`, on an arbitrary interval. -/
theorem J_change {S : Set ℝ} (hS : IsStripInterval S) {lam : ℝ≥0∞} (hlam : lam ≠ ⊤) (t : ℝ) :
    2 * Real.exp (-t ^ 2 / 2) * J S lam t =
      ∫ u : ℝ, Real.exp (-(u - t) ^ 2 / 2 +
        (1 - lam.toReal) / 2 * infDist u ((fun x ↦ 2 * x) '' S) ^ 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.J_change hS hlam t
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
