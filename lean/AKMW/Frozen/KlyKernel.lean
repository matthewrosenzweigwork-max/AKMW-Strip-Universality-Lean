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
public import AKMW.Defs.ExtKlyLimit
public import AKMW.Defs.Kfree
public import AKMW.Provider.KlyKernel

/-!
# `AKMW.External.kly_kernel`

Source: `paper/tex/AKMW_Final.tex`, lines 286-294.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.External

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- Centering midway between the two arcs gives `K_T^f`, and every `T > 0` occurs. No phase is needed:
`klyLimit` is the right side of their limit, and their phase stands on the left. They exclude `Y = 0`. -/
theorem kly_kernel {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (∀ (Y : ℝ) (ν η : ℂ), (Real.pi * (a * (a + 2 * Real.sqrt c)) : ℝ) *
        klyLimit a c (-((a + Real.sqrt c) + Real.sqrt c) * Y ^ 2 / 2) Y ν η =
      Kfree (((a + Real.sqrt c) - Real.sqrt c) * Y ^ 2 / (2 * Real.sqrt 2)) ν η) ∧
    ∀ T > 0, ∃ Y > 0, ((a + Real.sqrt c) - Real.sqrt c) * Y ^ 2 / (2 * Real.sqrt 2) = T :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.External.kly_kernel ha hc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW.External

end
-- FROZEN_ANCHOR_SUFFIX_END
