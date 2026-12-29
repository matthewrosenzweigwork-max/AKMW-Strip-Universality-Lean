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
public import AKMW.Defs.FieldLap
public import AKMW.Defs.FreeSetting
public import AKMW.Defs.IsC1BoundaryPoint
public import AKMW.Defs.Scale
public import AKMW.Provider.RegularCount

/-!
# `AKMW.regular_count`

Source: `paper/tex/AKMW_Final.tex`, lines 101.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- N02 (101). -/
theorem regular_count (hset : FreeSetting Q σ D) (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p)
    {n : ℂ} (hn : IsC1BoundaryPoint D p n) :
    Tendsto (fun N : ℕ ↦ (N : ℝ≥0∞) * σ (ball p (scale (fieldLap Q p) N))) atTop (𝓝 (1 / 2)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.regular_count hset hp hc hn
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
