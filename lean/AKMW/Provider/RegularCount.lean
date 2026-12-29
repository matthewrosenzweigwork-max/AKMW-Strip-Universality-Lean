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
import AKMW.Lib.Geometry.Count

/-!
# Proof of `AKMW.regular_count`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- N02 (101). -/
theorem regular_count (hset : FreeSetting Q σ D) (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p)
    {n : ℂ} (hn : IsC1BoundaryPoint D p n) :
    Tendsto (fun N : ℕ ↦ (N : ℝ≥0∞) * σ (ball p (scale (fieldLap Q p) N))) atTop (𝓝 (1 / 2)) :=
  AKMW.Geometry.regular_count (Or.inl hset) hp hc hn

end AKMW.Provider

end
