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
public import AKMW.Defs.ExtErfcC

/-!
# `AKMW.External.bnK`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

@[expose] public noncomputable section

namespace AKMW.External

/-- The bulk kernel of Byun–Noda, Theorem 1.3(i), with `a` for their `π c √p σ_MP(p)`. -/
def bnK (a : ℝ) (z w : ℂ) : ℂ :=
  exp (z * conj w - (‖z‖ ^ 2 : ℝ) / 2 - (‖w‖ ^ 2 : ℝ) / 2) * (1 / Real.sqrt (2 * Real.pi) : ℝ) *
    ∫ t : ℝ in (-2 * a)..(2 * a), exp (1 / 2 * (z - conj w - I * t) ^ 2)

end AKMW.External

end
