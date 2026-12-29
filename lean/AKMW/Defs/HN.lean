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
public import AKMW.Defs.Dz
public import AKMW.Defs.FieldC
public import AKMW.Defs.IsC2On

/-!
# `AKMW.HN`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

@[expose] public noncomputable section

namespace AKMW

/-- The polynomial `H_N` (953-956). -/
def HN (Q : ℂ → EReal) (N : ℕ) (a : ℂ) (s θ : ℝ) (z : ℂ) : ℂ :=
  N * (fieldC Q a / 2 + dz (fieldC Q) a * (s * exp (θ * I)) * z +
    dz (dz (fieldC Q)) a * (s * exp (θ * I)) ^ 2 * z ^ 2 / 2)

end AKMW

end
