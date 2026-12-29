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
public import AKMW.Defs.Ginibre

/-!
# `AKMW.External.klyLimit`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

@[expose] public noncomputable section

namespace AKMW.External

/-- The critical limit of Krüger–Lee–Yang, with `b_c = a + √c` and `t_c = a (a + 2√c)`. -/
def klyLimit (a c X Y : ℝ) (ν η : ℂ) : ℂ :=
  ginibre ν η / (2 * Real.pi * (a * (a + 2 * Real.sqrt c)) : ℝ) *
    (erfcC ((X + Real.sqrt c * Y ^ 2 : ℝ) + (ν + conj η) / (Real.sqrt 2 : ℝ)) -
      erfcC ((X + (a + Real.sqrt c) * Y ^ 2 : ℝ) + (ν + conj η) / (Real.sqrt 2 : ℝ)))

end AKMW.External

end
