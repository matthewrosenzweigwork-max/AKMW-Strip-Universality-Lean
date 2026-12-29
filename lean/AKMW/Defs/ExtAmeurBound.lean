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
public import AKMW.Defs.ExtHstrip

/-!
# `AKMW.External.AmeurBound`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

@[expose] public noncomputable section

namespace AKMW.External

/-- The growth bound that defines Ameur's spaces. -/
def AmeurBound (a : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ ζ, ‖f ζ‖ ^ 2 ≤ C * Real.exp (‖ζ‖ ^ 2) * Real.exp (-2 * infDist ζ (hstrip a) ^ 2)

end AKMW.External

end
