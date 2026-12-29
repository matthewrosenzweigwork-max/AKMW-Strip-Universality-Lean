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

/-!
# `AKMW.IsArcPair`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

@[expose] public noncomputable section

namespace AKMW

/-- One pair of arcs (247-250). -/
structure IsArcPair (fm fp : ℝ → ℝ) (y₀ : ℝ) : Prop where
  pos : 0 < y₀
  smooth_left : ContDiffOn ℝ 1 fm (Ico 0 y₀)
  smooth_right : ContDiffOn ℝ 1 fp (Ico 0 y₀)
  left_zero : fm 0 = 0
  right_zero : fp 0 = 0
  left_deriv : HasDerivWithinAt fm 0 (Ico 0 y₀) 0
  right_deriv : HasDerivWithinAt fp 0 (Ico 0 y₀) 0
  lt : ∀ y ∈ Ioo 0 y₀, fm y < fp y

end AKMW

end
