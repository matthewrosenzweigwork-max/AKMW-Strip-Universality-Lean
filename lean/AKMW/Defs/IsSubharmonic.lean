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
public import Mathlib.MeasureTheory.Integral.Average
public import AKMW.Defs.Area

/-!
# `AKMW.IsSubharmonic`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

@[expose] public noncomputable section

namespace AKMW

/-- Subharmonic functions: upper semicontinuous, locally bounded, submean on discs. -/
structure IsSubharmonic (Φ : ℂ → ℝ) : Prop where
  usc : UpperSemicontinuous Φ
  bdd : ∀ K : Set ℂ, IsCompact K → ∃ C, ∀ z ∈ K, |Φ z| ≤ C
  submean : ∀ z, ∀ r > 0, Φ z ≤ ⨍ w in ball z r, Φ w ∂area

end AKMW

end
