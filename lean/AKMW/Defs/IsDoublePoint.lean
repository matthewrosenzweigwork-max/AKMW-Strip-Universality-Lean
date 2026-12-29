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
public import AKMW.Defs.IsJordanDomain
public import AKMW.Defs.IsRegularBoundaryPoint

/-!
# `AKMW.IsDoublePoint`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

@[expose] public noncomputable section

namespace AKMW

/-- A double point (AKMW §1.4): for a small disc, the complement of `D` is the union of two
disjoint Jordan domains, with `p` a regular boundary point of each. -/
def IsDoublePoint (D : Set ℂ) (p : ℂ) : Prop :=
  ∃ r > 0, ∃ U₁ U₂ : Set ℂ, ball p r \ D = U₁ ∪ U₂ ∧ Disjoint U₁ U₂ ∧
    IsJordanDomain U₁ ∧ IsJordanDomain U₂ ∧
    IsRegularBoundaryPoint U₁ p ∧ IsRegularBoundaryPoint U₂ p

end AKMW

end
