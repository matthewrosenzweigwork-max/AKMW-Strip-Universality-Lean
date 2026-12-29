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
# `AKMW.ConvergesInLaw`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

@[expose] public noncomputable section

namespace AKMW

/-- Convergence in law for the vague topology. -/
def ConvergesInLaw (P : ℕ → Measure (TauCeti.PointMeasure ℂ))
    (P' : Measure (TauCeti.PointMeasure ℂ)) : Prop :=
  ∀ F : BoundedContinuousFunction (TauCeti.PointMeasure ℂ) ℝ,
    (∀ n, AEStronglyMeasurable F (P n)) ∧ AEStronglyMeasurable F P' ∧
      Tendsto (fun n ↦ ∫ ξ, F ξ ∂P n) atTop (𝓝 (∫ ξ, F ξ ∂P'))

end AKMW

end
