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
public import AKMW.Defs.Branch
public import AKMW.Defs.IsArcPair

/-!
# `AKMW.HasTwoBranches`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

@[expose] public noncomputable section

namespace AKMW

/-- Near `p`, `D` consists of `p` and two branches on opposite sides with the same tangent; the
first one is the chosen branch (double point, 253-254). -/
def HasTwoBranches (D : Set ℂ) (p τ : ℂ) (fm fp : ℝ → ℝ) (y₀ : ℝ) : Prop :=
  ‖τ‖ = 1 ∧ IsArcPair fm fp y₀ ∧ ∃ (gm gp : ℝ → ℝ) (y₁ : ℝ), IsArcPair gm gp y₁ ∧ ∃ r > 0,
    D ∩ ball p r = ({p} ∪ branch p τ fm fp y₀ ∪ branch p (-τ) gm gp y₁) ∩ ball p r

end AKMW

end
