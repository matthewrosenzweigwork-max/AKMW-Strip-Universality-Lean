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
# `AKMW.HasOneBranch`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

@[expose] public noncomputable section

namespace AKMW

/-- Near `p`, `D` consists of `p` and one branch (cusp, 252). -/
def HasOneBranch (D : Set ℂ) (p τ : ℂ) (fm fp : ℝ → ℝ) (y₀ : ℝ) : Prop :=
  ‖τ‖ = 1 ∧ IsArcPair fm fp y₀ ∧ ∃ r > 0,
    D ∩ ball p r = ({p} ∪ branch p τ fm fp y₀) ∩ ball p r

end AKMW

end
