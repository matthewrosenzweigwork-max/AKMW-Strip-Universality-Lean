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
# `AKMW.IsC1BoundaryPoint`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

@[expose] public noncomputable section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- `D` is, near `p`, the closure of a `C¹` domain with outward unit normal `n` (533, 101). -/
def IsC1BoundaryPoint (D : Set ℂ) (p n : ℂ) : Prop :=
  ‖n‖ = 1 ∧ ∃ g : ℝ → ℝ, ∃ r > 0, ContDiff ℝ 1 g ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
    ∀ x y : ℝ, ‖(x + y * I : ℂ)‖ < r → (p + n * (x + y * I) ∈ D ↔ x ≤ g y)

end AKMW

end
