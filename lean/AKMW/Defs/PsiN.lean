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
public import AKMW.Defs.Chart
public import AKMW.Defs.HN
public import AKMW.Defs.HatQ
public import AKMW.Defs.IsC2On

/-!
# `AKMW.PsiN`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

@[expose] public noncomputable section

namespace AKMW

/-- `Ψ_N = N Q̂ ∘ ζ_N - 2 Re H_N`. -/
def PsiN (Q : ℂ → EReal) (σ : Measure ℂ) (N : ℕ) (a : ℂ) (s θ : ℝ) (z : ℂ) : ℝ :=
  N * (hatQ Q σ (chart a s θ z)).toReal - 2 * (HN Q N a s θ z).re

end AKMW

end
