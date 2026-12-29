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

/-!
# `AKMW.IsConformalCusp`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

@[expose] public noncomputable section

namespace AKMW

/-- A conformal cusp (AKMW §1.4): for a small disc, the complement of `D` is a Jordan domain
`U`, and every conformal map of the upper half-plane onto `U` with boundary value `p` at `0`
continues analytically to a neighborhood of `0`, with derivative `0` there. -/
def IsConformalCusp (D : Set ℂ) (p : ℂ) : Prop :=
  p ∈ frontier D ∧ ∃ r > 0, IsJordanDomain (ball p r \ D) ∧
    ∀ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ {z | 0 < z.im} → InjOn Φ {z | 0 < z.im} →
      Φ '' {z | 0 < z.im} = ball p r \ D → Tendsto Φ (𝓝[{z | 0 < z.im}] 0) (𝓝 p) →
      ∃ Ψ : ℂ → ℂ, AnalyticAt ℂ Ψ 0 ∧ (∀ᶠ z in 𝓝 0, 0 < z.im → Ψ z = Φ z) ∧ deriv Ψ 0 = 0

end AKMW

end
