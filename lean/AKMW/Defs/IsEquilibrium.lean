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
public import AKMW.Defs.Energy

/-!
# `AKMW.IsEquilibrium`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

@[expose] public noncomputable section

namespace AKMW

/-- `σ` minimizes the weighted energy among compactly supported probability measures carried
by `E` (195-200 with `E = ℂ`; 209-210 with `E = D`). -/
structure IsEquilibrium (E : Set ℂ) (Q : ℂ → EReal) (σ : Measure ℂ) : Prop where
  prob : IsProbabilityMeasure σ
  compact : IsCompact σ.support
  carried : σ Eᶜ = 0
  le : ∀ ν : Measure ℂ, IsProbabilityMeasure ν → IsCompact ν.support → ν Eᶜ = 0 →
    energy Q σ ≤ energy Q ν

end AKMW

end
