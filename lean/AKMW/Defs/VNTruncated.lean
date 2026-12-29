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
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import AKMW.Defs.Chart
public import AKMW.Defs.HatQ
public import AKMW.Defs.RescaledSet

/-!
# `AKMW.vN`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

@[expose] public noncomputable section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- `v_N` of (1114-1117), set to zero on the preimage of `E` (1138-1141). -/
def vN (Q : ℂ → EReal) (σ : Measure ℂ) (E : Set ℂ) (C₀ : ℝ) (N : ℕ) (a : ℂ) (s θ : ℝ)
    (P : Polynomial ℂ) : ℂ → ℝ :=
  (rescaledSet E a s θ)ᶜ.indicator fun z ↦ Real.posLog (C₀⁻¹ * s * ‖P.eval (chart a s θ z)‖ *
    Real.exp (-(N * (hatQ Q σ (chart a s θ z)).toReal) / 2))

end AKMW

end
