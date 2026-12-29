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
public import AKMW.Defs.ExtErfcC

/-!
# `AKMW.External.acvK`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

@[expose] public noncomputable section

namespace AKMW.External

/-- The kernel `K_weak` of Akemann–Cikovic–Venker, Theorem 3(b). -/
def acvK (α : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  (Real.sqrt 2 / (Real.sqrt Real.pi * α) * Real.exp (-(z₁.im ^ 2 + z₂.im ^ 2) / α ^ 2) : ℝ) *
    (1 / (2 * Real.pi) : ℝ) * ∫ u : ℝ in (-Real.pi)..Real.pi,
      exp (-((α ^ 2 * u ^ 2 / 2 : ℝ) : ℂ) + I * u * (z₁ - conj z₂))

end AKMW.External

end
