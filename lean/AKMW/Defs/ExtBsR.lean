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
# `AKMW.External.bsR`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

@[expose] public noncomputable section

namespace AKMW.External

/-- (2.16). -/
def bsR (ρ τ₁ τ₂ : ℝ) (z : ℂ) : ℝ :=
  (Icc (ρ / 4 * (2 * τ₁ - 1)) (ρ / 4 * (2 * τ₂ - 1))).indicator (fun x ↦
    ∫ ξ : ℝ in (-(ρ / 2))..(ρ / 2), Real.exp (-(1 / 2) * (2 * x - ξ) ^ 2) /
      ∫ t : ℝ in (ρ / 2 * (2 * τ₁ - 1))..(ρ / 2 * (2 * τ₂ - 1)),
        Real.exp (-(1 / 2) * (t - ξ) ^ 2)) z.re

end AKMW.External

end
