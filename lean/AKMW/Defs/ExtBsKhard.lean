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
public import AKMW.Defs.ExtBsR
public import AKMW.Defs.ExtErfcC
public import AKMW.Defs.Ginibre

/-!
# `AKMW.External.bsKhard`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

@[expose] public noncomputable section

namespace AKMW.External

open Classical in
/-- (2.17), the kernel of the two-sided hard edge cuts. -/
def bsKhard (ρ τ₁ τ₂ : ℝ) (z w : ℂ) : ℂ :=
  if z.re ∈ Icc (ρ / 4 * (2 * τ₁ - 1)) (ρ / 4 * (2 * τ₂ - 1)) ∧
      w.re ∈ Icc (ρ / 4 * (2 * τ₁ - 1)) (ρ / 4 * (2 * τ₂ - 1)) then
    ginibre z w * ∫ ξ : ℝ in (-(ρ / 2))..(ρ / 2), exp (-(1 / 2) * (z + conj w - ξ) ^ 2) /
      ((∫ t : ℝ in (ρ / 2 * (2 * τ₁ - 1))..(ρ / 2 * (2 * τ₂ - 1)),
        Real.exp (-(1 / 2) * (t - ξ) ^ 2) : ℝ) : ℂ)
  else 0

end AKMW.External

end
