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
public import AKMW.Defs.ExtAksPhi
public import AKMW.Defs.ExtErfcC

/-!
# `AKMW.External.aksR`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

@[expose] public noncomputable section

namespace AKMW.External

/-- The one-point function `R^{(c)}` of Ameur–Kang–Seo. -/
def aksR (c : ℝ) (z : ℂ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ *
    (∫ t : ℝ in Iic 0, Real.exp (-(2 * z.re - t) ^ 2 / 2) / aksPhi c t) *
    Real.exp (2 * (1 - c) * max z.re 0 ^ 2)

end AKMW.External

end
