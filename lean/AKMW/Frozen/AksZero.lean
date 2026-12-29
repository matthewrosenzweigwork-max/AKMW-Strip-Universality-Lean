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
public import AKMW.Defs.ExtEdgePhi
public import AKMW.Defs.Kker
public import AKMW.Provider.AksZero

/-!
# `AKMW.External.aks_zero`

Source: `paper/tex/AKMW_Final.tex`, lines 787-789.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.External

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- 787-789: the limit `R^{(0)}` that Ameur–Kang–Seo print after their Theorem 1.2 is the diagonal of
`K_0`. Its decay, which they give after their Theorem 1.3, is `tail_zero`. -/
theorem aks_zero (z : ℂ) :
    Kker (Iic 0) 0 z z = (((∫ t : ℝ in Iio 0, Real.exp (-(2 * z.re - t) ^ 2 / 2) /
      (Real.sqrt (2 * Real.pi) * edgePhi t - t⁻¹ * Real.exp (-t ^ 2 / 2))) *
        Real.exp (2 * max z.re 0 ^ 2) : ℝ) : ℂ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.External.aks_zero z
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW.External

end
-- FROZEN_ANCHOR_SUFFIX_END
