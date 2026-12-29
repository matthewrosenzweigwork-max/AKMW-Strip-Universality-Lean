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
public import AKMW.Defs.Kker
public import AKMW.Provider.ForresterHonnerZero

/-!
# `AKMW.External.forresterHonner_zero`

Source: `paper/tex/AKMW_Final.tex`, lines 784-786.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.External

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- 784-786: the density of the plasma with a permeable boundary, Forrester–Honner (5.38), is the
diagonal of `K_0`. Their coordinate `y` points into the plasma. As printed, (5.38) has `ρ` for `π ρ`,
`x` for `y` in the exponent, and no `dt`; their asymptotic formula (5.39) has `π ρ`. -/
theorem forresterHonner_zero (y : ℝ) :
    Kker (Iic 0) 0 (-y : ℝ) (-y : ℝ) =
      (((if 0 < y then Real.exp (-2 * y ^ 2) else 1) * (2 / Real.sqrt Real.pi) *
        ∫ t : ℝ in Ioi 0, Real.exp (2 * Real.sqrt 2 * t * y - t ^ 2) /
          (1 + 2 / Real.sqrt Real.pi * (∫ s : ℝ in (0 : ℝ)..t, Real.exp (-s ^ 2)) +
            Real.exp (-t ^ 2) / (t * Real.sqrt Real.pi)) : ℝ) : ℂ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.External.forresterHonner_zero y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW.External

end
-- FROZEN_ANCHOR_SUFFIX_END
