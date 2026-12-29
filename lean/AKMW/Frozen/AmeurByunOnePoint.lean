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
public import AKMW.Defs.ExtAmeurF
public import AKMW.Defs.Khard
public import AKMW.Provider.AmeurByunOnePoint

/-!
# `AKMW.External.ameurByun_onePoint`

Source: `paper/tex/AKMW_Final.tex`, lines 306-308.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.External

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- The hard one-point function of Ameur–Byun, Theorem 8.4, after rotation by `π/2`. Their strip is
open, so the two sides are compared off its boundary. -/
theorem ameurByun_onePoint {T : ℝ} (hT : 0 < T) (z : ℂ) (hz : |z.re| ≠ T) :
    Khard T z z = {ζ : ℂ | |ζ.im| < T}.indicator (fun ζ ↦
      1 / (Real.sqrt (2 * Real.pi) : ℂ) * ∫ t : ℝ in (-2 * T)..(2 * T),
        exp (-(1 / 2) * ((2 * ζ.im - t : ℝ) : ℂ) ^ 2) / ameurF T t) (I * z) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.External.ameurByun_onePoint hT z hz
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW.External

end
-- FROZEN_ANCHOR_SUFFIX_END
