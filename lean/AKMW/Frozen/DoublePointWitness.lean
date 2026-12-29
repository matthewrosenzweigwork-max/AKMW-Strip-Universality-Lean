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
public import AKMW.Defs.Area
public import AKMW.Defs.DpField
public import AKMW.Defs.DpSet
public import AKMW.Defs.FieldLap
public import AKMW.Defs.FreeSetting
public import AKMW.Defs.HasTwoBranches
public import AKMW.Defs.IsDoublePoint
public import AKMW.Provider.DoublePointWitness

/-!
# `AKMW.doublePoint_witness`

Source: `paper/tex/AKMW_Final.tex`, lines 243-255 (O7).
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- O7a: a free double point, so T1a, T1b and T2 are not vacuous. -/
theorem doublePoint_witness :
    FreeSetting dpField (ENNReal.ofReal (1 / 7) • area.restrict dpSet) dpSet ∧
    IsDoublePoint dpSet 0 ∧ fieldLap dpField 0 = 1 / 7 ∧
    ∃ (fm fp : ℝ → ℝ) (y₀ : ℝ), HasTwoBranches dpSet 0 1 fm fp y₀ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.doublePoint_witness
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
