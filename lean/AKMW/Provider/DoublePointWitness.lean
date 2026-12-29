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
public import AKMW.Defs.Area
public import AKMW.Defs.DpField
public import AKMW.Defs.DpSet
public import AKMW.Defs.FieldLap
public import AKMW.Defs.FreeSetting
public import AKMW.Defs.HasTwoBranches
public import AKMW.Defs.IsDoublePoint
import AKMW.Lib.Examples.DoublePoint

/-!
# Proof of `AKMW.doublePoint_witness`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- Proof of `AKMW.doublePoint_witness`. -/
theorem doublePoint_witness :
    FreeSetting dpField (ENNReal.ofReal (1 / 7) • area.restrict dpSet) dpSet ∧
    IsDoublePoint dpSet 0 ∧ fieldLap dpField 0 = 1 / 7 ∧
    ∃ (fm fp : ℝ → ℝ) (y₀ : ℝ), HasTwoBranches dpSet 0 1 fm fp y₀ :=
  ⟨AKMW.Examples.freeSetting_dp, AKMW.Examples.isDoublePoint_dpSet,
    AKMW.Examples.fieldLap_dpField_zero, _, _, _, AKMW.Examples.hasTwoBranches_dpSet⟩

end AKMW.Provider

end
