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
public import AKMW.Defs.Branch
public import AKMW.Defs.IsArcPair
public import AKMW.Defs.IsDoublePoint
public import AKMW.Provider.DoublePointHasTwoBranches

/-!
# `AKMW.doublePoint_hasTwoBranches`

Source: `paper/tex/AKMW_Final.tex`, lines 665-676.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- N22, double points (665-676): both local branches. -/
theorem doublePoint_hasTwoBranches (hD : IsClosed D) (h : IsDoublePoint D p)
    (harea : ∀ r > 0, 0 < area (D ∩ ball p r)) :
    ∃ (τ : ℂ) (fm fp gm gp : ℝ → ℝ) (y₀ y₁ : ℝ), ‖τ‖ = 1 ∧ IsArcPair fm fp y₀ ∧
      IsArcPair gm gp y₁ ∧ ∃ r > 0,
        D ∩ ball p r = ({p} ∪ branch p τ fm fp y₀ ∪ branch p (-τ) gm gp y₁) ∩ ball p r :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.doublePoint_hasTwoBranches hD h harea
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
