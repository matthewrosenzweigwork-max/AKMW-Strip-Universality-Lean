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
public import AKMW.Defs.IsStripInterval
public import AKMW.Defs.Kker
public import AKMW.Provider.ProcessUnique

/-!
# `AKMW.process_unique`

Source: `paper/tex/AKMW_Final.tex`, lines 1676-1688.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- N34 (1676-1688) and O5: a determinantal law with the limiting kernel is unique. Its existence
is part of T2, where the source constructs it. -/
theorem process_unique {S : Set ℝ} (hS : IsStripInterval S) (lam : ℝ≥0∞)
    {P P' : Measure (TauCeti.PointMeasure ℂ)}
    (h : TauCeti.IsDeterminantal P id (Kker S lam) area)
    (h' : TauCeti.IsDeterminantal P' id (Kker S lam) area) : P = P' :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.process_unique hS lam h h'
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
