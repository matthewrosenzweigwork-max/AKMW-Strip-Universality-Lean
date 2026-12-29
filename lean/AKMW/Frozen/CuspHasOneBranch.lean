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
public import AKMW.Defs.HasOneBranch
public import AKMW.Defs.IsConformalCusp
public import AKMW.Provider.CuspHasOneBranch

/-!
# `AKMW.cusp_hasOneBranch`

Source: `paper/tex/AKMW_Final.tex`, lines 653-663.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- N22, cusps (653-663): a conformal cusp of AKMW satisfies the arcs hypothesis. -/
theorem cusp_hasOneBranch (hD : IsClosed D) (h : IsConformalCusp D p) :
    ∃ (τ : ℂ) (fm fp : ℝ → ℝ) (y₀ : ℝ), HasOneBranch D p τ fm fp y₀ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.cusp_hasOneBranch hD h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
