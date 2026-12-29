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
public import AKMW.Defs.Kfree
public import AKMW.Defs.Khard
public import AKMW.Provider.ProcessTranslate

/-!
# `AKMW.process_translate`

Source: `paper/tex/AKMW_Final.tex`, lines 270-271, 58-60.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- N10 (270-271, 58-60): the limiting process is translation invariant in the tangential
direction. -/
theorem process_translate {T : ℝ} (hT : 0 < T) {K : ℂ → ℂ → ℂ} (hK : K = Kfree T ∨ K = Khard T)
    {P : Measure (TauCeti.PointMeasure ℂ)} (hP : TauCeti.IsDeterminantal P id K area) (h : ℝ) :
    P.map (fun ξ ↦ (I * h : ℂ) +ᵥ ξ) = P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.process_translate hT hK hP h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
