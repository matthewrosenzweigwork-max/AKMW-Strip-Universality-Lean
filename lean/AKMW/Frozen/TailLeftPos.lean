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
public import AKMW.Defs.EJ
public import AKMW.Defs.IsStripInterval
public import AKMW.Defs.J
public import AKMW.Defs.Kker
public import AKMW.Provider.TailLeftPos

/-!
# `AKMW.tail_left_pos`

Source: `paper/tex/AKMW_Final.tex`, lines 805.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- C2a at the left endpoint (805). -/
theorem tail_left_pos {S : Set ℝ} (hS : IsStripInterval S) (hb : BddBelow S)
    {lam : ℝ≥0∞} (h0 : lam ≠ 0) (htop : lam ≠ ⊤) :
    J S lam (2 * sInf S) ≠ 0 ∧ eJ S lam (2 * sInf S) ≠ ⊤ ∧
    Tendsto (fun r : ℝ ↦ (Kker S lam (sInf S - r : ℝ) (sInf S - r : ℝ)).re /
      (Real.exp (2 * sInf S ^ 2) / (4 * J S lam (2 * sInf S)) *
        (Real.exp (-2 * lam.toReal * r ^ 2) / r))) atTop (𝓝 1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.tail_left_pos hS hb h0 htop
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
