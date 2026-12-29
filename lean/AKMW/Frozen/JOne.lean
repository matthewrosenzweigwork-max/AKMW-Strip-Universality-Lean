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
public import AKMW.Defs.Freq
public import AKMW.Defs.Gam
public import AKMW.Defs.IsStripInterval
public import AKMW.Defs.J
public import AKMW.Provider.JOne

/-!
# `AKMW.J_one`

Source: `paper/tex/AKMW_Final.tex`, lines 543-551.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- N20 (543-551). -/
theorem J_one {S : Set ℝ} (hS : IsStripInterval S) :
    (∀ t, J S 1 t = Real.sqrt (Real.pi / 2) * Real.exp (t ^ 2 / 2)) ∧
    (∀ t, ((J S ⊤ t / J S 1 t : ℝ) : ℂ) = ∫ u : ℝ in (fun u : ℝ ↦ 2 * u) '' S, gam (t - u)) ∧
    ∃ ε > 0, ∀ t ∈ freq S, ε ≤ J S ⊤ t / J S 1 t :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.J_one hS
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
