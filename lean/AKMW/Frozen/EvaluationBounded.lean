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
public import AKMW.Defs.BnormSq
public import AKMW.Defs.Freq
public import AKMW.Defs.IsStripInterval
public import AKMW.Defs.J
public import AKMW.Defs.Transform
public import AKMW.Provider.EvaluationBounded

/-!
# `AKMW.evaluation_bounded`

Source: `paper/tex/AKMW_Final.tex`, lines 1247-1251.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- N41 (1247-1251): lower bound for `J_λ` and bounded evaluation. -/
theorem evaluation_bounded {S : Set ℝ} (hS : IsStripInterval S) (lam : ℝ≥0∞) :
    (∃ c : ℝ, 0 < c ∧ ∀ t ∈ freq S, c * Real.exp (t ^ 2 / 2) ≤ J S lam t) ∧
    ∀ K : Set ℂ, IsCompact K → ∃ C : ℝ, ∀ b : ℝ → ℂ, Measurable b → bnormSq S lam b < ⊤ →
      ∀ z ∈ K, ‖transform S b z‖ ^ 2 ≤ C * (bnormSq S lam b).toReal :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.evaluation_bounded hS lam
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
