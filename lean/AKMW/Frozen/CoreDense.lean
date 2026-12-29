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
public import AKMW.Defs.BnormSq
public import AKMW.Defs.Freq
public import AKMW.Defs.IsStripInterval
public import AKMW.Defs.PsiLim
public import AKMW.Defs.Transform
public import AKMW.Provider.CoreDense

/-!
# `AKMW.core_dense`

Source: `paper/tex/AKMW_Final.tex`, lines 1337-1351.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- N28 (1337-1351). -/
theorem core_dense {S : Set ℝ} (hS : IsStripInterval S) (lam : ℝ≥0∞) :
    (∀ b : ℝ → ℂ, Measurable b → bnormSq S lam b < ⊤ → ∀ ε > 0, ∃ b' : ℝ → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) b' ∧ HasCompactSupport b' ∧ tsupport b' ⊆ freq S ∧
        bnormSq S lam (b - b') < ε) ∧
    ∀ b : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) b → HasCompactSupport b → tsupport b ⊆ freq S →
      ∫⁻ z, ‖transform S b z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-PsiLim S z)) ∂area < ⊤ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.core_dense hS lam
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
