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
public import AKMW.Defs.ExpWeight
public import AKMW.Defs.FreeSetting
public import AKMW.Defs.HatQ
public import AKMW.Provider.WeightZeroAsymp

/-!
# `AKMW.weight_zero_asymp`

Source: `paper/tex/AKMW_Final.tex`, lines 474-478.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- N15 (474-478), for any `N - 1` fixed points: the displayed asymptotics, and the logarithmic
divergence of the integral over the remaining point. -/
theorem weight_zero_asymp (hset : FreeSetting Q σ D) {N : ℕ} (hN : 1 ≤ N) (x : Fin (N - 1) → ℂ) :
    (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z in cocompact ℂ,
      c * ‖Z‖ ^ (-2 : ℤ) ≤ (expWeight (hatQ Q σ) N Z).toReal * ∏ j, ‖Z - x j‖ ^ 2 ∧
      (expWeight (hatQ Q σ) N Z).toReal * ∏ j, ‖Z - x j‖ ^ 2 ≤ C * ‖Z‖ ^ (-2 : ℤ)) ∧
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun R : ℝ ↦ (∫ Z in ball (0 : ℂ) R,
      (expWeight (hatQ Q σ) N Z).toReal * ∏ j, ‖Z - x j‖ ^ 2 ∂area) / Real.log R) atTop (𝓝 L) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.weight_zero_asymp hset hN x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
