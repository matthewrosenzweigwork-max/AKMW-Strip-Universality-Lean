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
public import AKMW.Defs.DbarEq
public import AKMW.Defs.IsSubharmonic
public import AKMW.Defs.LaplacianGE
public import AKMW.Provider.Hormander

/-!
# `AKMW.hormander`

Source: `paper/tex/AKMW_Final.tex`, lines 1386-1394.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- L5, `lem:horm` (1386-1394). -/
theorem hormander {Φ : ℂ → ℝ} (hΦ : IsSubharmonic Φ) {c : ℝ} (hc : 0 < c) {h : ℂ → ℂ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h) {U : Set ℂ} (hU : IsOpen U)
    (hsub : tsupport h ⊆ U) (hlap : LaplacianGE Φ (fun _ ↦ c) U) :
    ∃ u : ℂ → ℂ, DbarEq u h ∧
      ∫⁻ z, ‖u z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φ z)) ∂area ≤
        ENNReal.ofReal (4 / c) * ∫⁻ z, ‖h z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φ z)) ∂area :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.hormander hΦ hc hh hhc hU hsub hlap
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
