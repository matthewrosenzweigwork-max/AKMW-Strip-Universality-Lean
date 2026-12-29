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
public import AKMW.Defs.ExtAmeurBound
public import AKMW.Defs.ExtHstrip
public import AKMW.Defs.Transform
public import AKMW.Provider.AmeurSpaces

/-!
# `AKMW.External.ameur_spaces`

Source: `paper/tex/AKMW_Final.tex`, lines 1252-1254.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.External

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- 1252-1254: for `I = [-T, T]`, `H_1` and `H_∞` are Ameur's spaces after rotation by `π/2`, with
the same norms. -/
theorem ameur_spaces {T : ℝ} (hT : 0 < T) (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    ((∃ b : ℝ → ℂ, Measurable b ∧ bnormSq (Icc (-T) T) 1 b < ⊤ ∧
        ∀ z, f (I * z) = transform (Icc (-T) T) b z) ↔
      ∫⁻ ζ, ‖f ζ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-‖ζ‖ ^ 2)) ∂area < ⊤ ∧ AmeurBound T f) ∧
    ((∃ b : ℝ → ℂ, Measurable b ∧ bnormSq (Icc (-T) T) ⊤ b < ⊤ ∧
        ∀ z, f (I * z) = transform (Icc (-T) T) b z) ↔
      ∫⁻ ζ in hstrip T, ‖f ζ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-‖ζ‖ ^ 2)) ∂area < ⊤ ∧
        AmeurBound T f) ∧
    ∀ b : ℝ → ℂ, Measurable b → (∀ z, f (I * z) = transform (Icc (-T) T) b z) →
      (bnormSq (Icc (-T) T) 1 b < ⊤ → bnormSq (Icc (-T) T) 1 b =
        ∫⁻ ζ, ‖f ζ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-‖ζ‖ ^ 2)) ∂area) ∧
      (bnormSq (Icc (-T) T) ⊤ b < ⊤ → bnormSq (Icc (-T) T) ⊤ b =
        ∫⁻ ζ in hstrip T, ‖f ζ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-‖ζ‖ ^ 2)) ∂area) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.External.ameur_spaces hT f hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW.External

end
-- FROZEN_ANCHOR_SUFFIX_END
