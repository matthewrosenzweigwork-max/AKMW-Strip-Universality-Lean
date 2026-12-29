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
public import AKMW.Defs.ExtBsK
public import AKMW.Defs.ExtBsKhard
public import AKMW.Defs.ExtBsPhi
public import AKMW.Defs.ExtBsR
public import AKMW.Defs.J
public import AKMW.Defs.Khard
public import AKMW.Defs.Kker
public import AKMW.Provider.ByunSeo

/-!
# `AKMW.External.byunSeo`

Source: `paper/tex/AKMW_Final.tex`, lines 329-330, 561-567.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.External

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- 329-330 and 561-567, with `ρ = 4T` and `c₁ = c₂ = λ`. -/
theorem byunSeo {T : ℝ} (hT : 0 < T) {lam : ℝ≥0∞} (h0 : lam ≠ 0) (htop : lam ≠ ⊤) :
    (∀ t : ℝ, bsPhi (4 * T) lam.toReal lam.toReal t =
      2 * Real.exp (-t ^ 2 / 2) * J (Icc (-T) T) lam t) ∧
    (∀ z w : ℂ, Kker (Icc (-T) T) lam z w = bsK (4 * T) lam.toReal lam.toReal z w) ∧
    (∀ z : ℂ, Khard T z z = (bsR (4 * T) 0 1 z : ℂ)) ∧
    ∀ z w : ℂ, Khard T z w = bsKhard (4 * T) 0 1 z w :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.External.byunSeo hT h0 htop
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW.External

end
-- FROZEN_ANCHOR_SUFFIX_END
