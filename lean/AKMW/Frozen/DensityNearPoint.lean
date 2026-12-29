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
public import AKMW.Defs.FieldLap
public import AKMW.Defs.FreeSetting
public import AKMW.Defs.HatQ
public import AKMW.Defs.IsC2On
public import AKMW.Defs.LocalDroplet
public import AKMW.Provider.DensityNearPoint

/-!
# `AKMW.density_near_point`

Source: `paper/tex/AKMW_Final.tex`, lines 911-913.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- L2, both cases near `p` (911-913). -/
theorem density_near_point (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) :
    ∃ U, p ∈ U ∧ IsC2On Q U ∧ (∀ z ∈ U, 0 < fieldLap Q z) ∧
      σ.restrict U =
        (area.restrict (D ∩ U)).withDensity (fun z ↦ ENNReal.ofReal (fieldLap Q z)) ∧
      (∀ φ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
        ∫ z, (hatQ Q σ z).toReal * (Laplacian.laplacian φ : ℂ → ℝ) z ∂area =
          ∫ z in D, 4 * fieldLap Q z * φ z ∂area) ∧
      (∀ᵐ z ∂area.restrict (D ∩ U), hatQ Q σ z = Q z) ∧
      ContDiffOn ℝ 1 (fun z ↦ (hatQ Q σ z).toReal) U ∧
      ∀ α : ℝ, 0 < α → α < 1 → ∀ K ⊆ U, IsCompact K → ∃ C, ∀ z ∈ K, ∀ w ∈ K,
        ‖fderiv ℝ (fun z ↦ (hatQ Q σ z).toReal) z -
          fderiv ℝ (fun z ↦ (hatQ Q σ z).toReal) w‖ ≤ C * ‖z - w‖ ^ α :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.density_near_point hset hp hc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
