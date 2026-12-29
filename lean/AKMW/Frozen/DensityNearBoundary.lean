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
public import AKMW.Provider.DensityNearBoundary

/-!
# `AKMW.density_near_boundary`

Source: `paper/tex/AKMW_Final.tex`, lines 904-910.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- L2, `lem:density`, unrestricted case near `∂D` (904-910). -/
theorem density_near_boundary (hset : FreeSetting Q σ D) :
    ∃ U, frontier D ⊆ U ∧ IsC2On Q U ∧ (∀ z ∈ D ∩ U, hatQ Q σ z = Q z) ∧
      σ.restrict U =
        (area.restrict (D ∩ U)).withDensity (fun z ↦ ENNReal.ofReal (fieldLap Q z)) ∧
      (∀ᵐ z ∂area.restrict (D ∩ U), 0 ≤ fieldLap Q z) ∧
      ∀ φ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
        ∫ z, (hatQ Q σ z).toReal * (Laplacian.laplacian φ : ℂ → ℝ) z ∂area =
          ∫ z in D, 4 * fieldLap Q z * φ z ∂area :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.density_near_boundary hset
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
