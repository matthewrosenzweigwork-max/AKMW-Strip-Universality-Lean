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
public import AKMW.Defs.FreeSetting
public import AKMW.Defs.HatQ
public import AKMW.Defs.LocalDroplet
public import AKMW.Provider.HatQBounds

/-!
# `AKMW.hatQ_bounds`

Source: `paper/tex/AKMW_Final.tex`, lines 888-894.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- N26 (888-894) and O6. -/
theorem hatQ_bounds (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) :
    (∃ m : ℝ, ∀ z, (m : EReal) ≤ hatQ Q σ z) ∧
    (∀ K : Set ℂ, IsCompact K → ∃ M : ℝ, ∀ z ∈ K, hatQ Q σ z ≤ M) ∧
    (∀ z, Integrable (fun w ↦ Real.log ‖z - w‖) σ) ∧
    (∃ c : ℝ, ∀ z, hatQ Q σ z = ((c + 2 * ∫ w, Real.log ‖z - w‖ ∂σ : ℝ) : EReal)) ∧
    (FreeSetting Q σ D → (∀ z ∈ D, Q z ≤ hatQ Q σ z) ∧
      ∀ᵐ z ∂area.restrict D, hatQ Q σ z = Q z) ∧
    (LocalDroplet Q σ D → Continuous fun z ↦ (hatQ Q σ z).toReal) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.hatQ_bounds hset
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
