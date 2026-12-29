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
public import AKMW.Lib.Potential.Weights
public import AKMW.Defs.Area
public import AKMW.Defs.FreeSetting
public import AKMW.Defs.HatQ
public import AKMW.Defs.LocalDroplet

/-!
# Proof of `AKMW.hatQ_bounds`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- Proof of `AKMW.hatQ_bounds`. -/
theorem hatQ_bounds (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) :
    (∃ m : ℝ, ∀ z, (m : EReal) ≤ hatQ Q σ z) ∧
    (∀ K : Set ℂ, IsCompact K → ∃ M : ℝ, ∀ z ∈ K, hatQ Q σ z ≤ M) ∧
    (∀ z, Integrable (fun w ↦ Real.log ‖z - w‖) σ) ∧
    (∃ c : ℝ, ∀ z, hatQ Q σ z = ((c + 2 * ∫ w, Real.log ‖z - w‖ ∂σ : ℝ) : EReal)) ∧
    (FreeSetting Q σ D → (∀ z ∈ D, Q z ≤ hatQ Q σ z) ∧
      ∀ᵐ z ∂area.restrict D, hatQ Q σ z = Q z) ∧
    (LocalDroplet Q σ D → Continuous fun z ↦ (hatQ Q σ z).toReal) :=
  AKMW.Potential.hatQ_bounds hset

end AKMW.Provider

end
