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
public import AKMW.Defs.ExpWeight
public import AKMW.Defs.FreeSetting
public import AKMW.Defs.HatQ
public import AKMW.Defs.LocalDroplet
public import AKMW.Defs.Weight

/-!
# Proof of `AKMW.variational`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- Proof of `AKMW.variational`. -/
theorem variational (E : Set ℂ)
    (h : FreeSetting Q σ D ∧ E = univ ∨ LocalDroplet Q σ D ∧ E = D) :
    (∀ᵐ z ∂area.restrict E, hatQ Q σ z ≤ Q z) ∧ (∀ᵐ z ∂σ, hatQ Q σ z = Q z) ∧
    ∀ (N : ℕ) (lam : ℝ≥0∞), (E = univ ∨ lam = ⊤) →
      ∀ᵐ z ∂area, weight Q σ D N lam z ≤ expWeight (hatQ Q σ) N z :=
  AKMW.Potential.variational E h

end AKMW.Provider

end
