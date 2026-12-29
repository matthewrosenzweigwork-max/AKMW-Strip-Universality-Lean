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
public import AKMW.Defs.Elog
public import AKMW.Defs.IsFreePotential
public import Mathlib.Analysis.CStarAlgebra.Classes
public import AKMW.Lib.Potential.EnergyParts

/-!
# Proof of `AKMW.energy_parts_finite`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- Proof of `AKMW.energy_parts_finite`. -/
theorem energy_parts_finite (hQ : IsFreePotential Q) {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) :
    ∫⁻ z, (-Q z).toENNReal ∂μ ≠ ⊤ ∧ ∫⁻ x, (elog x.1 x.2).toENNReal ∂μ.prod μ ≠ ⊤ :=
  AKMW.Potential.energy_parts_free hQ hμ

end AKMW.Provider

end
