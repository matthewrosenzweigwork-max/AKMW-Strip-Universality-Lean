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
public import AKMW.Defs.Elog
public import AKMW.Defs.IsFreePotential
public import AKMW.Provider.EnergyPartsFinite

/-!
# `AKMW.energy_parts_finite`

Source: `paper/tex/AKMW_Final.tex`, lines 195-200 (O2).
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- O2: for compactly supported probability measures both parts of the energy that could
produce `∞ - ∞` are finite. -/
theorem energy_parts_finite (hQ : IsFreePotential Q) {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) :
    ∫⁻ z, (-Q z).toENNReal ∂μ ≠ ⊤ ∧ ∫⁻ x, (elog x.1 x.2).toENNReal ∂μ.prod μ ≠ ⊤ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.energy_parts_finite hQ hμ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
