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
public import AKMW.Defs.IsC2On
public import AKMW.Defs.IsEquilibrium

/-!
# `AKMW.LocalDroplet`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

@[expose] public noncomputable section

namespace AKMW

/-- A local droplet with its measure `σ = 1_D ΔQ dA` (203-216). -/
structure LocalDroplet (Q : ℂ → EReal) (σ : Measure ℂ) (D : Set ℂ) : Prop where
  compact : IsCompact D
  area_pos : 0 < area D
  smooth : ∃ U, D ⊆ U ∧ IsC2On Q U
  nonneg : ∀ᵐ z ∂area.restrict D, 0 ≤ fieldLap Q z
  density : σ = (area.restrict D).withDensity fun z ↦ ENNReal.ofReal (fieldLap Q z)
  equilibrium : IsEquilibrium D Q σ

end AKMW

end
