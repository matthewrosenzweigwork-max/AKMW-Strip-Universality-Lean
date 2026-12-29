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

/-!
# `AKMW.ConvergesLocallyInTV`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

@[expose] public noncomputable section

namespace AKMW

/-- Convergence in total variation of the restrictions to every bounded Borel set. -/
def ConvergesLocallyInTV (P : ℕ → Measure (TauCeti.PointMeasure ℂ))
    (P' : Measure (TauCeti.PointMeasure ℂ)) : Prop :=
  ∀ B : Set ℂ, MeasurableSet B → Bornology.IsBounded B →
    Tendsto (fun n ↦ etvDist ((P n).map fun ξ ↦ ξ.restrict B) (P'.map fun ξ ↦ ξ.restrict B))
      atTop (𝓝 0)

end AKMW

end
