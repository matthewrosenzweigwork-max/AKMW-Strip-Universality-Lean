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
public import AKMW.Defs.DI
public import AKMW.Defs.IsC2On
public import AKMW.Defs.Strip

/-!
# `AKMW.mLim`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

@[expose] public noncomputable section

namespace AKMW

open Classical in
/-- `m_λ`, `0 ≤ λ ≤ ∞`. -/
def mLim (S : Set ℝ) (lam : ℝ≥0∞) (z : ℂ) : ℝ :=
  if lam = ⊤ then (strip S).indicator (fun z ↦ Real.exp (-‖z‖ ^ 2)) z
  else Real.exp (-‖z‖ ^ 2 + 2 * (1 - lam.toReal) * dI S z.re ^ 2)

end AKMW

end
