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
public import AKMW.Defs.IsC2On
public import AKMW.Defs.IsEquilibrium
public import AKMW.Defs.IsFreePotential

/-!
# `AKMW.FreeSetting`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

@[expose] public noncomputable section

namespace AKMW

/-- The unrestricted setting: `σ` is the equilibrium measure, `D` its support, and `Q` is `C²`
in a neighborhood of `∂D` (90-91, 189-201). -/
structure FreeSetting (Q : ℂ → EReal) (σ : Measure ℂ) (D : Set ℂ) : Prop where
  potential : IsFreePotential Q
  equilibrium : IsEquilibrium univ Q σ
  droplet : D = σ.support
  smooth : ∃ U, frontier D ⊆ U ∧ IsC2On Q U

end AKMW

end
