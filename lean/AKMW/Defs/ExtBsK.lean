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
public import AKMW.Defs.ExtBsF
public import AKMW.Defs.ExtBsI
public import AKMW.Defs.ExtErfcC
public import AKMW.Defs.Ginibre

/-!
# `AKMW.External.bsK`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

@[expose] public noncomputable section

namespace AKMW.External

/-- The kernel following Theorem 2.1; on the diagonal it is (2.9). -/
def bsK (ρ c₁ c₂ : ℝ) (z w : ℂ) : ℂ :=
  ginibre z w * bsF ρ c₁ c₂ (z + conj w) *
    (Real.exp (bsI ρ c₁ c₂ (2 * z.re) / 2 + bsI ρ c₁ c₂ (2 * w.re) / 2) : ℂ)

end AKMW.External

end
