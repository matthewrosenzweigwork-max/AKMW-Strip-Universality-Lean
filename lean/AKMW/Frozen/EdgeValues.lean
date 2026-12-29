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
public import AKMW.Defs.Gam
public import AKMW.Defs.Kker
public import AKMW.Provider.EdgeValues

/-!
# `AKMW.edge_values`

Source: `paper/tex/AKMW_Final.tex`, lines 569-578.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- N21 (569-578). -/
theorem edge_values :
    Kker (Iic 0) 1 0 0 = 1 / 2 ∧
    ∫ t : ℝ in Iic 0, gam t / (∫ u : ℝ in Ioi t, gam u) = (Real.log 2 : ℂ) ∧
    Tendsto (fun x : ℝ ↦ (Kker (Iic 0) ⊤ x x).re) (𝓝[<] 0) (𝓝 (Real.log 2)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.edge_values
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
