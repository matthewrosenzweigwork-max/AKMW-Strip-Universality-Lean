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
public import AKMW.Defs.ConvergesInArea
public import AKMW.Defs.FieldLap
public import AKMW.Defs.IsStripInterval
public import AKMW.Defs.LocalDroplet
public import AKMW.Defs.RescaledSet
public import AKMW.Defs.Scale
public import AKMW.Defs.Strip
public import AKMW.Provider.MemSupportOfArea

/-!
# `AKMW.mem_support_of_area`

Source: `paper/tex/AKMW_Final.tex`, lines 435-441.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- N13 (435-441). -/
theorem mem_support_of_area (h : LocalDroplet Q σ D) (hp : p ∈ frontier D)
    (hc : 0 < fieldLap Q p) {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) {S : Set ℝ}
    (hS : IsStripInterval S) (harea : ConvergesInArea
      (fun N ↦ rescaledSet D (a N) (scale (fieldLap Q p) N) (θ N)) (strip S)) : p ∈ σ.support :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.mem_support_of_area h hp hc ha θ hS harea
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
