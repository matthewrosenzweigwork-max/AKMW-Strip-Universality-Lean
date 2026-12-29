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
public import AKMW.Defs.FieldLap
public import AKMW.Defs.IsC2On
public import AKMW.Defs.Scale
public import AKMW.Defs.VN
public import AKMW.Provider.VNTendsto

/-!
# `AKMW.VN_tendsto`

Source: `paper/tex/AKMW_Final.tex`, lines 958-970.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- N39 (958-970). -/
theorem VN_tendsto {U : Set ℂ} (hU : IsC2On Q U) (hp : p ∈ U) (hc : 0 < fieldLap Q p)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) :
    TendstoLocallyUniformly (fun N ↦ VN Q N (a N) (scale (fieldLap Q p) N) (θ N))
      (fun z ↦ ‖z‖ ^ 2) atTop :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.VN_tendsto hU hp hc ha θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
