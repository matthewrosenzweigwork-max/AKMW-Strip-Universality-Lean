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
public import AKMW.Defs.FreeSetting
public import AKMW.Defs.IsC2On
public import AKMW.Provider.DensityInterior

/-!
# `AKMW.density_interior`

Source: `paper/tex/AKMW_Final.tex`, lines 91-92.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- N01 (91-92): `dσ = ΔQ dA` in the interior of `D` wherever `Q` is `C²`. -/
theorem density_interior (hset : FreeSetting Q σ D) {U : Set ℂ} (hU : IsC2On Q U)
    (hUD : U ⊆ interior D) :
    (∀ z ∈ U, 0 ≤ fieldLap Q z) ∧
      σ.restrict U = (area.restrict U).withDensity fun z ↦ ENNReal.ofReal (fieldLap Q z) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.density_interior hset hU hUD
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
