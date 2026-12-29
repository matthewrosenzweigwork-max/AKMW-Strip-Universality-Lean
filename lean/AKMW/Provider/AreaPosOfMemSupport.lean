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
public import AKMW.Defs.LocalDroplet
import AKMW.Lib.Geometry.Mass

/-!
# Proof of `AKMW.area_pos_of_mem_support`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- In the unrestricted problem, or if `p ∈ supp σ`, `D` has positive area near `p` (674-676). -/
theorem area_pos_of_mem_support (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hs : p ∈ σ.support) (hc : 0 < fieldLap Q p) {r : ℝ} (hr : 0 < r) :
    0 < area (D ∩ ball p r) :=
  AKMW.Geometry.area_pos_of_mem_support hset hp hs hc hr

end AKMW.Provider

end
