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
public import AKMW.Defs.Area
public import AKMW.Defs.ExpWeight
public import AKMW.Defs.FreeSetting
public import AKMW.Defs.Gibbs
public import AKMW.Defs.IsDoublePoint
public import AKMW.Defs.LocalDroplet
public import AKMW.Defs.SegField
public import AKMW.Defs.SegSet
import AKMW.Lib.Examples.Segment

/-!
# Proof of `AKMW.segment_example`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- Proof of `AKMW.segment_example`. -/
theorem segment_example :
    FreeSetting segField (area.restrict (closedBall 2 1)) (closedBall 2 1) ∧
    LocalDroplet segField (area.restrict (closedBall 2 1)) segSet ∧
    IsDoublePoint segSet 0 ∧ (0 : ℂ) ∉ (area.restrict (closedBall (2 : ℂ) 1)).support ∧
    (∀ r, 0 < r → r ≤ 1 → ball (0 : ℂ) r \ segSet =
      (ball 0 r ∩ {z | 0 < z.im}) ∪ (ball 0 r ∩ {z | z.im < 0})) ∧
    (∀ r, 0 < r → r ≤ 1 → interior segSet ∩ ball (0 : ℂ) r = ∅) ∧
    ∀ N, gibbs (segSet.indicator (expWeight segField N)) N =
      gibbs ((closedBall (2 : ℂ) 1).indicator (expWeight segField N)) N := by
  refine ⟨AKMW.Examples.freeSetting_segment, AKMW.Examples.localDroplet_segment,
    AKMW.Examples.isDoublePoint_segSet, ?_, fun r _ hr ↦ AKMW.Examples.ball_sdiff_segSet hr,
    fun r _ hr ↦ AKMW.Examples.interior_segSet_inter hr, AKMW.Examples.gibbs_segSet⟩
  rw [AKMW.Examples.support_area_closedBall, mem_closedBall, dist_eq_norm, zero_sub, norm_neg,
    Complex.norm_two]
  norm_num

end AKMW.Provider

end
