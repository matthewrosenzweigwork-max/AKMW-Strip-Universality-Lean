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
public import AKMW.Defs.AsymptoticallyTangent
public import AKMW.Defs.Branch
public import AKMW.Defs.ExpWeight
public import AKMW.Defs.FieldLap
public import AKMW.Defs.FreeSetting
public import AKMW.Defs.HasOneBranch
public import AKMW.Defs.HasTwoBranches
public import AKMW.Defs.IsClosestAtDepth
public import AKMW.Defs.Kfree
public import AKMW.Defs.Khard
public import AKMW.Defs.LocalDroplet
public import AKMW.Defs.LocalLimit
public import AKMW.Defs.Scale
public import AKMW.Provider.SingularRescaled

/-!
# `AKMW.singular_rescaled`

Source: `paper/tex/AKMW_Final.tex`, lines 720-742.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- N25 (720-742): the scale built from `ΔQ(a_N)`. -/
theorem singular_rescaled {hard : Prop} [Decidable hard]
    (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ hard))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀)
    {T : ℝ} (hT : 0 < T) {r : ℝ} (hr : 0 < r) {a : ℕ → ℂ}
    (ha : ∀ᶠ N in atTop, IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p
      (T * scale (fieldLap Q p) N) (a N)) {θ : ℕ → ℝ} (hθ : AsymptoticallyTangent θ τ) :
    let w : ℕ → ℂ → ℝ≥0∞ := fun N ↦ if hard then D.indicator (expWeight Q N) else expWeight Q N
    let K : ℂ → ℂ → ℂ := if hard then Khard T else Kfree T
    LocalLimit id w a (fun N ↦ scale (fieldLap Q (a N)) N) θ K {z | hard → |z.re| ≠ T} :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.singular_rescaled hset hp hc hB hT hr ha hθ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
