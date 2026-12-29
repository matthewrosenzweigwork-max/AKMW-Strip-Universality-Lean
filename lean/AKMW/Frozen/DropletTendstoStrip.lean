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
public import AKMW.Defs.ConvergesInArea
public import AKMW.Defs.HasOneBranch
public import AKMW.Defs.HasTwoBranches
public import AKMW.Defs.IsClosestAtDepth
public import AKMW.Defs.RescaledSet
public import AKMW.Defs.Strip
public import AKMW.Provider.DropletTendstoStrip

/-!
# `AKMW.droplet_tendsto_strip`

Source: `paper/tex/AKMW_Final.tex`, lines 126-128, 686-691.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- N04 (126-128, 686-691): local convergence of the rescaled droplet to `Σ_T`. -/
theorem droplet_tendsto_strip (hD : IsClosed D) {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) {T : ℝ} (hT : 0 < T)
    {r : ℝ} (hr : 0 < r) {s : ℕ → ℝ} (hs : ∀ N, 0 < s N) (hs0 : Tendsto s atTop (𝓝 0))
    {a : ℕ → ℂ} (ha : ∀ᶠ N in atTop,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (T * s N) (a N))
    {θ : ℕ → ℝ} (hθ : AsymptoticallyTangent θ τ) :
    TendstoLocallyUniformlyOn (fun N ↦ (rescaledSet D (a N) (s N) (θ N)).indicator fun _ ↦ (1 : ℝ))
      ((strip (Icc (-T) T)).indicator fun _ ↦ 1) atTop (frontier (strip (Icc (-T) T)))ᶜ ∧
    ConvergesInArea (fun N ↦ rescaledSet D (a N) (s N) (θ N)) (strip (Icc (-T) T)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.droplet_tendsto_strip hD hB hT hr hs hs0 ha hθ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
