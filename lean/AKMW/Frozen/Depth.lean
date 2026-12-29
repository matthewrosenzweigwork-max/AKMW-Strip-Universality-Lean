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
public import AKMW.Defs.ArcSet
public import AKMW.Defs.Branch
public import AKMW.Defs.HasOneBranch
public import AKMW.Defs.HasTwoBranches
public import AKMW.Defs.IsClosestAtDepth
public import AKMW.Provider.Depth

/-!
# `AKMW.depth`

Source: `paper/tex/AKMW_Final.tex`, lines 587-597, 612-639.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- L1, `lem:depth` (587-597), with the exact equidistance shown in its proof (612-639). -/
theorem depth {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ} (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) {r : ℝ} (hr : 0 < r) :
    (∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∃ a, IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p δ a) ∧
    ∀ ε > 0, ∀ y₁ ∈ Ioo 0 y₀, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x y : ℝ,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p δ (p + τ * (x + y * I)) →
        δ ≤ ε * y ∧ |fp y - x - δ| ≤ ε * δ ∧ |fm y - x + δ| ≤ ε * δ ∧
        ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)),
          infDist (p + τ * (x + y * I)) (arcSet p τ f y₁) = δ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.depth hD hB hr
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
