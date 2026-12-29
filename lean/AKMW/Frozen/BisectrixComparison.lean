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
public import AKMW.Provider.BisectrixComparison

/-!
# `AKMW.bisectrix_comparison`

Source: `paper/tex/AKMW_Final.tex`, lines 698-718.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- N24 (698-718): the tip is seen in the direction `-iτ`; nearest points on both arcs are
unique and depend smoothly on the center; the two distances are `C¹` at the center and
`∇(d₋ - d₊) → (2, 0)`; the tangent of `{d₋ = d₊}` tends to the vertical. That `a_n` lies on this
set is the equidistance clause of `depth`. -/
theorem bisectrix_comparison (hD : IsClosed D) {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀)
    {y₁ C : ℝ} (hy₁ : y₁ ∈ Ioo 0 y₀) (hreg : ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)),
      AnalyticOnNhd ℝ f (Ioo 0 y₁) ∧ ∀ y ∈ Ioo 0 y₁, |deriv (deriv f) y| ≤ C / y)
    {r : ℝ} (hr : 0 < r) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    {a : ℕ → ℂ} (ha : ∀ᶠ n in atTop,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (δ n) (a n)) :
    Tendsto (fun n ↦ (p - a n) / dist p (a n)) atTop (𝓝 (-(I * τ))) ∧
    (∀ᶠ n in atTop, ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)),
      (∃! b, b ∈ arcSet p τ f y₁ ∧ dist (a n) b = infDist (a n) (arcSet p τ f y₁)) ∧
      ContDiffAt ℝ 1 (fun z ↦ infDist z (arcSet p τ f y₁)) (a n) ∧
      ∃ g : ℂ → ℂ, ContDiffAt ℝ (⊤ : ℕ∞) g (a n) ∧ ∀ᶠ z in 𝓝 (a n), g z ∈ arcSet p τ f y₁ ∧
        ∀ b ∈ arcSet p τ f y₁, b ≠ g z → dist z (g z) < dist z b) ∧
    Tendsto (fun n ↦ fderiv ℝ (fun z ↦ infDist z (arcSet p τ fm y₁) -
      infDist z (arcSet p τ fp y₁)) (a n) τ) atTop (𝓝 2) ∧
    Tendsto (fun n ↦ fderiv ℝ (fun z ↦ infDist z (arcSet p τ fm y₁) -
      infDist z (arcSet p τ fp y₁)) (a n) (I * τ)) atTop (𝓝 0) ∧
    ∀ v : ℕ → ℂ, (∀ n, ‖v n‖ = 1) → (∀ᶠ n in atTop, fderiv ℝ (fun z ↦
      infDist z (arcSet p τ fm y₁) - infDist z (arcSet p τ fp y₁)) (a n) (v n) = 0) →
      Tendsto (fun n ↦ v n ^ 2) atTop (𝓝 (-(τ ^ 2))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.bisectrix_comparison hD hB hy₁ hreg hr hδ hδ0 ha
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
