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
public import AKMW.Defs.Branch
public import AKMW.Defs.HasOneBranch
public import AKMW.Defs.HasTwoBranches
public import AKMW.Defs.IsClosestAtDepth
public import AKMW.Defs.Scale
import AKMW.Lib.Geometry.Center

/-!
# Proof of `AKMW.center_distance`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- N05 (130-141, 771-780). `m = 2` gives `N^{-1/4}` and `m = 3/2` gives `N^{-1/3}`. -/
theorem center_distance (hD : IsClosed D) {c : ℝ} (hc : 0 < c) {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) {T : ℝ} (hT : 0 < T)
    {A m : ℝ} (hA : 0 < A) (hm : 1 < m)
    (hw : Tendsto (fun y ↦ (fp y - fm y) / (A * y ^ m)) (𝓝[>] 0) (𝓝 1))
    {r : ℝ} (hr : 0 < r) {a : ℕ → ℂ} (ha : ∀ᶠ N in atTop,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (T * scale c N) (a N)) :
    Tendsto (fun N ↦ dist (a N) p / (2 * T * scale c N / A) ^ (1 / m)) atTop (𝓝 1) ∧
    Tendsto (fun N ↦ scale c N / dist (a N) p) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / (2 * m)) * dist (a N) p) atTop
      (𝓝 ((2 * T / (A * Real.sqrt c)) ^ (1 / m))) :=
  AKMW.Geometry.center_distance hD hc hB hT hA hm hw hr ha

end AKMW.Provider

end
