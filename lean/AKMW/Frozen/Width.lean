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
public import AKMW.Defs.FreeSetting
public import AKMW.Defs.HasOneBranch
public import AKMW.Defs.HasTwoBranches
public import AKMW.Defs.Kker
public import AKMW.Defs.LocalDroplet
public import AKMW.Defs.LocalLimit
public import AKMW.Defs.Scale
public import AKMW.Defs.Weight
public import AKMW.Provider.Width

/-!
# `AKMW.width`

Source: `paper/tex/AKMW_Final.tex`, lines 749-757.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- C1, `cor:width` (749-757). -/
theorem width {lam : ℕ → ℝ≥0∞} {lamInf : ℝ≥0∞}
    (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ N, lam N = ⊤))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀)
    {A m α u : ℝ} (hA : 0 < A) (hm : 1 < m) (hα : 0 < α)
    (hw : Tendsto (fun y ↦ (fp y - fm y) / (A * y ^ m)) (𝓝[>] 0) (𝓝 1))
    {x y : ℕ → ℝ}
    (hy : Tendsto (fun N ↦ y N / scale (fieldLap Q p) N ^ (1 / m)) atTop (𝓝 α))
    (hx : Tendsto (fun N ↦ (x N - (fp (y N) + fm (y N)) / 2) / scale (fieldLap Q p) N)
      atTop (𝓝 u))
    (hpos : ∀ N, lam N ≠ 0) (hlam : Tendsto lam atTop (𝓝 lamInf))
    {θ : ℝ} (hθ : exp (θ * I) = τ) :
    let S := Icc (-(A * α ^ m / 2) - u) (A * α ^ m / 2 - u)
    let a := fun N ↦ p + τ * (x N + y N * I)
    LocalLimit id (fun N ↦ weight Q σ D N (lam N)) a (fun N ↦ scale (fieldLap Q p) N) (fun _ ↦ θ) (Kker S lamInf)
      {_z | lamInf ≠ ⊤} :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.width hset hp hc hB hA hm hα hw hy hx hpos hlam hθ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
