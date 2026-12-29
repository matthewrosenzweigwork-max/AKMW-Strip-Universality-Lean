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
public import AKMW.Defs.ExpWeight
public import AKMW.Defs.FieldLap
public import AKMW.Defs.FreeSetting
public import AKMW.Defs.HasOneBranch
public import AKMW.Defs.HasTwoBranches
public import AKMW.Defs.IsClosestAtDepth
public import AKMW.Defs.IsConformalCusp
public import AKMW.Defs.IsDoublePoint
public import AKMW.Defs.IsLocalBranch
public import AKMW.Defs.Kfree
public import AKMW.Defs.Khard
public import AKMW.Defs.LocalDroplet
public import AKMW.Defs.LocalLimit
public import AKMW.Defs.Scale
public import AKMW.Provider.AkmwUniversality

/-!
# `AKMW.akmw_universality`

Source: `paper/tex/AKMW_Final.tex`, lines 218-241, 221-223.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- T1c and T1d, `th:akmw` (218-241) in the terms of AKMW: near a conformal cusp or a double point
the boundary arcs are tangent to one direction `iτ`, and, for every local branch `B`, every `T > 0` and every
choice of closest points and tangent angles, the free and the hard limits hold. For a local droplet
with a double point, `p ∈ supp σ` is assumed (221-223). -/
theorem akmw_universality (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (hp : p ∈ frontier D)
    (hc : 0 < fieldLap Q p)
    (hsing : IsConformalCusp D p ∨ IsDoublePoint D p ∧ (FreeSetting Q σ D ∨ p ∈ σ.support)) :
    ∃ (τ : ℂ) (fm fp : ℝ → ℝ) (y₀ : ℝ),
      (IsConformalCusp D p ∧ HasOneBranch D p τ fm fp y₀ ∨
        IsDoublePoint D p ∧ HasTwoBranches D p τ fm fp y₀) ∧
      ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, (∃ B, IsLocalBranch D p r B) ∧
      ∀ B, IsLocalBranch D p r B → ∀ T > 0,
        (∀ᶠ N in atTop, ∃ a, IsClosestAtDepth B D p (T * scale (fieldLap Q p) N) a) ∧
        ∀ a : ℕ → ℂ, (∀ᶠ N in atTop,
            IsClosestAtDepth B D p (T * scale (fieldLap Q p) N) (a N)) →
          ∀ θ : ℕ → ℝ, AsymptoticallyTangent θ τ →
            (FreeSetting Q σ D → LocalLimit id (fun N ↦ expWeight Q N) a
              (fun N ↦ scale (fieldLap Q p) N) θ (Kfree T) univ) ∧
            LocalLimit id (fun N ↦ D.indicator (expWeight Q N)) a
              (fun N ↦ scale (fieldLap Q p) N) θ (Khard T) {z | |z.re| ≠ T} :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.akmw_universality hset hp hc hsing
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
