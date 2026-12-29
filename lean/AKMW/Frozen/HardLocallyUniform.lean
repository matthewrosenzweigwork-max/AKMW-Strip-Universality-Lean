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
public import AKMW.Defs.DetK
public import AKMW.Defs.FieldLap
public import AKMW.Defs.FreeSetting
public import AKMW.Defs.IsStripInterval
public import AKMW.Defs.KPoint
public import AKMW.Defs.Kker
public import AKMW.Defs.LocalDroplet
public import AKMW.Defs.RescaledSet
public import AKMW.Defs.Scale
public import AKMW.Defs.Strip
public import AKMW.Defs.Weight
public import AKMW.Provider.HardLocallyUniform

/-!
# `AKMW.hard_locally_uniform`

Source: `paper/tex/AKMW_Final.tex`, lines 524-530, 1636-1641.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- N18 (524-530, 1636-1641): hard confinement, local uniform convergence off the walls. -/
theorem hard_locally_uniform (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p))
    (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (hind : TendstoLocallyUniformlyOn
      (fun N ↦ (rescaledSet D (a N) (scale (fieldLap Q p) N) (θ N)).indicator fun _ ↦ (1 : ℝ))
      ((strip S).indicator fun _ ↦ 1) atTop (frontier (strip S))ᶜ) (k : ℕ) (hk : 1 ≤ k) :
    TendstoLocallyUniformlyOn (fun N ↦ kPoint (weight Q σ D N ⊤) N (a N)
      (scale (fieldLap Q p) N) (θ N) k) (detK (Kker S ⊤) k) atTop
      {z | ∀ i, z i ∉ frontier (strip S)} :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.hard_locally_uniform hset hp hc ha θ hS hind k hk
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
