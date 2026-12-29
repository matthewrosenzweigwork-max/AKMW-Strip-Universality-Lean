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
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import AKMW.Defs.Area
public import AKMW.Defs.ConvergesInArea
public import AKMW.Defs.FieldLap
public import AKMW.Defs.FreeSetting
public import AKMW.Defs.IsStripInterval
public import AKMW.Defs.Kker
public import AKMW.Defs.LocalDroplet
public import AKMW.Defs.ProcessLaw
public import AKMW.Defs.RescaledSet
public import AKMW.Defs.Scale
public import AKMW.Defs.Strip
public import AKMW.Defs.Weight
public import AKMW.Provider.LaplaceFunctionalTendsto

/-!
# `AKMW.laplace_functional_tendsto`

Source: `paper/tex/AKMW_Final.tex`, lines 1684-1688.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- S4 (1684-1688): convergence of the Laplace functionals on nonnegative functions in `C_c(ℂ)`,
in the setting of T2, for the determinantal law `P` with kernel `K_λ`. -/
theorem laplace_functional_tendsto {lam : ℕ → ℝ≥0∞} {lamInf : ℝ≥0∞}
    (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ N, lam N = ⊤))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p))
    (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun N ↦ rescaledSet D (a N) (scale (fieldLap Q p) N) (θ N)) (strip S))
    (hpos : ∀ N, lam N ≠ 0) (hlam : Tendsto lam atTop (𝓝 lamInf))
    {P : Measure (TauCeti.PointMeasure ℂ)}
    (hP : TauCeti.IsDeterminantal P id (Kker S lamInf) area)
    {h : ℂ → ℝ} (hh : Continuous h) (hhc : HasCompactSupport h) (hh0 : ∀ z, 0 ≤ h z) :
    Tendsto (fun N ↦ ∫ ξ : TauCeti.PointMeasure ℂ, Real.exp (-∫ z, h z ∂(ξ : Measure ℂ))
        ∂processLaw (weight Q σ D N (lam N)) N (a N) (scale (fieldLap Q p) N) (θ N))
      atTop (𝓝 (∫ ξ : TauCeti.PointMeasure ℂ, Real.exp (-∫ z, h z ∂(ξ : Measure ℂ)) ∂P)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.laplace_functional_tendsto hset hp hc ha θ hS harea hpos hlam hP hh hhc hh0
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
