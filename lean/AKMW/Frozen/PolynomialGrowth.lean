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
public import AKMW.Defs.Area
public import AKMW.Defs.ConvergesInArea
public import AKMW.Defs.ExpWeight
public import AKMW.Defs.FieldLap
public import AKMW.Defs.FreeSetting
public import AKMW.Defs.IsStripInterval
public import AKMW.Defs.LocalDroplet
public import AKMW.Defs.MLim
public import AKMW.Defs.PsiLim
public import AKMW.Defs.PsiN
public import AKMW.Defs.Pull
public import AKMW.Defs.RescaledSet
public import AKMW.Defs.Scale
public import AKMW.Defs.Strip
public import AKMW.Defs.Weight
public import AKMW.Provider.PolynomialGrowth

/-!
# `AKMW.polynomial_growth`

Source: `paper/tex/AKMW_Final.tex`, lines 1089-1104.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- P1, `prop:compact` (1089-1104). -/
theorem polynomial_growth (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p))
    (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun N ↦ rescaledSet D (a N) (scale (fieldLap Q p) N) (θ N)) (strip S)) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
      (∀ K : Set ℂ, IsCompact K → ∀ᶠ N : ℕ in atTop, ∀ P : Polynomial ℂ, P.degree < N →
        ∫⁻ Z in D, ‖P.eval Z‖ₑ ^ 2 * expWeight Q N Z ∂area ≤ 1 → ∀ z ∈ K,
          ‖pull Q N (a N) (scale (fieldLap Q p) N) (θ N) P z‖ *
            Real.exp (-PsiN Q σ N (a N) (scale (fieldLap Q p) N) (θ N) z / 2) ≤
              C * (2 + ‖z‖) ^ A) ∧
      ∀ (lam : ℕ → ℝ≥0∞) (lamInf : ℝ≥0∞),
        (FreeSetting Q σ D ∨ ∀ N, lam N = ⊤) → (∀ N, lam N ≠ 0) →
        Tendsto lam atTop (𝓝 lamInf) →
        ∀ P : ℕ → Polynomial ℂ, (∀ N, (P N).degree < N) →
          (∀ N, ∫⁻ Z, ‖(P N).eval Z‖ₑ ^ 2 * weight Q σ D N (lam N) Z ∂area ≤ 1) →
          (∀ n : ℕ → ℕ, StrictMono n → ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ f : ℂ → ℂ,
            TendstoLocallyUniformly (fun i ↦ pull Q (n (j i)) (a (n (j i)))
              (scale (fieldLap Q p) (n (j i))) (θ (n (j i))) (P (n (j i)))) f atTop) ∧
          ∀ n : ℕ → ℕ, StrictMono n → ∀ f : ℂ → ℂ,
            TendstoLocallyUniformly (fun i ↦ pull Q (n i) (a (n i))
              (scale (fieldLap Q p) (n i)) (θ (n i)) (P (n i))) f atTop →
            Differentiable ℂ f ∧
            (∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A) ∧
            ∫⁻ z, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lamInf z) ∂area ≤ 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.polynomial_growth hset hp hc ha θ hS harea
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
