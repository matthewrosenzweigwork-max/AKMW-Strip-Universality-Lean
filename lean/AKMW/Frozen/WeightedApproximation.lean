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
public import AKMW.Defs.FieldLap
public import AKMW.Defs.FreeSetting
public import AKMW.Defs.Freq
public import AKMW.Defs.IsStripInterval
public import AKMW.Defs.LocalDroplet
public import AKMW.Defs.MN
public import AKMW.Defs.PsiN
public import AKMW.Defs.Pull
public import AKMW.Defs.RescaledSet
public import AKMW.Defs.Scale
public import AKMW.Defs.Strip
public import AKMW.Defs.Transform
public import AKMW.Defs.Weight
public import AKMW.Provider.WeightedApproximation

/-!
# `AKMW.weighted_approximation`

Source: `paper/tex/AKMW_Final.tex`, lines 1434-1448.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- L6, `lem:approx` (1434-1448). -/
theorem weighted_approximation {lam : ℕ → ℝ≥0∞}
    (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ N, lam N = ⊤))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p))
    (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun N ↦ rescaledSet D (a N) (scale (fieldLap Q p) N) (θ N)) (strip S))
    (hpos : ∀ N, lam N ≠ 0)
    {χ : ℝ → ℂ → ℝ} {Cχ : ℝ} (hχ : ∀ R > 0, ContDiff ℝ (⊤ : ℕ∞) (χ R) ∧
      (∀ z ∈ ball (0 : ℂ) R, χ R z = 1) ∧ tsupport (χ R) ⊆ ball 0 (2 * R) ∧
      (∀ z, 0 ≤ χ R z ∧ χ R z ≤ 1) ∧ ∀ z, ‖fderiv ℝ (χ R) z‖ ≤ Cχ / R) :
    ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ᶠ N : ℕ in atTop, ∀ b : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) b →
      HasCompactSupport b → tsupport b ⊆ freq S → ∃ P : Polynomial ℂ, P.degree < N ∧
        ∫⁻ z, ‖pull Q N (a N) (scale (fieldLap Q p) N) (θ N) P z - χ R z * transform S b z‖ₑ ^ 2 *
            ENNReal.ofReal (Real.exp (-PsiN Q σ N (a N) (scale (fieldLap Q p) N) (θ N) z)) ∂area ≤
          ENNReal.ofReal C * ∫⁻ z in {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R}, ‖transform S b z‖ₑ ^ 2 *
            ENNReal.ofReal (Real.exp (-PsiN Q σ N (a N) (scale (fieldLap Q p) N) (θ N) z)) ∂area ∧
        ∫⁻ z, ‖pull Q N (a N) (scale (fieldLap Q p) N) (θ N) P z - χ R z * transform S b z‖ₑ ^ 2 *
            MN Q (weight Q σ D N (lam N)) N (a N) (scale (fieldLap Q p) N) (θ N) z ∂area ≤
          ENNReal.ofReal C * ∫⁻ z in {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R}, ‖transform S b z‖ₑ ^ 2 *
            ENNReal.ofReal (Real.exp (-PsiN Q σ N (a N) (scale (fieldLap Q p) N) (θ N) z)) ∂area :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.weighted_approximation hset hp hc ha θ hS harea hpos hχ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
