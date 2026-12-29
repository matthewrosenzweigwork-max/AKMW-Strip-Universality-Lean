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
public import AKMW.Defs.IsStripInterval
public import AKMW.Defs.LocalDroplet
public import AKMW.Defs.MLim
public import AKMW.Defs.MN
public import AKMW.Defs.PsiLim
public import AKMW.Defs.PsiN
public import AKMW.Defs.RescaledSet
public import AKMW.Defs.Scale
public import AKMW.Defs.Strip
public import AKMW.Defs.Weight
public import AKMW.Provider.LimitPotential

/-!
# `AKMW.limit_potential`

Source: `paper/tex/AKMW_Final.tex`, lines 972-981.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- L3, `lem:limit` (972-981). -/
theorem limit_potential {lam : ℕ → ℝ≥0∞} {lamInf : ℝ≥0∞}
    (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ N, lam N = ⊤))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p))
    (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun N ↦ rescaledSet D (a N) (scale (fieldLap Q p) N) (θ N)) (strip S))
    (hpos : ∀ N, lam N ≠ 0) (hlam : Tendsto lam atTop (𝓝 lamInf)) :
    TendstoLocallyUniformly (fun N ↦ PsiN Q σ N (a N) (scale (fieldLap Q p) N) (θ N))
      (PsiLim S) atTop ∧
    (∀ C : Set ℂ, IsCompact C → Tendsto (fun N ↦ ∫⁻ z in C,
      ‖(MN Q (weight Q σ D N (lam N)) N (a N) (scale (fieldLap Q p) N) (θ N) z).toReal -
        mLim S lamInf z‖ₑ ∂area) atTop (𝓝 0)) ∧
    (∀ C : Set ℂ, IsCompact C → (∀ᶠ N in atTop, IntegrableOn (fun z ↦
      (MN Q (weight Q σ D N (lam N)) N (a N) (scale (fieldLap Q p) N) (θ N) z).toReal) C area) ∧
      IntegrableOn (mLim S lamInf) C area) ∧
    (lamInf ≠ ⊤ → TendstoLocallyUniformly (fun N z ↦
      (MN Q (weight Q σ D N (lam N)) N (a N) (scale (fieldLap Q p) N) (θ N) z).toReal)
      (mLim S lamInf) atTop) ∧
    ∀ C : Set ℂ, IsCompact C → ∃ B : ℝ, ∀ᶠ N in atTop, ∀ᵐ z ∂area.restrict C,
      MN Q (weight Q σ D N (lam N)) N (a N) (scale (fieldLap Q p) N) (θ N) z ≤ ENNReal.ofReal B :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.limit_potential hset hp hc ha θ hS harea hpos hlam
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
