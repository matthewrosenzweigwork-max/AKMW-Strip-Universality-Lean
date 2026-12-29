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
public import AKMW.Defs.ConvergesInArea
public import AKMW.Defs.FieldLap
public import AKMW.Defs.FreeSetting
public import AKMW.Defs.IsOrthonormalPoly
public import AKMW.Defs.IsStripInterval
public import AKMW.Defs.LN
public import AKMW.Defs.Lker
public import AKMW.Defs.LocalDroplet
public import AKMW.Defs.RescaledSet
public import AKMW.Defs.Scale
public import AKMW.Defs.Strip
public import AKMW.Defs.Weight
public import AKMW.Provider.KernelConvergence

/-!
# `AKMW.kernel_convergence`

Source: `paper/tex/AKMW_Final.tex`, lines 1548-1604.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- N30 (1548-1604), with existence of the orthonormal bases. -/
theorem kernel_convergence {lam : ℕ → ℝ≥0∞} {lamInf : ℝ≥0∞}
    (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ N, lam N = ⊤))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p))
    (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun N ↦ rescaledSet D (a N) (scale (fieldLap Q p) N) (θ N)) (strip S))
    (hpos : ∀ N, lam N ≠ 0) (hlam : Tendsto lam atTop (𝓝 lamInf)) :
    (∀ N, 1 ≤ N → ∃ P, IsOrthonormalPoly (weight Q σ D N (lam N)) N P) ∧
    ∀ P : ∀ N, Fin N → Polynomial ℂ,
      (∀ N, 1 ≤ N → IsOrthonormalPoly (weight Q σ D N (lam N)) N (P N)) →
      TendstoLocallyUniformly
        (fun N (x : ℂ × ℂ) ↦ LN Q N (a N) (scale (fieldLap Q p) N) (θ N) (P N) x.1 x.2)
        (fun x ↦ Lker S lamInf x.1 x.2) atTop :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.kernel_convergence hset hp hc ha θ hS harea hpos hlam
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
