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
public import AKMW.Defs.Kfree
public import AKMW.Defs.Khard
public import AKMW.Provider.KernelTranslate

/-!
# `AKMW.kernel_translate`

Source: `paper/tex/AKMW_Final.tex`, lines 267-271.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- N10 (267-271). -/
theorem kernel_translate {K : ℂ → ℂ → ℂ} {T : ℝ} (hK : K = Kfree T ∨ K = Khard T) (h : ℝ) :
    (∀ z w, K (z + I * h) (w + I * h) = exp (-(I * h * z.re)) * exp (I * h * w.re) * K z w) ∧
    ∀ (k : ℕ) (z : Fin k → ℂ), detK K k (fun i ↦ z i + I * h) = detK K k z :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.kernel_translate hK h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
