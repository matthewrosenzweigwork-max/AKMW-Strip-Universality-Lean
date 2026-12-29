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
public import AKMW.Defs.FT
public import AKMW.Defs.Gam
public import AKMW.Defs.Kfree
public import AKMW.Defs.Khard
public import AKMW.Provider.KernelMass

/-!
# `AKMW.kernel_mass`

Source: `paper/tex/AKMW_Final.tex`, lines 271-282.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- N11 (271-282). -/
theorem kernel_mass {T : ℝ} (hT : 0 < T) :
    Integrable (fun x : ℝ ↦ (Kfree T x x).re) ∧ ∫ x : ℝ, (Kfree T x x).re = 2 * T ∧
    IntegrableOn (fun x : ℝ ↦ (Khard T x x).re) (Icc (-T) T) ∧
    ∫ x in Icc (-T) T, (Khard T x x).re = 2 * T ∧
    (∀ t : ℝ, ∫ x : ℝ, gam (2 * x - t) = 1 / 2 ∧
      ∫ x in Icc (-T) T, gam (2 * x - t) = FT T t / 2) ∧
    ∀ x : ℝ, |x| ≤ T → (Kfree T x x).re < (Khard T x x).re :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.kernel_mass hT
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
