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
public import AKMW.Defs.HasOneBranch
public import AKMW.Defs.HasTwoBranches
public import AKMW.Defs.IsConformalCusp
public import AKMW.Defs.IsDoublePoint
public import AKMW.Provider.SingularityArcsRegular

/-!
# `AKMW.singularity_arcs_regular`

Source: `paper/tex/AKMW_Final.tex`, lines 657-662, 700-707.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- N22, addendum (657-662, 700-707): the arcs of an AKMW singularity are analytic for `y > 0`
with `f'' = O(1/y)`. -/
theorem singularity_arcs_regular (hD : IsClosed D) {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (h : IsConformalCusp D p ∧ HasOneBranch D p τ fm fp y₀ ∨
      IsDoublePoint D p ∧ HasTwoBranches D p τ fm fp y₀) :
    ∃ y₁ ∈ Ioo 0 y₀, ∃ C, ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)),
      AnalyticOnNhd ℝ f (Ioo 0 y₁) ∧ ∀ y ∈ Ioo 0 y₁, |deriv (deriv f) y| ≤ C / y :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.singularity_arcs_regular hD h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
