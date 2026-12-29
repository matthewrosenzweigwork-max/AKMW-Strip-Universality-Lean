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
import AKMW.Lib.Geometry.Arcs

/-!
# Proof of `AKMW.singularity_arcs_regular`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- N22, addendum (657-662, 700-707): the arcs of an AKMW singularity are analytic for `y > 0`
with `f'' = O(1/y)`. -/
theorem singularity_arcs_regular (hD : IsClosed D) {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (h : IsConformalCusp D p ∧ HasOneBranch D p τ fm fp y₀ ∨
      IsDoublePoint D p ∧ HasTwoBranches D p τ fm fp y₀) :
    ∃ y₁ ∈ Ioo 0 y₀, ∃ C, ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)),
      AnalyticOnNhd ℝ f (Ioo 0 y₁) ∧ ∀ y ∈ Ioo 0 y₁, |deriv (deriv f) y| ≤ C / y :=
  AKMW.Geometry.singularity_arcs_regular hD h

end AKMW.Provider

end
