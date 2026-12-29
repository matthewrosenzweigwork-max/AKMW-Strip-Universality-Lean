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
public import AKMW.Defs.FTh
public import AKMW.Defs.Kfree
public import AKMW.Defs.Khard
public import AKMW.Defs.Strip
public import AKMW.Lib.Fourier.StripKernel

/-!
# Proof of `AKMW.onePoint`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib/Fourier`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- N35 (157-186): the one-point functions of the two conjectures, with `J = [-2T, 2T]`. -/
theorem onePoint (T : ℝ) (z : ℂ) :
    Kfree T z z = FT T ((2 * z.re : ℝ) : ℂ) ∧
    Khard T z z = (strip (Icc (-T) T)).indicator (fun z ↦ FTh T ((2 * z.re : ℝ) : ℂ)) z :=
  Fourier.onePoint T z

end AKMW.Provider

end
