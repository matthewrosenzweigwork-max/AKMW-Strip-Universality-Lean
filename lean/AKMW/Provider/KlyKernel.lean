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
public import AKMW.Defs.ExtKlyLimit
public import AKMW.Defs.Kfree
import AKMW.Lib.Fourier.ExtErf

/-!
# Proof of `AKMW.External.kly_kernel`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib/Fourier`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate
open AKMW.External

public section

namespace AKMW.Provider.External

/-- Centering midway between the two arcs gives `K_T^f`, and every `T > 0` occurs. No phase is needed:
`klyLimit` is the right side of their limit, and their phase stands on the left. They exclude `Y = 0`. -/
theorem kly_kernel {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (∀ (Y : ℝ) (ν η : ℂ), (Real.pi * (a * (a + 2 * Real.sqrt c)) : ℝ) *
        klyLimit a c (-((a + Real.sqrt c) + Real.sqrt c) * Y ^ 2 / 2) Y ν η =
      Kfree (((a + Real.sqrt c) - Real.sqrt c) * Y ^ 2 / (2 * Real.sqrt 2)) ν η) ∧
    ∀ T > 0, ∃ Y > 0, ((a + Real.sqrt c) - Real.sqrt c) * Y ^ 2 / (2 * Real.sqrt 2) = T :=
  Fourier.kly_kernel ha hc

end AKMW.Provider.External

end
