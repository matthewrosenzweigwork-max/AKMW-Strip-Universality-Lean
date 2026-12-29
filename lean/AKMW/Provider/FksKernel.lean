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
public import AKMW.Defs.ExtFksG
public import AKMW.Defs.Kfree
import AKMW.Lib.Fourier.ExtFree

/-!
# Proof of `AKMW.External.fks_kernel`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib/Fourier`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate
open AKMW.External

public section

namespace AKMW.Provider.External

/-- The kernel (7) is `K_T^f`, `T = π α ν / 2`, up to a phase `g(z) conj (g w)` and a constant
factor. Here `z = (y₁ - i N Re Z₁)/α`, `w = (y₂ - i N Re Z₂)/α`. The factor `exp (i x (y₁ - y₂)/2)` of (7),
also such a phase for fixed `x`, is omitted. -/
theorem fks_kernel {α : ℝ} (hα : 0 < α) (ν : ℝ) (z w : ℂ) :
    α * (fksG α ν (α * (z + conj w) / 2) * (Real.exp (-z.re ^ 2 - w.re ^ 2) : ℂ)) =
      exp (I * (z.re * z.im : ℝ)) * conj (exp (I * (w.re * w.im : ℝ))) *
        Kfree (Real.pi * α * ν / 2) z w :=
  Fourier.fks_kernel hα ν z w

end AKMW.Provider.External

end
