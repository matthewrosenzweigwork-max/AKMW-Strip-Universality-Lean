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
public import AKMW.Provider.FksKernel

/-!
# `AKMW.External.fks_kernel`

Source: `paper/tex/AKMW_Final.tex`, lines 296-297.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.External

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- The kernel (7) is `K_T^f`, `T = π α ν / 2`, up to a phase `g(z) conj (g w)` and a constant
factor. Here `z = (y₁ - i N Re Z₁)/α`, `w = (y₂ - i N Re Z₂)/α`. The factor `exp (i x (y₁ - y₂)/2)` of (7),
also such a phase for fixed `x`, is omitted. -/
theorem fks_kernel {α : ℝ} (hα : 0 < α) (ν : ℝ) (z w : ℂ) :
    α * (fksG α ν (α * (z + conj w) / 2) * (Real.exp (-z.re ^ 2 - w.re ^ 2) : ℂ)) =
      exp (I * (z.re * z.im : ℝ)) * conj (exp (I * (w.re * w.im : ℝ))) *
        Kfree (Real.pi * α * ν / 2) z w :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.External.fks_kernel hα ν z w
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW.External

end
-- FROZEN_ANCHOR_SUFFIX_END
