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
public import AKMW.Defs.ExtAcvK
public import AKMW.Defs.Kfree
public import AKMW.Provider.AcvKernel

/-!
# `AKMW.External.acv_kernel`

Source: `paper/tex/AKMW_Final.tex`, lines 298-299.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.External

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- 298-299: `K_weak` is `K_T^f`, `T = π α / 2`, up to a phase. The factor `π α²` is the change of
scale, with Lebesgue measure replaced by `dA`. -/
theorem acv_kernel {α : ℝ} (hα : 0 < α) (z w : ℂ) :
    (Real.pi * α ^ 2 : ℝ) * acvK α (I * α * z) (I * α * w) =
      exp (I * (z.re * z.im : ℝ)) * conj (exp (I * (w.re * w.im : ℝ))) *
        Kfree (Real.pi * α / 2) z w :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.External.acv_kernel hα z w
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW.External

end
-- FROZEN_ANCHOR_SUFFIX_END
