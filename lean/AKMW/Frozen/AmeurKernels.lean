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
public import AKMW.Defs.ExtAmeurF
public import AKMW.Defs.ExtAmeurHsh
public import AKMW.Defs.Ginibre
public import AKMW.Defs.Kfree
public import AKMW.Defs.Khard
public import AKMW.Provider.AmeurKernels

/-!
# `AKMW.External.ameur_kernels`

Source: `paper/tex/AKMW_Final.tex`, lines 310-321.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.External

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- `(ζ, η) = (iz, iw)` turns Ameur's two kernels into `K_T^f` and `K_T^h`, for `T = a`.
In Ameur's theorems `a = a(p) = π c(p) σ_V(p)`, which is his definition of the height (319). -/
theorem ameur_kernels (T : ℝ) (z w : ℂ) :
    ginibre (I * z) (I * w) * ameurF T ((I * z - conj (I * w)) / I) = Kfree T z w ∧
    ameurHsh T (I * z) (I * w) = Khard T z w :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.External.ameur_kernels T z w
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW.External

end
-- FROZEN_ANCHOR_SUFFIX_END
