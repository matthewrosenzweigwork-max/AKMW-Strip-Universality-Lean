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
public import AKMW.Defs.ExtAksB
public import AKMW.Defs.ExtAksR
public import AKMW.Defs.ExtCwPsi
public import AKMW.Defs.ExtErfcC
public import AKMW.Defs.ExtHwErf
public import AKMW.Defs.Ginibre
public import AKMW.Defs.Kker
public import AKMW.Provider.EdgeKernels

/-!
# `AKMW.External.edge_kernels`

Source: `paper/tex/AKMW_Final.tex`, lines 535-541.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.External

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- 535-541: the half-plane kernels are the limits found in the three papers. -/
theorem edge_kernels (z w : ℂ) :
    Kker (Iic 0) 1 z w = ginibre z w * hwErf (z + conj w) ∧
    Kker (Iic 0) 1 z w = ginibre z w * (erfcC ((z + conj w) / (Real.sqrt 2 : ℝ)) / 2) ∧
    (z.re ≤ 0 → w.re ≤ 0 → Kker (Iic 0) ⊤ z w = ginibre z w * cwPsi (z + conj w)) ∧
    (∀ lam : ℝ≥0∞, lam ≠ 0 → lam ≠ ⊤ → Kker (Iic 0) lam z z = (aksR lam.toReal z : ℂ)) ∧
    ∀ lam : ℝ≥0∞, lam ≠ 0 → lam ≠ ⊤ → Kker (Iic 0) lam z w =
      ginibre z w * aksB lam.toReal (z + conj w) *
        (Real.exp ((1 - lam.toReal) * (max z.re 0 ^ 2 + max w.re 0 ^ 2)) : ℂ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.External.edge_kernels z w
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW.External

end
-- FROZEN_ANCHOR_SUFFIX_END
