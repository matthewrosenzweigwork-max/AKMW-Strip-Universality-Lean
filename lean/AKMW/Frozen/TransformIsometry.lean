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
public import AKMW.Defs.Area
public import AKMW.Defs.BnormSq
public import AKMW.Defs.Freq
public import AKMW.Defs.IsStripInterval
public import AKMW.Defs.MLim
public import AKMW.Defs.Transform
public import AKMW.Provider.TransformIsometry

/-!
# `AKMW.transform_isometry`

Source: `paper/tex/AKMW_Final.tex`, lines 1258.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- L4, first assertion (1258): `B` is an isometry into `L²(m_λ dA)`, with entire values. -/
theorem transform_isometry {S : Set ℝ} (hS : IsStripInterval S) (lam : ℝ≥0∞) {b : ℝ → ℂ}
    (hb : Measurable b) (hfin : bnormSq S lam b < ⊤) :
    (∀ z : ℂ, IntegrableOn (fun t : ℝ ↦ exp (t * z) * b t) (freq S)) ∧
    Differentiable ℂ (transform S b) ∧
    ∫⁻ z, ‖transform S b z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam z) ∂area = bnormSq S lam b :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.transform_isometry hS lam hb hfin
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
