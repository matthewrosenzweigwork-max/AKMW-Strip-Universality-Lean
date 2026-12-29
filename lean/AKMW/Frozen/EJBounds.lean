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
public import AKMW.Defs.EJ
public import AKMW.Defs.Freq
public import AKMW.Defs.IsStripInterval
public import AKMW.Provider.EJBounds

/-!
# `AKMW.eJ_bounds`

Source: `paper/tex/AKMW_Final.tex`, lines 491-499.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- N16 (491-499). -/
theorem eJ_bounds {S : Set ℝ} (hS : IsStripInterval S) (lam : ℝ≥0∞) :
    (∀ t ∈ freq S, 0 < eJ S ⊤ t ∧ eJ S ⊤ t ≤ eJ S lam t ∧ eJ S lam t ≤ eJ S 0 t ∧
      eJ S 0 t < ⊤) ∧
    (lam ≠ 0 → ∀ u ∈ frontier S, eJ S lam (2 * u) < ⊤) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.eJ_bounds hS lam
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
