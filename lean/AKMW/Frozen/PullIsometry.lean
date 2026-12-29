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
public import AKMW.Defs.Chart
public import AKMW.Defs.HatQ
public import AKMW.Defs.MN
public import AKMW.Defs.PsiN
public import AKMW.Defs.Pull
public import AKMW.Provider.PullIsometry

/-!
# `AKMW.pull_isometry`

Source: `paper/tex/AKMW_Final.tex`, lines 1081-1087.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- N40 (1081-1087): the change of variables is isometric. -/
theorem pull_isometry (w : ℂ → ℝ≥0∞) (N : ℕ) (a : ℂ) {s : ℝ} (hs : 0 < s) (θ : ℝ)
    (P : Polynomial ℂ) :
    ∫⁻ z, ‖pull Q N a s θ P z‖ₑ ^ 2 * MN Q w N a s θ z ∂area =
      ∫⁻ Z, ‖P.eval Z‖ₑ ^ 2 * w Z ∂area ∧
    ∀ z, ‖pull Q N a s θ P z‖ * Real.exp (-PsiN Q σ N a s θ z / 2) =
      s * ‖P.eval (chart a s θ z)‖ * Real.exp (-(N * (hatQ Q σ (chart a s θ z)).toReal) / 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.pull_isometry w N a hs θ P
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
