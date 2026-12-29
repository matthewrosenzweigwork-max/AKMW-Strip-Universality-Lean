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
public import AKMW.Defs.Area
public import AKMW.Defs.Chart
public import AKMW.Defs.HatQ
public import AKMW.Defs.MN
public import AKMW.Defs.PsiN
public import AKMW.Defs.Pull
public import AKMW.Lib.Limit.PullIso

/-!
# Proof of `AKMW.pull_isometry`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- N40 (1081-1087): the change of variables is isometric. -/
theorem pull_isometry (w : ℂ → ℝ≥0∞) (N : ℕ) (a : ℂ) {s : ℝ} (hs : 0 < s) (θ : ℝ)
    (P : Polynomial ℂ) :
    ∫⁻ z, ‖pull Q N a s θ P z‖ₑ ^ 2 * MN Q w N a s θ z ∂area =
      ∫⁻ Z, ‖P.eval Z‖ₑ ^ 2 * w Z ∂area ∧
    ∀ z, ‖pull Q N a s θ P z‖ * Real.exp (-PsiN Q σ N a s θ z / 2) =
      s * ‖P.eval (chart a s θ z)‖ * Real.exp (-(N * (hatQ Q σ (chart a s θ z)).toReal) / 2) :=
  Limit.pull_isometry w N a hs θ P

end AKMW.Provider

end
