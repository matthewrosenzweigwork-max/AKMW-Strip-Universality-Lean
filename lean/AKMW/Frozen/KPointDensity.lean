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
public import AKMW.Defs.Gibbs
public import AKMW.Defs.KPoint
public import AKMW.Defs.Partition
public import AKMW.Provider.KPointDensity

/-!
# `AKMW.kPoint_density`

Source: `paper/tex/AKMW_Final.tex`, lines 1607-1612.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- O4: `kPoint` is the density of the `k`-th factorial moment measure (1607-1612). -/
theorem kPoint_density {w : ℂ → ℝ≥0∞} (hw : Measurable w) {N : ℕ} (h0 : partition w N ≠ 0)
    (htop : partition w N ≠ ⊤) (a : ℂ) {s : ℝ} (hs : 0 < s) (θ : ℝ) (k : ℕ)
    {F : (Fin k → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ∑ e : Fin k ↪ Fin N, F (fun i ↦ exp (-(θ * I)) * (x (e i) - a) / s) ∂gibbs w N =
      ∫⁻ z, F z * ENNReal.ofReal (kPoint w N a s θ k z) ∂Measure.pi fun _ ↦ area :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.kPoint_density hw h0 htop a hs θ k hF
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
