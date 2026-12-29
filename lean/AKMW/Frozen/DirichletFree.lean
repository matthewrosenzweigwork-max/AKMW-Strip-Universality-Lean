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
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import AKMW.Defs.Area
public import AKMW.Defs.Chart
public import AKMW.Defs.DirichletEstimate
public import AKMW.Defs.ExpWeight
public import AKMW.Defs.FieldLap
public import AKMW.Defs.FreeSetting
public import AKMW.Defs.Scale
public import AKMW.Defs.VNTruncated
public import AKMW.Provider.DirichletFree

/-!
# `AKMW.dirichlet_free`

Source: `paper/tex/AKMW_Final.tex`, lines 1112-1176.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- S2 in the unrestricted problem (1112-1176): for small `d` and large `C₀`, `v_N` vanishes
where `d ≤ dist(Z, ∂D) ≤ 2d` in `D`, and is set to zero where `dist(Z, ∂D) ≥ 3d/2` in `D`. -/
theorem dirichlet_free (h : FreeSetting Q σ D) (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d : ℝ, 0 < d → d < d₀ → ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ C₀ : ℝ, C₁ ≤ C₀ →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (a : ℂ) (θ : ℝ) (P : Polynomial ℂ), P.degree < N →
        ∫⁻ Z in D, ‖P.eval Z‖ₑ ^ 2 * expWeight Q N Z ∂area ≤ 1 →
        (∀ z, chart a (scale (fieldLap Q p) N) θ z ∈ D →
          d ≤ infDist (chart a (scale (fieldLap Q p) N) θ z) (frontier D) →
          infDist (chart a (scale (fieldLap Q p) N) θ z) (frontier D) ≤ 2 * d →
          vN Q σ ∅ C₀ N a (scale (fieldLap Q p) N) θ P z = 0) ∧
        DirichletEstimate Q σ D {Z ∈ D | 3 * d / 2 ≤ infDist Z (frontier D)} (fieldLap Q p) C₀ C
          N a θ P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.dirichlet_free h hp hc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
