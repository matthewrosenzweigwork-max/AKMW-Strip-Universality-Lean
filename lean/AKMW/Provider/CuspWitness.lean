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
public import AKMW.Defs.Deltoid
public import AKMW.Defs.HasOneBranch
public import AKMW.Defs.IsConformalCusp
public import AKMW.Defs.LocalDroplet
import AKMW.Lib.Examples.Cusp
import AKMW.Lib.Examples.CuspMap

/-!
# Proof of `AKMW.cusp_witness`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- O7b, N42 (254-255, 777): a local droplet with a (3,2)-cusp. -/
theorem cusp_witness :
    LocalDroplet (fun Z ↦ ((2 * ‖Z‖ ^ 2 - 2 / 3 * (Z ^ 3).re : ℝ) : EReal))
      ((2 : ℝ≥0∞) • area.restrict deltoid) deltoid ∧
    IsConformalCusp deltoid (3 / 2) ∧
    ∃ (fm fp : ℝ → ℝ) (y₀ : ℝ), HasOneBranch deltoid (3 / 2) I fm fp y₀ ∧
      Tendsto (fun y ↦ (fp y - fm y) / ((2 / 3 : ℝ) ^ (3 / 2 : ℝ) * y ^ (3 / 2 : ℝ)))
        (𝓝[>] 0) (𝓝 1) := by
  exact ⟨AKMW.Examples.localDroplet_cusp, AKMW.Examples.isConformalCusp_deltoid, _, _, _,
    AKMW.Examples.hasOneBranch_deltoid, AKMW.Examples.tendsto_cusp_width⟩

end AKMW.Provider

end
