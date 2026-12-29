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

/-!
# `AKMW.ConvergesL1Loc`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

@[expose] public noncomputable section

namespace AKMW

/-- Convergence in `L¹_loc(ℂ^k)`. -/
def ConvergesL1Loc {k : ℕ} (r : ℕ → (Fin k → ℂ) → ℝ) (r' : (Fin k → ℂ) → ℝ) : Prop :=
  ∀ C : Set (Fin k → ℂ), IsCompact C →
    (∀ᶠ n in atTop, IntegrableOn (r n) C (Measure.pi fun _ ↦ area)) ∧
    IntegrableOn r' C (Measure.pi fun _ ↦ area) ∧
    Tendsto (fun n ↦ ∫⁻ z in C, ‖r n z - r' z‖ₑ ∂Measure.pi fun _ ↦ area) atTop (𝓝 0)

end AKMW

end
