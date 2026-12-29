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
public import AKMW.Defs.GibbsDensity
public import AKMW.Defs.Partition

/-!
# `AKMW.kPoint`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

@[expose] public noncomputable section

namespace AKMW

/-- The `k`-point function of the rescaled process with respect to `dA^{⊗k}`, as the explicit
marginal integral `N!/(N-k)! · s^{2k} · Z⁻¹ ∫ (Gibbs density)(ζ(z), y) dy`. -/
def kPoint (w : ℂ → ℝ≥0∞) (N : ℕ) (a : ℂ) (s θ : ℝ) (k : ℕ) (z : Fin k → ℂ) : ℝ :=
  ((N.descFactorial k : ℝ≥0∞) * ENNReal.ofReal (s ^ (2 * k)) * (partition w N)⁻¹ *
    ∫⁻ y : Fin (N - k) → ℂ, gibbsDensity w (Sum.elim (fun i ↦ chart a s θ (z i)) y)
      ∂Measure.pi fun _ ↦ area).toReal

end AKMW

end
