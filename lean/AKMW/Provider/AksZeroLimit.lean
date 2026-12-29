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
public import AKMW.Defs.Kker
import AKMW.Lib.Fourier.ZeroLimit

/-!
# Proof of `AKMW.External.aks_zero_limit`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib/Fourier`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Provider.External

/-- 787-789: the one-point functions converge to that of `K_0` as the confinement tends to zero. -/
theorem aks_zero_limit (z : ℂ) :
    Tendsto (fun lam : ℝ≥0∞ ↦ Kker (Iic 0) lam z z) (𝓝[>] 0) (𝓝 (Kker (Iic 0) 0 z z)) :=
  Fourier.tendsto_Kker_zero (Fourier.isStripInterval_Iic 0) z z

end AKMW.Provider.External

end
