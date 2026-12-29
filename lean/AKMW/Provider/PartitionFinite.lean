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
public import AKMW.Defs.FreeSetting
public import AKMW.Defs.Gibbs
public import AKMW.Defs.LocalDroplet
public import AKMW.Defs.Partition
public import AKMW.Defs.Weight
public import AKMW.Lib.Processes.PartitionFinite

/-!
# Proof of `AKMW.partition_finite`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- N27 (896-902) and O3. -/
theorem partition_finite (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) {lam : ℝ≥0∞}
    (hlam : lam ≠ 0) (hloc : FreeSetting Q σ D ∨ lam = ⊤)
    {N : ℕ} (hN : 1 ≤ N) :
    (∀ P : Polynomial ℂ, P.degree < N → P ≠ 0 →
      0 < ∫⁻ Z, ‖P.eval Z‖ₑ ^ 2 * weight Q σ D N lam Z ∂area ∧
      ∫⁻ Z, ‖P.eval Z‖ₑ ^ 2 * weight Q σ D N lam Z ∂area < ⊤) ∧
    0 < partition (weight Q σ D N lam) N ∧ partition (weight Q σ D N lam) N < ⊤ ∧
    IsProbabilityMeasure (gibbs (weight Q σ D N lam) N) :=
  Processes.partition_finite hset hlam hloc hN

end AKMW.Provider

end
