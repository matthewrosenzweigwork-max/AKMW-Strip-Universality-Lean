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
public import AKMW.Lib.Fourier.Weight

/-!
# Proof of `AKMW.eJ_bounds`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib/Fourier`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- N16 (491-499). -/
theorem eJ_bounds {S : Set ℝ} (hS : IsStripInterval S) (lam : ℝ≥0∞) :
    (∀ t ∈ freq S, 0 < eJ S ⊤ t ∧ eJ S ⊤ t ≤ eJ S lam t ∧ eJ S lam t ≤ eJ S 0 t ∧
      eJ S 0 t < ⊤) ∧
    (lam ≠ 0 → ∀ u ∈ frontier S, eJ S lam (2 * u) < ⊤) :=
  ⟨fun _ ht ↦ ⟨Fourier.eJ_pos hS ⊤ ht, Fourier.eJ_top_le hS.measurableSet lam _,
      Fourier.eJ_le_zero hS.measurableSet lam _, Fourier.eJ_lt_top hS.measurableSet 0 ht⟩,
    fun h0 _ hu ↦ Fourier.eJ_lt_top_of_mem hS.measurableSet h0
      (hS.closed.frontier_subset hu)⟩

end AKMW.Provider

end
