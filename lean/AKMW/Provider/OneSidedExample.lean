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
public import AKMW.Defs.Strip


/-!
# Proof of `AKMW.one_sided_example`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib/Fourier`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- N12 (369-371). -/
theorem one_sided_example (T : ℝ) :
    (∀ j : ℕ, ∀ z ∈ strip (Icc (-T) T), ‖exp (j * (z - T))‖ ≤ 1) ∧
    ∀ z : ℂ, T < z.re → Tendsto (fun j : ℕ ↦ ‖exp (j * (z - T))‖) atTop atTop :=
  by
  have h (j : ℕ) (z : ℂ) : ‖exp (j * (z - T))‖ = Real.exp (j * (z.re - T)) := by
    rw [norm_exp]
    congr 1
    simp
  refine ⟨fun j z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [h, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) (sub_nonpos.2 hz.2)
  · simp only [h]
    exact Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hz))

end AKMW.Provider

end
