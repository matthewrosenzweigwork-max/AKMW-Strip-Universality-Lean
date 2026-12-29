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
public import AKMW.Defs.FT
public import AKMW.Defs.Gam
public import AKMW.Defs.Kfree
public import AKMW.Defs.Khard
public import AKMW.Lib.Fourier.Mass

/-!
# Proof of `AKMW.kernel_mass`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib/Fourier`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- N11 (271-282). -/
theorem kernel_mass {T : ℝ} (hT : 0 < T) :
    Integrable (fun x : ℝ ↦ (Kfree T x x).re) ∧ ∫ x : ℝ, (Kfree T x x).re = 2 * T ∧
    IntegrableOn (fun x : ℝ ↦ (Khard T x x).re) (Icc (-T) T) ∧
    ∫ x in Icc (-T) T, (Khard T x x).re = 2 * T ∧
    (∀ t : ℝ, ∫ x : ℝ, gam (2 * x - t) = 1 / 2 ∧
      ∫ x in Icc (-T) T, gam (2 * x - t) = FT T t / 2) ∧
    ∀ x : ℝ, |x| ≤ T → (Kfree T x x).re < (Khard T x x).re :=
  have h := Fourier.kernel_mass hT
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, Fourier.integral_gam_two_mul hT,
    fun _ hx ↦ Fourier.Kfree_lt_Khard hT hx⟩

end AKMW.Provider

end
