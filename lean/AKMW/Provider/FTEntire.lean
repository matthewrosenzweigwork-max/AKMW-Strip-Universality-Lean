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
public import AKMW.Defs.FTh
public import AKMW.Defs.Gam
public import AKMW.Lib.Fourier.StripKernel

/-!
# Proof of `AKMW.FT_entire`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib/Fourier`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- N36 (145-154): `γ`, `F_T`, `F_T^h` are entire, and `F_T > 0` on the real line. -/
theorem FT_entire {T : ℝ} (hT : 0 < T) : Differentiable ℂ gam ∧ Differentiable ℂ (FT T) ∧
    Differentiable ℂ (FTh T) ∧ ∀ t : ℝ, 0 < (FT T t).re ∧ (FT T t).im = 0 :=
  ⟨Fourier.differentiable_gam, Fourier.differentiable_FT T, Fourier.differentiable_FTh hT,
    fun t ↦ by
      rw [Fourier.FT_ofReal]
      exact ⟨by simpa using Fourier.rFT_pos hT t, ofReal_im _⟩⟩

end AKMW.Provider

end
