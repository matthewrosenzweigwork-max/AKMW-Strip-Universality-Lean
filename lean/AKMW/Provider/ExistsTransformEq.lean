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
public import AKMW.Defs.BnormSq
public import AKMW.Defs.IsStripInterval
public import AKMW.Defs.MLim
public import AKMW.Defs.PsiLim
public import AKMW.Defs.Transform
public import AKMW.Lib.Fourier.Spectrum

/-!
# Proof of `AKMW.exists_transform_eq`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib/Fourier`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- L4, second assertion (1259-1260): Paley–Wiener identification. -/
theorem exists_transform_eq {S : Set ℝ} (hS : IsStripInterval S) (lam : ℝ≥0∞) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {C A : ℝ}
    (hgrowth : ∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A)
    (hL2 : ∫⁻ z, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam z) ∂area ≤ 1) :
    ∃ b : ℝ → ℂ, Measurable b ∧ bnormSq S lam b ≤ 1 ∧ f = transform S b :=
  Fourier.exists_transform_eq hS lam hf hgrowth hL2

end AKMW.Provider

end
