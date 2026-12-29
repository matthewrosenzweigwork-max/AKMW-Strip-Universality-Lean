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
public import AKMW.Defs.Freq
public import AKMW.Defs.IsStripInterval
public import AKMW.Defs.PsiLim
public import AKMW.Defs.Transform
public import AKMW.Lib.Fourier.Transform
public import AKMW.Lib.Fourier.Core

/-!
# Proof of `AKMW.core_dense`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib/Fourier`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- N28 (1337-1351). -/
theorem core_dense {S : Set ℝ} (hS : IsStripInterval S) (lam : ℝ≥0∞) :
    (∀ b : ℝ → ℂ, Measurable b → bnormSq S lam b < ⊤ → ∀ ε > 0, ∃ b' : ℝ → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) b' ∧ HasCompactSupport b' ∧ tsupport b' ⊆ freq S ∧
        bnormSq S lam (b - b') < ε) ∧
    ∀ b : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) b → HasCompactSupport b → tsupport b ⊆ freq S →
      ∫⁻ z, ‖transform S b z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-PsiLim S z)) ∂area < ⊤ :=
  ⟨fun _ hb h _ hε ↦ Fourier.exists_smooth_approx hS lam hb h hε, fun b hb hc hbS ↦ by
    have h0 := Fourier.bnormSq_lt_top_of_compactSupport hS.measurableSet 0 hb.continuous hc hbS
    have h1 := Fourier.lintegral_transform hS.measurableSet 0 hb.continuous.measurable
      (Fourier.gaussSq_lt_top hS h0)
    simp only [Fourier.mLim_zero] at h1
    exact h1.trans_lt h0⟩

end AKMW.Provider

end
