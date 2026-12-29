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
public import AKMW.Defs.Kker
public import AKMW.Defs.MLim
public import AKMW.Defs.Transform
public import AKMW.Lib.Fourier.Projection

/-!
# Proof of `AKMW.Kker_projection`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib/Fourier`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- N32 (1642-1644): `K_λ` acts as the orthogonal projection onto `√m_λ H_λ`. -/
theorem Kker_projection {S : Set ℝ} (hS : IsStripInterval S) (lam : ℝ≥0∞) {g : ℂ → ℂ}
    (hg : MemLp g 2 area) :
    ∃ b : ℝ → ℂ, Measurable b ∧ bnormSq S lam b < ⊤ ∧
      (∀ z, Integrable (fun w ↦ Kker S lam z w * g w) area ∧
        ∫ w, Kker S lam z w * g w ∂area = (Real.sqrt (mLim S lam z) : ℂ) * transform S b z) ∧
      ∀ b' : ℝ → ℂ, Measurable b' → bnormSq S lam b' < ⊤ →
        ∫ z, (g z - (Real.sqrt (mLim S lam z) : ℂ) * transform S b z) *
          conj ((Real.sqrt (mLim S lam z) : ℂ) * transform S b' z) ∂area = 0 :=
  Fourier.Kker_projection hS lam hg

end AKMW.Provider

end
