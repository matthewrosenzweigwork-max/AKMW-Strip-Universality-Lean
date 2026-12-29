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
public import AKMW.Defs.Lker
public import AKMW.Defs.MLim
public import AKMW.Defs.Transform
public import AKMW.Lib.Fourier.Reproducing

/-!
# Proof of `AKMW.Lker_reproducing`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib/Fourier`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- L4, third assertion (1261-1265): `L_λ` is the reproducing kernel of `H_λ`. -/
theorem Lker_reproducing {S : Set ℝ} (hS : IsStripInterval S) (lam : ℝ≥0∞) (w : ℂ) :
    (∃ k : ℝ → ℂ, Measurable k ∧ bnormSq S lam k < ⊤ ∧
      ∀ z, Lker S lam z w = transform S k z) ∧
    ∀ b : ℝ → ℂ, Measurable b → bnormSq S lam b < ⊤ →
      Integrable (fun z ↦ transform S b z * conj (Lker S lam z w) * (mLim S lam z : ℂ)) area ∧
      transform S b w = ∫ z, transform S b z * conj (Lker S lam z w) * (mLim S lam z : ℂ) ∂area :=
  ⟨⟨Fourier.kvec S lam w, Fourier.measurable_kvec hS.measurableSet lam w,
      Fourier.bnormSq_kvec_lt_top hS lam w, fun z ↦ Fourier.Lker_eq_transform S lam z w⟩,
    fun _ hb h ↦ Fourier.reproducing hS lam w hb h⟩

end AKMW.Provider

end
