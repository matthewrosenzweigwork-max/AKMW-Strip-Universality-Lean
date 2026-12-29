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
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import AKMW.Defs.ConvergesInArea
public import AKMW.Defs.FieldLap
public import AKMW.Defs.FreeSetting
public import AKMW.Defs.IsStripInterval
public import AKMW.Defs.LapPsiN
public import AKMW.Defs.LocalDroplet
public import AKMW.Defs.PsiN
public import AKMW.Defs.RescaledSet
public import AKMW.Defs.Scale
public import AKMW.Defs.Strip
public import AKMW.Lib.Limit.UniformW2q

/-!
# Proof of `AKMW.uniform_W2q`

The statement is in `AKMW/Frozen`. It is proved here from the lemmas in `AKMW/Lib`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Provider

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- S1 (985-987, 1028-1034): the uniform interior `W^{2,q}` bound for `Ψ_N`; `G` and `H` are the
weak gradient and the weak Hessian. The constant `C q` depends only on `R` and `q`, and how large
`N` must be does not depend on `q`. -/
theorem uniform_W2q {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ≥0∞ → ℝ, (∀ q, 0 < C q) ∧ ∀ {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ},
      (FreeSetting Q σ D ∨ LocalDroplet Q σ D) → p ∈ frontier D → 0 < fieldLap Q p →
      ∀ {a : ℕ → ℂ}, Tendsto a atTop (𝓝 p) → ∀ (θ : ℕ → ℝ) {S : Set ℝ}, IsStripInterval S →
      ConvergesInArea (fun N ↦ rescaledSet D (a N) (scale (fieldLap Q p) N) (θ N)) (strip S) →
      ∃ C' : ℝ≥0∞ → ℝ, ∀ᶠ N : ℕ in atTop,
        let Ψ := PsiN Q σ N (a N) (scale (fieldLap Q p) N) (θ N)
        let ΔΨ := lapPsiN Q D (fieldLap Q p) N (a N) (θ N)
        (∀ φ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 (2 * R) →
          ∫ z, Ψ z * (Laplacian.laplacian φ : ℂ → ℝ) z = ∫ z, ΔΨ z * φ z) ∧
        ∃ (G : ℂ → ℂ →L[ℝ] ℝ) (H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ),
          TauCeti.HasWeakFDerivOn volume ⟨ball (0 : ℂ) R, isOpen_ball⟩ Ψ G ∧
          TauCeti.HasWeakFDerivOn volume ⟨ball (0 : ℂ) R, isOpen_ball⟩ G H ∧
          ∀ q : ℝ≥0∞, 1 < q → q < ⊤ →
            eLpNorm Ψ q (volume.restrict (ball 0 R)) + eLpNorm G q (volume.restrict (ball 0 R)) +
                eLpNorm H q (volume.restrict (ball 0 R)) ≤
              ENNReal.ofReal (C q) * (eLpNorm Ψ q (volume.restrict (ball 0 (2 * R))) +
                eLpNorm ΔΨ q (volume.restrict (ball 0 (2 * R)))) ∧
            ENNReal.ofReal (C q) * (eLpNorm Ψ q (volume.restrict (ball 0 (2 * R))) +
                eLpNorm ΔΨ q (volume.restrict (ball 0 (2 * R)))) ≤ ENNReal.ofReal (C' q) := by
  obtain ⟨C, hC0, hC⟩ := Limit.uniform_W2q_along hR
  exact ⟨C, hC0, fun hset hp hc _ ha θ _ hS harea ↦ hC hset hp hc tendsto_id ha θ hS harea⟩

end AKMW.Provider

end
