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
public import AKMW.Defs.FourierU
public import AKMW.Defs.IsStripInterval
public import AKMW.Defs.PsiLim
public import AKMW.Provider.PartialFourier

/-!
# `AKMW.partial_fourier`

Source: `paper/tex/AKMW_Final.tex`, lines 1287-1299, 1099-1103, 1291-1292.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- S3 (1287-1299): for every entire `f` with the growth (1099-1103) and `g(z) = e^{z²/2} f(z)`, the partial Fourier
transform of `g` in `y` satisfies `ĝ(x, t) = e^{tx} b(t)`, `b = ĝ(0, ·)`, in `𝒟'(ℝ)`: this is the
identity tested against `η`, `⟨ĝ(x,·), η⟩ = ∫ g(x + iy) η̂(y) dy`. The first assertion says that
`x ↦ g(x + i·)`, tested against each Schwartz function, is continuous (1291-1292). -/
theorem partial_fourier {S : Set ℝ} (hS : IsStripInterval S) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {C A : ℝ} (hgrowth : ∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A) :
    let g : ℂ → ℂ := fun z ↦ exp (z ^ 2 / 2) * f z
    (∀ φ : SchwartzMap ℝ ℂ, (∀ x : ℝ, Integrable fun y : ℝ ↦ g (x + y * I) * φ y) ∧
      Continuous fun x : ℝ ↦ ∫ y : ℝ, g (x + y * I) * φ y) ∧
    ∀ η : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → ∀ x : ℝ,
      Integrable (fun y : ℝ ↦ g (x + y * I) * fourierU η y) ∧
      ∫ y : ℝ, g (x + y * I) * fourierU η y =
        ∫ y : ℝ, g (y * I) * fourierU (fun t ↦ (Real.exp (t * x) : ℂ) * η t) y :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact AKMW.Provider.partial_fourier hS hf hgrowth
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end AKMW

end
-- FROZEN_ANCHOR_SUFFIX_END
