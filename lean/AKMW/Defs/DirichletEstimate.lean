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
public import AKMW.Defs.Area
public import AKMW.Defs.Chart
public import AKMW.Defs.ExpWeight
public import AKMW.Defs.HatQ
public import AKMW.Defs.LaplacianGE
public import AKMW.Defs.PsiN
public import AKMW.Defs.RescaledSet
public import AKMW.Defs.RhoN
public import AKMW.Defs.Scale
public import AKMW.Defs.VNTruncated

/-!
# `AKMW.DirichletEstimate`
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

@[expose] public noncomputable section

namespace AKMW

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- The assertions of (1144-1176) for one polynomial `P`, with constant `C`: `v_N` is locally
Lipschitz with compact support; `ρ_N` is the density of `Δ₀ Ψ_N / 2` off the preimage of `E`;
(1152-1155); the energy estimate (1168-1176), with
the equality of the potentials on which it rests (1177-1181). -/
structure DirichletEstimate (Q : ℂ → EReal) (σ : Measure ℂ) (D E : Set ℂ) (c C₀ C : ℝ) (N : ℕ)
    (a : ℂ) (θ : ℝ) (P : Polynomial ℂ) : Prop where
  lipschitz : LocallyLipschitz (vN Q σ E C₀ N a (scale c N) θ P)
  compact : HasCompactSupport (vN Q σ E C₀ N a (scale c N) θ P)
  density : ∀ φ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ (rescaledSet E a (scale c N) θ)ᶜ →
    ∫ z, PsiN Q σ N a (scale c N) θ z * (Laplacian.laplacian φ : ℂ → ℝ) z ∂area =
      ∫ z, 2 * rhoN Q D E c N a θ z * φ z ∂area
  nonneg : ∀ᵐ z ∂area, 0 ≤ rhoN Q D E c N a θ z
  le : ∀ᵐ z ∂area, rhoN Q D E c N a θ z ≤
    (rescaledSet D a (scale c N) θ).indicator (fun _ ↦ C) z
  laplacian : LaplacianGE (vN Q σ E C₀ N a (scale c N) θ P) (fun z ↦ -rhoN Q D E c N a θ z) univ
  energy : ∫⁻ z, ‖fderiv ℝ (vN Q σ E C₀ N a (scale c N) θ P) z‖ₑ ^ 2 ∂area ≤
    ∫⁻ z, ENNReal.ofReal (vN Q σ E C₀ N a (scale c N) θ P z * rhoN Q D E c N a θ z) ∂area
  potential_eq : ∀ᵐ z ∂area, 0 < rhoN Q D E c N a θ z →
    hatQ Q σ (chart a (scale c N) θ z) = Q (chart a (scale c N) θ z)
  bound_scaled : ∫⁻ z, ENNReal.ofReal (vN Q σ E C₀ N a (scale c N) θ P z * rhoN Q D E c N a θ z) ∂area ≤
    ENNReal.ofReal C * ∫⁻ z in rescaledSet D a (scale c N) θ, ENNReal.ofReal (scale c N ^ 2) *
      ‖P.eval (chart a (scale c N) θ z)‖ₑ ^ 2 * expWeight Q N (chart a (scale c N) θ z) ∂area
  bound : ∫⁻ z, ENNReal.ofReal (vN Q σ E C₀ N a (scale c N) θ P z * rhoN Q D E c N a θ z) ∂area ≤
    ENNReal.ofReal C * ∫⁻ Z in D, ‖P.eval Z‖ₑ ^ 2 * expWeight Q N Z ∂area

end AKMW

end
