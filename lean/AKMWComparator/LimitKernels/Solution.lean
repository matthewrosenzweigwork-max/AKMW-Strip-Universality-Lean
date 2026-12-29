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
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import AKMW.Lib.Assembly.KernelPrinted
public import AKMW.Lib.Assembly.PolarizePrinted
public import AKMW.Lib.Dbar.Coeff
public import AKMW.Lib.Dbar.PrintedAsymptotics
public import AKMW.Lib.Dbar.PrintedGeneral
public import AKMW.Lib.Dbar.PrintedSteps
public import AKMW.Lib.Dbar.Remark
public import AKMW.Lib.Dbar.SubharmonicRep
public import AKMW.Lib.Fourier.Endpoint
public import AKMW.Lib.Fourier.Equation
public import AKMW.Lib.Fourier.Lines
public import AKMW.Lib.Fourier.Printed
public import AKMW.Lib.Fourier.PrintedSteps
public import AKMW.Lib.Fourier.TailIntegral
public import AKMW.Lib.Processes.ConsistentLaws
public import AKMW.Lib.Processes.FrameBasis
public import AKMW.Lib.Processes.JanossyTV
public import AKMW.Lib.Processes.JointDensity

/-!
Proofs of the statements in `Challenge`. The definitions and statements are repeated word for word.
Each definition is equal to the one of the same name in the library `AKMW`; for structures and the
definitions built from them this is proved (`lib_eq`). Each theorem is proved by the theorem of the
same name in the library.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

@[expose] public noncomputable section

namespace StripUniversality

/-- `dA = dx dy / π`. -/
def area : Measure ℂ := ENNReal.ofReal Real.pi⁻¹ • volume

/-- `Δ = ∂∂̄ = Δ₀ / 4`. -/
def lap (q : ℂ → ℝ) (z : ℂ) : ℝ := (Laplacian.laplacian q : ℂ → ℝ) z / 4

/-- Integral of an extended real function, `∫ f⁺ - ∫ f⁻`; it is meant for functions for which one of
the two parts is finite. -/
def eintegral {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → EReal) : EReal :=
  ((∫⁻ x, (f x).toENNReal ∂μ : ℝ≥0∞) : EReal) - ((∫⁻ x, (-f x).toENNReal ∂μ : ℝ≥0∞) : EReal)

/-- `log |z - w|` with value `-∞` on the diagonal. -/
def elog (z w : ℂ) : EReal := ENNReal.log ‖z - w‖ₑ

/-- The weighted energy (lines 196-198). -/
def energy (Q : ℂ → EReal) (μ : Measure ℂ) : EReal :=
  eintegral μ Q - eintegral (μ.prod μ) fun x ↦ elog x.1 x.2

/-- `σ` minimizes the weighted energy among compactly supported probability measures carried by `E`
(lines 195-200 with `E = ℂ`; 209-210 with `E = D`). -/
structure IsEquilibrium (E : Set ℂ) (Q : ℂ → EReal) (σ : Measure ℂ) : Prop where
  prob : IsProbabilityMeasure σ
  compact : IsCompact σ.support
  carried : σ Eᶜ = 0
  le : ∀ ν : Measure ℂ, IsProbabilityMeasure ν → IsCompact ν.support → ν Eᶜ = 0 →
    energy Q σ ≤ energy Q ν

/-- The structure `IsEquilibrium` is the one of the library. -/
theorem IsEquilibrium.lib_eq : @IsEquilibrium = @AKMW.IsEquilibrium := by
  funext E Q σ
  exact propext ⟨fun h ↦ ⟨h.prob, h.compact, h.carried, h.le⟩, fun h ↦ ⟨h.prob, h.compact,
    h.carried, h.le⟩⟩

/-- `Q` is real valued and `C²` on the open set `U`. -/
def IsC2On (Q : ℂ → EReal) (U : Set ℂ) : Prop :=
  IsOpen U ∧ (∀ z ∈ U, Q z ≠ ⊤ ∧ Q z ≠ ⊥) ∧ ContDiffOn ℝ 2 (fun z ↦ (Q z).toReal) U

/-- `ΔQ(z)`, used only where `Q` is real valued and `C²`. -/
def fieldLap (Q : ℂ → EReal) (z : ℂ) : ℝ := lap (fun w ↦ (Q w).toReal) z

/-- Assumptions on the potential in the unrestricted problem (lines 189-194). -/
structure IsFreePotential (Q : ℂ → EReal) : Prop where
  ne_bot : ∀ z, Q z ≠ ⊥
  lsc : LowerSemicontinuous Q
  finite_open : ∃ U : Set ℂ, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U, Q z ≠ ⊤
  growth : 1 < liminf (fun z : ℂ ↦ Q z / ((Real.log (‖z‖ ^ 2) : ℝ) : EReal)) (cocompact ℂ)

/-- The structure `IsFreePotential` is the one of the library. -/
theorem IsFreePotential.lib_eq : @IsFreePotential = @AKMW.IsFreePotential := by
  funext Q
  exact propext ⟨fun h ↦ ⟨h.ne_bot, h.lsc, h.finite_open, h.growth⟩, fun h ↦ ⟨h.ne_bot, h.lsc,
    h.finite_open, h.growth⟩⟩

/-- The unrestricted setting: `σ` is the equilibrium measure, `D` its support, and `Q` is `C²` in a
neighborhood of `∂D` (lines 90-91, 189-201). -/
structure FreeSetting (Q : ℂ → EReal) (σ : Measure ℂ) (D : Set ℂ) : Prop where
  potential : IsFreePotential Q
  equilibrium : IsEquilibrium univ Q σ
  droplet : D = σ.support
  smooth : ∃ U, frontier D ⊆ U ∧ IsC2On Q U

/-- The structure `FreeSetting` is the one of the library. -/
theorem FreeSetting.lib_eq : @FreeSetting = @AKMW.FreeSetting := by
  funext Q σ D
  refine propext ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun h ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [← IsFreePotential.lib_eq]; exact h.potential
  · rw [← IsEquilibrium.lib_eq]; exact h.equilibrium
  · exact h.droplet
  · exact h.smooth
  · rw [IsFreePotential.lib_eq]; exact h.potential
  · rw [IsEquilibrium.lib_eq]; exact h.equilibrium
  · exact h.droplet
  · exact h.smooth

/-- A local droplet with its measure `σ = 1_D ΔQ dA` (lines 203-216). -/
structure LocalDroplet (Q : ℂ → EReal) (σ : Measure ℂ) (D : Set ℂ) : Prop where
  compact : IsCompact D
  area_pos : 0 < area D
  smooth : ∃ U, D ⊆ U ∧ IsC2On Q U
  nonneg : ∀ᵐ z ∂area.restrict D, 0 ≤ fieldLap Q z
  density : σ = (area.restrict D).withDensity fun z ↦ ENNReal.ofReal (fieldLap Q z)
  equilibrium : IsEquilibrium D Q σ

/-- The structure `LocalDroplet` is the one of the library. -/
theorem LocalDroplet.lib_eq : @LocalDroplet = @AKMW.LocalDroplet := by
  funext Q σ D
  refine propext ⟨fun h ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun h ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact h.compact
  · exact h.area_pos
  · exact h.smooth
  · exact h.nonneg
  · exact h.density
  · rw [← IsEquilibrium.lib_eq]; exact h.equilibrium
  · exact h.compact
  · exact h.area_pos
  · exact h.smooth
  · exact h.nonneg
  · exact h.density
  · rw [IsEquilibrium.lib_eq]; exact h.equilibrium

/-- The normalized logarithmic potential `Q̂` of `σ`: `Q̂(z) = 2 ∫ log |z - w| dσ(w)` plus the
constant for which `∫ (Q̂ - Q) dσ = 0`; for the equilibrium measure, `Q̂ = Q` then holds `σ`-almost
everywhere (lines 443-450). -/
def hatQ (Q : ℂ → EReal) (σ : Measure ℂ) (z : ℂ) : EReal :=
  (eintegral σ Q - 2 * eintegral (σ.prod σ) fun x ↦ elog x.1 x.2) + 2 * eintegral σ (elog z)

/-- `∏_{i ≠ j} |x_i - x_j|`, over ordered pairs; this is `∏_{j<k} |x_j - x_k|²`. -/
def interaction {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℂ) : ℝ≥0∞ :=
  ∏ e ∈ (Finset.univ : Finset ι).offDiag, ‖x e.1 - x e.2‖ₑ

/-- The unnormalized Gibbs density with one-body weight `w`. -/
def gibbsDensity {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ℂ → ℝ≥0∞) (x : ι → ℂ) : ℝ≥0∞ :=
  interaction x * ∏ i, w (x i)

/-- The partition function `Z_N`. -/
def partition (w : ℂ → ℝ≥0∞) (N : ℕ) : ℝ≥0∞ :=
  ∫⁻ x : Fin N → ℂ, gibbsDensity w x ∂Measure.pi fun _ ↦ area

/-- The Gibbs measure. -/
def gibbs (w : ℂ → ℝ≥0∞) (N : ℕ) : Measure (Fin N → ℂ) :=
  (partition w N)⁻¹ • (Measure.pi fun _ ↦ area).withDensity (gibbsDensity w)

/-- `s_N = (N c)^{-1/2}`. -/
def scale (c : ℝ) (N : ℕ) : ℝ := (Real.sqrt (N * c))⁻¹

/-- `ζ_N(z) = a + s e^{iθ} z`. -/
def chart (a : ℂ) (s θ : ℝ) (z : ℂ) : ℂ := a + s * exp (θ * I) * z

/-- `d_I(x) = dist(x, I)`. -/
def dI (S : Set ℝ) (x : ℝ) : ℝ := infDist x S

/-- The strip `S_I`. -/
def strip (S : Set ℝ) : Set ℂ := {z | z.re ∈ S}

/-- A closed interval with nonempty interior, possibly unbounded. -/
structure IsStripInterval (S : Set ℝ) : Prop where
  closed : IsClosed S
  ordConnected : S.OrdConnected
  interior : (interior S).Nonempty

/-- The structure `IsStripInterval` is the one of the library. -/
theorem IsStripInterval.lib_eq : @IsStripInterval = @AKMW.IsStripInterval := by
  funext S
  exact propext ⟨fun h ↦ ⟨h.closed, h.ordConnected, h.interior⟩, fun h ↦ ⟨h.closed, h.ordConnected,
    h.interior⟩⟩

/-- `2 I° = {2u : u ∈ I°}`. -/
def freq (S : Set ℝ) : Set ℝ := (fun u ↦ 2 * u) '' interior S

open Classical in
/-- `m_λ`, `0 ≤ λ ≤ ∞`. -/
def mLim (S : Set ℝ) (lam : ℝ≥0∞) (z : ℂ) : ℝ :=
  if lam = ⊤ then (strip S).indicator (fun z ↦ Real.exp (-‖z‖ ^ 2)) z
  else Real.exp (-‖z‖ ^ 2 + 2 * (1 - lam.toReal) * dI S z.re ^ 2)

open Classical in
/-- `J_λ`, `0 ≤ λ ≤ ∞`, in `[0, ∞]`. -/
def eJ (S : Set ℝ) (lam : ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  if lam = ⊤ then ∫⁻ x in S, ENNReal.ofReal (Real.exp (2 * t * x - 2 * x ^ 2))
  else ∫⁻ x, ENNReal.ofReal
    (Real.exp (2 * t * x - 2 * x ^ 2 + 2 * (1 - lam.toReal) * dI S x ^ 2))

/-- `J_λ` as a real number; `eJ` is finite and positive on `2I°`. -/
def J (S : Set ℝ) (lam : ℝ≥0∞) (t : ℝ) : ℝ := (eJ S lam t).toReal

/-- The kernel `L_λ` (lines 1262-1265). -/
def Lker (S : Set ℝ) (lam : ℝ≥0∞) (z w : ℂ) : ℂ :=
  exp (-(z ^ 2 + conj w ^ 2) / 2) / 2 * ∫ t in freq S, exp (t * (z + conj w)) / (J S lam t : ℂ)

/-- The limiting kernel `K_λ` (lines 512-517). -/
def Kker (S : Set ℝ) (lam : ℝ≥0∞) (z w : ℂ) : ℂ :=
  (Real.sqrt (mLim S lam z * mLim S lam w) : ℂ) * Lker S lam z w

/-- The `k`-point function of the limiting process. -/
def detK (K : ℂ → ℂ → ℂ) (k : ℕ) (z : Fin k → ℂ) : ℝ := (Matrix.of fun i j ↦ K (z i) (z j)).det.re

/-- The rescaled droplet `D_N`. -/
def rescaledSet (D : Set ℂ) (a : ℂ) (s θ : ℝ) : Set ℂ := {z | chart a s θ z ∈ D}

/-- Local convergence in area (line 429). -/
def ConvergesInArea (E : ℕ → Set ℂ) (S : Set ℂ) : Prop :=
  ∀ R : ℝ, Tendsto (fun n ↦ area ((E n ∆ S) ∩ ball 0 R)) atTop (𝓝 0)

/-- `∂ = (∂_x - i ∂_y) / 2`. -/
def dz (f : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ f z 1 - I * fderiv ℝ f z I) / 2

/-- `∂̄ = (∂_x + i ∂_y) / 2`. -/
def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2

/-- `Q` as a complex valued function, used where it is real valued. -/
def fieldC (Q : ℂ → EReal) (z : ℂ) : ℂ := ((Q z).toReal : ℂ)

/-- The polynomial `H_N` (lines 953-956). -/
def HN (Q : ℂ → EReal) (N : ℕ) (a : ℂ) (s θ : ℝ) (z : ℂ) : ℂ :=
  N * (fieldC Q a / 2 + dz (fieldC Q) a * (s * exp (θ * I)) * z +
    dz (dz (fieldC Q)) a * (s * exp (θ * I)) ^ 2 * z ^ 2 / 2)

/-- `Ψ_N = N Q̂ ∘ ζ_N - 2 Re H_N`. -/
def PsiN (Q : ℂ → EReal) (σ : Measure ℂ) (N : ℕ) (a : ℂ) (s θ : ℝ) (z : ℂ) : ℝ :=
  N * (hatQ Q σ (chart a s θ z)).toReal - 2 * (HN Q N a s θ z).re

/-- `Ψ(z) = |z|² - 2 d_I(Re z)²`. -/
def PsiLim (S : Set ℝ) (z : ℂ) : ℝ := ‖z‖ ^ 2 - 2 * dI S z.re ^ 2

/-- `M_N = e^{2 Re H_N} w_N ∘ ζ_N`, for the one-body weight `w`. -/
def MN (Q : ℂ → EReal) (w : ℂ → ℝ≥0∞) (N : ℕ) (a : ℂ) (s θ : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (2 * (HN Q N a s θ z).re)) * w (chart a s θ z)

/-- `f_N = s_N (P ∘ ζ_N) e^{-H_N}` (lines 1077-1080). -/
def pull (Q : ℂ → EReal) (N : ℕ) (a : ℂ) (s θ : ℝ) (P : Polynomial ℂ) (z : ℂ) : ℂ :=
  s * P.eval (chart a s θ z) * exp (-HN Q N a s θ z)

/-- The transform `B b` (lines 1241-1243). -/
def transform (S : Set ℝ) (b : ℝ → ℂ) (z : ℂ) : ℂ :=
  exp (-z ^ 2 / 2) / (Real.sqrt (2 * Real.pi) : ℂ) * ∫ t in freq S, exp (t * z) * b t

/-- `‖b‖_λ²` (line 1245), in `[0, ∞]`. -/
def bnormSq (S : Set ℝ) (lam : ℝ≥0∞) (b : ℝ → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal Real.pi⁻¹ * ∫⁻ t in freq S, ‖b t‖ₑ ^ 2 * eJ S lam t

/-- Subharmonic functions: upper semicontinuous, locally bounded, submean on discs. -/
structure IsSubharmonic (Φ : ℂ → ℝ) : Prop where
  usc : UpperSemicontinuous Φ
  bdd : ∀ K : Set ℂ, IsCompact K → ∃ C, ∀ z ∈ K, |Φ z| ≤ C
  submean : ∀ z, ∀ r > 0, Φ z ≤ ⨍ w in ball z r, Φ w ∂area

/-- The structure `IsSubharmonic` is the one of the library. -/
theorem IsSubharmonic.lib_eq : @IsSubharmonic = @AKMW.IsSubharmonic := by
  funext Φ
  exact propext ⟨fun h ↦ ⟨h.usc, h.bdd, h.submean⟩, fun h ↦ ⟨h.usc, h.bdd, h.submean⟩⟩

/-- `Δ₀ Φ ≥ g` as distributions on the open set `U`. -/
def LaplacianGE (Φ g : ℂ → ℝ) (U : Set ℂ) : Prop :=
  ∀ φ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U → (∀ z, 0 ≤ φ z) →
    ∫ z, g z * φ z ∂area ≤ ∫ z, Φ z * (Laplacian.laplacian φ : ℂ → ℝ) z ∂area

/-- `∂̄ u = h` as distributions on `ℂ`. -/
def DbarEq (u h : ℂ → ℂ) : Prop :=
  LocallyIntegrable u area ∧ ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    -∫ z, u z * dbar φ z ∂area = ∫ z, h z * φ z ∂area

/-- `P` is an orthonormal basis of the polynomials of degree `< N` in `L²(w dA)`. -/
def IsOrthonormalPoly (w : ℂ → ℝ≥0∞) (N : ℕ) (P : Fin N → Polynomial ℂ) : Prop :=
  (∀ j, (P j).degree < N) ∧ ∀ i j,
    ∫ Z, (P i).eval Z * conj ((P j).eval Z) * ((w Z).toReal : ℂ) ∂area = if i = j then 1 else 0

/-- The holomorphic factor `L^{(N)}` of the rescaled correlation kernel. -/
def LN (Q : ℂ → EReal) (N : ℕ) (a : ℂ) (s θ : ℝ) (P : Fin N → Polynomial ℂ) (z w : ℂ) : ℂ :=
  ∑ j, pull Q N a s θ (P j) z * conj (pull Q N a s θ (P j) w)

/-- The unitary Fourier transform with phase `e^{-iyt}` (line 1268). -/
def fourierU (η : ℝ → ℂ) (y : ℝ) : ℂ :=
  (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ t : ℝ, exp (-(I * y * t)) * η t

end StripUniversality

namespace StripUniversality.Fourier

open scoped ENNReal ComplexConjugate Pointwise

/-- `γ` on the real line. -/
def rgam (x : ℝ) : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)

end StripUniversality.Fourier

namespace StripUniversality.Fourier

open scoped ENNReal ComplexConjugate

/-- `H_λ(u) = e^{2b² - 2bu} / J_λ(2b - u)` (lines 814-815). -/
def ampH (S : Set ℝ) (lam : ℝ≥0∞) (b u : ℝ) : ℝ :=
  Real.exp (2 * b ^ 2 - 2 * b * u) / J S lam (2 * b - u)

/-- The measure `m_λ dA`. -/
def massMeasure (S : Set ℝ) (lam : ℝ≥0∞) : Measure ℂ :=
  area.withDensity fun z ↦ ENNReal.ofReal (mLim S lam z)

end StripUniversality.Fourier

namespace StripUniversality.Fourier

open scoped ENNReal ComplexConjugate ContDiff

/-- `g(z) = e^{z²/2} f(z)`. -/
def gfun (f : ℂ → ℂ) (z : ℂ) : ℂ := exp (z ^ 2 / 2) * f z

end StripUniversality.Fourier

namespace StripUniversality.Dbar

open scoped ENNReal ContDiff symmDiff

/-- The rectangle `J + i[-R/2, R/2]`, `J = [α, β]`. -/
def rect (α β R : ℝ) : Set ℂ := {z | z.re ∈ Icc α β ∧ z.im ∈ Icc (-(R / 2)) (R / 2)}

/-- `E_{N,R}` (lines 1475-1477), for the rescaled set `D_N`. -/
def plate (DN : Set ℂ) (α β R : ℝ) : Set ℂ := DN ∩ rect α β R

end StripUniversality.Dbar

namespace StripUniversality.Dbar

open scoped ENNReal

/-- The kernel `log (1 + R² / |u|²)`; its value at `u = 0` is irrelevant. -/
def transferKer (R : ℝ) (u : ℂ) : ℝ := Real.log (1 + R ^ 2 / ‖u‖ ^ 2)

/-- The uniform probability measure on `E` (lines 1487-1489). -/
def unif (E : Set ℂ) : Measure ℂ := (volume E)⁻¹ • volume.restrict E

/-- `b_{N,R}` of (4.8) (lines 1490-1493). -/
def transfer (R : ℝ) (ν : Measure ℂ) (z : ℂ) : ℝ :=
  ∫ w, transferKer R (z - w) ∂ν

/-- `∫_ℝ log (1 + t⁻²) dt` (line 1501). -/
def transferConst : ℝ := ∫ t : ℝ, Real.log (1 + 1 / t ^ 2)

end StripUniversality.Dbar

namespace StripUniversality.Processes

open MeasureTheory Filter Topology Set Polynomial
open scoped ENNReal ComplexConjugate InnerProductSpace

/-- The space `𝒫_N` in `L²(M_N dA)`: the image of the polynomials of degree `< N` under `P ↦ s_N (P
∘ ζ_N) e^{-H_N}` (lines 1086-1087). It consists of the classes in `L²(M_N dA)` that have a
representative `pull p` with `deg p < N`; this is the full image if all these `pull p` are in
`L²(M_N dA)`, as is the case for `s > 0` and a measurable, everywhere finite weight that has an
orthonormal basis (`IsOrthonormalPoly`; see `memLp_pull`). -/
def pullSpace (Q : ℂ → EReal) (w : ℂ → ℝ≥0∞) (N : ℕ) (a : ℂ) (s θ : ℝ) :
    Submodule ℂ (Lp ℂ 2 (area.withDensity (MN Q w N a s θ))) where
  carrier := {F | ∃ p : ℂ[X], p.degree < N ∧
    F =ᵐ[area.withDensity (MN Q w N a s θ)] pull Q N a s θ p}
  zero_mem' := ⟨0, by rw [degree_zero]; exact WithBot.bot_lt_coe N, by
    filter_upwards [Lp.coeFn_zero ℂ 2 (area.withDensity (MN Q w N a s θ))] with z hz
    rw [hz]; simp [pull]⟩
  add_mem' := by
    rintro F G ⟨p, hp, hF⟩ ⟨q, hq, hG⟩
    refine ⟨p + q, (degree_add_le _ _).trans_lt (max_lt hp hq), ?_⟩
    filter_upwards [Lp.coeFn_add F G, hF, hG] with z h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    simp only [pull, eval_add]; ring
  smul_mem' := by
    rintro c F ⟨p, hp, hF⟩
    refine ⟨c • p, (degree_smul_le _ _).trans_lt hp, ?_⟩
    filter_upwards [Lp.coeFn_smul c F, hF] with z h1 h2
    rw [h1, Pi.smul_apply, h2]
    simp only [pull, eval_smul, smul_eq_mul]; ring

end StripUniversality.Processes

namespace StripUniversality.Processes

open MeasureTheory Filter Topology Set
open scoped ENNReal

/-- Area measure on the window `E^k`. -/
abbrev windowMeasure (E : Set ℂ) (k : ℕ) : Measure (Fin k → ℂ) :=
  Measure.pi fun _ ↦ area.restrict E

/-- The term `(-1)^l / l! ∫_{E^l} ρ_{k+l}(z, u) du` of the series (lines 1654-1658). -/
def janossyTerm (ρ : ∀ k : ℕ, (Fin k → ℂ) → ℝ) (E : Set ℂ) (k l : ℕ) (z : Fin k → ℂ) : ℝ :=
  (-1) ^ l / l.factorial * ∫ u, ρ (k + l) (Fin.append z u) ∂windowMeasure E l

end StripUniversality.Processes

namespace StripUniversality.Processes

open MeasureTheory Set
open scoped ENNReal
open TauCeti

/-- `P` is the law of the point measure of finitely many labelled points whose correlation densities
with respect to `dA` are `ρ k`, `k ≥ 0`. -/
structure HasDensities (P : Measure (PointMeasure ℂ)) (ρ : ∀ k : ℕ, (Fin k → ℂ) → ℝ) : Prop where
  /-- The densities are measurable. -/
  measurable (k : ℕ) : Measurable (ρ k)
  /-- The densities are nonnegative. -/
  nonneg (k : ℕ) (z : Fin k → ℂ) : 0 ≤ ρ k z
  /-- The law comes from a labelled configuration with these factorial moment densities. -/
  exists_law : ∃ (N : ℕ) (G : Measure (Fin N → ℂ)), IsProbabilityMeasure G ∧
    P = G.map PointMeasure.ofTuple ∧ ∀ (k : ℕ) (F : (Fin k → ℂ) → ℝ≥0∞), Measurable F →
      ∫⁻ x, ∑ e : Fin k ↪ Fin N, F (x ∘ e) ∂G =
        ∫⁻ z, F z * ENNReal.ofReal (ρ k z) ∂Measure.pi fun _ ↦ area

/-- The structure `HasDensities` is the one of the library. -/
theorem HasDensities.lib_eq : @HasDensities = @AKMW.Processes.HasDensities := by
  funext P ρ
  exact propext ⟨fun h ↦ ⟨h.measurable, h.nonneg, h.exists_law⟩, fun h ↦ ⟨h.measurable, h.nonneg,
    h.exists_law⟩⟩

end StripUniversality.Processes

namespace StripUniversality.Processes

open MeasureTheory Filter Topology Set
open scoped ENNReal
open TauCeti

/-- The hypotheses of the abstract limit theorem: laws of finite configurations whose correlation
densities `ρ j k` converge to `r k` in `L¹` on bounded windows, with bounds `C^k`. -/
structure DensityLimit (P : ℕ → Measure (PointMeasure ℂ)) (ρ : ℕ → ∀ k : ℕ, (Fin k → ℂ) → ℝ)
    (r : ∀ k : ℕ, (Fin k → ℂ) → ℝ) : Prop where
  /-- Eventually `P j` is the law of a finite configuration with densities `ρ j`. -/
  hasDensities : ∀ᶠ j in atTop, HasDensities (P j) (ρ j)
  /-- The limit densities are measurable. -/
  measurable (k : ℕ) : Measurable (r k)
  /-- Bounds of the form `C^k` on bounded windows. -/
  bound (E : Set ℂ) (hE : MeasurableSet E) (hEb : Bornology.IsBounded E) : ∃ C : ℝ, 0 ≤ C ∧
    (∀ᶠ j in atTop, ∀ k : ℕ, ∀ᵐ z ∂(Measure.pi fun _ : Fin k ↦ area).restrict (univ.pi fun _ ↦ E),
      |ρ j k z| ≤ C ^ k) ∧
    ∀ k : ℕ, ∀ᵐ z ∂(Measure.pi fun _ : Fin k ↦ area).restrict (univ.pi fun _ ↦ E),
      |r k z| ≤ C ^ k
  /-- Convergence in `L¹` on bounded windows. -/
  tendsto (k : ℕ) (E : Set ℂ) (hE : MeasurableSet E) (hEb : Bornology.IsBounded E) :
    Tendsto (fun j ↦ ∫⁻ z in univ.pi fun _ ↦ E, ‖ρ j k z - r k z‖ₑ ∂Measure.pi fun _ ↦ area)
      atTop (𝓝 0)

/-- The structure `DensityLimit` is the one of the library. -/
theorem DensityLimit.lib_eq : @DensityLimit = @AKMW.Processes.DensityLimit := by
  funext P ρ r
  refine propext ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun h ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [← HasDensities.lib_eq]; exact h.hasDensities
  · exact h.measurable
  · exact h.bound
  · exact h.tendsto
  · rw [HasDensities.lib_eq]; exact h.hasDensities
  · exact h.measurable
  · exact h.bound
  · exact h.tendsto

end StripUniversality.Processes

namespace StripUniversality.Processes

open MeasureTheory Filter Topology Set
open scoped ENNReal

/-- The alternating series (lines 1654-1658) for the Janossy density of exactly `k` points in `E`.
-/
def janossy (ρ : ∀ k : ℕ, (Fin k → ℂ) → ℝ) (E : Set ℂ) (k : ℕ) (z : Fin k → ℂ) : ℝ :=
  ∑' l, janossyTerm ρ E k l z

end StripUniversality.Processes

namespace StripUniversality.Processes

open MeasureTheory Set
open scoped ENNReal
open TauCeti

/-- The configuration of the points with labels in `R`. -/
def cfg {ι : Type*} (z : ι → ℂ) (R : Finset ι) : PointMeasure ℂ := ∑ i ∈ R, PointMeasure.dirac (z i)

end StripUniversality.Processes

namespace StripUniversality.Processes

open MeasureTheory Filter Topology Set Function
open scoped ENNReal
open TauCeti

/-- `Q` is the law on the configurations in `E` defined by the Janossy densities `j_k` of the
correlation densities `r` (lines 1671-1673): the probability of an event `A` is `∑_k (1/k!) ∫_{E^k}
1_A j_k`. -/
structure IsWindowLaw (r : ∀ k : ℕ, (Fin k → ℂ) → ℝ) (E : Set ℂ)
    (Q : Measure (PointMeasure ℂ)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure Q
  hasSum (A : Set (PointMeasure ℂ)) (hA : MeasurableSet A) :
    HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ *
      ∫ z, A.indicator (fun _ ↦ (1 : ℝ)) (cfg z Finset.univ) * janossy r E k z
        ∂windowMeasure E k) (Q.real A)

/-- The structure `IsWindowLaw` is the one of the library. -/
theorem IsWindowLaw.lib_eq : @IsWindowLaw = @AKMW.Processes.IsWindowLaw := by
  funext r E Q
  exact propext ⟨fun h ↦ ⟨h.isProbabilityMeasure, h.hasSum⟩, fun h ↦ ⟨h.isProbabilityMeasure,
    h.hasSum⟩⟩

end StripUniversality.Processes

namespace StripUniversality.Fourier

open scoped ENNReal ComplexConjugate ContDiff

/-- `J_0` is convex, as a function `ℝ → [0, ∞]`; the same holds for every `λ`. (Line 1342.) -/
theorem eJ_convex {S : Set ℝ}
    (hS : MeasurableSet S) (lam : ℝ≥0∞) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (s t : ℝ) :
    eJ S lam (a * s + b * t) ≤
      ENNReal.ofReal a * eJ S lam s + ENNReal.ofReal b * eJ S lam t := by
  exact AKMW.Fourier.eJ_convex hS lam ha hb hab s t

/-- `J_0` is convex and finite on `2I°` as a real function; the same holds for every `λ`. (Line
1342.) -/
theorem convexOn_J {S : Set ℝ} (hS : IsStripInterval S) (lam : ℝ≥0∞) :
    ConvexOn ℝ (freq S) (J S lam) ∧ ∀ t ∈ freq S, eJ S lam t < ⊤ := by
  have this := @AKMW.Fourier.convexOn_J
  rw [← IsStripInterval.lib_eq] at this
  exact this hS lam

end StripUniversality.Fourier

namespace StripUniversality.Fourier

open scoped ENNReal ComplexConjugate

/-- For `b = sup I < ∞` and `t ∈ 2I°`, `t < 2b`, and the exponent in `J_0` equals `2(t - 2b)x + 2b²`
for `x > b`. (Lines 497-498.) -/
theorem J_zero_exponent_right {S : Set ℝ} {b : ℝ} (hS : IsStripInterval S) (hb : IsLUB S b) {t : ℝ}
    (ht : t ∈ freq S) : t < 2 * b ∧ ∀ x > b,
      2 * t * x - 2 * x ^ 2 + 2 * (1 - (0 : ℝ≥0∞).toReal) * dI S x ^ 2 =
        2 * (t - 2 * b) * x + 2 * b ^ 2 := by
  have this := @AKMW.Fourier.J_zero_exponent_right
  rw [← IsStripInterval.lib_eq] at this
  exact this hS hb ht

/-- For `a = inf I > -∞` and `t ∈ 2I°`, `t > 2a`, and the exponent in `J_0` equals `2(t - 2a)x +
2a²` for `x < a`. (Lines 498-499.) -/
theorem J_zero_exponent_left {S : Set ℝ} {a : ℝ} (hS : IsStripInterval S) (ha : IsGLB S a) {t : ℝ}
    (ht : t ∈ freq S) : 2 * a < t ∧ ∀ x < a,
      2 * t * x - 2 * x ^ 2 + 2 * (1 - (0 : ℝ≥0∞).toReal) * dI S x ^ 2 =
        2 * (t - 2 * a) * x + 2 * a ^ 2 := by
  have this := @AKMW.Fourier.J_zero_exponent_left
  rw [← IsStripInterval.lib_eq] at this
  exact this hS ha ht

end StripUniversality.Fourier

namespace StripUniversality.Fourier

open scoped ENNReal ComplexConjugate ContDiff

/-- There is `δ > 0` such that `[t - δ, t]` or `[t, t + δ]` lies in `2I` for every `t ∈ 2I°`, and
then `J_∞(t) / J_1(t) ≥ ∫_0^δ γ`. (Lines 549-552.) -/
theorem exists_integral_rgam_le_ratio {S : Set ℝ} (hS : IsStripInterval S) :
    ∃ δ > 0, ∀ t ∈ freq S,
      (Icc (t - δ) t ⊆ (fun u : ℝ ↦ 2 * u) '' S ∨ Icc t (t + δ) ⊆ (fun u : ℝ ↦ 2 * u) '' S) ∧
      ∫ u in (0 : ℝ)..δ, rgam u ≤ J S ⊤ t / J S 1 t := by
  have this := @AKMW.Fourier.exists_integral_rgam_le_ratio
  rw [← IsStripInterval.lib_eq] at this
  exact this hS

/-- For `2b - u ∈ 2I°`: `H_λ(u) = e^{2b² - 2bu} / J_λ(2b - u) ≤ C_I e^{-u²/2}`. The constant depends
neither on `λ` nor on `b`, and `b` may be any real number. (Line 817.) -/
theorem exists_amplitude_le {S : Set ℝ} (hS : IsStripInterval S) :
    ∃ C > 0, ∀ (lam : ℝ≥0∞) (b u : ℝ), 2 * b - u ∈ freq S →
      Real.exp (2 * b ^ 2 - 2 * b * u) / J S lam (2 * b - u) ≤ C * Real.exp (-u ^ 2 / 2) := by
  have this := @AKMW.Fourier.exists_amplitude_le
  rw [← IsStripInterval.lib_eq] at this
  exact this hS

end StripUniversality.Fourier

namespace StripUniversality.Fourier

open scoped ENNReal ComplexConjugate

/-- With `b = sup I < ∞` and `L = 2(b - inf I)`: `H_0(u) ≤ 2u` on `(0, L)`. (Line 834.) -/
theorem ampH_zero_le {S : Set ℝ} {b : ℝ} (hS : IsStripInterval S) (hb : IsLUB S b) {u : ℝ}
    (hu : 2 * b - u ∈ freq S) : ampH S 0 b u ≤ 2 * u := by
  have this := @AKMW.Fourier.ampH_zero_le
  rw [← IsStripInterval.lib_eq] at this
  exact this hS hb hu

/-- With `b = sup I < ∞`: `H_0(u)^{-1} = 1/(2u) + O_I(1)` as `u ↓ 0`. (Line 830.) -/
theorem exists_ampH_zero_inv_sub_le {S : Set ℝ} {b : ℝ} (hS : IsStripInterval S) (hb : IsLUB S b) :
    ∃ u₀ > 0, ∃ C : ℝ, ∀ u, 0 < u → u ≤ u₀ →
      2 * b - u ∈ freq S ∧ |(ampH S 0 b u)⁻¹ - 1 / (2 * u)| ≤ C := by
  have this := @AKMW.Fourier.exists_ampH_zero_inv_sub_le
  rw [← IsStripInterval.lib_eq] at this
  exact this hS hb

/-- With `b = sup I < ∞`: `H_0(u) ∼ 2u` as `u ↓ 0`. (Line 835.) -/
theorem tendsto_ampH_zero_div {S : Set ℝ} {b : ℝ} (hS : IsStripInterval S) (hb : IsLUB S b) :
    Tendsto (fun u ↦ ampH S 0 b u / (2 * u)) (𝓝[>] 0) (𝓝 1) := by
  have this := @AKMW.Fourier.tendsto_ampH_zero_div
  rw [← IsStripInterval.lib_eq] at this
  exact this hS hb

/-- With `b = sup I < ∞`, `L = 2(b - inf I)`, `q_λ(x) = K_λ(x, x)`: `4r e^{2λr²} q_λ(b+r) =
∫_0^{2rL} e^{-v} H_λ(v/(2r)) dv`, and the integral converges. Printed for `0 < λ < ∞`; it holds for
`λ = 0` too. (Lines 820-822.) -/
theorem four_mul_Kker_right_eq {S : Set ℝ} {lam : ℝ≥0∞} {b : ℝ}
    (hS : IsStripInterval S) (hb : IsLUB S b) (h : lam ≠ ⊤) {r : ℝ}
    (hr : 0 < r) :
    IntegrableOn (fun v ↦ Real.exp (-v) * ampH S lam b (v / (2 * r)))
      {v : ℝ | 2 * b - v / (2 * r) ∈ freq S} ∧
    4 * r * Real.exp (2 * lam.toReal * r ^ 2) * (Kker S lam (b + r : ℝ) (b + r : ℝ)).re =
      ∫ v in {v : ℝ | 2 * b - v / (2 * r) ∈ freq S},
        Real.exp (-v) * ampH S lam b (v / (2 * r)) := by
  have this := @AKMW.Fourier.four_mul_Kker_right_eq
  rw [← IsStripInterval.lib_eq] at this
  exact this hS hb h hr

/-- With `b = sup I < ∞`, `L = 2(b - inf I)`, `q_λ(x) = K_λ(x, x)`: `4r² q_0(b+r) = ∫_0^{2rL} e^{-v}
r H_0(v/(2r)) dv`, and the integral converges. (Lines 837-838.) -/
theorem four_mul_sq_Kker_zero_right_eq {S : Set ℝ} {b : ℝ}
    (hS : IsStripInterval S) (hb : IsLUB S b) {r : ℝ}
    (hr : 0 < r) :
    IntegrableOn (fun v ↦ Real.exp (-v) * (r * ampH S 0 b (v / (2 * r))))
      {v : ℝ | 2 * b - v / (2 * r) ∈ freq S} ∧
    4 * r ^ 2 * (Kker S 0 (b + r : ℝ) (b + r : ℝ)).re =
      ∫ v in {v : ℝ | 2 * b - v / (2 * r) ∈ freq S},
        Real.exp (-v) * (r * ampH S 0 b (v / (2 * r))) := by
  have this := @AKMW.Fourier.four_mul_sq_Kker_zero_right_eq
  rw [← IsStripInterval.lib_eq] at this
  exact this hS hb hr

/-- For `I = [x₀,x₁]`, `q_λ(x) = K_λ(x, x)` and every `0 ≤ λ ≤ ∞`, `∫ q_λ = ½ ∫_{2I°} J_λ(t)⁻¹ (∫
e^{2tx-x²} m_λ(x) dx) dt = |I|`; all the integrals converge. (Lines 841-845.) -/
theorem integral_Kker_self_eq_integral_freq {x₀ x₁ : ℝ} (h : x₀ < x₁) (lam : ℝ≥0∞) :
    Integrable (fun x : ℝ ↦ (Kker (Icc x₀ x₁) lam x x).re) ∧
    (∀ t ∈ freq (Icc x₀ x₁),
      Integrable fun x : ℝ ↦ Real.exp (2 * t * x - x ^ 2) * mLim (Icc x₀ x₁) lam x) ∧
    IntegrableOn (fun t ↦ 1 / J (Icc x₀ x₁) lam t *
      ∫ x : ℝ, Real.exp (2 * t * x - x ^ 2) * mLim (Icc x₀ x₁) lam x) (freq (Icc x₀ x₁)) ∧
    ∫ x : ℝ, (Kker (Icc x₀ x₁) lam x x).re =
      1 / 2 * ∫ t in freq (Icc x₀ x₁), 1 / J (Icc x₀ x₁) lam t *
        ∫ x : ℝ, Real.exp (2 * t * x - x ^ 2) * mLim (Icc x₀ x₁) lam x ∧
    1 / 2 * ∫ t in freq (Icc x₀ x₁), 1 / J (Icc x₀ x₁) lam t *
        ∫ x : ℝ, Real.exp (2 * t * x - x ^ 2) * mLim (Icc x₀ x₁) lam x = x₁ - x₀ := by
  exact AKMW.Fourier.integral_Kker_self_eq_integral_freq h lam

end StripUniversality.Fourier

namespace StripUniversality.Fourier

open scoped ENNReal ComplexConjugate ContDiff

/-- `H_λ`, the set of classes in `L²(m_λ dA)` of the functions `𝓑 b` with `‖b‖_λ < ∞`, is complete,
so it is a closed subspace and a Hilbert space. (Line 1251.) -/
theorem isComplete_transform_image {S : Set ℝ} (hS : IsStripInterval S) (lam : ℝ≥0∞) :
    IsComplete {u : Lp ℂ 2 (massMeasure S lam) | ∃ b : ℝ → ℂ, Measurable b ∧
      bnormSq S lam b < ⊤ ∧ u =ᵐ[massMeasure S lam] transform S b} ∧
    IsClosed {u : Lp ℂ 2 (massMeasure S lam) | ∃ b : ℝ → ℂ, Measurable b ∧
      bnormSq S lam b < ⊤ ∧ u =ᵐ[massMeasure S lam] transform S b} := by
  have this := @AKMW.Fourier.isComplete_transform_image
  rw [← IsStripInterval.lib_eq] at this
  exact this hS lam

end StripUniversality.Fourier

namespace StripUniversality.Fourier

open scoped ENNReal ComplexConjugate

/-- The three equalities behind the isometry in Lemma 3.4, for `f = 𝓑 b` with `‖b‖_λ < ∞` and `g =
e^{z²/2} f`: `∫ |f|² m_λ dA` equals the integral of `π⁻¹ e^{-x²} m_λ(x) |g(x + iy)|²`, then `π⁻¹
∫_{2I°} |b(t)|² (∫ e^{2tx-x²} m_λ(x) dx) dt`, and then `‖b‖_λ²`. (Lines 1272-1279.) -/
theorem lintegral_transform_steps {S : Set ℝ} {b : ℝ → ℂ} (hS : IsStripInterval S) (lam : ℝ≥0∞)
    (hb : Measurable b) (hfin : bnormSq S lam b < ⊤) :
    ∫⁻ z, ‖transform S b z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam z) ∂area =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-x ^ 2) * mLim S lam x) *
        ∫⁻ y : ℝ, ‖gfun (transform S b) (x + y * I)‖ₑ ^ 2 ∧
    ENNReal.ofReal Real.pi⁻¹ * ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-x ^ 2) * mLim S lam x) *
        ∫⁻ y : ℝ, ‖gfun (transform S b) (x + y * I)‖ₑ ^ 2 =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ t in freq S, ‖b t‖ₑ ^ 2 *
        ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (2 * t * x - x ^ 2) * mLim S lam x) ∧
    ENNReal.ofReal Real.pi⁻¹ * ∫⁻ t in freq S, ‖b t‖ₑ ^ 2 *
        ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (2 * t * x - x ^ 2) * mLim S lam x) =
      bnormSq S lam b := by
  have this := @AKMW.Fourier.lintegral_transform_steps
  rw [← IsStripInterval.lib_eq] at this
  exact this hS lam hb hfin

/-- The growth bound (3.36) for `g = e^{z²/2} f`: `|g(x+iy)| ≤ C (2+|x|+|y|)^A e^{x²-d_I(x)²}`, with
the constants `C` and `A ≥ 0` of the growth bound for `f`. (Lines 1288-1290.) -/
theorem norm_gfun_le {f : ℂ → ℂ} {C A : ℝ} (S : Set ℝ) (hA : 0 ≤ A)
    (h : ∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A) (x y : ℝ) :
    ‖gfun f (x + y * I)‖ ≤ C * (2 + |x| + |y|) ^ A * Real.exp (x ^ 2 - dI S x ^ 2) := by
  exact AKMW.Fourier.norm_gfun_le S hA h x y

end StripUniversality.Fourier

namespace StripUniversality.Fourier

open scoped ENNReal ComplexConjugate ContDiff SchwartzMap

/-- For an entire `f` with the growth bound of Proposition 3.3 and `g = e^{z²/2} f`: `x ↦ g(x + i·)`
is continuous with values in `𝓢'(ℝ)`, with the topology of pointwise convergence on `𝓢'(ℝ)`. (Lines
1291-1292.) -/
theorem exists_continuous_tempered {f : ℂ → ℂ} {C A : ℝ} (S : Set ℝ) (hf : Differentiable ℂ f)
    (h : ∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A) :
    ∃ G : ℝ → 𝓢'(ℝ, ℂ), Continuous G ∧ ∀ (x : ℝ) (φ : 𝓢(ℝ, ℂ)),
      Integrable (fun y : ℝ ↦ gfun f (x + y * I) * φ y) ∧
      G x φ = ∫ y : ℝ, gfun f (x + y * I) * φ y := by
  exact AKMW.Fourier.exists_continuous_tempered S hf h

/-- For an entire `f` with the growth bound of Proposition 3.3 and `g = e^{z²/2} f`: the equation
`∂_x ĝ = t ĝ` for the partial Fourier transform `ĝ(x, t)` of `g` in the vertical variable, tested
against `η ∈ C_c^∞`. The integrals converge. (Lines 1292-1294.) -/
theorem hasDerivAt_partial_fourier {f : ℂ → ℂ} {C A : ℝ} {η : ℝ → ℂ}
    (S : Set ℝ) (hf : Differentiable ℂ f)
    (h : ∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (x : ℝ) :
    Integrable (fun y : ℝ ↦ gfun f (x + y * I) * fourierU η y) ∧
    Integrable (fun y : ℝ ↦ gfun f (x + y * I) * fourierU (fun t ↦ t * η t) y) ∧
    HasDerivAt (fun x : ℝ ↦ ∫ y : ℝ, gfun f (x + y * I) * fourierU η y)
      (∫ y : ℝ, gfun f (x + y * I) * fourierU (fun t ↦ t * η t) y) x := by
  exact AKMW.Fourier.hasDerivAt_partial_fourier S hf h hη hc x

/-- For an entire `f` with the growth bound of Proposition 3.3 and `g = e^{z²/2} f`: the equation
`∂_x (e^{-tx} ĝ) = 0` for the partial Fourier transform `ĝ(x, t)` of `g` in the vertical variable,
tested against `η ∈ C_c^∞`. The integrals converge. (Lines 1294-1296.) -/
theorem hasDerivAt_exp_mul_partial_fourier {f : ℂ → ℂ} {C A : ℝ} {η : ℝ → ℂ}
    (S : Set ℝ) (hf : Differentiable ℂ f)
    (h : ∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (x : ℝ) :
    Integrable (fun y : ℝ ↦
      gfun f (x + y * I) * fourierU (fun t ↦ (Real.exp (-(t * x)) : ℂ) * η t) y) ∧
    HasDerivAt (fun x : ℝ ↦ ∫ y : ℝ,
      gfun f (x + y * I) * fourierU (fun t ↦ (Real.exp (-(t * x)) : ℂ) * η t) y) 0 x := by
  exact AKMW.Fourier.hasDerivAt_exp_mul_partial_fourier S hf h hη hc x

end StripUniversality.Fourier

namespace StripUniversality.Fourier

open scoped ENNReal ComplexConjugate ContDiff

/-- For `g = e^{z²/2} f`: `∫_I e^{-2x²} ∫_ℝ |g(x + iy)|² dy dx = π ∫_{S_I} |f|² m_λ dA`. (Lines
1300-1304.) -/
theorem lintegral_lines_eq {S : Set ℝ} {f : ℂ → ℂ}
    (hS : MeasurableSet S) (lam : ℝ≥0∞) (hf : Continuous f) :
    ∫⁻ x in S, ENNReal.ofReal (Real.exp (-2 * x ^ 2)) * ∫⁻ y : ℝ, ‖gfun f (x + y * I)‖ₑ ^ 2 =
      ENNReal.ofReal Real.pi *
        ∫⁻ z in strip S, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam z) ∂area := by
  exact AKMW.Fourier.lintegral_lines_eq hS lam hf

/-- If `f` has norm at most one in `L²(m_λ dA)`, then `∫_I e^{-2x²} ∫_ℝ |g(x + iy)|² dy dx ≤ π`,
where `g = e^{z²/2} f`. (Lines 1300-1304.) -/
theorem lintegral_lines_le {S : Set ℝ} {f : ℂ → ℂ}
    (hS : MeasurableSet S) (lam : ℝ≥0∞) (hf : Continuous f)
    (hL2 : ∫⁻ z, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam z) ∂area ≤ 1) :
    ∫⁻ x in S, ENNReal.ofReal (Real.exp (-2 * x ^ 2)) * ∫⁻ y : ℝ, ‖gfun f (x + y * I)‖ₑ ^ 2 ≤
      ENNReal.ofReal Real.pi := by
  exact AKMW.Fourier.lintegral_lines_le hS lam hf hL2

/-- Let `f` be entire with `∫ |f|² m_λ dA ≤ 1`, and `g = e^{z²/2} f`. For almost every `x ∈ I`,
`ĝ(x, ·) ∈ L²(ℝ)`. That is, `g(x + i·) ∈ L²(ℝ)`, and its Fourier transform is represented by a
function `β ∈ L²(ℝ)` of the same norm. (Line 1305.) -/
theorem ae_partial_fourier_memLp {S : Set ℝ} {f : ℂ → ℂ}
    (hS : MeasurableSet S) (lam : ℝ≥0∞) (hf : Differentiable ℂ f)
    (hL2 : ∫⁻ z, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam z) ∂area ≤ 1) :
    ∀ᵐ x : ℝ, x ∈ S → MemLp (fun y : ℝ ↦ gfun f (x + y * I)) 2 ∧
      ∃ β : ℝ → ℂ, Measurable β ∧ MemLp β 2 ∧
        ∫⁻ t, ‖β t‖ₑ ^ 2 = ∫⁻ y : ℝ, ‖gfun f (x + y * I)‖ₑ ^ 2 ∧
        ∀ η : ℝ → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η →
          ∫ y : ℝ, gfun f (x + y * I) * fourierU η y = ∫ t : ℝ, β t * η t := by
  exact AKMW.Fourier.ae_partial_fourier_memLp hS lam hf hL2

/-- Let `f` be entire with the growth bound of Proposition 3.3 and finite norm in `L²(m_λ dA)`. Then
the distribution `b = ĝ(0, ·)` of (3.37) is a function in `L²_loc(ℝ)`. (Lines 1300-1308.) -/
theorem exists_locally_sq_integrable_spectrum {S : Set ℝ}
    (hS : IsStripInterval S) (lam : ℝ≥0∞) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {C A : ℝ}
    (hgrowth : ∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A)
    (hL2 : ∫⁻ z, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam z) ∂area < ⊤) :
    ∃ b : ℝ → ℂ, Measurable b ∧
      (∀ K : Set ℝ, IsCompact K → MemLp b 2 (volume.restrict K)) ∧
      ∀ η : ℝ → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η →
        ∫ y : ℝ, (exp ((y * I : ℂ) ^ 2 / 2) * f (y * I)) * fourierU η y = ∫ t : ℝ, b t * η t
    := by
  have this := @AKMW.Fourier.exists_locally_sq_integrable_spectrum
  rw [← IsStripInterval.lib_eq] at this
  exact this hS lam hf hgrowth hL2

end StripUniversality.Fourier

namespace StripUniversality.Dbar

open scoped ComplexConjugate ContDiff ENNReal

/-- The estimate of Lemma 4.1, for a subharmonic `Φ` and a smooth compactly supported `h`, with a
second proof. For smooth weights it uses the same lemma as `hormander`, so it is not an independent
proof; it follows the paper in the passage from smooth weights to `Φ`: monotone mollification and
weak limits of the solutions. (Lines 1386-1430.) -/
theorem hormander_printed {Φ : ℂ → ℝ} {h : ℂ → ℂ} {a : ℝ} {U : Set ℂ}
    (hs : IsSubharmonic Φ) (ha : 0 < a) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (hU : IsOpen U) (hsub : tsupport h ⊆ U)
    (hlap : LaplacianGE Φ (fun _ ↦ a) U) :
    ∃ v : ℂ → ℂ, DbarEq v h ∧
      ∫⁻ z, ‖v z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φ z)) ∂area ≤
        ENNReal.ofReal (4 / a) * ∫⁻ z, ‖h z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φ z)) ∂area := by
  have this := @AKMW.Dbar.hormander_printed
  rw [← IsSubharmonic.lib_eq] at this
  exact this hs ha hh hhc hU hsub hlap

end StripUniversality.Dbar

namespace StripUniversality.Dbar

open scoped ENNReal

/-- For every `ε > 0` and every polynomial `P`, the entire function `e^{-H_N} P` belongs to
`L²(e^{-Ψ_N - ε|z|²} dA)`. (Lines 1452-1455.) -/
theorem lintegral_remark_lt_top {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ}
    (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (N : ℕ) (a : ℂ)
    (s θ : ℝ) {ε : ℝ} (hε : 0 < ε) (P : Polynomial ℂ) :
    Differentiable ℂ (fun z ↦ exp (-HN Q N a s θ z) * P.eval z) ∧
      ∫⁻ z, ‖exp (-HN Q N a s θ z) * P.eval z‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-(PsiN Q σ N a s θ z + ε * ‖z‖ ^ 2))) ∂area < ⊤ := by
  have this := @AKMW.Dbar.lintegral_remark_lt_top
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq] at this
  exact this hset N a s θ hε P

/-- The bound on the degree is lost if `ε|z|²` is added to the weight. With `Ψ_N` alone, every
entire function in the weighted space belongs to `𝒫_N`. With `Ψ_N + ε|z|²` the space contains
`e^{-H_N} P` with `deg P = d` for every `d`, and it contains entire functions outside `𝒫_N`. (Lines
1452-1455.) -/
theorem degree_constraint_lost {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {s : ℝ} {N : ℕ}
    (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (hN : 0 < N) (a : ℂ)
    (hs : 0 < s) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∀ g : ℂ → ℂ, Differentiable ℂ g →
      ∫⁻ z, ‖g z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-PsiN Q σ N a s θ z)) ∂area < ⊤ →
        ∃ P : Polynomial ℂ, P.degree < N ∧ pull Q N a s θ P = g) ∧
    (∀ d : ℕ, ∃ P : Polynomial ℂ, P.natDegree = d ∧
      ∫⁻ z, ‖exp (-HN Q N a s θ z) * P.eval z‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-(PsiN Q σ N a s θ z + ε * ‖z‖ ^ 2))) ∂area < ⊤) ∧
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∫⁻ z, ‖g z‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-(PsiN Q σ N a s θ z + ε * ‖z‖ ^ 2))) ∂area < ⊤ ∧
      ∀ P : Polynomial ℂ, P.degree < N → pull Q N a s θ P ≠ g := by
  have this := @AKMW.Dbar.degree_constraint_lost
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq] at this
  exact this hset hN a hs θ hε

end StripUniversality.Dbar

namespace StripUniversality.Dbar

open scoped ENNReal ContDiff

/-- The rescaled potential `Ψ_N` is subharmonic on `ℂ`. (Line 1481.) -/
theorem isSubharmonic_PsiN {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {s : ℝ}
    (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (N : ℕ) (a : ℂ)
    (hs : 0 < s) (θ : ℝ) : IsSubharmonic (PsiN Q σ N a s θ) := by
  have this := @AKMW.Dbar.isSubharmonic_PsiN
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq, ← IsSubharmonic.lib_eq] at this
  exact this hset N a hs θ

end StripUniversality.Dbar

namespace StripUniversality.Dbar

open scoped ENNReal

/-- At infinity, `N Q̂(ζ_N(z)) = 2 N log |z| + O_N(1)`. (Line 1534.) -/
theorem exists_abs_hatQ_chart_sub_le {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ}
    (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (N : ℕ)
    (a : ℂ) {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    ∃ r C : ℝ, 1 ≤ r ∧ ∀ z : ℂ, r ≤ ‖z‖ →
      |N * (hatQ Q σ (chart a s θ z)).toReal - 2 * N * Real.log ‖z‖| ≤ C := by
  have this := @AKMW.Dbar.exists_abs_hatQ_chart_sub_le
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq] at this
  exact this hset N a hs θ

end StripUniversality.Dbar

namespace StripUniversality.Dbar

open scoped ENNReal ComplexConjugate

/-- Let `g` be entire with `∫ |g|² e^{-Ψ_N} dA < ∞`, and `e^{H_N(z)} g(z) = ∑ c_j z^j`. Then the
radial integral in lines 1537-1540 is finite for some `r_N > 0`, and `c_j = 0` for all `j ≥ N - 1`.
Hence `e^{H_N} g` is a polynomial of degree at most `N - 2`. (Lines 1530-1542.) -/
theorem power_series_argument {N : ℕ} {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {s θ : ℝ} {a : ℂ}
    {g : ℂ → ℂ} (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (hs : 0 < s)
    (hg : Differentiable ℂ g)
    (hfin : ∫⁻ z, ‖g z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-PsiN Q σ N a s θ z)) ∂area < ⊤) :
    ∃ c : ℕ → ℂ, (∀ z, HasSum (fun j ↦ c j * z ^ j) (exp (HN Q N a s θ z) * g z)) ∧
      (∃ r > 0, ∫⁻ ρ in Ioi r,
        ∑' j, ENNReal.ofReal (‖c j‖ ^ 2 * ρ ^ (2 * (j : ℤ) - 2 * N + 1)) < ⊤) ∧
      (∀ j, N - 1 ≤ j → c j = 0) ∧
      ∀ z, exp (HN Q N a s θ z) * g z = ∑ j ∈ Finset.range (N - 1), c j * z ^ j := by
  have this := @AKMW.Dbar.power_series_argument
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq] at this
  exact this hset hs hg hfin

end StripUniversality.Dbar

namespace StripUniversality.Dbar

open scoped ENNReal ContDiff

/-- The bounds of the potential `b_{N,R}` of the plate `E_{N,R}`, along particle numbers `n j → ∞`:
`J = [α, β]` is a closed interval in the interior of the strip interval, `ℓ = β - α`, and `R` is
large. (Lines 1475-1477, 1497-1502.) -/
theorem transfer_display_along {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ} {α β : ℝ}
    {S : Set ℝ} {n : ℕ → ℕ} (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) (hn : Tendsto n atTop atTop) {a : ℕ → ℂ}
    (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S))
    (hαβ : α < β) (hJ : Icc α β ⊆ interior S) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ᶠ j : ℕ in atTop, ∀ z : ℂ,
      0 ≤ transfer R (unif (plate (rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j))
        α β R)) z ∧
      transfer R (unif (plate (rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) α β R)) z ≤
        2 / ((β - α) * R) * ∫ _u in Icc α β, ∫ v in Icc (-(R / 2)) (R / 2),
          Real.log (1 + R ^ 2 / (z.im - v) ^ 2) ∧
      2 / ((β - α) * R) * ∫ _u in Icc α β, ∫ v in Icc (-(R / 2)) (R / 2),
          Real.log (1 + R ^ 2 / (z.im - v) ^ 2) ≤ 2 * ∫ t : ℝ, Real.log (1 + 1 / t ^ 2) ∧
      Integrable fun t : ℝ ↦ Real.log (1 + 1 / t ^ 2) := by
  have this := @AKMW.Dbar.transfer_display_along
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq, ← IsStripInterval.lib_eq] at this
  exact this hset hp hc hn ha θ hS harea hαβ hJ

/-- The two displays in the setting of Lemma 4.2, along `n j → ∞`, with `f = transform S b ∈ 𝒟`,
`Ψ_N = PsiN …`, `Φ = Ψ_N + b_{N,R}` and `E_{N,R} = plate …`. For fixed large `R` and all large `j`,
there is one `u = u_{N,R}` with `∂̄u = f ∂̄χ_R` and all three inequalities, the last integral is
finite, and `h = h_{N,R}` is the entire representative of `χ_R f - u`, with finite weighted norm in
both printed forms. (Lines 1521-1526, 1530-1533.) -/
theorem solution_display_along {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ} {α β : ℝ}
    {S : Set ℝ} {n : ℕ → ℕ} (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) (hn : Tendsto n atTop atTop) {a : ℕ → ℂ}
    (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S))
    {χ : ℝ → ℂ → ℝ} {Cχ : ℝ} (hχ : ∀ R > 0, ContDiff ℝ (⊤ : ℕ∞) (χ R) ∧
      (∀ z ∈ ball (0 : ℂ) R, χ R z = 1) ∧ tsupport (χ R) ⊆ ball 0 (2 * R) ∧
      (∀ z, 0 ≤ χ R z ∧ χ R z ≤ 1) ∧ ∀ z, ‖fderiv ℝ (χ R) z‖ ≤ Cχ / R)
    (hαβ : α < β) (hJ : Icc α β ⊆ interior S) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ᶠ j : ℕ in atTop, ∀ b : ℝ → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) b → HasCompactSupport b → tsupport b ⊆ freq S → ∃ u h : ℂ → ℂ,
        DbarEq u (fun z ↦ transform S b z * dbar (fun w ↦ (χ R w : ℂ)) z) ∧
        ∫⁻ z, ‖u z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp
            (-PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z)) ∂area ≤
          ENNReal.ofReal (Real.exp (2 * transferConst)) * ∫⁻ z, ‖u z‖ₑ ^ 2 *
            ENNReal.ofReal (Real.exp (-(PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z +
              transfer R (unif (plate (rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j))
                α β R)) z))) ∂area ∧
        ENNReal.ofReal (Real.exp (2 * transferConst)) * ∫⁻ z, ‖u z‖ₑ ^ 2 *
            ENNReal.ofReal (Real.exp (-(PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z +
              transfer R (unif (plate (rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j))
                α β R)) z))) ∂area ≤
          ENNReal.ofReal (17 ^ 2 * Real.exp (2 * transferConst) * R ^ 2) *
            ∫⁻ z, ‖transform S b z * dbar (fun w ↦ (χ R w : ℂ)) z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp
              (-(PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z +
                transfer R (unif (plate (rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j))
                  α β R)) z))) ∂area ∧
        ENNReal.ofReal (17 ^ 2 * Real.exp (2 * transferConst) * R ^ 2) *
            ∫⁻ z, ‖transform S b z * dbar (fun w ↦ (χ R w : ℂ)) z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp
              (-(PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z +
                transfer R (unif (plate (rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j))
                  α β R)) z))) ∂area ≤
          ENNReal.ofReal (17 ^ 2 * Cχ ^ 2 * Real.exp (2 * transferConst)) *
            ∫⁻ z in {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R}, ‖transform S b z‖ₑ ^ 2 * ENNReal.ofReal
              (Real.exp (-PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z)) ∂area ∧
        ∫⁻ z in {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R}, ‖transform S b z‖ₑ ^ 2 * ENNReal.ofReal
            (Real.exp (-PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z)) ∂area < ⊤ ∧
        Differentiable ℂ h ∧ (∀ᵐ z ∂area, χ R z * transform S b z - u z = h z) ∧
        ∫⁻ z, ‖h z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp
          (-PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z)) ∂area < ⊤ ∧
        ∫⁻ z, ‖exp (HN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z) * h z‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-(n j * (hatQ Q σ
            (chart (a j) (scale (fieldLap Q p) (n j)) (θ j) z)).toReal))) ∂area < ⊤ := by
  have this := @AKMW.Dbar.solution_display_along
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq, ← IsStripInterval.lib_eq] at this
  exact this hset hp hc hn ha θ hS harea hχ hαβ hJ

end StripUniversality.Dbar

namespace StripUniversality.Assembly

open MeasureTheory Filter Topology Set Metric Polynomial
open scoped ENNReal ComplexConjugate

/-- For fixed `v`, the function `L^{(N)}(·, v)` belongs to `𝒫_N`, the space of rescaled polynomials.
(Line 1355.) -/
theorem exists_LN_eq_pull {w : ℂ → ℝ≥0∞} {N : ℕ} {P : Fin N → ℂ[X]}
    (Q : ℂ → EReal) (hP : IsOrthonormalPoly w N P) (a : ℂ) (s θ : ℝ)
    (v : ℂ) : ∃ q : ℂ[X], q.degree < N ∧ ∀ z, LN Q N a s θ P z v = pull Q N a s θ q z := by
  exact AKMW.Assembly.exists_LN_eq_pull Q hP a s θ v

/-- `L^{(N)}` is the reproducing kernel of `𝒫_N` in `L²(M_N dA)`. (Line 1355.) -/
theorem integral_LN_mul_pull {w : ℂ → ℝ≥0∞} {N : ℕ} {s : ℝ} {P : Fin N → ℂ[X]}
    (hw : Measurable w) (hfin : ∀ Z, w Z ≠ ∞)
    (hP : IsOrthonormalPoly w N P) (Q : ℂ → EReal) (a : ℂ) (hs : 0 < s) (θ : ℝ) {q : ℂ[X]}
    (hq : q.degree < N) (z : ℂ) :
    ∫ v, pull Q N a s θ q v * LN Q N a s θ P z v ∂area.withDensity (MN Q w N a s θ) =
      pull Q N a s θ q z := by
  exact AKMW.Assembly.integral_LN_mul_pull hw hfin hP Q a hs θ hq z

end StripUniversality.Assembly

namespace StripUniversality.Assembly

open Complex
open scoped ComplexConjugate

/-- `∂_z^j ∂̄_w^k L(z₀, z₀) = ∂^j ∂̄^k l(z₀)` for `L(z, w) = G(z, w̄)`, `G` entire, and `l(z) = L(z,
z)`; the paper takes `z₀ = 0`. (Lines 1597-1601.) -/
theorem dz_dbar_diag {G : ℂ × ℂ → ℂ} (hG : Differentiable ℂ G) (j k : ℕ) (z₀ : ℂ) :
    dz^[j] (fun z ↦ dbar^[k] (fun w ↦ G (z, conj w)) z₀) z₀ =
      dz^[j] (dbar^[k] fun z ↦ G (z, conj z)) z₀ := by
  exact AKMW.Assembly.dz_dbar_diag hG j k z₀

end StripUniversality.Assembly

namespace StripUniversality.Processes

open MeasureTheory Filter Topology Set Polynomial
open scoped ENNReal ComplexConjugate InnerProductSpace

/-- The functions `q_j = s_N (p_j ∘ ζ_N) e^{-H_N}` form an orthonormal basis of `𝒫_N` in `L²(M_N
dA)`. (Lines 1613-1617.) -/
theorem exists_orthonormalBasis_pull {w : ℂ → ℝ≥0∞} {N : ℕ} {P : Fin N → ℂ[X]} {s : ℝ}
    (hw : Measurable w) (hfin : ∀ Z, w Z ≠ ∞)
    (hP : IsOrthonormalPoly w N P) (Q : ℂ → EReal) (a : ℂ) (hs : 0 < s) (θ : ℝ) :
    ∃ b : OrthonormalBasis (Fin N) ℂ (pullSpace Q w N a s θ), ∀ j,
      ((b j : Lp ℂ 2 (area.withDensity (MN Q w N a s θ))) : ℂ → ℂ)
        =ᵐ[area.withDensity (MN Q w N a s θ)] pull Q N a s θ (P j) := by
  exact AKMW.Processes.exists_orthonormalBasis_pull hw hfin hP Q a hs θ

end StripUniversality.Processes

namespace StripUniversality.Processes

open MeasureTheory Filter Topology Set Polynomial TauCeti
open scoped ENNReal ComplexConjugate

/-- The law of the rescaled points `z_i = e^{-iθ} (Z_i - a) / s` has the density `(1/N!) |det
q_{j-1}(z_i)|² ∏ M_N(z_i)` with respect to `dA^{⊗N}`. (Lines 1618-1624.) -/
theorem map_gibbs_eq_withDensity {w : ℂ → ℝ≥0∞} {N : ℕ} {P : Fin N → ℂ[X]} {s : ℝ}
    (hw : Measurable w) (hfin : ∀ Z, w Z ≠ ∞)
    (hP : IsOrthonormalPoly w N P) (Q : ℂ → EReal) (a : ℂ) (hs : 0 < s) (θ : ℝ) :
    (gibbs w N).map (fun x i ↦ Complex.exp (-(θ * Complex.I)) * (x i - a) / s) =
      (Measure.pi fun _ ↦ area).withDensity fun z ↦
        ENNReal.ofReal ((N.factorial : ℝ)⁻¹ *
          ‖(Matrix.of fun i j ↦ pull Q N a s θ (P j) (z i)).det‖ ^ 2) *
        ∏ i, MN Q w N a s θ (z i) := by
  exact AKMW.Processes.map_gibbs_eq_withDensity hw hfin hP Q a hs θ

/-- The law of the rescaled points has the density `(1/N!) det L^{(N)}(z_i, z_j) ∏ M_N(z_i)` with
respect to `dA^{⊗N}`. (Lines 1618-1624.) -/
theorem map_gibbs_eq_withDensity_detK {w : ℂ → ℝ≥0∞} {N : ℕ} {P : Fin N → ℂ[X]} {s : ℝ}
    (hw : Measurable w) (hfin : ∀ Z, w Z ≠ ∞)
    (hP : IsOrthonormalPoly w N P) (Q : ℂ → EReal) (a : ℂ) (hs : 0 < s) (θ : ℝ) :
    (gibbs w N).map (fun x i ↦ Complex.exp (-(θ * Complex.I)) * (x i - a) / s) =
      (Measure.pi fun _ ↦ area).withDensity fun z ↦
        ENNReal.ofReal ((N.factorial : ℝ)⁻¹ * detK (LN Q N a s θ P) N z) *
        ∏ i, MN Q w N a s θ (z i) := by
  exact AKMW.Processes.map_gibbs_eq_withDensity_detK hw hfin hP Q a hs θ

/-- For `N` points, `|det q_j(z_i)|² = det L^{(N)}(z_i, z_j)`. In particular the right side is real
and nonnegative. (Lines 1621-1624.) -/
theorem norm_det_pull_sq {N : ℕ}
    (Q : ℂ → EReal) (P : Fin N → ℂ[X]) (a : ℂ) (s θ : ℝ) (z : Fin N → ℂ) :
    ((‖(Matrix.of fun i j ↦ pull Q N a s θ (P j) (z i)).det‖ ^ 2 : ℝ) : ℂ) =
      (Matrix.of fun i j ↦ LN Q N a s θ P (z i) (z j)).det := by
  exact AKMW.Processes.norm_det_pull_sq Q P a s θ z

end StripUniversality.Processes

namespace StripUniversality.Processes

open MeasureTheory Filter Topology Set
open scoped ENNReal
open TauCeti

/-- Under the hypotheses of `DensityLimit`: the limit Janossy densities define a probability `Q` on
configurations in `E`; for large `j`, the laws in `E` differ from `Q` on every event by at most `∑_k
‖j_{N,k} - j_k‖ / k!`; hence they converge to `Q` in total variation. (Lines 1671-1674.) -/
theorem DensityLimit.exists_janossy_law {E : Set ℂ} {P : ℕ → Measure (PointMeasure ℂ)}
    {ρ : ℕ → ∀ k : ℕ, (Fin k → ℂ) → ℝ} {r : ∀ k : ℕ, (Fin k → ℂ) → ℝ}
    (h : DensityLimit P ρ r) (hE : MeasurableSet E)
    (hEb : Bornology.IsBounded E) :
    ∃ Q : Measure (PointMeasure ℂ), IsProbabilityMeasure Q ∧
      (∀ A, MeasurableSet A → HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ *
        ∫ z, A.indicator (fun _ ↦ (1 : ℝ)) (cfg z Finset.univ) * janossy r E k z
          ∂windowMeasure E k) (Q.real A)) ∧
      (∀ᶠ j in atTop, ∀ A, MeasurableSet A →
        ENNReal.ofReal |((P j).map fun ξ ↦ ξ.restrict E).real A - Q.real A| ≤
          ∑' k : ℕ, (k.factorial : ℝ≥0∞)⁻¹ *
            ∫⁻ z, ‖janossy (ρ j) E k z - janossy r E k z‖ₑ ∂windowMeasure E k) ∧
      Tendsto (fun j ↦ etvDist ((P j).map fun ξ ↦ ξ.restrict E) Q) atTop (𝓝 0) := by
  have this := @AKMW.Processes.DensityLimit.exists_janossy_law
  rw [← DensityLimit.lib_eq] at this
  exact this h hE hEb

end StripUniversality.Processes

namespace StripUniversality.Processes

open MeasureTheory Filter Topology Set Function
open scoped ENNReal
open TauCeti

/-- Under the hypotheses of `DensityLimit`: the limit laws on bounded sets define one locally finite
point process: there is exactly one law on the locally finite configurations in `ℂ` whose
restriction to every bounded Borel set `E` is the limit law on `E`. (Lines 1676-1677.) -/
theorem DensityLimit.existsUnique_process {P : ℕ → Measure (PointMeasure ℂ)}
    {ρ : ℕ → ∀ k : ℕ, (Fin k → ℂ) → ℝ} {r : ∀ k : ℕ, (Fin k → ℂ) → ℝ} (h : DensityLimit P ρ r) :
    ∃! P' : Measure (PointMeasure ℂ), IsProbabilityMeasure P' ∧
      ∀ E : Set ℂ, MeasurableSet E → Bornology.IsBounded E →
        IsWindowLaw r E (P'.map fun ξ ↦ ξ.restrict E) := by
  have this := @AKMW.Processes.DensityLimit.existsUnique_process
  rw [← DensityLimit.lib_eq, ← IsWindowLaw.lib_eq] at this
  exact this h

end StripUniversality.Processes

end
