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
public import AKMW.Frozen.BorelSpacePointMeasure
public import AKMW.Frozen.CoreDense
public import AKMW.Frozen.DensityInterior
public import AKMW.Frozen.DensityNearBoundary
public import AKMW.Frozen.DensityNearPoint
public import AKMW.Frozen.DirichletFree
public import AKMW.Frozen.DirichletLocal
public import AKMW.Frozen.EJBounds
public import AKMW.Frozen.EnergyPartsFinite
public import AKMW.Frozen.EnergyPartsFiniteLocal
public import AKMW.Frozen.EvaluationBounded
public import AKMW.Frozen.ExistsTransformEq
public import AKMW.Frozen.ExistsUniqueEquilibrium
public import AKMW.Frozen.HardLocallyUniform
public import AKMW.Frozen.HatQBounds
public import AKMW.Frozen.Hormander
public import AKMW.Frozen.KPointDensity
public import AKMW.Frozen.KPointEqDet
public import AKMW.Frozen.KernelConvergence
public import AKMW.Frozen.KkerProjection
public import AKMW.Frozen.LaplaceFunctionalTendsto
public import AKMW.Frozen.LimitPotential
public import AKMW.Frozen.LkerReproducing
public import AKMW.Frozen.LocalAreaUniversality
public import AKMW.Frozen.LocalAreaUniversalityAlong
public import AKMW.Frozen.PartialFourier
public import AKMW.Frozen.PartitionFinite
public import AKMW.Frozen.PartitionZero
public import AKMW.Frozen.PolynomialGrowth
public import AKMW.Frozen.ProcessUnique
public import AKMW.Frozen.PullIsometry
public import AKMW.Frozen.TransformIsometry
public import AKMW.Frozen.UniformW2q
public import AKMW.Frozen.VNTendsto
public import AKMW.Frozen.Variational
public import AKMW.Frozen.WeightOne
public import AKMW.Frozen.WeightZeroAsymp
public import AKMW.Frozen.WeightedApproximation
public import AKMW.Lib.Limit.Compactness
public import AKMW.Lib.Limit.Confinement
public import AKMW.Lib.Limit.LocalMass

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

/-- `Q^{(λ)} = Q̂ + λ (Q - Q̂)`. -/
def interp (Q : ℂ → EReal) (σ : Measure ℂ) (lam : ℝ≥0∞) (z : ℂ) : EReal :=
  hatQ Q σ z + (lam : EReal) * (Q z - hatQ Q σ z)

/-- `e^{-N V}` as an extended nonnegative function. -/
def expWeight (V : ℂ → EReal) (N : ℕ) (z : ℂ) : ℝ≥0∞ := EReal.exp (-((N : EReal) * V z))

open Classical in
/-- The weights `w_N` (lines 460-465). -/
def weight (Q : ℂ → EReal) (σ : Measure ℂ) (D : Set ℂ) (N : ℕ) (lam : ℝ≥0∞) : ℂ → ℝ≥0∞ :=
  if lam = ⊤ then D.indicator (expWeight Q N) else expWeight (interp Q σ lam) N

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

/-- The rescaled configuration `∑ δ_{z_j}`, `z_j = e^{-iθ} (Z_j - a) / s`. -/
def rescaled (a : ℂ) (s θ : ℝ) {N : ℕ} (x : Fin N → ℂ) : TauCeti.PointMeasure ℂ :=
  TauCeti.PointMeasure.ofTuple fun j ↦ exp (-(θ * I)) * (x j - a) / s

/-- The law of the rescaled point process. -/
def processLaw (w : ℂ → ℝ≥0∞) (N : ℕ) (a : ℂ) (s θ : ℝ) : Measure (TauCeti.PointMeasure ℂ) :=
  (gibbs w N).map (rescaled a s θ)

/-- The `k`-point function of the rescaled process with respect to `dA^{⊗k}`, as the explicit
marginal integral `N!/(N-k)! · s^{2k} · Z⁻¹ ∫ (Gibbs density)(ζ(z), y) dy`. -/
def kPoint (w : ℂ → ℝ≥0∞) (N : ℕ) (a : ℂ) (s θ : ℝ) (k : ℕ) (z : Fin k → ℂ) : ℝ :=
  ((N.descFactorial k : ℝ≥0∞) * ENNReal.ofReal (s ^ (2 * k)) * (partition w N)⁻¹ *
    ∫⁻ y : Fin (N - k) → ℂ, gibbsDensity w (Sum.elim (fun i ↦ chart a s θ (z i)) y)
      ∂Measure.pi fun _ ↦ area).toReal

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

/-- Convergence in law for the vague topology. -/
def ConvergesInLaw (P : ℕ → Measure (TauCeti.PointMeasure ℂ))
    (P' : Measure (TauCeti.PointMeasure ℂ)) : Prop :=
  ∀ F : BoundedContinuousFunction (TauCeti.PointMeasure ℂ) ℝ,
    (∀ n, AEStronglyMeasurable F (P n)) ∧ AEStronglyMeasurable F P' ∧
      Tendsto (fun n ↦ ∫ ξ, F ξ ∂P n) atTop (𝓝 (∫ ξ, F ξ ∂P'))

/-- Convergence in total variation of the restrictions to every bounded Borel set. -/
def ConvergesLocallyInTV (P : ℕ → Measure (TauCeti.PointMeasure ℂ))
    (P' : Measure (TauCeti.PointMeasure ℂ)) : Prop :=
  ∀ B : Set ℂ, MeasurableSet B → Bornology.IsBounded B →
    Tendsto (fun n ↦ etvDist ((P n).map fun ξ ↦ ξ.restrict B) (P'.map fun ξ ↦ ξ.restrict B))
      atTop (𝓝 0)

/-- Convergence in `L¹_loc(ℂ^k)`. -/
def ConvergesL1Loc {k : ℕ} (r : ℕ → (Fin k → ℂ) → ℝ) (r' : (Fin k → ℂ) → ℝ) : Prop :=
  ∀ C : Set (Fin k → ℂ), IsCompact C →
    (∀ᶠ n in atTop, IntegrableOn (r n) C (Measure.pi fun _ ↦ area)) ∧
    IntegrableOn r' C (Measure.pi fun _ ↦ area) ∧
    Tendsto (fun n ↦ ∫⁻ z in C, ‖r n z - r' z‖ₑ ∂Measure.pi fun _ ↦ area) atTop (𝓝 0)

/-- The `k`-point function of the limiting process. -/
def detK (K : ℂ → ℂ → ℂ) (k : ℕ) (z : Fin k → ℂ) : ℝ := (Matrix.of fun i j ↦ K (z i) (z j)).det.re

/-- The conclusion shared by the limit theorems (lines 226-240, 508-522): there is a determinantal
process with kernel `K`; the rescaled processes for the weights `w j` with `n j` particles, centers
`a j`, scales `s j` and angles `θ j` converge to it in law and in total variation on every bounded
Borel set; all `k`-point functions converge in `L¹_loc(ℂ^k)`, and locally uniformly on `U^k` (`U =
∅` claims no uniform convergence). -/
def LocalLimit (n : ℕ → ℕ) (w : ℕ → ℂ → ℝ≥0∞) (a : ℕ → ℂ) (s θ : ℕ → ℝ) (K : ℂ → ℂ → ℂ)
    (U : Set ℂ) : Prop :=
  ∃ P : Measure (TauCeti.PointMeasure ℂ), TauCeti.IsDeterminantal P id K area ∧
    ConvergesInLaw (fun j ↦ processLaw (w j) (n j) (a j) (s j) (θ j)) P ∧
    ConvergesLocallyInTV (fun j ↦ processLaw (w j) (n j) (a j) (s j) (θ j)) P ∧
    ∀ k : ℕ, 1 ≤ k →
      ConvergesL1Loc (fun j ↦ kPoint (w j) (n j) (a j) (s j) (θ j) k) (detK K k) ∧
      TendstoLocallyUniformlyOn (fun j ↦ kPoint (w j) (n j) (a j) (s j) (θ j) k) (detK K k)
        atTop {z | ∀ i, z i ∈ U}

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

/-- `V_N = N Q ∘ ζ_N - 2 Re H_N` (lines 959-961). -/
def VN (Q : ℂ → EReal) (N : ℕ) (a : ℂ) (s θ : ℝ) (z : ℂ) : ℝ :=
  N * (Q (chart a s θ z)).toReal - 2 * (HN Q N a s θ z).re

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

/-- `Δ₀ Ψ_N = (4/c) 1_{D_N} ΔQ ∘ ζ_N` (lines 985-987), `s = (N c)^{-1/2}`. -/
def lapPsiN (Q : ℂ → EReal) (D : Set ℂ) (c : ℝ) (N : ℕ) (a : ℂ) (θ : ℝ) : ℂ → ℝ :=
  (rescaledSet D a (scale c N) θ).indicator fun z ↦ 4 / c * fieldLap Q (chart a (scale c N) θ z)

/-- The truncated logarithm `v_N` (lines 1114-1117), set to zero on the preimage of `E` (lines
1138-1141). -/
def vN (Q : ℂ → EReal) (σ : Measure ℂ) (E : Set ℂ) (C₀ : ℝ) (N : ℕ) (a : ℂ) (s θ : ℝ)
    (P : Polynomial ℂ) : ℂ → ℝ :=
  (rescaledSet E a s θ)ᶜ.indicator fun z ↦ Real.posLog (C₀⁻¹ * s * ‖P.eval (chart a s θ z)‖ *
    Real.exp (-(N * (hatQ Q σ (chart a s θ z)).toReal) / 2))

/-- `ρ_N` of lines 1148-1150: the density of `Δ₀ Ψ_N / 2` off the preimage of `E`, zero elsewhere.
-/
def rhoN (Q : ℂ → EReal) (D E : Set ℂ) (c : ℝ) (N : ℕ) (a : ℂ) (θ : ℝ) : ℂ → ℝ :=
  (rescaledSet E a (scale c N) θ)ᶜ.indicator fun z ↦ lapPsiN Q D c N a θ z / 2

/-- The assertions of lines 1144-1176 for one polynomial `P`, with constant `C`: `v_N` is locally
Lipschitz with compact support; `ρ_N` is the density of `Δ₀ Ψ_N / 2` off the preimage of `E`; the
bounds `0 ≤ ρ_N ≤ C 1_{D_N}` and `Δ₀ v_N ≥ -ρ_N` of (3.24) (lines 1152-1155); the energy estimate
(lines 1168-1176), with the equality of the potentials on which it rests (lines 1177-1181). -/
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

/-- The structure `DirichletEstimate` is the one of the library. -/
theorem DirichletEstimate.lib_eq : @DirichletEstimate = @AKMW.DirichletEstimate := by
  funext Q σ D E c C₀ C N a θ P
  exact propext ⟨fun h ↦ ⟨h.lipschitz, h.compact, h.density, h.nonneg, h.le, h.laplacian, h.energy,
    h.potential_eq, h.bound_scaled, h.bound⟩, fun h ↦ ⟨h.lipschitz, h.compact, h.density, h.nonneg,
      h.le, h.laplacian, h.energy, h.potential_eq, h.bound_scaled, h.bound⟩⟩

/-- The unitary Fourier transform with phase `e^{-iyt}` (line 1268). -/
def fourierU (η : ℝ → ℂ) (y : ℝ) : ℂ :=
  (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ t : ℝ, exp (-(I * y * t)) * η t

/-- **Theorem 2.1** (lines 501-522). Local area universality. Let the rescaled droplets converge
locally in area to the strip `S_I` over a closed interval `I` with interior, and let `λ_N > 0` tend
to `λ ∈ [0, ∞]`. Then the rescaled point processes converge, in law and in total variation on
bounded Borel sets, to the determinantal process with kernel `K_λ`. All `k`-point functions converge
in `L¹_loc`, and locally uniformly if `λ < ∞`. For a local droplet only hard confinement `λ_N = ∞`
is considered. -/
theorem local_area_universality {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    {lam : ℕ → ℝ≥0∞} {lamInf : ℝ≥0∞}
    (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ N, lam N = ⊤))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p))
    (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun N ↦ rescaledSet D (a N) (scale (fieldLap Q p) N) (θ N)) (strip S))
    (hpos : ∀ N, lam N ≠ 0) (hlam : Tendsto lam atTop (𝓝 lamInf)) :
    LocalLimit id (fun N ↦ weight Q σ D N (lam N)) a (fun N ↦ scale (fieldLap Q p) N) θ (Kker S lamInf)
      {_z | lamInf ≠ ⊤} := by
  have this := @AKMW.local_area_universality
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq, ← IsStripInterval.lib_eq] at this
  exact this hset hp hc ha θ hS harea hpos hlam

/-- **After Theorem 2.1** (line 524). Theorem 2.1 along a subsequence of particle numbers on which
the droplets converge in area and `λ_N` converges. -/
theorem local_area_universality_along {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    {n : ℕ → ℕ} (hn : StrictMono n)
    {lam : ℕ → ℝ≥0∞} {lamInf : ℝ≥0∞}
    (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ j, lam j = ⊤))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p))
    (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S))
    (hpos : ∀ j, lam j ≠ 0) (hlam : Tendsto lam atTop (𝓝 lamInf)) :
    LocalLimit n (fun j ↦ weight Q σ D (n j) (lam j)) a (fun j ↦ scale (fieldLap Q p) (n j)) θ
      (Kker S lamInf) {_z | lamInf ≠ ⊤} := by
  have this := @AKMW.local_area_universality_along
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq, ← IsStripInterval.lib_eq] at this
  exact this hn hset hp hc ha θ hS harea hpos hlam

/-- **After Theorem 2.1; end of Section 4** (lines 524-530, 1636-1641). Hard confinement: if the
indicator functions of the rescaled droplets converge locally uniformly off the walls of the strip,
then all `k`-point functions converge locally uniformly off the walls. -/
theorem hard_locally_uniform {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p))
    (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (hind : TendstoLocallyUniformlyOn
      (fun N ↦ (rescaledSet D (a N) (scale (fieldLap Q p) N) (θ N)).indicator fun _ ↦ (1 : ℝ))
      ((strip S).indicator fun _ ↦ 1) atTop (frontier (strip S))ᶜ) (k : ℕ) (hk : 1 ≤ k) :
    TendstoLocallyUniformlyOn (fun N ↦ kPoint (weight Q σ D N ⊤) N (a N)
      (scale (fieldLap Q p) N) (θ N) k) (detK (Kker S ⊤) k) atTop
      {z | ∀ i, z i ∉ frontier (strip S)} := by
  have this := @AKMW.hard_locally_uniform
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq, ← IsStripInterval.lib_eq] at this
  exact this hset hp hc ha θ hS hind k hk

/-- **Lemma 3.1** (lines 904-910). In the unrestricted problem there is a neighborhood of `∂D` in
which `σ = 1_D ΔQ dA`, `Q̂ = Q` on `D`, and `Δ₀ Q̂ = 4 · 1_D ΔQ` as distributions. -/
theorem density_near_boundary {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ}
    (hset : FreeSetting Q σ D) :
    ∃ U, frontier D ⊆ U ∧ IsC2On Q U ∧ (∀ z ∈ D ∩ U, hatQ Q σ z = Q z) ∧
      σ.restrict U =
        (area.restrict (D ∩ U)).withDensity (fun z ↦ ENNReal.ofReal (fieldLap Q z)) ∧
      (∀ᵐ z ∂area.restrict (D ∩ U), 0 ≤ fieldLap Q z) ∧
      ∀ φ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
        ∫ z, (hatQ Q σ z).toReal * (Laplacian.laplacian φ : ℂ → ℝ) z ∂area =
          ∫ z in D, 4 * fieldLap Q z * φ z ∂area := by
  have this := @AKMW.density_near_boundary
  rw [← FreeSetting.lib_eq] at this
  exact this hset

/-- **Lemma 3.1** (lines 911-913). Near a boundary point `p` with `ΔQ(p) > 0`, in both settings, `σ
= 1_D ΔQ dA`, `Δ₀ Q̂ = 4 · 1_D ΔQ` as distributions, `Q̂ = Q` almost everywhere on `D`, and `Q̂` is
`C^{1,α}` for every `α < 1`. -/
theorem density_near_point {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) :
    ∃ U, p ∈ U ∧ IsC2On Q U ∧ (∀ z ∈ U, 0 < fieldLap Q z) ∧
      σ.restrict U =
        (area.restrict (D ∩ U)).withDensity (fun z ↦ ENNReal.ofReal (fieldLap Q z)) ∧
      (∀ φ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
        ∫ z, (hatQ Q σ z).toReal * (Laplacian.laplacian φ : ℂ → ℝ) z ∂area =
          ∫ z in D, 4 * fieldLap Q z * φ z ∂area) ∧
      (∀ᵐ z ∂area.restrict (D ∩ U), hatQ Q σ z = Q z) ∧
      ContDiffOn ℝ 1 (fun z ↦ (hatQ Q σ z).toReal) U ∧
      ∀ α : ℝ, 0 < α → α < 1 → ∀ K ⊆ U, IsCompact K → ∃ C, ∀ z ∈ K, ∀ w ∈ K,
        ‖fderiv ℝ (fun z ↦ (hatQ Q σ z).toReal) z -
          fderiv ℝ (fun z ↦ (hatQ Q σ z).toReal) w‖ ≤ C * ‖z - w‖ ^ α := by
  have this := @AKMW.density_near_point
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq] at this
  exact this hset hp hc

/-- **Lemma 3.2** (lines 972-981). Under local convergence in area, the rescaled potentials `Ψ_N`
converge locally uniformly to `|z|² - 2 d_I(Re z)²`. The rescaled weights `M_N` are eventually
bounded on compact sets and converge to `m_λ` in `L¹_loc`, and locally uniformly if `λ < ∞`. -/
theorem limit_potential {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    {lam : ℕ → ℝ≥0∞} {lamInf : ℝ≥0∞}
    (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ N, lam N = ⊤))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p))
    (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun N ↦ rescaledSet D (a N) (scale (fieldLap Q p) N) (θ N)) (strip S))
    (hpos : ∀ N, lam N ≠ 0) (hlam : Tendsto lam atTop (𝓝 lamInf)) :
    TendstoLocallyUniformly (fun N ↦ PsiN Q σ N (a N) (scale (fieldLap Q p) N) (θ N))
      (PsiLim S) atTop ∧
    (∀ C : Set ℂ, IsCompact C → Tendsto (fun N ↦ ∫⁻ z in C,
      ‖(MN Q (weight Q σ D N (lam N)) N (a N) (scale (fieldLap Q p) N) (θ N) z).toReal -
        mLim S lamInf z‖ₑ ∂area) atTop (𝓝 0)) ∧
    (∀ C : Set ℂ, IsCompact C → (∀ᶠ N in atTop, IntegrableOn (fun z ↦
      (MN Q (weight Q σ D N (lam N)) N (a N) (scale (fieldLap Q p) N) (θ N) z).toReal) C area) ∧
      IntegrableOn (mLim S lamInf) C area) ∧
    (lamInf ≠ ⊤ → TendstoLocallyUniformly (fun N z ↦
      (MN Q (weight Q σ D N (lam N)) N (a N) (scale (fieldLap Q p) N) (θ N) z).toReal)
      (mLim S lamInf) atTop) ∧
    ∀ C : Set ℂ, IsCompact C → ∃ B : ℝ, ∀ᶠ N in atTop, ∀ᵐ z ∂area.restrict C,
      MN Q (weight Q σ D N (lam N)) N (a N) (scale (fieldLap Q p) N) (θ N) z ≤ ENNReal.ofReal B
    := by
  have this := @AKMW.limit_potential
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq, ← IsStripInterval.lib_eq] at this
  exact this hset hp hc ha θ hS harea hpos hlam

/-- **Proposition 3.3** (lines 1089-1104). Compactness. If `P` has degree `< N` and `∫_D |P|²
e^{-NQ} dA ≤ 1`, then on each compact set, for large `N`, the rescaled polynomial `f_N` is at most
`C (2 + |z|)^A e^{Ψ_N/2}`, with constants independent of `N`, of `P` and of the compact set. If
moreover `∫ |P_N|² w_N dA ≤ 1` over the whole plane and `λ_N → λ`, then every subsequence of `f_N`
has a locally uniformly convergent subsequence, and each limit is entire, has the same growth bound
relative to `Ψ`, and has norm at most one in `L²(m_λ dA)`. -/
theorem polynomial_growth {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p))
    (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun N ↦ rescaledSet D (a N) (scale (fieldLap Q p) N) (θ N)) (strip S)) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
      (∀ K : Set ℂ, IsCompact K → ∀ᶠ N : ℕ in atTop, ∀ P : Polynomial ℂ, P.degree < N →
        ∫⁻ Z in D, ‖P.eval Z‖ₑ ^ 2 * expWeight Q N Z ∂area ≤ 1 → ∀ z ∈ K,
          ‖pull Q N (a N) (scale (fieldLap Q p) N) (θ N) P z‖ *
            Real.exp (-PsiN Q σ N (a N) (scale (fieldLap Q p) N) (θ N) z / 2) ≤
              C * (2 + ‖z‖) ^ A) ∧
      ∀ (lam : ℕ → ℝ≥0∞) (lamInf : ℝ≥0∞),
        (FreeSetting Q σ D ∨ ∀ N, lam N = ⊤) → (∀ N, lam N ≠ 0) →
        Tendsto lam atTop (𝓝 lamInf) →
        ∀ P : ℕ → Polynomial ℂ, (∀ N, (P N).degree < N) →
          (∀ N, ∫⁻ Z, ‖(P N).eval Z‖ₑ ^ 2 * weight Q σ D N (lam N) Z ∂area ≤ 1) →
          (∀ n : ℕ → ℕ, StrictMono n → ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ f : ℂ → ℂ,
            TendstoLocallyUniformly (fun i ↦ pull Q (n (j i)) (a (n (j i)))
              (scale (fieldLap Q p) (n (j i))) (θ (n (j i))) (P (n (j i)))) f atTop) ∧
          ∀ n : ℕ → ℕ, StrictMono n → ∀ f : ℂ → ℂ,
            TendstoLocallyUniformly (fun i ↦ pull Q (n i) (a (n i))
              (scale (fieldLap Q p) (n i)) (θ (n i)) (P (n i))) f atTop →
            Differentiable ℂ f ∧
            (∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A) ∧
            ∫⁻ z, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lamInf z) ∂area ≤ 1 := by
  have this := @AKMW.polynomial_growth
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq, ← IsStripInterval.lib_eq] at this
  exact this hset hp hc ha θ hS harea

/-- **Lemma 3.4** (line 1258). The transform `𝓑` maps functions of finite norm `‖b‖_λ` to entire
functions and is an isometry into `L²(m_λ dA)`. -/
theorem transform_isometry {S : Set ℝ} (hS : IsStripInterval S) (lam : ℝ≥0∞) {b : ℝ → ℂ}
    (hb : Measurable b) (hfin : bnormSq S lam b < ⊤) :
    (∀ z : ℂ, IntegrableOn (fun t : ℝ ↦ exp (t * z) * b t) (freq S)) ∧
    Differentiable ℂ (transform S b) ∧
    ∫⁻ z, ‖transform S b z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam z) ∂area = bnormSq S lam b := by
  have this := @AKMW.transform_isometry
  rw [← IsStripInterval.lib_eq] at this
  exact this hS lam hb hfin

/-- **Lemma 3.4** (lines 1259-1260). Every entire function with the growth bound of Proposition 3.3
and norm at most one in `L²(m_λ dA)` is the transform of a function `b` with `‖b‖_λ ≤ 1`. -/
theorem exists_transform_eq {S : Set ℝ} (hS : IsStripInterval S) (lam : ℝ≥0∞) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {C A : ℝ}
    (hgrowth : ∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A)
    (hL2 : ∫⁻ z, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam z) ∂area ≤ 1) :
    ∃ b : ℝ → ℂ, Measurable b ∧ bnormSq S lam b ≤ 1 ∧ f = transform S b := by
  have this := @AKMW.exists_transform_eq
  rw [← IsStripInterval.lib_eq] at this
  exact this hS lam hf hgrowth hL2

/-- **Lemma 3.4, (3.33)** (lines 1261-1265). `L_λ` is the reproducing kernel of the image of the
transform. -/
theorem Lker_reproducing {S : Set ℝ} (hS : IsStripInterval S) (lam : ℝ≥0∞) (w : ℂ) :
    (∃ k : ℝ → ℂ, Measurable k ∧ bnormSq S lam k < ⊤ ∧
      ∀ z, Lker S lam z w = transform S k z) ∧
    ∀ b : ℝ → ℂ, Measurable b → bnormSq S lam b < ⊤ →
      Integrable (fun z ↦ transform S b z * conj (Lker S lam z w) * (mLim S lam z : ℂ)) area ∧
      transform S b w = ∫ z, transform S b z * conj (Lker S lam z w) * (mLim S lam z : ℂ) ∂area
    := by
  have this := @AKMW.Lker_reproducing
  rw [← IsStripInterval.lib_eq] at this
  exact this hS lam w

/-- **Lemma 4.1** (lines 1386-1394). Hörmander's estimate. Let `Φ` be subharmonic with `Δ₀ Φ ≥ c >
0` near the support of a smooth compactly supported `h`. Then `∂̄u = h` has a solution with `∫ |u|²
e^{-Φ} ≤ (4/c) ∫ |h|² e^{-Φ}`. -/
theorem hormander {Φ : ℂ → ℝ} (hΦ : IsSubharmonic Φ) {c : ℝ} (hc : 0 < c) {h : ℂ → ℂ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h) {U : Set ℂ} (hU : IsOpen U)
    (hsub : tsupport h ⊆ U) (hlap : LaplacianGE Φ (fun _ ↦ c) U) :
    ∃ u : ℂ → ℂ, DbarEq u h ∧
      ∫⁻ z, ‖u z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φ z)) ∂area ≤
        ENNReal.ofReal (4 / c) * ∫⁻ z, ‖h z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φ z)) ∂area := by
  have this := @AKMW.hormander
  rw [← IsSubharmonic.lib_eq] at this
  exact this hΦ hc hh hhc hU hsub hlap

/-- **Lemma 4.2** (lines 1434-1448). Weighted polynomial approximation. The cut-off transform `χ_R 𝓑
b` of a test function `b` is approximated by rescaled polynomials of degree `< N`. The squared
error, with weight `e^{-Ψ_N}` and with weight `M_N`, is at most a constant times the integral of `|𝓑
b|² e^{-Ψ_N}` over `R ≤ |z| ≤ 2R`. The constant does not depend on `R`, `N` or `b`; the bound holds
for large `R` and `N ≥ N₀(R)`. -/
theorem weighted_approximation {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ} {lam : ℕ → ℝ≥0∞}
    (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ N, lam N = ⊤))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p))
    (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun N ↦ rescaledSet D (a N) (scale (fieldLap Q p) N) (θ N)) (strip S))
    (hpos : ∀ N, lam N ≠ 0)
    {χ : ℝ → ℂ → ℝ} {Cχ : ℝ} (hχ : ∀ R > 0, ContDiff ℝ (⊤ : ℕ∞) (χ R) ∧
      (∀ z ∈ ball (0 : ℂ) R, χ R z = 1) ∧ tsupport (χ R) ⊆ ball 0 (2 * R) ∧
      (∀ z, 0 ≤ χ R z ∧ χ R z ≤ 1) ∧ ∀ z, ‖fderiv ℝ (χ R) z‖ ≤ Cχ / R) :
    ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ᶠ N : ℕ in atTop, ∀ b : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) b →
      HasCompactSupport b → tsupport b ⊆ freq S → ∃ P : Polynomial ℂ, P.degree < N ∧
        ∫⁻ z, ‖pull Q N (a N) (scale (fieldLap Q p) N) (θ N) P z - χ R z * transform S b z‖ₑ ^ 2 *
            ENNReal.ofReal (Real.exp (-PsiN Q σ N (a N) (scale (fieldLap Q p) N) (θ N) z)) ∂area ≤
          ENNReal.ofReal C * ∫⁻ z in {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R}, ‖transform S b z‖ₑ ^ 2 *
            ENNReal.ofReal (Real.exp (-PsiN Q σ N (a N) (scale (fieldLap Q p) N) (θ N) z)) ∂area ∧
        ∫⁻ z, ‖pull Q N (a N) (scale (fieldLap Q p) N) (θ N) P z - χ R z * transform S b z‖ₑ ^ 2 *
            MN Q (weight Q σ D N (lam N)) N (a N) (scale (fieldLap Q p) N) (θ N) z ∂area ≤
          ENNReal.ofReal C * ∫⁻ z in {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R}, ‖transform S b z‖ₑ ^ 2 *
            ENNReal.ofReal (Real.exp (-PsiN Q σ N (a N) (scale (fieldLap Q p) N) (θ N) z)) ∂area
    := by
  have this := @AKMW.weighted_approximation
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq, ← IsStripInterval.lib_eq] at this
  exact this hset hp hc ha θ hS harea hpos hχ

/-- **Introduction** (lines 91-92). In the interior of the droplet, wherever `Q` is `C²`, `ΔQ ≥ 0`
and the equilibrium measure is `ΔQ dA`. -/
theorem density_interior {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ}
    (hset : FreeSetting Q σ D) {U : Set ℂ} (hU : IsC2On Q U)
    (hUD : U ⊆ interior D) :
    (∀ z ∈ U, 0 ≤ fieldLap Q z) ∧
      σ.restrict U = (area.restrict U).withDensity fun z ↦ ENNReal.ofReal (fieldLap Q z) := by
  have this := @AKMW.density_interior
  rw [← FreeSetting.lib_eq] at this
  exact this hset hU hUD

/-- **Section 1.2** (lines 195-200). The weighted energy has exactly one minimizer among the
compactly supported probability measures. -/
theorem existsUnique_equilibrium {Q : ℂ → EReal}
    (hQ : IsFreePotential Q) : ∃! σ, IsEquilibrium univ Q σ := by
  have this := @AKMW.existsUnique_equilibrium
  rw [← IsEquilibrium.lib_eq, ← IsFreePotential.lib_eq] at this
  exact this hQ

/-- **Section 2.1; (3.1), (3.3)** (lines 451-452, 863-886). Euler-Lagrange conditions: `Q̂ ≤ Q`
almost everywhere on `ℂ` in the unrestricted problem and almost everywhere on `D` for a local
droplet, and `Q̂ = Q` almost everywhere for `σ`. Hence the weights `w_N` (for a local droplet, those
with `λ_N = ∞`) are at most `e^{-N Q̂}` almost everywhere on `ℂ`. -/
theorem variational {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} (E : Set ℂ)
    (h : FreeSetting Q σ D ∧ E = univ ∨ LocalDroplet Q σ D ∧ E = D) :
    (∀ᵐ z ∂area.restrict E, hatQ Q σ z ≤ Q z) ∧ (∀ᵐ z ∂σ, hatQ Q σ z = Q z) ∧
    ∀ (N : ℕ) (lam : ℝ≥0∞), (E = univ ∨ lam = ⊤) →
      ∀ᵐ z ∂area, weight Q σ D N lam z ≤ expWeight (hatQ Q σ) N z := by
  have this := @AKMW.variational
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq] at this
  exact this E h

/-- **Section 2.1** (lines 471-478). For `λ_N = 0` the partition function is infinite. -/
theorem partition_zero {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ}
    (hset : FreeSetting Q σ D) {N : ℕ} (hN : 1 ≤ N) :
    partition (weight Q σ D N 0) N = ⊤ := by
  have this := @AKMW.partition_zero
  rw [← FreeSetting.lib_eq] at this
  exact this hset hN

/-- **Section 2.1** (lines 474-478). For `λ_N = 0`, as a function of one particle the Gibbs density
is, up to a factor independent of this particle, of exact order `|Z|^{-2}` at infinity, so its
integral over a disc of radius `R` grows like a positive constant times `log R`. -/
theorem weight_zero_asymp {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ}
    (hset : FreeSetting Q σ D) {N : ℕ} (hN : 1 ≤ N) (x : Fin (N - 1) → ℂ) :
    (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z in cocompact ℂ,
      c * ‖Z‖ ^ (-2 : ℤ) ≤ (expWeight (hatQ Q σ) N Z).toReal * ∏ j, ‖Z - x j‖ ^ 2 ∧
      (expWeight (hatQ Q σ) N Z).toReal * ∏ j, ‖Z - x j‖ ^ 2 ≤ C * ‖Z‖ ^ (-2 : ℤ)) ∧
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun R : ℝ ↦ (∫ Z in ball (0 : ℂ) R,
      (expWeight (hatQ Q σ) N Z).toReal * ∏ j, ‖Z - x j‖ ^ 2 ∂area) / Real.log R) atTop (𝓝 L)
    := by
  have this := @AKMW.weight_zero_asymp
  rw [← FreeSetting.lib_eq] at this
  exact this hset hN x

/-- **Section 3.1** (lines 888-894). `Q̂` is a constant plus `2 ∫ log |z - w| dσ(w)`, with
convergent integrals; it is bounded below and locally bounded. In the unrestricted problem `Q ≤ Q̂`
on the droplet, with equality almost everywhere there; for a local droplet `Q̂` is continuous. -/
theorem hatQ_bounds {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ}
    (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) :
    (∃ m : ℝ, ∀ z, (m : EReal) ≤ hatQ Q σ z) ∧
    (∀ K : Set ℂ, IsCompact K → ∃ M : ℝ, ∀ z ∈ K, hatQ Q σ z ≤ M) ∧
    (∀ z, Integrable (fun w ↦ Real.log ‖z - w‖) σ) ∧
    (∃ c : ℝ, ∀ z, hatQ Q σ z = ((c + 2 * ∫ w, Real.log ‖z - w‖ ∂σ : ℝ) : EReal)) ∧
    (FreeSetting Q σ D → (∀ z ∈ D, Q z ≤ hatQ Q σ z) ∧
      ∀ᵐ z ∂area.restrict D, hatQ Q σ z = Q z) ∧
    (LocalDroplet Q σ D → Continuous fun z ↦ (hatQ Q σ z).toReal) := by
  have this := @AKMW.hatQ_bounds
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq] at this
  exact this hset

/-- **Section 3.1** (lines 896-902). For `λ_N > 0` (for a local droplet, `λ_N = ∞`), all nonzero
polynomials of degree `< N` have positive finite norm, the partition function is positive and
finite, and the Gibbs measure is a probability measure. -/
theorem partition_finite {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ}
    (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) {lam : ℝ≥0∞}
    (hlam : lam ≠ 0) (hloc : FreeSetting Q σ D ∨ lam = ⊤)
    {N : ℕ} (hN : 1 ≤ N) :
    (∀ P : Polynomial ℂ, P.degree < N → P ≠ 0 →
      0 < ∫⁻ Z, ‖P.eval Z‖ₑ ^ 2 * weight Q σ D N lam Z ∂area ∧
      ∫⁻ Z, ‖P.eval Z‖ₑ ^ 2 * weight Q σ D N lam Z ∂area < ⊤) ∧
    0 < partition (weight Q σ D N lam) N ∧ partition (weight Q σ D N lam) N < ⊤ ∧
    IsProbabilityMeasure (gibbs (weight Q σ D N lam) N) := by
  have this := @AKMW.partition_finite
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq] at this
  exact this hset hlam hloc hN

/-- **Section 3.1, (3.7), (3.8)** (lines 958-970). The rescaled potentials `V_N` converge locally
uniformly to `|z|²`. -/
theorem VN_tendsto {Q : ℂ → EReal} {p : ℂ}
    {U : Set ℂ} (hU : IsC2On Q U) (hp : p ∈ U) (hc : 0 < fieldLap Q p)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) :
    TendstoLocallyUniformly (fun N ↦ VN Q N (a N) (scale (fieldLap Q p) N) (θ N))
      (fun z ↦ ‖z‖ ^ 2) atTop := by
  exact AKMW.VN_tendsto hU hp hc ha θ

/-- **Section 3.2, (3.19)** (lines 1081-1087). The passage to rescaled polynomials preserves the
norm, and carries `|P| e^{-N Q̂/2}` to `|f_N| e^{-Ψ_N/2}` up to the factor `s_N`. -/
theorem pull_isometry {Q : ℂ → EReal} {σ : Measure ℂ}
    (w : ℂ → ℝ≥0∞) (N : ℕ) (a : ℂ) {s : ℝ} (hs : 0 < s) (θ : ℝ)
    (P : Polynomial ℂ) :
    ∫⁻ z, ‖pull Q N a s θ P z‖ₑ ^ 2 * MN Q w N a s θ z ∂area =
      ∫⁻ Z, ‖P.eval Z‖ₑ ^ 2 * w Z ∂area ∧
    ∀ z, ‖pull Q N a s θ P z‖ * Real.exp (-PsiN Q σ N a s θ z / 2) =
      s * ‖P.eval (chart a s θ z)‖ * Real.exp (-(N * (hatQ Q σ (chart a s θ z)).toReal) / 2)
    := by
  exact AKMW.pull_isometry w N a hs θ P

/-- **Section 3.3** (lines 1247-1251). `J_λ(t) ≥ c e^{t²/2}` on `2I°`, and point evaluation of the
transform is bounded, uniformly on compact sets. -/
theorem evaluation_bounded {S : Set ℝ} (hS : IsStripInterval S) (lam : ℝ≥0∞) :
    (∃ c : ℝ, 0 < c ∧ ∀ t ∈ freq S, c * Real.exp (t ^ 2 / 2) ≤ J S lam t) ∧
    ∀ K : Set ℂ, IsCompact K → ∃ C : ℝ, ∀ b : ℝ → ℂ, Measurable b → bnormSq S lam b < ⊤ →
      ∀ z ∈ K, ‖transform S b z‖ ^ 2 ≤ C * (bnormSq S lam b).toReal := by
  have this := @AKMW.evaluation_bounded
  rw [← IsStripInterval.lib_eq] at this
  exact this hS lam

/-- **Section 3.3, (3.41), (3.42)** (lines 1337-1351). Smooth functions with compact support in
`2I°` are dense for `‖·‖_λ`, and their transforms are square integrable with respect to `e^{-Ψ}`. -/
theorem core_dense {S : Set ℝ} (hS : IsStripInterval S) (lam : ℝ≥0∞) :
    (∀ b : ℝ → ℂ, Measurable b → bnormSq S lam b < ⊤ → ∀ ε > 0, ∃ b' : ℝ → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) b' ∧ HasCompactSupport b' ∧ tsupport b' ⊆ freq S ∧
        bnormSq S lam (b - b') < ε) ∧
    ∀ b : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) b → HasCompactSupport b → tsupport b ⊆ freq S →
      ∫⁻ z, ‖transform S b z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-PsiLim S z)) ∂area < ⊤ := by
  have this := @AKMW.core_dense
  rw [← IsStripInterval.lib_eq] at this
  exact this hS lam

/-- **Section 4.2, (4.18)** (lines 1548-1604). Orthonormal polynomial bases exist, and the
holomorphic factors `L^{(N)}(z, w)` of the rescaled correlation kernels converge to `L_λ(z, w)`
locally uniformly in both variables. -/
theorem kernel_convergence {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    {lam : ℕ → ℝ≥0∞} {lamInf : ℝ≥0∞}
    (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ N, lam N = ⊤))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p))
    (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun N ↦ rescaledSet D (a N) (scale (fieldLap Q p) N) (θ N)) (strip S))
    (hpos : ∀ N, lam N ≠ 0) (hlam : Tendsto lam atTop (𝓝 lamInf)) :
    (∀ N, 1 ≤ N → ∃ P, IsOrthonormalPoly (weight Q σ D N (lam N)) N P) ∧
    ∀ P : ∀ N, Fin N → Polynomial ℂ,
      (∀ N, 1 ≤ N → IsOrthonormalPoly (weight Q σ D N (lam N)) N (P N)) →
      TendstoLocallyUniformly
        (fun N (x : ℂ × ℂ) ↦ LN Q N (a N) (scale (fieldLap Q p) N) (θ N) (P N) x.1 x.2)
        (fun x ↦ Lker S lamInf x.1 x.2) atTop := by
  have this := @AKMW.kernel_convergence
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq, ← IsStripInterval.lib_eq] at this
  exact this hset hp hc ha θ hS harea hpos hlam

/-- **Section 4.3, (4.22)** (lines 1613-1633). The `k`-point functions of the rescaled process are
determinants of the rescaled correlation kernel at every point, and the process is determinantal. -/
theorem kPoint_eq_det {Q : ℂ → EReal} {w : ℂ → ℝ≥0∞} (hw : Measurable w) {N : ℕ} (hN : 1 ≤ N)
    (hfin : ∀ z, w z ≠ ⊤) {P : Fin N → Polynomial ℂ}
    (hP : IsOrthonormalPoly w N P) (a : ℂ) {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    let K : ℂ → ℂ → ℂ := fun z v ↦
      (Real.sqrt ((MN Q w N a s θ z).toReal * (MN Q w N a s θ v).toReal) : ℂ) *
        LN Q N a s θ P z v
    (∀ (k : ℕ) (z : Fin k → ℂ), kPoint w N a s θ k z = detK K k z) ∧
      TauCeti.IsDeterminantal (processLaw w N a s θ) id K area := by
  exact AKMW.kPoint_eq_det hw hN hfin hP a hs θ

/-- **Section 4.3** (lines 1607-1612). The explicit marginal integral `kPoint` is the density of the
`k`-th factorial moment measure of the rescaled process. -/
theorem kPoint_density {w : ℂ → ℝ≥0∞} (hw : Measurable w) {N : ℕ} (h0 : partition w N ≠ 0)
    (htop : partition w N ≠ ⊤) (a : ℂ) {s : ℝ} (hs : 0 < s) (θ : ℝ) (k : ℕ)
    {F : (Fin k → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ∑ e : Fin k ↪ Fin N, F (fun i ↦ exp (-(θ * I)) * (x (e i) - a) / s) ∂gibbs w N =
      ∫⁻ z, F z * ENNReal.ofReal (kPoint w N a s θ k z) ∂Measure.pi fun _ ↦ area := by
  exact AKMW.kPoint_density hw h0 htop a hs θ k hF

/-- **Section 4.3** (lines 1642-1644). `K_λ` is the kernel of the orthogonal projection of `L²(dA)`
onto `√m_λ` times the image of the transform. -/
theorem Kker_projection {S : Set ℝ} (hS : IsStripInterval S) (lam : ℝ≥0∞) {g : ℂ → ℂ}
    (hg : MemLp g 2 area) :
    ∃ b : ℝ → ℂ, Measurable b ∧ bnormSq S lam b < ⊤ ∧
      (∀ z, Integrable (fun w ↦ Kker S lam z w * g w) area ∧
        ∫ w, Kker S lam z w * g w ∂area = (Real.sqrt (mLim S lam z) : ℂ) * transform S b z) ∧
      ∀ b' : ℝ → ℂ, Measurable b' → bnormSq S lam b' < ⊤ →
        ∫ z, (g z - (Real.sqrt (mLim S lam z) : ℂ) * transform S b z) *
          conj ((Real.sqrt (mLim S lam z) : ℂ) * transform S b' z) ∂area = 0 := by
  have this := @AKMW.Kker_projection
  rw [← IsStripInterval.lib_eq] at this
  exact this hS lam hg

/-- **Not a statement of the paper**. For a compactly supported probability measure, both parts of
the weighted energy that could produce `∞ - ∞` are finite. So the energy is well defined. -/
theorem energy_parts_finite {Q : ℂ → EReal}
    (hQ : IsFreePotential Q) {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) :
    ∫⁻ z, (-Q z).toENNReal ∂μ ≠ ⊤ ∧ ∫⁻ x, (elog x.1 x.2).toENNReal ∂μ.prod μ ≠ ⊤ := by
  have this := @AKMW.energy_parts_finite
  rw [← IsFreePotential.lib_eq] at this
  exact this hQ hμ

/-- **Not a statement of the paper**. The same for the constrained problem that defines a local
droplet. -/
theorem energy_parts_finite_local {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ}
    (h : LocalDroplet Q σ D) {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (hD : μ Dᶜ = 0) :
    ∫⁻ z, (-Q z).toENNReal ∂μ ≠ ⊤ ∧ ∫⁻ x, (elog x.1 x.2).toENNReal ∂μ.prod μ ≠ ⊤ := by
  have this := @AKMW.energy_parts_finite_local
  rw [← LocalDroplet.lib_eq] at this
  exact this h hμ hD

/-- **Proof of Lemma 3.2** (lines 985-987, 1028-1034). Uniform interior `W^{2,q}` bound for the
rescaled potentials `Ψ_N`, `1 < q < ∞`. The Calderón-Zygmund constant depends only on the radius and
`q`. -/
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
  have this := @AKMW.uniform_W2q
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq, ← IsStripInterval.lib_eq] at this
  exact this hR

/-- **Proof of Proposition 3.3** (lines 1112-1176). Local droplets, for large `N` and polynomials
`P` of degree `< N` with `∫_D |P|² e^{-NQ} dA ≤ 1`: the truncated logarithms `v_N` of (3.22) are
locally Lipschitz with compact support, satisfy `Δ₀ v_N ≥ -ρ_N` with `0 ≤ ρ_N ≤ C 1_{D_N}`, and have
uniformly bounded Dirichlet energy. -/
theorem dirichlet_local {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    (h : LocalDroplet Q σ D) (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (a : ℂ) (θ : ℝ) (P : Polynomial ℂ), P.degree < N →
      ∫⁻ Z in D, ‖P.eval Z‖ₑ ^ 2 * expWeight Q N Z ∂area ≤ 1 →
      DirichletEstimate Q σ D ∅ (fieldLap Q p) 1 C N a θ P := by
  have this := @AKMW.dirichlet_local
  rw [← LocalDroplet.lib_eq, ← DirichletEstimate.lib_eq] at this
  exact this h hp hc

/-- **Proof of Proposition 3.3** (lines 1112-1181). The same in the unrestricted problem, after
`v_N` is set to zero deep inside the droplet. This is possible since `v_N` vanishes in a collar
inside the droplet when the constant `C₀` is large. -/
theorem dirichlet_free {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    (h : FreeSetting Q σ D) (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d : ℝ, 0 < d → d < d₀ → ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ C₀ : ℝ, C₁ ≤ C₀ →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (a : ℂ) (θ : ℝ) (P : Polynomial ℂ), P.degree < N →
        ∫⁻ Z in D, ‖P.eval Z‖ₑ ^ 2 * expWeight Q N Z ∂area ≤ 1 →
        (∀ z, chart a (scale (fieldLap Q p) N) θ z ∈ D →
          d ≤ infDist (chart a (scale (fieldLap Q p) N) θ z) (frontier D) →
          infDist (chart a (scale (fieldLap Q p) N) θ z) (frontier D) ≤ 2 * d →
          vN Q σ ∅ C₀ N a (scale (fieldLap Q p) N) θ P z = 0) ∧
        DirichletEstimate Q σ D {Z ∈ D | 3 * d / 2 ≤ infDist Z (frontier D)} (fieldLap Q p) C₀ C
          N a θ P := by
  have this := @AKMW.dirichlet_free
  rw [← FreeSetting.lib_eq, ← DirichletEstimate.lib_eq] at this
  exact this h hp hc

/-- **Proof of Lemma 3.4, (3.37)** (lines 1287-1299). For an entire `f` with the growth of
Proposition 3.3 and `g = e^{z²/2} f`, the partial Fourier transform of `g` in the vertical variable
is `ĝ(x, t) = e^{tx} ĝ(0, t)` as a distribution, and it depends continuously on `x`. -/
theorem partial_fourier {S : Set ℝ} (hS : IsStripInterval S) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {C A : ℝ} (hgrowth : ∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A) :
    let g : ℂ → ℂ := fun z ↦ exp (z ^ 2 / 2) * f z
    (∀ φ : SchwartzMap ℝ ℂ, (∀ x : ℝ, Integrable fun y : ℝ ↦ g (x + y * I) * φ y) ∧
      Continuous fun x : ℝ ↦ ∫ y : ℝ, g (x + y * I) * φ y) ∧
    ∀ η : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → ∀ x : ℝ,
      Integrable (fun y : ℝ ↦ g (x + y * I) * fourierU η y) ∧
      ∫ y : ℝ, g (x + y * I) * fourierU η y =
        ∫ y : ℝ, g (y * I) * fourierU (fun t ↦ (Real.exp (t * x) : ℂ) * η t) y := by
  have this := @AKMW.partial_fourier
  rw [← IsStripInterval.lib_eq] at this
  exact this hS hf hgrowth

/-- **End of Section 4** (lines 1684-1688). In the setting of Theorem 2.1 the Laplace functionals of
the rescaled processes converge, on nonnegative continuous functions with compact support, to that
of the determinantal process with kernel `K_λ`. -/
theorem laplace_functional_tendsto {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    {lam : ℕ → ℝ≥0∞} {lamInf : ℝ≥0∞}
    (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ N, lam N = ⊤))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p))
    (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun N ↦ rescaledSet D (a N) (scale (fieldLap Q p) N) (θ N)) (strip S))
    (hpos : ∀ N, lam N ≠ 0) (hlam : Tendsto lam atTop (𝓝 lamInf))
    {P : Measure (TauCeti.PointMeasure ℂ)}
    (hP : TauCeti.IsDeterminantal P id (Kker S lamInf) area)
    {h : ℂ → ℝ} (hh : Continuous h) (hhc : HasCompactSupport h) (hh0 : ∀ z, 0 ≤ h z) :
    Tendsto (fun N ↦ ∫ ξ : TauCeti.PointMeasure ℂ, Real.exp (-∫ z, h z ∂(ξ : Measure ℂ))
        ∂processLaw (weight Q σ D N (lam N)) N (a N) (scale (fieldLap Q p) N) (θ N))
      atTop (𝓝 (∫ ξ : TauCeti.PointMeasure ℂ, Real.exp (-∫ z, h z ∂(ξ : Measure ℂ)) ∂P)) := by
  have this := @AKMW.laplace_functional_tendsto
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq, ← IsStripInterval.lib_eq] at this
  exact this hset hp hc ha θ hS harea hpos hlam hP hh hhc hh0

/-- **Section 2.2, (2.11)** (lines 491-499). `0 < J_∞ ≤ J_λ ≤ J_0 < ∞` on `2I°`, and `J_λ` is finite
at the endpoints if `λ > 0`. -/
theorem eJ_bounds {S : Set ℝ} (hS : IsStripInterval S) (lam : ℝ≥0∞) :
    (∀ t ∈ freq S, 0 < eJ S ⊤ t ∧ eJ S ⊤ t ≤ eJ S lam t ∧ eJ S lam t ≤ eJ S 0 t ∧
      eJ S 0 t < ⊤) ∧
    (lam ≠ 0 → ∀ u ∈ frontier S, eJ S lam (2 * u) < ⊤) := by
  have this := @AKMW.eJ_bounds
  rw [← IsStripInterval.lib_eq] at this
  exact this hS lam

/-- **Section 2.1** (lines 466-467). The case `λ_N = 1` is free confinement. -/
theorem weight_one {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ}
    (hset : FreeSetting Q σ D) (N : ℕ) : weight Q σ D N 1 = expWeight Q N := by
  have this := @AKMW.weight_one
  rw [← FreeSetting.lib_eq] at this
  exact this hset N

/-- **Section 4.3** (lines 1676-1688). A determinantal law with the limiting kernel is unique. Its
existence is part of Theorem 2.1. -/
theorem process_unique {S : Set ℝ} (hS : IsStripInterval S) (lam : ℝ≥0∞)
    {P P' : Measure (TauCeti.PointMeasure ℂ)}
    (h : TauCeti.IsDeterminantal P id (Kker S lam) area)
    (h' : TauCeti.IsDeterminantal P' id (Kker S lam) area) : P = P' := by
  have this := @AKMW.process_unique
  rw [← IsStripInterval.lib_eq] at this
  exact this hS lam h h'

/-- **Not a statement of the paper**. The evaluation sigma-algebra on locally finite point
configurations is the Borel sigma-algebra of the vague topology. This shows that convergence in law,
as defined here, has its usual meaning. -/
theorem borelSpace_pointMeasure : BorelSpace (TauCeti.PointMeasure ℂ) := by
  exact AKMW.borelSpace_pointMeasure

end StripUniversality

namespace StripUniversality.Limit

open scoped ENNReal symmDiff

/-- Compactness of the rescaled potentials, along particle numbers `n j → ∞`. Every subsequence has
a further subsequence along which `Ψ_N` converges locally uniformly. If `Ψ'` is a subsequential
limit, then `0 = 1_{D_N} (Ψ_N - V_N) → 1_{S_I} (Ψ' - |·|²)` in `L¹_loc`, where the first equality
holds a.e. on each compact set for large `N`, so `1_{S_I} (Ψ' - |·|²) = 0`. (Lines 1035-1042.) -/
theorem subsequence_along {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S)) :
    let Ψ : ℕ → ℂ → ℝ := fun j ↦ PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j)
    let V : ℕ → ℂ → ℝ := fun j ↦ VN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j)
    let E : ℕ → Set ℂ := fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)
    (∀ m : ℕ → ℕ, StrictMono m → ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ Ψ' : ℂ → ℝ,
      TendstoLocallyUniformly (fun i ↦ Ψ (m (k i))) Ψ' atTop) ∧
    ∀ m : ℕ → ℕ, StrictMono m → ∀ Ψ' : ℂ → ℝ,
      TendstoLocallyUniformly (fun i ↦ Ψ (m i)) Ψ' atTop →
      (∀ K : Set ℂ, IsCompact K →
        (∀ᶠ i in atTop, ∀ᵐ z ∂area.restrict K,
          (E (m i)).indicator (fun z ↦ Ψ (m i) z - V (m i) z) z = 0) ∧
        Tendsto (fun i ↦ ∫⁻ z in K, ‖(E (m i)).indicator (fun z ↦ Ψ (m i) z - V (m i) z) z -
          (strip S).indicator (fun z ↦ Ψ' z - ‖z‖ ^ 2) z‖ₑ ∂area) atTop (𝓝 0)) ∧
      ∀ z, (strip S).indicator (fun z ↦ Ψ' z - ‖z‖ ^ 2) z = 0 := by
  have this := @AKMW.Limit.subsequence_along
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq, ← IsStripInterval.lib_eq] at this
  exact this hset hp hc hn ha θ hS harea

/-- The rescaled weights for `λ_N → ∞` in Lemma 3.2, along particle numbers `n j → ∞`. On the strip:
the bound and the limit displayed in lines 1061-1064. On a compact set `K` off the strip: a gap `c_K
> 0`, the two bounds of `∫_K M_N` for finite and for infinite `λ_N`, and their convergence to zero;
hence `∫_K M_N → 0`. (Lines 1060-1070.) -/
theorem infinite_confinement_along {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    {lam : ℕ → ℝ≥0∞}
    (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ j, lam j = ⊤))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S))
    (hlam : Tendsto lam atTop (𝓝 ⊤)) :
    let E : ℕ → Set ℂ := fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)
    let V : ℕ → ℂ → ℝ := fun j ↦ VN Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j)
    let Ψ : ℕ → ℂ → ℝ := fun j ↦ PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j)
    let M : ℕ → ℂ → ℝ≥0∞ := fun j ↦
      MN Q (weight Q σ D (n j) (lam j)) (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j)
    (∀ R : ℝ, (∃ C : ℝ, ∀ᶠ j in atTop,
        ∫⁻ z in strip S ∩ ball 0 R, ‖(M j z).toReal - Real.exp (-V j z)‖ₑ ∂area ≤
          ENNReal.ofReal C * area ((strip S \ E j) ∩ ball 0 R)) ∧
      Tendsto (fun j ↦ area ((strip S \ E j) ∩ ball 0 R)) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ ∫⁻ z in strip S ∩ ball 0 R, ‖(M j z).toReal - Real.exp (-V j z)‖ₑ ∂area)
        atTop (𝓝 0)) ∧
    ∀ K : Set ℂ, IsCompact K → K ⊆ (strip S)ᶜ →
      (∃ cK : ℝ, 0 < cK ∧ ∃ C : ℝ,
        (∀ᶠ j in atTop, (∀ z ∈ K, cK ≤ V j z - Ψ j z) ∧
          (lam j ≠ ⊤ → ∫⁻ z in K, M j z ∂area ≤
            ENNReal.ofReal (C * Real.exp (-(cK * (lam j).toReal)))) ∧
          (lam j = ⊤ → ∫⁻ z in K, M j z ∂area ≤ ENNReal.ofReal C * area (E j ∩ K))) ∧
        (∀ m : ℕ → ℕ, StrictMono m → (∀ i, lam (m i) ≠ ⊤) →
          Tendsto (fun i ↦ C * Real.exp (-(cK * (lam (m i)).toReal))) atTop (𝓝 0)) ∧
        Tendsto (fun j ↦ ENNReal.ofReal C * area (E j ∩ K)) atTop (𝓝 0)) ∧
      Tendsto (fun j ↦ ∫⁻ z in K, M j z ∂area) atTop (𝓝 0) := by
  have this := @AKMW.Limit.infinite_confinement_along
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq, ← IsStripInterval.lib_eq] at this
  exact this hset hp hc hn ha θ hS harea hlam

/-- If the rescaled polynomials `f_N` converge to `f` locally uniformly along a subsequence of
particle numbers, then along this subsequence `∫_{B_R} |f|² m_λ = lim ∫_{B_R} |f_N|² M_N ≤ 1`.
(Lines 1223-1228.) -/
theorem tendsto_local_mass_along {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S))
    {lam : ℕ → ℝ≥0∞} {lamInf : ℝ≥0∞} (hfree : FreeSetting Q σ D ∨ ∀ j, lam j = ⊤)
    (hlam : Tendsto lam atTop (𝓝 lamInf)) {P : ℕ → Polynomial ℂ} (hdeg : ∀ j, (P j).degree < n j)
    (hP : ∀ j, ∫⁻ Z, ‖(P j).eval Z‖ₑ ^ 2 * weight Q σ D (n j) (lam j) Z ∂area ≤ 1)
    {m : ℕ → ℕ} (hm : StrictMono m) {f : ℂ → ℂ}
    (hf : TendstoLocallyUniformly (fun i ↦ pull Q (n (m i)) (a (m i))
      (scale (fieldLap Q p) (n (m i))) (θ (m i)) (P (m i))) f atTop) (R : ℝ) :
    (∀ i, ∫⁻ z in ball 0 R, ‖pull Q (n (m i)) (a (m i)) (scale (fieldLap Q p) (n (m i)))
        (θ (m i)) (P (m i)) z‖ₑ ^ 2 * MN Q (weight Q σ D (n (m i)) (lam (m i))) (n (m i)) (a (m i))
          (scale (fieldLap Q p) (n (m i))) (θ (m i)) z ∂area ≤ 1) ∧
      Tendsto (fun i ↦ ∫⁻ z in ball 0 R, ‖pull Q (n (m i)) (a (m i))
        (scale (fieldLap Q p) (n (m i))) (θ (m i)) (P (m i)) z‖ₑ ^ 2 *
          MN Q (weight Q σ D (n (m i)) (lam (m i))) (n (m i)) (a (m i))
            (scale (fieldLap Q p) (n (m i))) (θ (m i)) z ∂area) atTop
        (𝓝 (∫⁻ z in ball 0 R, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lamInf z) ∂area)) := by
  have this := @AKMW.Limit.tendsto_local_mass_along
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq, ← IsStripInterval.lib_eq] at this
  exact this hset hp hc hn ha θ hS harea hfree hlam hdeg hP hm hf R

end StripUniversality.Limit

end
