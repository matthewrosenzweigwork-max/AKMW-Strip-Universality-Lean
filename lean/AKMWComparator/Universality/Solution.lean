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
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.CStarAlgebra.Classes
public import AKMW.Frozen.AcvKernel
public import AKMW.Frozen.AkmwUniversality
public import AKMW.Frozen.AksZero
public import AKMW.Frozen.AksZeroLimit
public import AKMW.Frozen.AmeurByunFreeOnePoint
public import AKMW.Frozen.AmeurByunOnePoint
public import AKMW.Frozen.AmeurKernels
public import AKMW.Frozen.AmeurSpaces
public import AKMW.Frozen.AreaPosOfMemSupport
public import AKMW.Frozen.BisectrixComparison
public import AKMW.Frozen.ByunNodaKernel
public import AKMW.Frozen.ByunSeo
public import AKMW.Frozen.CenterDistance
public import AKMW.Frozen.CuspHasOneBranch
public import AKMW.Frozen.CuspWitness
public import AKMW.Frozen.Depth
public import AKMW.Frozen.DoublePointHasTwoBranches
public import AKMW.Frozen.DoublePointWitness
public import AKMW.Frozen.DropletTendstoStrip
public import AKMW.Frozen.EdgeKernels
public import AKMW.Frozen.EdgeValues
public import AKMW.Frozen.FTEntire
public import AKMW.Frozen.FksKernel
public import AKMW.Frozen.ForresterHonnerZero
public import AKMW.Frozen.JChange
public import AKMW.Frozen.JOne
public import AKMW.Frozen.KernelMass
public import AKMW.Frozen.KernelTranslate
public import AKMW.Frozen.KkerHalfPlane
public import AKMW.Frozen.KkerStrip
public import AKMW.Frozen.KkerUniv
public import AKMW.Frozen.KlyKernel
public import AKMW.Frozen.MemSupportOfArea
public import AKMW.Frozen.MemSupportOfBranch
public import AKMW.Frozen.OnePoint
public import AKMW.Frozen.OneSidedExample
public import AKMW.Frozen.ProcessTranslate
public import AKMW.Frozen.RegularArea
public import AKMW.Frozen.RegularCount
public import AKMW.Frozen.RegularUniversality
public import AKMW.Frozen.SegmentExample
public import AKMW.Frozen.SingularCount
public import AKMW.Frozen.SingularFree
public import AKMW.Frozen.SingularHard
public import AKMW.Frozen.SingularRescaled
public import AKMW.Frozen.SingularityArcsRegular
public import AKMW.Frozen.TailLeftPos
public import AKMW.Frozen.TailRightPos
public import AKMW.Frozen.TailZero
public import AKMW.Frozen.TotalMass
public import AKMW.Frozen.Width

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

/-- The Ginibre kernel `G`. -/
def ginibre (z w : ℂ) : ℂ := exp (z * conj w - (‖z‖ ^ 2 : ℝ) / 2 - (‖w‖ ^ 2 : ℝ) / 2)

/-- `γ` as an entire function. -/
def gam (u : ℂ) : ℂ := (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * exp (-u ^ 2 / 2)

/-- `F_T`. -/
def FT (T : ℝ) (u : ℂ) : ℂ := ∫ t : ℝ in (-(2 * T))..(2 * T), gam (u - t)

/-- `F_T^h`. -/
def FTh (T : ℝ) (u : ℂ) : ℂ := ∫ t : ℝ in (-(2 * T))..(2 * T), gam (u - t) / FT T t

/-- The free kernel `K_T^f`. -/
def Kfree (T : ℝ) (z w : ℂ) : ℂ := ginibre z w * FT T (z + conj w)

open Classical in
/-- The hard kernel `K_T^h`. -/
def Khard (T : ℝ) (z w : ℂ) : ℂ :=
  if |z.re| ≤ T ∧ |w.re| ≤ T then ginibre z w * FTh T (z + conj w) else 0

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

/-- One pair of arcs (lines 247-250). -/
structure IsArcPair (fm fp : ℝ → ℝ) (y₀ : ℝ) : Prop where
  pos : 0 < y₀
  smooth_left : ContDiffOn ℝ 1 fm (Ico 0 y₀)
  smooth_right : ContDiffOn ℝ 1 fp (Ico 0 y₀)
  left_zero : fm 0 = 0
  right_zero : fp 0 = 0
  left_deriv : HasDerivWithinAt fm 0 (Ico 0 y₀) 0
  right_deriv : HasDerivWithinAt fp 0 (Ico 0 y₀) 0
  lt : ∀ y ∈ Ioo 0 y₀, fm y < fp y

/-- The structure `IsArcPair` is the one of the library. -/
theorem IsArcPair.lib_eq : @IsArcPair = @AKMW.IsArcPair := by
  funext fm fp y₀
  exact propext ⟨fun h ↦ ⟨h.pos, h.smooth_left, h.smooth_right, h.left_zero, h.right_zero,
    h.left_deriv, h.right_deriv, h.lt⟩, fun h ↦ ⟨h.pos, h.smooth_left, h.smooth_right, h.left_zero,
      h.right_zero, h.left_deriv, h.right_deriv, h.lt⟩⟩

/-- The branch between two arcs, with tip `p` and frame `τ`, `|τ| = 1`: the point with coordinates
`(x, y)` is `p + τ (x + i y)`. -/
def branch (p τ : ℂ) (fm fp : ℝ → ℝ) (y₀ : ℝ) : Set ℂ :=
  {Z | ∃ x y : ℝ, 0 < y ∧ y < y₀ ∧ fm y ≤ x ∧ x ≤ fp y ∧ Z = p + τ * (x + y * I)}

/-- Near `p`, `D` consists of `p` and one branch (cusp, line 252). -/
def HasOneBranch (D : Set ℂ) (p τ : ℂ) (fm fp : ℝ → ℝ) (y₀ : ℝ) : Prop :=
  ‖τ‖ = 1 ∧ IsArcPair fm fp y₀ ∧ ∃ r > 0,
    D ∩ ball p r = ({p} ∪ branch p τ fm fp y₀) ∩ ball p r

/-- The definition `HasOneBranch` is the one of the library. -/
theorem HasOneBranch.lib_eq : @HasOneBranch = @AKMW.HasOneBranch := by
  unfold HasOneBranch AKMW.HasOneBranch
  rw [IsArcPair.lib_eq]
  rfl

/-- Near `p`, `D` consists of `p` and two branches on opposite sides with the same tangent; the
first one is the chosen branch (double point, lines 253-254). -/
def HasTwoBranches (D : Set ℂ) (p τ : ℂ) (fm fp : ℝ → ℝ) (y₀ : ℝ) : Prop :=
  ‖τ‖ = 1 ∧ IsArcPair fm fp y₀ ∧ ∃ (gm gp : ℝ → ℝ) (y₁ : ℝ), IsArcPair gm gp y₁ ∧ ∃ r > 0,
    D ∩ ball p r = ({p} ∪ branch p τ fm fp y₀ ∪ branch p (-τ) gm gp y₁) ∩ ball p r

/-- The definition `HasTwoBranches` is the one of the library. -/
theorem HasTwoBranches.lib_eq : @HasTwoBranches = @AKMW.HasTwoBranches := by
  unfold HasTwoBranches AKMW.HasTwoBranches
  rw [IsArcPair.lib_eq]
  rfl

/-- The closed boundary arc of a branch up to height `y₁`. -/
def arcSet (p τ : ℂ) (f : ℝ → ℝ) (y₁ : ℝ) : Set ℂ :=
  (fun y : ℝ ↦ p + τ * (f y + y * I)) '' Icc 0 y₁

/-- `a` is a point of `B` closest to `p` among the points of `B` at distance `δ` from `∂D`. -/
def IsClosestAtDepth (B D : Set ℂ) (p : ℂ) (δ : ℝ) (a : ℂ) : Prop :=
  a ∈ B ∧ infDist a (frontier D) = δ ∧
    ∀ b ∈ B, infDist b (frontier D) = δ → dist a p ≤ dist b p

/-- The angles `θ_n` make the imaginary axis asymptotically tangent to the direction `iτ`, that is
`e^{iθ_n} → ±τ`. -/
def AsymptoticallyTangent (θ : ℕ → ℝ) (τ : ℂ) : Prop :=
  Tendsto (fun n ↦ exp (2 * (θ n * I))) atTop (𝓝 (τ ^ 2))

/-- A Jordan domain: a bounded domain whose boundary is a Jordan curve. -/
structure IsJordanDomain (U : Set ℂ) : Prop where
  isOpen : IsOpen U
  connected : IsConnected U
  bounded : Bornology.IsBounded U
  jordan : TauCeti.IsJordanCurve (frontier U)

/-- The structure `IsJordanDomain` is the one of the library. -/
theorem IsJordanDomain.lib_eq : @IsJordanDomain = @AKMW.IsJordanDomain := by
  funext U
  exact propext ⟨fun h ↦ ⟨h.isOpen, h.connected, h.bounded, h.jordan⟩, fun h ↦ ⟨h.isOpen,
    h.connected, h.bounded, h.jordan⟩⟩

/-- A conformal cusp (Ameur, Kang, Makarov and Wennman, Section 1.4): in some disc around `p`, the
complement of `D` is a Jordan domain `U`, and every conformal map of the upper half-plane onto `U`
with boundary value `p` at `0` continues analytically to a neighborhood of `0`, with derivative `0`
there. -/
def IsConformalCusp (D : Set ℂ) (p : ℂ) : Prop :=
  p ∈ frontier D ∧ ∃ r > 0, IsJordanDomain (ball p r \ D) ∧
    ∀ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ {z | 0 < z.im} → InjOn Φ {z | 0 < z.im} →
      Φ '' {z | 0 < z.im} = ball p r \ D → Tendsto Φ (𝓝[{z | 0 < z.im}] 0) (𝓝 p) →
      ∃ Ψ : ℂ → ℂ, AnalyticAt ℂ Ψ 0 ∧ (∀ᶠ z in 𝓝 0, 0 < z.im → Ψ z = Φ z) ∧ deriv Ψ 0 = 0

/-- The definition `IsConformalCusp` is the one of the library. -/
theorem IsConformalCusp.lib_eq : @IsConformalCusp = @AKMW.IsConformalCusp := by
  unfold IsConformalCusp AKMW.IsConformalCusp
  rw [IsJordanDomain.lib_eq]

/-- `p` is a regular boundary point of `U`: near `p`, `U` is one side of a regular analytic arc
through `p`. -/
def IsRegularBoundaryPoint (U : Set ℂ) (p : ℂ) : Prop :=
  ∃ d : OpenPartialHomeomorph ℂ ℂ, p ∈ d.source ∧ DifferentiableOn ℂ d d.source ∧
    (d p).im = 0 ∧ d.source ∩ U = d.source ∩ d ⁻¹' {w | 0 < w.im}

/-- A double point (Ameur, Kang, Makarov and Wennman, Section 1.4): in some disc around `p`, the
complement of `D` is the union of two disjoint Jordan domains, with `p` a regular boundary point of
each. -/
def IsDoublePoint (D : Set ℂ) (p : ℂ) : Prop :=
  ∃ r > 0, ∃ U₁ U₂ : Set ℂ, ball p r \ D = U₁ ∪ U₂ ∧ Disjoint U₁ U₂ ∧
    IsJordanDomain U₁ ∧ IsJordanDomain U₂ ∧
    IsRegularBoundaryPoint U₁ p ∧ IsRegularBoundaryPoint U₂ p

/-- The definition `IsDoublePoint` is the one of the library. -/
theorem IsDoublePoint.lib_eq : @IsDoublePoint = @AKMW.IsDoublePoint := by
  unfold IsDoublePoint AKMW.IsDoublePoint
  rw [IsJordanDomain.lib_eq]
  rfl

/-- The transform `B b` (lines 1241-1243). -/
def transform (S : Set ℝ) (b : ℝ → ℂ) (z : ℂ) : ℂ :=
  exp (-z ^ 2 / 2) / (Real.sqrt (2 * Real.pi) : ℂ) * ∫ t in freq S, exp (t * z) * b t

/-- `‖b‖_λ²` (line 1245), in `[0, ∞]`. -/
def bnormSq (S : Set ℝ) (lam : ℝ≥0∞) (b : ℝ → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal Real.pi⁻¹ * ∫⁻ t in freq S, ‖b t‖ₑ ^ 2 * eJ S lam t

/-- A local branch of `D` at `p` (lines 118-120): a connected component of `(D ∩ closedBall p r) \
{p}` having `p` in its closure. -/
def IsLocalBranch (D : Set ℂ) (p : ℂ) (r : ℝ) (B : Set ℂ) : Prop :=
  p ∈ closure B ∧ ∃ z ∈ (D ∩ closedBall p r) \ {p},
    B = connectedComponentIn ((D ∩ closedBall p r) \ {p}) z

/-- `D` is, near `p`, the closure of a `C¹` domain with outward unit normal `n` (lines 101, 533). -/
def IsC1BoundaryPoint (D : Set ℂ) (p n : ℂ) : Prop :=
  ‖n‖ = 1 ∧ ∃ g : ℝ → ℝ, ∃ r > 0, ContDiff ℝ 1 g ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
    ∀ x y : ℝ, ‖(x + y * I : ℂ)‖ < r → (p + n * (x + y * I) ∈ D ↔ x ≤ g y)

/-- The potential of the example of a disc with a segment (lines 259-265). -/
def segField (Z : ℂ) : EReal := ((‖Z - 2‖ ^ 2 : ℝ) : EReal)

/-- The disc together with the segment (lines 259-265). -/
def segSet : Set ℂ := closedBall 2 1 ∪ (fun x : ℝ ↦ (x : ℂ)) '' Icc (-1) 1

/-- The potential of the example of a free double point, `doublePoint_witness`. -/
def dpField (Z : ℂ) : EReal :=
  ((‖Z‖ ^ 2 / 7 : ℝ) : EReal) - ((2 / 7 : ℝ) : EReal) * elog Z 1 -
    ((2 / 7 : ℝ) : EReal) * elog Z (-1)

/-- The droplet of the example of a free double point. -/
def dpSet : Set ℂ := closedBall 0 3 \ (ball 1 1 ∪ ball (-1) 1)

/-- The filled deltoid, the complement of the image of `|ζ| > 1` under `ζ ↦ ζ + ζ^{-2}/2`. -/
def deltoid : Set ℂ := ((fun ζ : ℂ ↦ ζ + ζ⁻¹ ^ 2 / 2) '' {ζ | 1 < ‖ζ‖})ᶜ

end StripUniversality

namespace StripUniversality.External

/-- `erfc z = (2/√π) ∫_z^∞ e^{-t²} dt`, along the segment from `z` to `0` and then `(0, ∞)`. -/
def erfcC (z : ℂ) : ℂ :=
  1 - (2 / Real.sqrt Real.pi : ℝ) * ∫ s : ℝ in (0 : ℝ)..1, z * exp (-(s * z) ^ 2)

/-- The function `erf` of Hedenmalm–Wennman, with their contour from `z` to `0` to `∞`. -/
def hwErf (z : ℂ) : ℂ :=
  (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ((∫ t : ℝ in Ioi 0, exp (-t ^ 2 / 2)) -
    ∫ s : ℝ in (0 : ℝ)..1, z * exp (-(s * z) ^ 2 / 2))

/-- Ameur's `F_a`. -/
def ameurF (a : ℝ) (ζ : ℂ) : ℂ :=
  1 / (Real.sqrt (2 * Real.pi) : ℂ) * ∫ t : ℝ in (-2 * a)..(2 * a), exp (-(1 / 2) * (ζ - t) ^ 2)

/-- Ameur's `F̃_a`. -/
def ameurFh (a : ℝ) (ζ : ℂ) : ℂ :=
  1 / (Real.sqrt (2 * Real.pi) : ℂ) *
    ∫ t : ℝ in (-2 * a)..(2 * a), exp (-(1 / 2) * (ζ - t) ^ 2) / ameurF a t

/-- The horizontal strip `|Im ζ| ≤ a`. -/
def hstrip (a : ℝ) : Set ℂ := {ζ | -a ≤ ζ.im ∧ ζ.im ≤ a}

open Classical in
/-- Ameur's soft/hard plasma kernel. -/
def ameurHsh (a : ℝ) (ζ η : ℂ) : ℂ :=
  if ζ ∈ hstrip a ∧ η ∈ hstrip a then ginibre ζ η * ameurFh a ((ζ - conj η) / I) else 0

/-- The growth bound that defines Ameur's spaces. -/
def AmeurBound (a : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ ζ, ‖f ζ‖ ^ 2 ≤ C * Real.exp (‖ζ‖ ^ 2) * Real.exp (-2 * infDist ζ (hstrip a) ^ 2)

/-- The critical limit of Krüger–Lee–Yang, with `b_c = a + √c` and `t_c = a (a + 2√c)`. -/
def klyLimit (a c X Y : ℝ) (ν η : ℂ) : ℂ :=
  ginibre ν η / (2 * Real.pi * (a * (a + 2 * Real.sqrt c)) : ℝ) *
    (erfcC ((X + Real.sqrt c * Y ^ 2 : ℝ) + (ν + conj η) / (Real.sqrt 2 : ℝ)) -
      erfcC ((X + (a + Real.sqrt c) * Y ^ 2 : ℝ) + (ν + conj η) / (Real.sqrt 2 : ℝ)))

/-- Byun and Seo, (2.6). -/
def bsI (ρ c₁ c₂ t : ℝ) : ℝ :=
  (1 - c₁) / 2 * min (t + ρ / 2) 0 ^ 2 + (1 - c₂) / 2 * max (t - ρ / 2) 0 ^ 2

/-- Byun and Seo, (2.7). -/
def bsPhi (ρ c₁ c₂ ξ : ℝ) : ℝ := ∫ t : ℝ, Real.exp (-(1 / 2) * (t - ξ) ^ 2 + bsI ρ c₁ c₂ t)

/-- Byun and Seo, (2.8). -/
def bsF (ρ c₁ c₂ : ℝ) (z : ℂ) : ℂ :=
  ∫ ξ : ℝ in (-(ρ / 2))..(ρ / 2), exp (-(1 / 2) * (z - ξ) ^ 2) / (bsPhi ρ c₁ c₂ ξ : ℂ)

/-- The kernel following Theorem 2.1 of Byun and Seo; on the diagonal it is their (2.9). -/
def bsK (ρ c₁ c₂ : ℝ) (z w : ℂ) : ℂ :=
  ginibre z w * bsF ρ c₁ c₂ (z + conj w) *
    (Real.exp (bsI ρ c₁ c₂ (2 * z.re) / 2 + bsI ρ c₁ c₂ (2 * w.re) / 2) : ℂ)

/-- Byun and Seo, (2.16). -/
def bsR (ρ τ₁ τ₂ : ℝ) (z : ℂ) : ℝ :=
  (Icc (ρ / 4 * (2 * τ₁ - 1)) (ρ / 4 * (2 * τ₂ - 1))).indicator (fun x ↦
    ∫ ξ : ℝ in (-(ρ / 2))..(ρ / 2), Real.exp (-(1 / 2) * (2 * x - ξ) ^ 2) /
      ∫ t : ℝ in (ρ / 2 * (2 * τ₁ - 1))..(ρ / 2 * (2 * τ₂ - 1)),
        Real.exp (-(1 / 2) * (t - ξ) ^ 2)) z.re

open Classical in
/-- Byun and Seo, (2.17): the kernel for two hard walls. -/
def bsKhard (ρ τ₁ τ₂ : ℝ) (z w : ℂ) : ℂ :=
  if z.re ∈ Icc (ρ / 4 * (2 * τ₁ - 1)) (ρ / 4 * (2 * τ₂ - 1)) ∧
      w.re ∈ Icc (ρ / 4 * (2 * τ₁ - 1)) (ρ / 4 * (2 * τ₂ - 1)) then
    ginibre z w * ∫ ξ : ℝ in (-(ρ / 2))..(ρ / 2), exp (-(1 / 2) * (z + conj w - ξ) ^ 2) /
      ((∫ t : ℝ in (ρ / 2 * (2 * τ₁ - 1))..(ρ / 2 * (2 * τ₂ - 1)),
        Real.exp (-(1 / 2) * (t - ξ) ^ 2) : ℝ) : ℂ)
  else 0

/-- `(2π)^{-1/2} ∫_t^∞ e^{-u²/2} du`, the function `F(t)` of line 569. -/
def edgePhi (t : ℝ) : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u : ℝ in Ioi t, Real.exp (-u ^ 2 / 2)

/-- The soft/hard function `Ψ` of Cronvall–Wennman. -/
def cwPsi (z : ℂ) : ℂ :=
  1 / (Real.sqrt (2 * Real.pi) : ℂ) * ∫ t : ℝ in Iic 0, exp (-(t - z) ^ 2 / 2) / (edgePhi t : ℂ)

/-- The function `Φ_c` of Ameur–Kang–Seo, for confinement parameter `c`. -/
def aksPhi (c t : ℝ) : ℝ :=
  edgePhi t + 1 / Real.sqrt c * (1 - edgePhi (t / Real.sqrt c)) *
    Real.exp ((1 - c) * t ^ 2 / (2 * c))

/-- The one-point function `R^{(c)}` of Ameur–Kang–Seo. -/
def aksR (c : ℝ) (z : ℂ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ *
    (∫ t : ℝ in Iic 0, Real.exp (-(2 * z.re - t) ^ 2 / 2) / aksPhi c t) *
    Real.exp (2 * (1 - c) * max z.re 0 ^ 2)

/-- The function `b_c` of Ameur–Kang–Seo, as an entire function. -/
def aksB (c : ℝ) (q : ℂ) : ℂ :=
  (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
    ∫ t : ℝ in Iic 0, exp (-(q - t) ^ 2 / 2) / (aksPhi c t : ℂ)

/-- Fyodorov, Khoruzhenko and Sommers, (8), with `ν` for the semicircular density at the base point.
-/
def fksG (α ν : ℝ) (y : ℂ) : ℂ :=
  ∫ u : ℝ in (-(Real.pi * ν))..(Real.pi * ν),
    exp (-((α ^ 2 * u ^ 2 / 2 : ℝ) : ℂ) - 2 * u * y) / (Real.sqrt (2 * Real.pi) : ℂ)

/-- The kernel `K_weak` of Akemann–Cikovic–Venker, Theorem 3(b). -/
def acvK (α : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  (Real.sqrt 2 / (Real.sqrt Real.pi * α) * Real.exp (-(z₁.im ^ 2 + z₂.im ^ 2) / α ^ 2) : ℝ) *
    (1 / (2 * Real.pi) : ℝ) * ∫ u : ℝ in (-Real.pi)..Real.pi,
      exp (-((α ^ 2 * u ^ 2 / 2 : ℝ) : ℂ) + I * u * (z₁ - conj z₂))

/-- The bulk kernel of Byun–Noda, Theorem 1.3(i), with `a` for their `π c √p σ_MP(p)`. -/
def bnK (a : ℝ) (z w : ℂ) : ℂ :=
  exp (z * conj w - (‖z‖ ^ 2 : ℝ) / 2 - (‖w‖ ^ 2 : ℝ) / 2) * (1 / Real.sqrt (2 * Real.pi) : ℝ) *
    ∫ t : ℝ in (-2 * a)..(2 * a), exp (1 / 2 * (z - conj w - I * t) ^ 2)

end StripUniversality.External

namespace StripUniversality

/-- **Theorem 1.1, (1.13)** (lines 218-241, 243-255). Free confinement under the hypothesis (1.15)
on the two boundary arcs, at a cusp (one branch) or a double point (two branches). For every depth
`T > 0`, the processes rescaled at the points of the branch closest to the tip at distance `T s_N`
from the boundary converge to the process with kernel `K_T^f`; all `k`-point functions converge
locally uniformly. -/
theorem singular_free {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    (hset : FreeSetting Q σ D) (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p)
    {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀)
    {T : ℝ} (hT : 0 < T) {r : ℝ} (hr : 0 < r) {a : ℕ → ℂ}
    (ha : ∀ᶠ N in atTop, IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p
      (T * scale (fieldLap Q p) N) (a N)) {θ : ℕ → ℝ} (hθ : AsymptoticallyTangent θ τ) :
    LocalLimit id (fun N ↦ expWeight Q N) a (fun N ↦ scale (fieldLap Q p) N) θ (Kfree T) univ
    := by
  have this := @AKMW.singular_free
  rw [← FreeSetting.lib_eq, ← HasOneBranch.lib_eq, ← HasTwoBranches.lib_eq] at this
  exact this hset hp hc hB hT hr ha hθ

/-- **Theorem 1.1, (1.14)** (lines 218-241, 243-255). Hard confinement under the hypothesis (1.15)
on the two boundary arcs, at a cusp or a double point, also for local droplets. The limit has kernel
`K_T^h`; the `k`-point functions converge locally uniformly off the lines `|Re z| = T`. -/
theorem singular_hard {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p)
    {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀)
    {T : ℝ} (hT : 0 < T) {r : ℝ} (hr : 0 < r) {a : ℕ → ℂ}
    (ha : ∀ᶠ N in atTop, IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p
      (T * scale (fieldLap Q p) N) (a N)) {θ : ℕ → ℝ} (hθ : AsymptoticallyTangent θ τ) :
    LocalLimit id (fun N ↦ D.indicator (expWeight Q N)) a (fun N ↦ scale (fieldLap Q p) N) θ (Khard T)
      {z | |z.re| ≠ T} := by
  have this := @AKMW.singular_hard
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq, ← HasOneBranch.lib_eq, ← HasTwoBranches.lib_eq]
    at this
  exact this hset hp hc hB hT hr ha hθ

/-- **Theorem 1.1** (lines 218-241). Universality at the singularities of Ameur, Kang, Makarov and
Wennman. At every conformal cusp and every double point `p` with `ΔQ(p) > 0` the boundary arcs have
a common tangent. For every local branch, every `T > 0`, every choice of closest points at depth `T
s_N` and every choice of asymptotically tangent axes, the free limit (in the unrestricted problem)
and the hard limit hold. At a double point of a local droplet, `p ∈ supp σ` is assumed. -/
theorem akmw_universality {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (hp : p ∈ frontier D)
    (hc : 0 < fieldLap Q p)
    (hsing : IsConformalCusp D p ∨ IsDoublePoint D p ∧ (FreeSetting Q σ D ∨ p ∈ σ.support)) :
    ∃ (τ : ℂ) (fm fp : ℝ → ℝ) (y₀ : ℝ),
      (IsConformalCusp D p ∧ HasOneBranch D p τ fm fp y₀ ∨
        IsDoublePoint D p ∧ HasTwoBranches D p τ fm fp y₀) ∧
      ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, (∃ B, IsLocalBranch D p r B) ∧
      ∀ B, IsLocalBranch D p r B → ∀ T > 0,
        (∀ᶠ N in atTop, ∃ a, IsClosestAtDepth B D p (T * scale (fieldLap Q p) N) a) ∧
        ∀ a : ℕ → ℂ, (∀ᶠ N in atTop,
            IsClosestAtDepth B D p (T * scale (fieldLap Q p) N) (a N)) →
          ∀ θ : ℕ → ℝ, AsymptoticallyTangent θ τ →
            (FreeSetting Q σ D → LocalLimit id (fun N ↦ expWeight Q N) a
              (fun N ↦ scale (fieldLap Q p) N) θ (Kfree T) univ) ∧
            LocalLimit id (fun N ↦ D.indicator (expWeight Q N)) a
              (fun N ↦ scale (fieldLap Q p) N) θ (Khard T) {z | |z.re| ≠ T} := by
  have this := @AKMW.akmw_universality
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq, ← HasOneBranch.lib_eq, ← HasTwoBranches.lib_eq,
    ← IsConformalCusp.lib_eq, ← IsDoublePoint.lib_eq] at this
  exact this hset hp hc hsing

/-- **After Lemma 2.2** (lines 653-663). Every conformal cusp satisfies the hypothesis on the arcs:
near the tip the droplet is the tip together with one branch between two graphs that are tangent to
one direction. -/
theorem cusp_hasOneBranch {D : Set ℂ} {p : ℂ} (hD : IsClosed D) (h : IsConformalCusp D p) :
    ∃ (τ : ℂ) (fm fp : ℝ → ℝ) (y₀ : ℝ), HasOneBranch D p τ fm fp y₀ := by
  have this := @AKMW.cusp_hasOneBranch
  rw [← HasOneBranch.lib_eq, ← IsConformalCusp.lib_eq] at this
  exact this hD h

/-- **After Lemma 2.2** (lines 665-676). At a double point near which the droplet has positive area,
the droplet is the tip together with two branches on opposite sides, each between two tangent
graphs. -/
theorem doublePoint_hasTwoBranches {D : Set ℂ} {p : ℂ} (hD : IsClosed D) (h : IsDoublePoint D p)
    (harea : ∀ r > 0, 0 < area (D ∩ ball p r)) :
    ∃ (τ : ℂ) (fm fp gm gp : ℝ → ℝ) (y₀ y₁ : ℝ), ‖τ‖ = 1 ∧ IsArcPair fm fp y₀ ∧
      IsArcPair gm gp y₁ ∧ ∃ r > 0,
        D ∩ ball p r = ({p} ∪ branch p τ fm fp y₀ ∪ branch p (-τ) gm gp y₁) ∩ ball p r := by
  have this := @AKMW.doublePoint_hasTwoBranches
  rw [← IsArcPair.lib_eq, ← IsDoublePoint.lib_eq] at this
  exact this hD h harea

/-- **After Lemma 2.2** (lines 674-676). If `p ∈ supp σ` and `ΔQ(p) > 0`, the droplet has positive
area in every disc around `p`. -/
theorem area_pos_of_mem_support {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hs : p ∈ σ.support) (hc : 0 < fieldLap Q p) {r : ℝ} (hr : 0 < r) :
    0 < area (D ∩ ball p r) := by
  have this := @AKMW.area_pos_of_mem_support
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq] at this
  exact this hset hp hs hc hr

/-- **Lemma 2.2** (lines 587-597, 612-639). Closest points at a given depth. For small `δ` there is
a point of the branch closest to the tip at distance `δ` from the boundary. At each such point, `δ`
is small compared with the height, the horizontal distances to the two arcs are `δ (1 + o(1))`, and
the distance to each of the arcs is exactly `δ`. -/
theorem depth {D : Set ℂ} {p : ℂ} {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ} (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) {r : ℝ} (hr : 0 < r) :
    (∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∃ a, IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p δ a) ∧
    ∀ ε > 0, ∀ y₁ ∈ Ioo 0 y₀, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x y : ℝ,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p δ (p + τ * (x + y * I)) →
        δ ≤ ε * y ∧ |fp y - x - δ| ≤ ε * δ ∧ |fm y - x + δ| ≤ ε * δ ∧
        ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)),
          infDist (p + τ * (x + y * I)) (arcSet p τ f y₁) = δ := by
  have this := @AKMW.depth
  rw [← HasOneBranch.lib_eq, ← HasTwoBranches.lib_eq] at this
  exact this hD hB hr

/-- **Corollary 2.3** (lines 749-757). Prescribed width. If the gap of the two arcs is `~ A y^m`
with `m > 1`, and the centers have height `~ α s_N^{1/m}` and offset `u s_N + o(s_N)` from the
midline, then the limiting process has kernel `K_λ` of the strip over the interval of length `A α^m`
centered at `-u`. -/
theorem width {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ} {lam : ℕ → ℝ≥0∞} {lamInf : ℝ≥0∞}
    (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ N, lam N = ⊤))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀)
    {A m α u : ℝ} (hA : 0 < A) (hm : 1 < m) (hα : 0 < α)
    (hw : Tendsto (fun y ↦ (fp y - fm y) / (A * y ^ m)) (𝓝[>] 0) (𝓝 1))
    {x y : ℕ → ℝ}
    (hy : Tendsto (fun N ↦ y N / scale (fieldLap Q p) N ^ (1 / m)) atTop (𝓝 α))
    (hx : Tendsto (fun N ↦ (x N - (fp (y N) + fm (y N)) / 2) / scale (fieldLap Q p) N)
      atTop (𝓝 u))
    (hpos : ∀ N, lam N ≠ 0) (hlam : Tendsto lam atTop (𝓝 lamInf))
    {θ : ℝ} (hθ : exp (θ * I) = τ) :
    let S := Icc (-(A * α ^ m / 2) - u) (A * α ^ m / 2 - u)
    let a := fun N ↦ p + τ * (x N + y N * I)
    LocalLimit id (fun N ↦ weight Q σ D N (lam N)) a (fun N ↦ scale (fieldLap Q p) N) (fun _ ↦ θ) (Kker S lamInf)
      {_z | lamInf ≠ ⊤} := by
  have this := @AKMW.width
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq, ← HasOneBranch.lib_eq, ← HasTwoBranches.lib_eq]
    at this
  exact this hset hp hc hB hA hm hα hw hy hx hpos hlam hθ

/-- **Corollary 2.4, (2.25)** (lines 794-802). Decay of the one-point function to the right of a
strip that is bounded on that side, for `0 < λ < ∞`: at distance `r` it is asymptotic to an explicit
constant times `e^{-2λr²}/r`. -/
theorem tail_right_pos {S : Set ℝ} (hS : IsStripInterval S) (hb : BddAbove S)
    {lam : ℝ≥0∞} (h0 : lam ≠ 0) (htop : lam ≠ ⊤) :
    J S lam (2 * sSup S) ≠ 0 ∧ eJ S lam (2 * sSup S) ≠ ⊤ ∧
    Tendsto (fun r : ℝ ↦ (Kker S lam (sSup S + r : ℝ) (sSup S + r : ℝ)).re /
      (Real.exp (2 * sSup S ^ 2) / (4 * J S lam (2 * sSup S)) *
        (Real.exp (-2 * lam.toReal * r ^ 2) / r))) atTop (𝓝 1) := by
  have this := @AKMW.tail_right_pos
  rw [← IsStripInterval.lib_eq] at this
  exact this hS hb h0 htop

/-- **Corollary 2.4** (line 805). The same decay to the left of a strip that is bounded on that
side, for `0 < λ < ∞`. -/
theorem tail_left_pos {S : Set ℝ} (hS : IsStripInterval S) (hb : BddBelow S)
    {lam : ℝ≥0∞} (h0 : lam ≠ 0) (htop : lam ≠ ⊤) :
    J S lam (2 * sInf S) ≠ 0 ∧ eJ S lam (2 * sInf S) ≠ ⊤ ∧
    Tendsto (fun r : ℝ ↦ (Kker S lam (sInf S - r : ℝ) (sInf S - r : ℝ)).re /
      (Real.exp (2 * sInf S ^ 2) / (4 * J S lam (2 * sInf S)) *
        (Real.exp (-2 * lam.toReal * r ^ 2) / r))) atTop (𝓝 1) := by
  have this := @AKMW.tail_left_pos
  rw [← IsStripInterval.lib_eq] at this
  exact this hS hb h0 htop

/-- **Corollary 2.4** (lines 802, 805). Decay for `λ = 0`: at distance `r` from the strip the
one-point function is asymptotic to `1/(4r²)`, on each side on which the strip is bounded. -/
theorem tail_zero {S : Set ℝ} (hS : IsStripInterval S) :
    (BddAbove S → Tendsto (fun r : ℝ ↦
      4 * r ^ 2 * (Kker S 0 (sSup S + r : ℝ) (sSup S + r : ℝ)).re) atTop (𝓝 1)) ∧
    (BddBelow S → Tendsto (fun r : ℝ ↦
      4 * r ^ 2 * (Kker S 0 (sInf S - r : ℝ) (sInf S - r : ℝ)).re) atTop (𝓝 1)) := by
  have this := @AKMW.tail_zero
  rw [← IsStripInterval.lib_eq] at this
  exact this hS

/-- **Corollary 2.4** (lines 806-807). If `I` is bounded, the integral of the one-point function
`K_λ(x, x)` over all `x ∈ ℝ` is the length of `I`, for every `0 ≤ λ ≤ ∞`. -/
theorem total_mass {x₀ x₁ : ℝ} (h : x₀ < x₁) (lam : ℝ≥0∞) :
    Integrable (fun x : ℝ ↦ (Kker (Icc x₀ x₁) lam x x).re) ∧
    ∫ x : ℝ, (Kker (Icc x₀ x₁) lam x x).re = x₁ - x₀ := by
  exact AKMW.total_mass h lam

/-- **Introduction** (line 101). In the unrestricted problem, at a boundary point near which `D` is
the closure of a `C¹` domain, `N σ(B(p, s_N)) → 1/2`, where `σ` is the equilibrium measure. -/
theorem regular_count {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    (hset : FreeSetting Q σ D) (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p)
    {n : ℂ} (hn : IsC1BoundaryPoint D p n) :
    Tendsto (fun N : ℕ ↦ (N : ℝ≥0∞) * σ (ball p (scale (fieldLap Q p) N))) atTop (𝓝 (1 / 2))
    := by
  have this := @AKMW.regular_count
  rw [← FreeSetting.lib_eq] at this
  exact this hset hp hc hn

/-- **Introduction** (lines 105-108). At a cusp or a double point the number `N σ(B(p, R s_N))`
tends to `0` for every `R > 0`. -/
theorem singular_count {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (hp : p ∈ frontier D)
    (hc : 0 < fieldLap Q p) {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun N : ℕ ↦ (N : ℝ≥0∞) * σ (ball p (R * scale (fieldLap Q p) N))) atTop (𝓝 0) := by
  have this := @AKMW.singular_count
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq, ← HasOneBranch.lib_eq, ← HasTwoBranches.lib_eq]
    at this
  exact this hset hp hc hB hR

/-- **Introduction; (2.21)** (lines 126-128, 686-691). At centers of depth `T s_N` the rescaled
droplet converges to the strip `|Re z| ≤ T`: the indicator functions converge locally uniformly off
the walls, and the sets converge locally in area. -/
theorem droplet_tendsto_strip {D : Set ℂ} {p : ℂ} (hD : IsClosed D) {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) {T : ℝ} (hT : 0 < T)
    {r : ℝ} (hr : 0 < r) {s : ℕ → ℝ} (hs : ∀ N, 0 < s N) (hs0 : Tendsto s atTop (𝓝 0))
    {a : ℕ → ℂ} (ha : ∀ᶠ N in atTop,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (T * s N) (a N))
    {θ : ℕ → ℝ} (hθ : AsymptoticallyTangent θ τ) :
    TendstoLocallyUniformlyOn (fun N ↦ (rescaledSet D (a N) (s N) (θ N)).indicator fun _ ↦ (1 : ℝ))
      ((strip (Icc (-T) T)).indicator fun _ ↦ 1) atTop (frontier (strip (Icc (-T) T)))ᶜ ∧
    ConvergesInArea (fun N ↦ rescaledSet D (a N) (s N) (θ N)) (strip (Icc (-T) T)) := by
  have this := @AKMW.droplet_tendsto_strip
  rw [← HasOneBranch.lib_eq, ← HasTwoBranches.lib_eq] at this
  exact this hD hB hT hr hs hs0 ha hθ

/-- **Introduction; after Corollary 2.3** (lines 130-141, 771-780). If the gap of the arcs is `~ A
y^m`, the centers are at distance `~ (2 T s_N / A)^{1/m}` from the tip. This is much larger than
`s_N` and of order `N^{-1/(2m)}`: `N^{-1/4}` for `m = 2` and `N^{-1/3}` for `m = 3/2`. -/
theorem center_distance {D : Set ℂ} {p : ℂ}
    (hD : IsClosed D) {c : ℝ} (hc : 0 < c) {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) {T : ℝ} (hT : 0 < T)
    {A m : ℝ} (hA : 0 < A) (hm : 1 < m)
    (hw : Tendsto (fun y ↦ (fp y - fm y) / (A * y ^ m)) (𝓝[>] 0) (𝓝 1))
    {r : ℝ} (hr : 0 < r) {a : ℕ → ℂ} (ha : ∀ᶠ N in atTop,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (T * scale c N) (a N)) :
    Tendsto (fun N ↦ dist (a N) p / (2 * T * scale c N / A) ^ (1 / m)) atTop (𝓝 1) ∧
    Tendsto (fun N ↦ scale c N / dist (a N) p) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / (2 * m)) * dist (a N) p) atTop
      (𝓝 ((2 * T / (A * Real.sqrt c)) ^ (1 / m))) := by
  have this := @AKMW.center_distance
  rw [← HasOneBranch.lib_eq, ← HasTwoBranches.lib_eq] at this
  exact this hD hc hB hT hA hm hw hr ha

/-- **After Theorem 1.1** (lines 257-258). The hypothesis on the arcs implies `p ∈ supp σ`. -/
theorem mem_support_of_branch {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) : p ∈ σ.support := by
  have this := @AKMW.mem_support_of_branch
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq, ← HasOneBranch.lib_eq, ← HasTwoBranches.lib_eq]
    at this
  exact this hset hp hc hB

/-- **After Theorem 1.1** (lines 259-265). The union of the disc `|Z - 2| ≤ 1` and the segment `[-1,
1]` is a local droplet for `Q = |Z - 2|²`. The origin, an inner point of the segment, is a double
point but does not belong to `supp σ`, and the droplet has no interior points near it. The Gibbs
measures for hard confinement are the same as for the disc alone. So `p ∈ supp σ` cannot be dropped
at a double point of a local droplet. -/
theorem segment_example :
    FreeSetting segField (area.restrict (closedBall 2 1)) (closedBall 2 1) ∧
    LocalDroplet segField (area.restrict (closedBall 2 1)) segSet ∧
    IsDoublePoint segSet 0 ∧ (0 : ℂ) ∉ (area.restrict (closedBall (2 : ℂ) 1)).support ∧
    (∀ r, 0 < r → r ≤ 1 → ball (0 : ℂ) r \ segSet =
      (ball 0 r ∩ {z | 0 < z.im}) ∪ (ball 0 r ∩ {z | z.im < 0})) ∧
    (∀ r, 0 < r → r ≤ 1 → interior segSet ∩ ball (0 : ℂ) r = ∅) ∧
    ∀ N, gibbs (segSet.indicator (expWeight segField N)) N =
      gibbs ((closedBall (2 : ℂ) 1).indicator (expWeight segField N)) N := by
  have this := @AKMW.segment_example
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq, ← IsDoublePoint.lib_eq] at this
  exact this

/-- **Section 1.2** (lines 267-271). Under the translation by `ih` the kernels `K_T^f` and `K_T^h`
change by a phase only, so all correlation functions are invariant. -/
theorem kernel_translate {K : ℂ → ℂ → ℂ} {T : ℝ} (hK : K = Kfree T ∨ K = Khard T) (h : ℝ) :
    (∀ z w, K (z + I * h) (w + I * h) = exp (-(I * h * z.re)) * exp (I * h * w.re) * K z w) ∧
    ∀ (k : ℕ) (z : Fin k → ℂ), detK K k (fun i ↦ z i + I * h) = detK K k z := by
  exact AKMW.kernel_translate hK h

/-- **Abstract; Section 1.2** (lines 61-62, 270-271). The limiting point processes are invariant
under translations in the tangential direction. -/
theorem process_translate {T : ℝ} (hT : 0 < T) {K : ℂ → ℂ → ℂ} (hK : K = Kfree T ∨ K = Khard T)
    {P : Measure (TauCeti.PointMeasure ℂ)} (hP : TauCeti.IsDeterminantal P id K area) (h : ℝ) :
    P.map (fun ξ ↦ (I * h : ℂ) +ᵥ ξ) = P := by
  exact AKMW.process_translate hT hK hP h

/-- **Section 1.1** (lines 157-186). The one-point functions are `F_T(2 Re z)` in the free case and
`1_{|Re z| ≤ T} F_T^h(2 Re z)` in the hard case, as in the two conjectures. -/
theorem onePoint (T : ℝ) (z : ℂ) :
    Kfree T z z = FT T ((2 * z.re : ℝ) : ℂ) ∧
    Khard T z z = (strip (Icc (-T) T)).indicator (fun z ↦ FTh T ((2 * z.re : ℝ) : ℂ)) z := by
  exact AKMW.onePoint T z

/-- **Section 1.1, (1.6), (1.7)** (lines 145-154). `γ`, `F_T` and `F_T^h` are entire, and `F_T` is
real and positive on the real line. -/
theorem FT_entire {T : ℝ} (hT : 0 < T) : Differentiable ℂ gam ∧ Differentiable ℂ (FT T) ∧
    Differentiable ℂ (FTh T) ∧ ∀ t : ℝ, 0 < (FT T t).re ∧ (FT T t).im = 0 := by
  exact AKMW.FT_entire hT

/-- **Section 1.2, (1.16)** (lines 271-282). The integral of `K_T^f(x, x)` over `ℝ` and the integral
of `K_T^h(x, x)` over `[-T, T]` are both `2T`. On `[-T, T]` the hard one-point function is strictly
larger than the free one. -/
theorem kernel_mass {T : ℝ} (hT : 0 < T) :
    Integrable (fun x : ℝ ↦ (Kfree T x x).re) ∧ ∫ x : ℝ, (Kfree T x x).re = 2 * T ∧
    IntegrableOn (fun x : ℝ ↦ (Khard T x x).re) (Icc (-T) T) ∧
    ∫ x in Icc (-T) T, (Khard T x x).re = 2 * T ∧
    (∀ t : ℝ, ∫ x : ℝ, gam (2 * x - t) = 1 / 2 ∧
      ∫ x in Icc (-T) T, gam (2 * x - t) = FT T t / 2) ∧
    ∀ x : ℝ, |x| ≤ T → (Kfree T x x).re < (Khard T x x).re := by
  exact AKMW.kernel_mass hT

/-- **Section 1.4** (lines 369-371). The functions `e^{j(z - T)}` are bounded by one on the strip
and unbounded to its right, so control on the strip alone does not give compactness. -/
theorem one_sided_example (T : ℝ) :
    (∀ j : ℕ, ∀ z ∈ strip (Icc (-T) T), ‖exp (j * (z - T))‖ ≤ 1) ∧
    ∀ z : ℂ, T < z.re → Tendsto (fun j : ℕ ↦ ‖exp (j * (z - T))‖) atTop atTop := by
  exact AKMW.one_sided_example T

/-- **Section 2.1** (lines 435-441). For a local droplet, local convergence in area to a strip
implies `p ∈ supp σ`. -/
theorem mem_support_of_area {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    (h : LocalDroplet Q σ D) (hp : p ∈ frontier D)
    (hc : 0 < fieldLap Q p) {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) {S : Set ℝ}
    (hS : IsStripInterval S) (harea : ConvergesInArea
      (fun N ↦ rescaledSet D (a N) (scale (fieldLap Q p) N) (θ N)) (strip S)) : p ∈ σ.support
    := by
  have this := @AKMW.mem_support_of_area
  rw [← LocalDroplet.lib_eq, ← IsStripInterval.lib_eq] at this
  exact this h hp hc ha θ hS harea

/-- **After Theorem 2.1** (line 532). For `I = ℝ` the limiting kernel is the Ginibre kernel, for
every `λ`. -/
theorem Kker_univ (lam : ℝ≥0∞) : Kker univ lam = ginibre := by
  exact AKMW.Kker_univ lam

/-- **After Theorem 2.1** (lines 532-535). At a `C¹` boundary point the rescaled droplet converges
in area to a half-plane. -/
theorem regular_area {D : Set ℂ} {p : ℂ}
    {c : ℝ} (hc : 0 < c) {n : ℂ} (hn : IsC1BoundaryPoint D p n) {θ : ℝ}
    (hθ : exp (θ * I) = n) :
    ConvergesInArea (fun N ↦ rescaledSet D p (scale c N) θ) (strip (Iic 0)) := by
  exact AKMW.regular_area hc hn hθ

/-- **After Theorem 2.1** (lines 532-541). Universality at a `C¹` boundary point with `ΔQ(p) > 0`:
the limit is the half-plane process with kernel `K_λ`, for every confinement regime. -/
theorem regular_universality {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    {lam : ℕ → ℝ≥0∞} {lamInf : ℝ≥0∞}
    (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ ∀ N, lam N = ⊤))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {n : ℂ} (hn : IsC1BoundaryPoint D p n)
    {θ : ℝ} (hθ : exp (θ * I) = n) (hpos : ∀ N, lam N ≠ 0) (hlam : Tendsto lam atTop (𝓝 lamInf)) :
    LocalLimit id (fun N ↦ weight Q σ D N (lam N)) (fun _ ↦ p) (fun N ↦ scale (fieldLap Q p) N)
      (fun _ ↦ θ) (Kker (Iic 0) lamInf) {_z | lamInf ≠ ⊤} ∧
    ((∀ N, lam N = ⊤) → LocalLimit id (fun N ↦ weight Q σ D N ⊤) (fun _ ↦ p)
      (fun N ↦ scale (fieldLap Q p) N) (fun _ ↦ θ) (Kker (Iic 0) ⊤) {z | z.re ≠ 0}) := by
  have this := @AKMW.regular_universality
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq] at this
  exact this hset hp hc hn hθ hpos hlam

/-- **After Theorem 2.1** (lines 532-541). The free half-plane kernel is `G(z, w) ∫_{-∞}^0 γ(z + w̄
- t) dt`. -/
theorem Kker_halfPlane (z w : ℂ) :
    Kker (Iic 0) 1 z w = ginibre z w * ∫ t : ℝ in Iic 0, gam (z + conj w - t) := by
  exact AKMW.Kker_halfPlane z w

/-- **(2.13)** (lines 543-551). `J_1(t) = √(π/2) e^{t²/2}`; the ratio `J_∞/J_1` is the integral of
`γ(t - u)` over `2I` and is bounded below by a positive constant on `2I°`. -/
theorem J_one {S : Set ℝ} (hS : IsStripInterval S) :
    (∀ t, J S 1 t = Real.sqrt (Real.pi / 2) * Real.exp (t ^ 2 / 2)) ∧
    (∀ t, ((J S ⊤ t / J S 1 t : ℝ) : ℂ) = ∫ u : ℝ in (fun u : ℝ ↦ 2 * u) '' S, gam (t - u)) ∧
    ∃ ε > 0, ∀ t ∈ freq S, ε ≤ J S ⊤ t / J S 1 t := by
  have this := @AKMW.J_one
  rw [← IsStripInterval.lib_eq] at this
  exact this hS

/-- **After Theorem 2.1** (lines 552-559). For `I = [-T, T]` the kernels `K_1` and `K_∞` are `K_T^f`
and `K_T^h`, so Theorem 2.1 contains the kernels of Theorem 1.1. -/
theorem Kker_strip {T : ℝ} (hT : 0 < T) :
    Kker (Icc (-T) T) 1 = Kfree T ∧ Kker (Icc (-T) T) ⊤ = Khard T := by
  exact AKMW.Kker_strip hT

/-- **After Theorem 2.1** (lines 561-565). The change of variables `u = 2x` in `J_λ`, for `λ < ∞`,
which gives the function `Φ` of Byun and Seo. -/
theorem J_change {S : Set ℝ} (hS : IsStripInterval S) {lam : ℝ≥0∞} (hlam : lam ≠ ⊤) (t : ℝ) :
    2 * Real.exp (-t ^ 2 / 2) * J S lam t =
      ∫ u : ℝ, Real.exp (-(u - t) ^ 2 / 2 +
        (1 - lam.toReal) / 2 * infDist u ((fun x ↦ 2 * x) '' S) ^ 2) := by
  have this := @AKMW.J_change
  rw [← IsStripInterval.lib_eq] at this
  exact this hS hlam t

/-- **(2.15)** (lines 569-578). At the edge of the half-plane the one-point function is `1/2` in the
free case and has the limit `log 2` from inside in the hard case. -/
theorem edge_values :
    Kker (Iic 0) 1 0 0 = 1 / 2 ∧
    ∫ t : ℝ in Iic 0, gam t / (∫ u : ℝ in Ioi t, gam u) = (Real.log 2 : ℂ) ∧
    Tendsto (fun x : ℝ ↦ (Kker (Iic 0) ⊤ x x).re) (𝓝[<] 0) (𝓝 (Real.log 2)) := by
  exact AKMW.edge_values

/-- **Section 2.3** (lines 657-662, 700-707). The arcs at a conformal cusp or a double point are
real analytic for `y > 0`, with `f''(y) = O(1/y)`. -/
theorem singularity_arcs_regular {D : Set ℂ} {p : ℂ}
    (hD : IsClosed D) {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (h : IsConformalCusp D p ∧ HasOneBranch D p τ fm fp y₀ ∨
      IsDoublePoint D p ∧ HasTwoBranches D p τ fm fp y₀) :
    ∃ y₁ ∈ Ioo 0 y₀, ∃ C, ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)),
      AnalyticOnNhd ℝ f (Ioo 0 y₁) ∧ ∀ y ∈ Ioo 0 y₁, |deriv (deriv f) y| ≤ C / y := by
  have this := @AKMW.singularity_arcs_regular
  rw [← HasOneBranch.lib_eq, ← HasTwoBranches.lib_eq, ← IsConformalCusp.lib_eq, ←
    IsDoublePoint.lib_eq] at this
  exact this hD h

/-- **Section 2.3** (lines 698-718). Comparison with the coordinates of Ameur, Kang, Makarov and
Wennman. The arcs are assumed to be real analytic for `y > 0` with `f''(y) = O(1/y)`, as
`singularity_arcs_regular` proves at cusps and double points. Seen from the centers, the tip lies in
the direction `-iτ`. Near the centers the nearest points on the two arcs are unique and depend
smoothly on the center, and the tangent of the set of equal distance to both arcs tends to the
vertical. -/
theorem bisectrix_comparison {D : Set ℂ} {p : ℂ} (hD : IsClosed D) {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀)
    {y₁ C : ℝ} (hy₁ : y₁ ∈ Ioo 0 y₀) (hreg : ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)),
      AnalyticOnNhd ℝ f (Ioo 0 y₁) ∧ ∀ y ∈ Ioo 0 y₁, |deriv (deriv f) y| ≤ C / y)
    {r : ℝ} (hr : 0 < r) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    {a : ℕ → ℂ} (ha : ∀ᶠ n in atTop,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (δ n) (a n)) :
    Tendsto (fun n ↦ (p - a n) / dist p (a n)) atTop (𝓝 (-(I * τ))) ∧
    (∀ᶠ n in atTop, ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)),
      (∃! b, b ∈ arcSet p τ f y₁ ∧ dist (a n) b = infDist (a n) (arcSet p τ f y₁)) ∧
      ContDiffAt ℝ 1 (fun z ↦ infDist z (arcSet p τ f y₁)) (a n) ∧
      ∃ g : ℂ → ℂ, ContDiffAt ℝ (⊤ : ℕ∞) g (a n) ∧ ∀ᶠ z in 𝓝 (a n), g z ∈ arcSet p τ f y₁ ∧
        ∀ b ∈ arcSet p τ f y₁, b ≠ g z → dist z (g z) < dist z b) ∧
    Tendsto (fun n ↦ fderiv ℝ (fun z ↦ infDist z (arcSet p τ fm y₁) -
      infDist z (arcSet p τ fp y₁)) (a n) τ) atTop (𝓝 2) ∧
    Tendsto (fun n ↦ fderiv ℝ (fun z ↦ infDist z (arcSet p τ fm y₁) -
      infDist z (arcSet p τ fp y₁)) (a n) (I * τ)) atTop (𝓝 0) ∧
    ∀ v : ℕ → ℂ, (∀ n, ‖v n‖ = 1) → (∀ᶠ n in atTop, fderiv ℝ (fun z ↦
      infDist z (arcSet p τ fm y₁) - infDist z (arcSet p τ fp y₁)) (a n) (v n) = 0) →
      Tendsto (fun n ↦ v n ^ 2) atTop (𝓝 (-(τ ^ 2))) := by
  have this := @AKMW.bisectrix_comparison
  rw [← HasOneBranch.lib_eq, ← HasTwoBranches.lib_eq] at this
  exact this hD hB hy₁ hreg hr hδ hδ0 ha

/-- **Section 2.3** (lines 720-742). The limits of Theorem 1.1 also hold with the scale `(N
ΔQ(a_N))^{-1/2}` built from the value of `ΔQ` at the center. -/
theorem singular_rescaled {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    {hard : Prop} [Decidable hard]
    (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ hard))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀)
    {T : ℝ} (hT : 0 < T) {r : ℝ} (hr : 0 < r) {a : ℕ → ℂ}
    (ha : ∀ᶠ N in atTop, IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p
      (T * scale (fieldLap Q p) N) (a N)) {θ : ℕ → ℝ} (hθ : AsymptoticallyTangent θ τ) :
    let w : ℕ → ℂ → ℝ≥0∞ := fun N ↦ if hard then D.indicator (expWeight Q N) else expWeight Q N
    let K : ℂ → ℂ → ℂ := if hard then Khard T else Kfree T
    LocalLimit id w a (fun N ↦ scale (fieldLap Q (a N)) N) θ K {z | hard → |z.re| ≠ T} := by
  have this := @AKMW.singular_rescaled
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq, ← HasOneBranch.lib_eq, ← HasTwoBranches.lib_eq]
    at this
  exact this hset hp hc hB hT hr ha hθ

/-- **Not a statement of the paper**. An explicit potential whose droplet in the unrestricted
problem has a double point at `0`, with `ΔQ(0) > 0` and two branches. So the hypotheses of Theorem
1.1 for a free double point can be satisfied. -/
theorem doublePoint_witness :
    FreeSetting dpField (ENNReal.ofReal (1 / 7) • area.restrict dpSet) dpSet ∧
    IsDoublePoint dpSet 0 ∧ fieldLap dpField 0 = 1 / 7 ∧
    ∃ (fm fp : ℝ → ℝ) (y₀ : ℝ), HasTwoBranches dpSet 0 1 fm fp y₀ := by
  have this := @AKMW.doublePoint_witness
  rw [← FreeSetting.lib_eq, ← HasTwoBranches.lib_eq, ← IsDoublePoint.lib_eq] at this
  exact this

/-- **After Theorem 1.1** (lines 254-255, 777). The filled deltoid is a local droplet with a
(3,2)-cusp at `3/2`, and the gap of its arcs is `~ (2/3)^{3/2} y^{3/2}`. -/
theorem cusp_witness :
    LocalDroplet (fun Z ↦ ((2 * ‖Z‖ ^ 2 - 2 / 3 * (Z ^ 3).re : ℝ) : EReal))
      ((2 : ℝ≥0∞) • area.restrict deltoid) deltoid ∧
    IsConformalCusp deltoid (3 / 2) ∧
    ∃ (fm fp : ℝ → ℝ) (y₀ : ℝ), HasOneBranch deltoid (3 / 2) I fm fp y₀ ∧
      Tendsto (fun y ↦ (fp y - fm y) / ((2 / 3 : ℝ) ^ (3 / 2 : ℝ) * y ^ (3 / 2 : ℝ)))
        (𝓝[>] 0) (𝓝 1) := by
  have this := @AKMW.cusp_witness
  rw [← LocalDroplet.lib_eq, ← HasOneBranch.lib_eq, ← IsConformalCusp.lib_eq] at this
  exact this

end StripUniversality

namespace StripUniversality.External

/-- **Section 1.3** (lines 316-321). The rotation by `π/2` turns the two strip kernels of Ameur into
`K_T^f` and `K_T^h`. -/
theorem ameur_kernels (T : ℝ) (z w : ℂ) :
    ginibre (I * z) (I * w) * ameurF T ((I * z - conj (I * w)) / I) = Kfree T z w ∧
    ameurHsh T (I * z) (I * w) = Khard T z w := by
  exact AKMW.External.ameur_kernels T z w

/-- **Section 3.3** (lines 1252-1254). For `I = [-T, T]` the images of the transform for `λ = 1` and
`λ = ∞` are, after rotation by `π/2`, the two spaces of entire functions that Ameur defines by a
growth bound, with the same norms. -/
theorem ameur_spaces {T : ℝ} (hT : 0 < T) (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    ((∃ b : ℝ → ℂ, Measurable b ∧ bnormSq (Icc (-T) T) 1 b < ⊤ ∧
        ∀ z, f (I * z) = transform (Icc (-T) T) b z) ↔
      ∫⁻ ζ, ‖f ζ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-‖ζ‖ ^ 2)) ∂area < ⊤ ∧ AmeurBound T f) ∧
    ((∃ b : ℝ → ℂ, Measurable b ∧ bnormSq (Icc (-T) T) ⊤ b < ⊤ ∧
        ∀ z, f (I * z) = transform (Icc (-T) T) b z) ↔
      ∫⁻ ζ in hstrip T, ‖f ζ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-‖ζ‖ ^ 2)) ∂area < ⊤ ∧
        AmeurBound T f) ∧
    ∀ b : ℝ → ℂ, Measurable b → (∀ z, f (I * z) = transform (Icc (-T) T) b z) →
      (bnormSq (Icc (-T) T) 1 b < ⊤ → bnormSq (Icc (-T) T) 1 b =
        ∫⁻ ζ, ‖f ζ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-‖ζ‖ ^ 2)) ∂area) ∧
      (bnormSq (Icc (-T) T) ⊤ b < ⊤ → bnormSq (Icc (-T) T) ⊤ b =
        ∫⁻ ζ in hstrip T, ‖f ζ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-‖ζ‖ ^ 2)) ∂area) := by
  exact AKMW.External.ameur_spaces hT f hf

/-- **Section 1.3** (lines 286-296). The critical limiting kernel of Krüger, Lee and Yang, centered
midway between the two arcs and multiplied by `π t_c`, is `K_T^f`, and every `T > 0` occurs. -/
theorem kly_kernel {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (∀ (Y : ℝ) (ν η : ℂ), (Real.pi * (a * (a + 2 * Real.sqrt c)) : ℝ) *
        klyLimit a c (-((a + Real.sqrt c) + Real.sqrt c) * Y ^ 2 / 2) Y ν η =
      Kfree (((a + Real.sqrt c) - Real.sqrt c) * Y ^ 2 / (2 * Real.sqrt 2)) ν η) ∧
    ∀ T > 0, ∃ Y > 0, ((a + Real.sqrt c) - Real.sqrt c) * Y ^ 2 / (2 * Real.sqrt 2) = T := by
  exact AKMW.External.kly_kernel ha hc

/-- **Section 1.3; after Theorem 2.1** (lines 329-330, 561-567). The kernels of Byun and Seo for
symmetric walls with `ρ = 4T` are `K_λ` for `0 < λ < ∞` and, for two hard walls, `K_T^h`. -/
theorem byunSeo {T : ℝ} (hT : 0 < T) {lam : ℝ≥0∞} (h0 : lam ≠ 0) (htop : lam ≠ ⊤) :
    (∀ t : ℝ, bsPhi (4 * T) lam.toReal lam.toReal t =
      2 * Real.exp (-t ^ 2 / 2) * J (Icc (-T) T) lam t) ∧
    (∀ z w : ℂ, Kker (Icc (-T) T) lam z w = bsK (4 * T) lam.toReal lam.toReal z w) ∧
    (∀ z : ℂ, Khard T z z = (bsR (4 * T) 0 1 z : ℂ)) ∧
    ∀ z w : ℂ, Khard T z w = bsKhard (4 * T) 0 1 z w := by
  exact AKMW.External.byunSeo hT h0 htop

/-- **After Theorem 2.1** (lines 535-541). The half-plane kernels are those of Hedenmalm and Wennman
(free), of Cronvall and Wennman (hard) and of Ameur, Kang and Seo (`0 < λ < ∞`). -/
theorem edge_kernels (z w : ℂ) :
    Kker (Iic 0) 1 z w = ginibre z w * hwErf (z + conj w) ∧
    Kker (Iic 0) 1 z w = ginibre z w * (erfcC ((z + conj w) / (Real.sqrt 2 : ℝ)) / 2) ∧
    (z.re ≤ 0 → w.re ≤ 0 → Kker (Iic 0) ⊤ z w = ginibre z w * cwPsi (z + conj w)) ∧
    (∀ lam : ℝ≥0∞, lam ≠ 0 → lam ≠ ⊤ → Kker (Iic 0) lam z z = (aksR lam.toReal z : ℂ)) ∧
    ∀ lam : ℝ≥0∞, lam ≠ 0 → lam ≠ ⊤ → Kker (Iic 0) lam z w =
      ginibre z w * aksB lam.toReal (z + conj w) *
        (Real.exp ((1 - lam.toReal) * (max z.re 0 ^ 2 + max w.re 0 ^ 2)) : ℂ) := by
  exact AKMW.External.edge_kernels z w

/-- **After Corollary 2.3** (lines 787-789). The limiting one-point function of Ameur, Kang and Seo
for vanishing confinement is the diagonal of the half-plane kernel `K_0`. -/
theorem aks_zero (z : ℂ) :
    Kker (Iic 0) 0 z z = (((∫ t : ℝ in Iio 0, Real.exp (-(2 * z.re - t) ^ 2 / 2) /
      (Real.sqrt (2 * Real.pi) * edgePhi t - t⁻¹ * Real.exp (-t ^ 2 / 2))) *
        Real.exp (2 * max z.re 0 ^ 2) : ℝ) : ℂ) := by
  exact AKMW.External.aks_zero z

/-- **After Corollary 2.3** (lines 787-789). The one-point functions of the half-plane kernels `K_λ`
converge pointwise to that of `K_0` as `λ` decreases to `0`. -/
theorem aks_zero_limit (z : ℂ) :
    Tendsto (fun lam : ℝ≥0∞ ↦ Kker (Iic 0) lam z z) (𝓝[>] 0) (𝓝 (Kker (Iic 0) 0 z z)) := by
  exact AKMW.External.aks_zero_limit z

/-- **After Corollary 2.3** (lines 784-786). The density of Forrester and Honner for a permeable
boundary, with the misprints of their formula (5.38) corrected, is the diagonal of the half-plane
kernel `K_0`. -/
theorem forresterHonner_zero (y : ℝ) :
    Kker (Iic 0) 0 (-y : ℝ) (-y : ℝ) =
      (((if 0 < y then Real.exp (-2 * y ^ 2) else 1) * (2 / Real.sqrt Real.pi) *
        ∫ t : ℝ in Ioi 0, Real.exp (2 * Real.sqrt 2 * t * y - t ^ 2) /
          (1 + 2 / Real.sqrt Real.pi * (∫ s : ℝ in (0 : ℝ)..t, Real.exp (-s ^ 2)) +
            Real.exp (-t ^ 2) / (t * Real.sqrt Real.pi)) : ℝ) : ℂ) := by
  exact AKMW.External.forresterHonner_zero y

/-- **Section 1.3** (lines 296-297). The kernel of Fyodorov, Khoruzhenko and Sommers for weakly
non-Hermitian matrices is `K_T^f` with `T = π α ν / 2`, up to a phase, a constant factor and a
change of variables. -/
theorem fks_kernel {α : ℝ} (hα : 0 < α) (ν : ℝ) (z w : ℂ) :
    α * (fksG α ν (α * (z + conj w) / 2) * (Real.exp (-z.re ^ 2 - w.re ^ 2) : ℂ)) =
      exp (I * (z.re * z.im : ℝ)) * conj (exp (I * (w.re * w.im : ℝ))) *
        Kfree (Real.pi * α * ν / 2) z w := by
  exact AKMW.External.fks_kernel hα ν z w

/-- **Section 1.3** (lines 298-299). The weak non-Hermiticity kernel of Akemann, Cikovic and Venker
is `K_T^f` with `T = π α / 2`, up to a phase, a rotation by `π/2` and the change of scale. -/
theorem acv_kernel {α : ℝ} (hα : 0 < α) (z w : ℂ) :
    (Real.pi * α ^ 2 : ℝ) * acvK α (I * α * z) (I * α * w) =
      exp (I * (z.re * z.im : ℝ)) * conj (exp (I * (w.re * w.im : ℝ))) *
        Kfree (Real.pi * α / 2) z w := by
  exact AKMW.External.acv_kernel hα z w

/-- **Section 1.3** (lines 300-302). The bulk kernel of Byun and Noda is `K_T^f` after rotation by
`π/2`. -/
theorem byunNoda_kernel (T : ℝ) (z w : ℂ) : bnK T (I * z) (I * w) = Kfree T z w := by
  exact AKMW.External.byunNoda_kernel T z w

/-- **Section 1.3** (lines 296-300, 327-329). The free one-point function of Ameur and Byun is that
of `K_T^f` after rotation by `π/2`. -/
theorem ameurByun_freeOnePoint (T : ℝ) (z : ℂ) :
    Kfree T z z = ameurF T ((2 * (I * z).im : ℝ) : ℂ) := by
  exact AKMW.External.ameurByun_freeOnePoint T z

/-- **Section 1.3** (lines 306-308). The hard one-point function of Ameur and Byun is that of
`K_T^h` after rotation by `π/2`, off the boundary of the strip. -/
theorem ameurByun_onePoint {T : ℝ} (hT : 0 < T) (z : ℂ) (hz : |z.re| ≠ T) :
    Khard T z z = {ζ : ℂ | |ζ.im| < T}.indicator (fun ζ ↦
      1 / (Real.sqrt (2 * Real.pi) : ℂ) * ∫ t : ℝ in (-2 * T)..(2 * T),
        exp (-(1 / 2) * ((2 * ζ.im - t : ℝ) : ℂ) ^ 2) / ameurF T t) (I * z) := by
  exact AKMW.External.ameurByun_onePoint hT z hz

end StripUniversality.External

end
