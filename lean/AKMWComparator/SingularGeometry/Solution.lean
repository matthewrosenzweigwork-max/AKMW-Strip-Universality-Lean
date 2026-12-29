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
public import AKMW.Lib.Assembly.Conventions
public import AKMW.Lib.Geometry.CuspOrder
public import AKMW.Lib.Geometry.CuspParam
public import AKMW.Lib.Geometry.Density
public import AKMW.Lib.Geometry.DepthPrinted
public import AKMW.Lib.Geometry.PrintedSteps
public import AKMW.Lib.Geometry.Rotation
public import AKMW.Lib.Geometry.SidesRange
public import AKMW.Lib.Growth.DistanceSquare
public import AKMW.Lib.Growth.MutualAC
public import AKMW.Lib.Growth.PrintedSteps
public import AKMW.Lib.Growth.Subharmonic
public import AKMW.Lib.Limit.GrowthSteps
public import AKMW.Lib.Limit.SupportBound
public import AKMW.Lib.Potential.Printed
public import AKMW.Lib.Potential.PrintedPotential
public import AKMW.Lib.Potential.PrintedVariation
public import AKMW.Lib.Processes.DilateLimit
public import AKMW.Lib.Processes.DilateLocalLimit
public import AKMW.Lib.Processes.DilateStrip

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

/-- `∂ = (∂_x - i ∂_y) / 2`. -/
def dz (f : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ f z 1 - I * fderiv ℝ f z I) / 2

/-- `Q` as a complex valued function, used where it is real valued. -/
def fieldC (Q : ℂ → EReal) (z : ℂ) : ℂ := ((Q z).toReal : ℂ)

/-- Subharmonic functions: upper semicontinuous, locally bounded, submean on discs. -/
structure IsSubharmonic (Φ : ℂ → ℝ) : Prop where
  usc : UpperSemicontinuous Φ
  bdd : ∀ K : Set ℂ, IsCompact K → ∃ C, ∀ z ∈ K, |Φ z| ≤ C
  submean : ∀ z, ∀ r > 0, Φ z ≤ ⨍ w in ball z r, Φ w ∂area

/-- The structure `IsSubharmonic` is the one of the library. -/
theorem IsSubharmonic.lib_eq : @IsSubharmonic = @AKMW.IsSubharmonic := by
  funext Φ
  exact propext ⟨fun h ↦ ⟨h.usc, h.bdd, h.submean⟩, fun h ↦ ⟨h.usc, h.bdd, h.submean⟩⟩

/-- A local branch of `D` at `p` (lines 118-120): a connected component of `(D ∩ closedBall p r) \
{p}` having `p` in its closure. -/
def IsLocalBranch (D : Set ℂ) (p : ℂ) (r : ℝ) (B : Set ℂ) : Prop :=
  p ∈ closure B ∧ ∃ z ∈ (D ∩ closedBall p r) \ {p},
    B = connectedComponentIn ((D ∩ closedBall p r) \ {p}) z

/-- The truncated logarithm `v_N` (lines 1114-1117), set to zero on the preimage of `E` (lines
1138-1141). -/
def vN (Q : ℂ → EReal) (σ : Measure ℂ) (E : Set ℂ) (C₀ : ℝ) (N : ℕ) (a : ℂ) (s θ : ℝ)
    (P : Polynomial ℂ) : ℂ → ℝ :=
  (rescaledSet E a s θ)ᶜ.indicator fun z ↦ Real.posLog (C₀⁻¹ * s * ‖P.eval (chart a s θ z)‖ *
    Real.exp (-(N * (hatQ Q σ (chart a s θ z)).toReal) / 2))

end StripUniversality

namespace StripUniversality.Assembly

open scoped ENNReal ComplexConjugate

/-- The convention for free confinement (lines 704-705): for large `N` the imaginary axis, whose
direction is `i e^{iθ_N}`, is tangent at `a_N` to the bisectrix `{d₋ = d₊}`, that is, it is in the
kernel of the derivative of `d₋ - d₊` (`a_N` is on the bisectrix by the proof of Lemma 2.2, see
`AKMW.depth`). Here `d₋` and `d₊` are the distances to the two arcs up to the height `y₁`. Under the
hypotheses of `AKMW.bisectrix_comparison`, `d₋ - d₊` is `C¹` at `a_N` with nonzero derivative for
large `N`, so this kernel is a line. The convention does not determine its orientation: see
`AxisTangent.add_pi` in `lean/AKMW/Lib/Assembly/Conventions.lean`. -/
def AxisTangent (p τ : ℂ) (fm fp : ℝ → ℝ) (y₁ : ℝ) (a : ℕ → ℂ) (θ : ℕ → ℝ) : Prop :=
  ∀ᶠ N in atTop, fderiv ℝ (fun z ↦ infDist z (arcSet p τ fm y₁) - infDist z (arcSet p τ fp y₁))
    (a N) (exp (θ N * I) * I) = 0

/-- The convention for hard confinement (lines 702-704): for large `N` the rotation by `θ_N` puts
the tip `p` on the positive imaginary axis, seen from the center `a_N`. -/
def TipOnAxis (p : ℂ) (a : ℕ → ℂ) (θ : ℕ → ℝ) : Prop :=
  ∀ᶠ N in atTop, exp (θ N * I) * I = (p - a N) / dist p (a N)

end StripUniversality.Assembly

namespace StripUniversality.Processes

open MeasureTheory Filter Topology Set
open scoped ENNReal
open TauCeti

/-- Multiplication by `κ ≠ 0` as a homeomorphism of `ℂ`. -/
def dilHomeo {κ : ℝ} (hκ : κ ≠ 0) : ℂ ≃ₜ ℂ :=
  Homeomorph.mulLeft₀ (κ : ℂ) (Complex.ofReal_ne_zero.2 hκ)

/-- The configuration with the points of `ξ` multiplied by `κ ≠ 0`; by convention empty for `κ = 0`.
-/
def dilate (κ : ℝ) (ξ : PointMeasure ℂ) : PointMeasure ℂ :=
  if hκ : κ ≠ 0 then
    have := Measure.IsFiniteMeasureOnCompacts.map (ξ : Measure ℂ) (dilHomeo hκ)
    PointMeasure.mk ((ξ : Measure ℂ).map (dilHomeo hκ)) ξ.isIntegerValued.map
  else 0

end StripUniversality.Processes

namespace StripUniversality.Processes

open MeasureTheory Filter Topology Set Function
open scoped ENNReal
open TauCeti

/-- The factorial moment measures of `P` have the densities `r k`, `k ≥ 1`: for windows `B c(1) × ⋯
× B c(k)`, with `B` a family of disjoint bounded Borel sets, the mean number of ordered `k`-tuples
of points is the integral of `r k`; where `r k` is negative, the density is `0` (`ENNReal.ofReal`).
This is the form of the last field of `TauCeti.IsDeterminantal`; `Enumerates.sum_momentPart_eq` in
`lean/AKMW/Lib/Processes/OrderedPoints.lean` is the form for all Borel sets in `E^k`. -/
def HasMomentDensities (P : Measure (PointMeasure ℂ)) (r : ∀ k : ℕ, (Fin k → ℂ) → ℝ) : Prop :=
  ∀ (k m : ℕ) (B : Fin m → Set ℂ) (c : Fin k → Fin m), 1 ≤ k → (∀ j, MeasurableSet (B j)) →
    (∀ j, Bornology.IsBounded (B j)) → Pairwise (Disjoint on B) →
    ∫⁻ ξ, ξ.factorialCountMoment B c ∂P =
      ∫⁻ z in univ.pi fun i ↦ B (c i), ENNReal.ofReal (r k z) ∂Measure.pi fun _ ↦ area

end StripUniversality.Processes

namespace StripUniversality.Geometry

open Filter Topology Set Metric Complex

/-- The unit normal `(1, -m)/√(1 + m²)` of a graph `x = f(y)` of slope `m`, pointing to the right.
-/
def unitNormal (m : ℝ) : ℂ := (1 - m * I) / (√(1 + m ^ 2) : ℝ)

end StripUniversality.Geometry

namespace StripUniversality.Potential

open scoped ENNReal

/-- The measure `(1 - t) σ + t ν`. -/
def segment (σ ν : Measure ℂ) (t : ℝ) : Measure ℂ :=
  ENNReal.ofReal (1 - t) • σ + ENNReal.ofReal t • ν

end StripUniversality.Potential

namespace StripUniversality.Growth

open scoped ENNReal NNReal ContDiff

/-- The deep part `{Z ∈ D : dist(Z, ∂D) ≥ 3d/2}` of the droplet (lines 1138-1141). -/
def deep (D : Set ℂ) (d : ℝ) : Set ℂ := {Z ∈ D | 3 * d / 2 ≤ infDist Z (frontier D)}

end StripUniversality.Growth

namespace StripUniversality.Assembly

open scoped ENNReal ComplexConjugate

/-- Theorem 1.1 in the conventions of Ameur, Kang, Makarov and Wennman, for cusps and double points
with `ΔQ(p) > 0`. Every local branch is bounded by two arcs (see `cusp_hasOneBranch` and
`doublePoint_hasTwoBranches`); at a double point each of the two branches has its own arcs and its
own direction `τ` from the tip into the branch. Hard confinement: if the tip is on the positive
imaginary axis, then `e^{iθ_N} → -τ`. Free confinement: if the imaginary axis is tangent to the
bisectrix `{d₋ = d₊}`, then `e^{2iθ_N} → τ²`; the convention does not fix the orientation of the
axis, so `e^{iθ_N}` is close to `τ` or to `-τ`, possibly depending on `N`, and the limit is the
same. In both cases such angles exist, and the limits hold with the scale `(N ΔQ(p))^{-1/2}` and
with the scale `(N ΔQ(a_N))^{-1/2}`. The height `y₁` up to which the arcs are used is any small one.
At a double point of a local droplet, `p ∈ supp σ` is assumed. (Lines 218-240, 698-742.) -/
theorem akmw_universality_conventions {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p)
    (hsing : IsConformalCusp D p ∨ IsDoublePoint D p ∧ (FreeSetting Q σ D ∨ p ∈ σ.support)) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, (∃ B, IsLocalBranch D p r B) ∧
      ∀ B, IsLocalBranch D p r B → ∃ (τ : ℂ) (fm fp : ℝ → ℝ) (y₀ : ℝ),
        (IsConformalCusp D p ∧ HasOneBranch D p τ fm fp y₀ ∨
          IsDoublePoint D p ∧ HasTwoBranches D p τ fm fp y₀) ∧
        B = branch p τ fm fp y₀ ∩ closedBall p r ∧
        ∃ y₂ ∈ Ioo 0 y₀, ∀ y₁ ∈ Ioc 0 y₂, ∀ T > 0,
          (∀ᶠ N in atTop, ∃ a, IsClosestAtDepth B D p (T * scale (fieldLap Q p) N) a) ∧
          ∀ a : ℕ → ℂ, (∀ᶠ N in atTop,
              IsClosestAtDepth B D p (T * scale (fieldLap Q p) N) (a N)) →
            ((∃ θ, TipOnAxis p a θ) ∧ ∀ θ, TipOnAxis p a θ →
              Tendsto (fun N ↦ exp (θ N * I)) atTop (𝓝 (-τ)) ∧
              LocalLimit id (fun N ↦ D.indicator (expWeight Q N)) a
                (fun N ↦ scale (fieldLap Q p) N) θ (Khard T) {z | |z.re| ≠ T} ∧
              LocalLimit id (fun N ↦ D.indicator (expWeight Q N)) a
                (fun N ↦ scale (fieldLap Q (a N)) N) θ (Khard T) {z | |z.re| ≠ T}) ∧
            ((∃ θ, AxisTangent p τ fm fp y₁ a θ) ∧ ∀ θ, AxisTangent p τ fm fp y₁ a θ →
              AsymptoticallyTangent θ τ ∧ (FreeSetting Q σ D →
                LocalLimit id (fun N ↦ expWeight Q N) a
                  (fun N ↦ scale (fieldLap Q p) N) θ (Kfree T) univ ∧
                LocalLimit id (fun N ↦ expWeight Q N) a
                  (fun N ↦ scale (fieldLap Q (a N)) N) θ (Kfree T) univ)) := by
  have this := @AKMW.Assembly.akmw_universality_conventions
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq, ← HasOneBranch.lib_eq, ← HasTwoBranches.lib_eq,
    ← IsConformalCusp.lib_eq, ← IsDoublePoint.lib_eq] at this
  exact this hset hp hc hsing

end StripUniversality.Assembly

namespace StripUniversality.Processes

open MeasureTheory Filter Topology Set Function
open scoped ENNReal
open TauCeti

/-- Let `P` be the law of a locally finite configuration whose factorial moment measures have
locally integrable densities `r k`, `k ≥ 1`, and let `κ_j → 1`. Then the laws of the configurations
multiplied by `κ_j` converge to `P` in total variation on every bounded Borel set. No bound on the
densities and no continuity is assumed. (Lines 730-742.) -/
theorem convergesLocallyInTV_dilate {P : Measure (PointMeasure ℂ)} {r : ∀ k : ℕ, (Fin k → ℂ) → ℝ}
    [IsProbabilityMeasure P] (hr : HasMomentDensities P r)
    (hri : ∀ k, 1 ≤ k → LocallyIntegrable (r k) (Measure.pi fun _ ↦ area)) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop (𝓝 1)) : ConvergesLocallyInTV (fun j ↦ P.map (dilate (κ j))) P := by
  exact AKMW.Processes.convergesLocallyInTV_dilate hr hri hκ

/-- If the rescaled processes with the scales `s j` have a local limit with kernel `K`, then so do
the processes with the scales `s j / κ j`, for every `κ j → 1`. The convergence of the `k`-point
functions is locally uniform on `U^k` if `U` is open and the limit is continuous there. (Lines
720-742.) -/
theorem localLimit_div {K : ℂ → ℂ → ℂ} {n : ℕ → ℕ} {w : ℕ → ℂ → ℝ≥0∞} {a : ℕ → ℂ} {s θ : ℕ → ℝ}
    {U : Set ℂ} (hU : IsOpen U)
    (hK : ∀ k, 1 ≤ k → ContinuousOn (detK K k) {z | ∀ i, z i ∈ U}) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop (𝓝 1)) (h : LocalLimit n w a s θ K U) :
    LocalLimit n w a (fun j ↦ s j / κ j) θ K U := by
  exact AKMW.Processes.localLimit_div hU hK hκ h

end StripUniversality.Processes

namespace StripUniversality.Processes

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal ComplexConjugate

/-- Theorem 1.1 for free confinement, at the scale `(N ΔQ(a_N))^{-1/2}` built from the value of `ΔQ`
at the center. It is deduced from the limit at the scale `(N ΔQ(p))^{-1/2}` by dilation with `κ_N =
(ΔQ(a_N) / ΔQ(p))^{1/2} → 1`, as in the paper. (Lines 720-742.) -/
theorem singular_free_rescaled {a : ℕ → ℂ} {θ : ℕ → ℝ} {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ}
    {p τ : ℂ} {fm fp : ℝ → ℝ} {y₀ T r : ℝ} (hset : FreeSetting Q σ D) (hp : p ∈ frontier D)
    (hc : 0 < fieldLap Q p) (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀)
    (hT : 0 < T) (hr : 0 < r)
    (ha : ∀ᶠ N in atTop, IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p
      (T * scale (fieldLap Q p) N) (a N)) (hθ : AsymptoticallyTangent θ τ) :
    LocalLimit id (fun N ↦ expWeight Q N) a (fun N ↦ scale (fieldLap Q (a N)) N) θ (Kfree T)
      univ := by
  have this := @AKMW.Processes.singular_free_rescaled
  rw [← FreeSetting.lib_eq, ← HasOneBranch.lib_eq, ← HasTwoBranches.lib_eq] at this
  exact this hset hp hc hB hT hr ha hθ

/-- Theorem 1.1 for hard confinement, at the scale `(N ΔQ(a_N))^{-1/2}` built from the value of `ΔQ`
at the center, deduced by dilation as in the free case. (Lines 720-742.) -/
theorem singular_hard_rescaled {a : ℕ → ℂ} {θ : ℕ → ℝ} {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ}
    {p τ : ℂ} {fm fp : ℝ → ℝ} {y₀ T r : ℝ} (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hT : 0 < T) (hr : 0 < r)
    (ha : ∀ᶠ N in atTop, IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p
      (T * scale (fieldLap Q p) N) (a N)) (hθ : AsymptoticallyTangent θ τ) :
    LocalLimit id (fun N ↦ D.indicator (expWeight Q N)) a (fun N ↦ scale (fieldLap Q (a N)) N) θ
      (Khard T) {z | |z.re| ≠ T} := by
  have this := @AKMW.Processes.singular_hard_rescaled
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq, ← HasOneBranch.lib_eq, ← HasTwoBranches.lib_eq]
    at this
  exact this hset hp hc hB hT hr ha hθ

end StripUniversality.Processes

namespace StripUniversality.Geometry

open Filter Topology Set Metric Complex
open scoped Nat

/-- At every conformal cusp the arcs come from a real analytic function `g` as in `cusp_param`. If
the cusp is a (3,2)-cusp, that is `g'''(0) ≠ 0`, the distance of the centers from the tip is of
order `N^{-1/3}`, for every depth `T s_N`. (Lines 254-255, 776-778.) -/
theorem conformal_cusp_distance {D : Set ℂ} {p τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (hD : IsClosed D) (hcusp : IsConformalCusp D p)
    (hB : HasOneBranch D p τ fm fp y₀) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ (∀ᶠ y in 𝓝[>] 0, fm y = g √y ∧ fp y = g (-√y)) ∧
      (iteratedDeriv 3 g 0 ≠ 0 → ∀ c > 0, ∀ T > 0, ∀ r > 0, ∀ a : ℕ → ℂ, (∀ᶠ N in atTop,
        IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (T * scale c N) (a N)) →
        ∃ L > 0, Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 3 : ℝ) * dist (a N) p) atTop (𝓝 L)) := by
  have this := @AKMW.Geometry.conformal_cusp_distance
  rw [← HasOneBranch.lib_eq, ← IsConformalCusp.lib_eq] at this
  exact this hD hcusp hB

/-- At a double point the arcs extend to analytic functions `F₁`, `F₂`. If their contact is of order
two, that is `(F₂ - F₁)''(0) ≠ 0`, the distance of the centers from the tip is of order `N^{-1/4}`,
for every depth `T s_N`. (Lines 776-777.) -/
theorem double_point_distance {D : Set ℂ} {p τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (hD : IsClosed D) (hd : IsDoublePoint D p)
    (hB : HasTwoBranches D p τ fm fp y₀) :
    ∃ F₁ F₂ : ℝ → ℝ, AnalyticAt ℝ F₁ 0 ∧ AnalyticAt ℝ F₂ 0 ∧
      (∀ᶠ y in 𝓝[>] 0, fm y = F₁ y ∧ fp y = F₂ y) ∧
      (iteratedDeriv 2 (fun y ↦ F₂ y - F₁ y) 0 ≠ 0 → ∀ c > 0, ∀ T > 0, ∀ r > 0, ∀ a : ℕ → ℂ,
        (∀ᶠ N in atTop,
          IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (T * scale c N) (a N)) →
        ∃ L > 0, Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ) * dist (a N) p) atTop (𝓝 L)) := by
  have this := @AKMW.Geometry.double_point_distance
  rw [← HasTwoBranches.lib_eq, ← IsDoublePoint.lib_eq] at this
  exact this hD hd hB

/-- At a (3,2)-cusp the gap is `~ A y^{3/2}` with `A = -g'''(0)/3 > 0`. The hypotheses on `g` are
the conclusions of `cusp_param`; `g'''(0) ≠ 0` is the definition of a (3,2)-cusp. (Lines 254-255,
776-778.) -/
theorem three_two_cusp_gap {fm fp g : ℝ → ℝ}
    (hg : AnalyticAt ℝ g 0) (hO : ∃ C, ∀ᶠ t in 𝓝 0, |g t| ≤ C * |t| ^ 3)
    (harc : ∀ᶠ y in 𝓝[>] 0, fm y = g √y ∧ fp y = g (-√y) ∧ g √y < g (-√y))
    (h3 : iteratedDeriv 3 g 0 ≠ 0) :
    0 < -iteratedDeriv 3 g 0 / 3 ∧
      Tendsto (fun y ↦ (fp y - fm y) / (-iteratedDeriv 3 g 0 / 3 * y ^ (3 / 2 : ℝ))) (𝓝[>] 0)
        (𝓝 1) := by
  exact AKMW.Geometry.three_two_cusp_gap hg hO harc h3

/-- At a (3,2)-cusp the distance of the centers from the tip is of order `N^{-1/3}`: `N^{1/3} |a_N -
p|` tends to a positive constant. Here `c = ΔQ(p)`, the depth is `T s_N`, and `g` is the function of
`cusp_param`, with `g'''(0) ≠ 0`. (Lines 776-778.) -/
theorem three_two_cusp_distance {D : Set ℂ} {p τ : ℂ} {fm fp g : ℝ → ℝ} {y₀ : ℝ}
    (hD : IsClosed D) {c : ℝ} (hc : 0 < c)
    (hB : HasOneBranch D p τ fm fp y₀) (hg : AnalyticAt ℝ g 0)
    (hO : ∃ C, ∀ᶠ t in 𝓝 0, |g t| ≤ C * |t| ^ 3)
    (harc : ∀ᶠ y in 𝓝[>] 0, fm y = g √y ∧ fp y = g (-√y) ∧ g √y < g (-√y))
    (h3 : iteratedDeriv 3 g 0 ≠ 0) {T : ℝ} (hT : 0 < T) {r : ℝ} (hr : 0 < r) {a : ℕ → ℂ}
    (ha : ∀ᶠ N in atTop,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (T * scale c N) (a N)) :
    0 < (2 * T / (-iteratedDeriv 3 g 0 / 3 * √c)) ^ (2 / 3 : ℝ) ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 3 : ℝ) * dist (a N) p) atTop
        (𝓝 ((2 * T / (-iteratedDeriv 3 g 0 / 3 * √c)) ^ (2 / 3 : ℝ))) := by
  have this := @AKMW.Geometry.three_two_cusp_distance
  rw [← HasOneBranch.lib_eq] at this
  exact this hD hc hB hg hO harc h3 hT hr ha

/-- For any quadratic gap `f_+(y) - f_-(y) ~ A y²`, at a cusp or a double point, the distance of the
centers from the tip is of order `N^{-1/4}`: `N^{1/4} |a_N - p|` tends to a positive constant.
(Lines 776-777.) -/
theorem quadratic_gap_distance {D : Set ℂ} {p τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (hD : IsClosed D) {c : ℝ} (hc : 0 < c)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) {A : ℝ} (hA : 0 < A)
    (hgap : Tendsto (fun y ↦ (fp y - fm y) / (A * y ^ 2)) (𝓝[>] 0) (𝓝 1)) {T : ℝ} (hT : 0 < T)
    {r : ℝ} (hr : 0 < r) {a : ℕ → ℂ} (ha : ∀ᶠ N in atTop,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (T * scale c N) (a N)) :
    0 < (2 * T / (A * √c)) ^ (1 / 2 : ℝ) ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ) * dist (a N) p) atTop
        (𝓝 ((2 * T / (A * √c)) ^ (1 / 2 : ℝ))) := by
  have this := @AKMW.Geometry.quadratic_gap_distance
  rw [← HasOneBranch.lib_eq, ← HasTwoBranches.lib_eq] at this
  exact this hD hc hB hA hgap hT hr ha

end StripUniversality.Geometry

namespace StripUniversality.Geometry

open scoped ENNReal symmDiff

/-- `D` has density zero at `p`: `area (D ∩ B_r(p)) / r² → 0` as `r ↓ 0`. The area of `B_r(p)` is
`r²`, since `dA = dx dy / π`. (Line 105.) -/
theorem density_zero {D : Set ℂ} {p : ℂ} {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) :
    Tendsto (fun r : ℝ ↦ area (D ∩ ball p r) / ENNReal.ofReal (r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  have this := @AKMW.Geometry.density_zero
  rw [← HasOneBranch.lib_eq, ← HasTwoBranches.lib_eq] at this
  exact this hB

end StripUniversality.Geometry

namespace StripUniversality.Geometry

open Filter Topology Set Metric Complex

/-- For small `δ` and every closest point `a` at depth `δ`: every nearest boundary point `b` lies on
one of the two graphs, at positive height `t` with `|t - y| ≤ δ`; `(a - b)/δ` is the unit normal of
that graph pointing into the branch, and it differs from the horizontal direction `±τ` by at most
`ε`. For a given droplet and branch, the bound on `δ` depends only on `ε`, not on `a` or `b`. (Lines
613-618.) -/
theorem nearest_normal {D : Set ℂ} {fm fp : ℝ → ℝ} {y₀ ε r : ℝ} {p τ : ℂ} (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x y : ℝ,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p δ (p + τ * (x + y * I)) →
      ∀ b ∈ frontier D, dist (p + τ * (x + y * I)) b = δ → ∃ t, 0 < t ∧ t < y₀ ∧ |t - y| ≤ δ ∧
        ((b = p + τ * (fm t + t * I) ∧
            (p + τ * (x + y * I) - b) / δ = τ * unitNormal (deriv fm t) ∧
            ‖(p + τ * (x + y * I) - b) / δ - τ‖ ≤ ε) ∨
          (b = p + τ * (fp t + t * I) ∧
            (p + τ * (x + y * I) - b) / δ = -(τ * unitNormal (deriv fp t)) ∧
            ‖(p + τ * (x + y * I) - b) / δ + τ‖ ≤ ε)) := by
  have this := @AKMW.Geometry.nearest_normal
  rw [← HasOneBranch.lib_eq, ← HasTwoBranches.lib_eq] at this
  exact this hD hB hr hε

/-- For small `δ` and every closest point `a = (x, y)` at depth `δ`: each graph has a nearest
boundary point `(f_±(y_±), y_±)`, with `|y_± - y| ≤ δ`, and `f_±(y) - x = ± δ / √(1 + f_±'(y_±)²)`
up to `δ sup_{|t - y| ≤ δ} |f_±'(t)|`, which is at most `ε δ`. (Lines 640-648.) -/
theorem sides_normal_formula {D : Set ℂ} {fm fp : ℝ → ℝ} {y₀ ε r : ℝ} {p τ : ℂ} (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x y : ℝ,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p δ (p + τ * (x + y * I)) →
      Icc (y - δ) (y + δ) ⊆ Ioo 0 y₀ ∧
      ∀ f s, (f = fm ∧ s = -1 ∨ f = fp ∧ s = (1 : ℝ)) →
        (∀ t ∈ Icc (y - δ) (y + δ), |deriv f t| ≤ ε) ∧
        ∃ t ∈ Icc (y - δ) (y + δ), p + τ * (f t + t * I) ∈ frontier D ∧
          dist (p + τ * (x + y * I)) (p + τ * (f t + t * I)) = δ ∧
          |f y - x - s * (δ / √(1 + deriv f t ^ 2))| ≤
            δ * sSup ((fun t ↦ |deriv f t|) '' Icc (y - δ) (y + δ)) := by
  have this := @AKMW.Geometry.sides_normal_formula
  rw [← HasOneBranch.lib_eq, ← HasTwoBranches.lib_eq] at this
  exact this hD hB hr hε

end StripUniversality.Geometry

namespace StripUniversality.Geometry

open Filter Topology Set Metric Complex
open scoped ComplexConjugate

/-- Formula (2.21) with its error term. For `|v| ≤ R` the rescaled arcs differ from the walls `±T`
by at most `e_N + R sup_{|t - y_N| ≤ R s_N} |f_±'(t)|`, where the sequence `e_N → 0` does not depend
on `R` and `v`, and the supremum tends to `0`. Here `δ = T s_N`. (Lines 680-685.) -/
theorem uniformsides_bound {D : Set ℂ} {p τ : ℂ} {fm fp : ℝ → ℝ} {y₀ r T : ℝ} (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hT : 0 < T)
    (hr : 0 < r) {s : ℕ → ℝ} (hs : ∀ᶠ N in atTop, 0 < s N) (hs0 : Tendsto s atTop (𝓝 0))
    {x y : ℕ → ℝ} (ha : ∀ᶠ N in atTop, IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p
      (T * s N) (p + τ * (x N + y N * I))) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ R > 0,
      ∀ f T', (f = fm ∧ T' = -T ∨ f = fp ∧ T' = T) →
        (∀ᶠ N in atTop, ∀ v, |v| ≤ R → |(f (y N + s N * v) - x N) / s N - T'| ≤
          e N + R * sSup ((fun t ↦ |deriv f t|) '' Icc (y N - R * s N) (y N + R * s N))) ∧
        Tendsto (fun N ↦ sSup ((fun t ↦ |deriv f t|) '' Icc (y N - R * s N) (y N + R * s N)))
          atTop (𝓝 0) := by
  have this := @AKMW.Geometry.uniformsides_bound
  rw [← HasOneBranch.lib_eq, ← HasTwoBranches.lib_eq] at this
  exact this hD hB hT hr hs hs0 ha

/-- At a conformal cusp the two arcs are `x = g(±√y)` for small `y > 0`, with `g` real analytic,
`g(t) = O(t³)`, and the odd part of `g` is not identically zero near `0`. The arcs are strictly
separated. (Lines 657-661.) -/
theorem cusp_param {D : Set ℂ} {p τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (hD : IsClosed D) (hc : IsConformalCusp D p) (hB : HasOneBranch D p τ fm fp y₀) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ (∃ C, ∀ᶠ t in 𝓝 0, |g t| ≤ C * |t| ^ 3) ∧
      (∀ᶠ y in 𝓝[>] 0, fm y = g √y ∧ fp y = g (-√y) ∧ g √y < g (-√y)) ∧
      ¬ ∀ᶠ t in 𝓝 0, g t - g (-t) = 0 := by
  have this := @AKMW.Geometry.cusp_param
  rw [← HasOneBranch.lib_eq, ← IsConformalCusp.lib_eq] at this
  exact this hD hc hB

/-- Near a conformal cusp, in a suitable frame, `D` is the tip and the region `g(√y) ≤ x ≤ g(-√y)`,
`y > 0`, with `g` real analytic and `g(t) = O(t³)`. (Lines 657-663.) -/
theorem cusp_set_param {D : Set ℂ} {p : ℂ} (hD : IsClosed D) (hc : IsConformalCusp D p) :
    ∃ τ : ℂ, ‖τ‖ = 1 ∧ ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ (∃ C, ∀ᶠ t in 𝓝 0, |g t| ≤ C * |t| ^ 3) ∧
      (∀ᶠ y in 𝓝[>] 0, g √y < g (-√y)) ∧ (¬ ∀ᶠ t in 𝓝 0, g t - g (-t) = 0) ∧
      ∃ ρ > 0, ∀ w : ℂ, ‖w‖ < ρ → (p + τ * w ∈ D ↔
        w = 0 ∨ (0 < w.im ∧ g √w.im ≤ w.re ∧ w.re ≤ g (-√w.im))) := by
  have this := @AKMW.Geometry.cusp_set_param
  rw [← IsConformalCusp.lib_eq] at this
  exact this hD hc

end StripUniversality.Geometry

namespace StripUniversality.Geometry

open Filter Topology Set Metric Complex

/-- If the angles `θ_n` place the tip on the positive imaginary axis, `e^{iθ_n} i = (p - a_n)/|p -
a_n|`, then `e^{iθ_n} → -τ`: the axes differ from the frame `τ` by a rotation by `π + o(1)`. In
particular they are asymptotically tangent. (Lines 702-704.) -/
theorem rotation_tendsto {D : Set ℂ} {p τ : ℂ} {fm fp : ℝ → ℝ} {y₀ r : ℝ} (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀)
    (hr : 0 < r) {δ : ℕ → ℝ} (hδ : ∀ᶠ n in atTop, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    {a : ℕ → ℂ} (ha : ∀ᶠ n in atTop,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (δ n) (a n)) {θ : ℕ → ℝ}
    (hθ : ∀ᶠ n in atTop, exp (θ n * I) * I = (p - a n) / dist p (a n)) :
    Tendsto (fun n ↦ exp (θ n * I)) atTop (𝓝 (-τ)) ∧ AsymptoticallyTangent θ τ := by
  have this := @AKMW.Geometry.rotation_tendsto
  rw [← HasOneBranch.lib_eq, ← HasTwoBranches.lib_eq] at this
  exact this hD hB hr hδ hδ0 ha hθ

/-- If `x_δ + i y_δ` is a closest point to the tip at depth `δ`, in the frame `τ`, then `|f_±(t) -
x_δ| ≤ (1 + o(1)) δ` for `|t - y_δ| ≤ 2 δ`. (Lines 706-708.) -/
theorem sides_range {D : Set ℂ} {p τ : ℂ} {fm fp : ℝ → ℝ} {y₀ r : ℝ} (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hr : 0 < r)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x y : ℝ,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p δ (p + τ * (x + y * I)) →
        ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)), ∀ t, |t - y| ≤ 2 * δ → |f t - x| ≤ (1 + ε) * δ := by
  have this := @AKMW.Geometry.sides_range
  rw [← HasOneBranch.lib_eq, ← HasTwoBranches.lib_eq] at this
  exact this hD hB hr hε

end StripUniversality.Geometry

namespace StripUniversality.Limit

open scoped ENNReal symmDiff

/-- The lower bound that puts `p` into the support of `σ`. Let `D` be a local droplet whose rescaled
sets `D_N` converge locally in area to `S_I`. If `|S_I ∩ B_R| > 0`, then along particle numbers `n j
→ ∞`, for large `j`, `σ(B_{R s}(a)) ≥ (c/2) s² |D_N ∩ B_R| > 0`, with open discs as in the paper.
(Lines 437-440.) -/
theorem sigma_ball_ge_along {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ} {S : Set ℝ}
    (h : LocalDroplet Q σ D) (hp : p ∈ frontier D)
    (hc : 0 < fieldLap Q p) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ)
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S))
    {R : ℝ} (hR : 0 < area (strip S ∩ ball 0 R)) :
    ∀ᶠ j in atTop,
      ENNReal.ofReal (fieldLap Q p / 2 * scale (fieldLap Q p) (n j) ^ 2) *
          area (rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j) ∩ ball 0 R) ≤
        σ (ball (a j) (R * scale (fieldLap Q p) (n j))) ∧
      0 < ENNReal.ofReal (fieldLap Q p / 2 * scale (fieldLap Q p) (n j) ^ 2) *
          area (rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j) ∩ ball 0 R) := by
  have this := @AKMW.Limit.sigma_ball_ge_along
  rw [← LocalDroplet.lib_eq] at this
  exact this h hp hc hn ha θ harea hR

end StripUniversality.Limit

namespace StripUniversality.Limit

open MeasureTheory Filter Topology Set Metric Complex TopologicalSpace Module
open scoped ENNReal NNReal symmDiff ContDiff

/-- Poincaré's inequality in the form used for `v_N`: the mean oscillation of a Lipschitz function
on a disc is at most `8 ‖∇v‖_{L²}`, with the norm over the same disc and with respect to Lebesgue
measure. The constant does not depend on the disc. (Lines 1187-1189.) -/
theorem oscillation_le_local {v : ℂ → ℝ} {K : ℝ≥0} (hv : LipschitzWith K v) (x : ℂ) (r : ℝ) :
    ENNReal.ofReal (⨍ y in ball x r, |v y - ⨍ z in ball x r, v z|) ≤
      8 * eLpNorm (fderiv ℝ v) 2 (volume.restrict (ball x r)) := by
  exact AKMW.Limit.oscillation_le_local hv x r

/-- The bounds for the truncated logarithms `v_N`, in both settings, for all large `N` and all
polynomials of degree `< N` with `∫_D |P|² e^{-NQ} dA ≤ 1`: the mean oscillation on every disc is at
most `8 ‖∇v_N‖_{L²} ≤ C`, with the norm over the same disc and with respect to Lebesgue measure, and
`v_N + C' |w - z|²` is subharmonic for every `z` and every `C' ≥ C`. The constant `C` does not
depend on `N`, the center, the angle, the polynomial or the disc. (Lines 1187-1190, 1214.) -/
theorem exists_vN_steps {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (hp : p ∈ frontier D)
    {c : ℝ} (hc : 0 < c) :
    ∃ (E : Set ℂ) (C₀ C : ℝ), Eᶜ ∈ 𝓝 p ∧ 1 ≤ C₀ ∧ 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∀ (a : ℂ) (θ : ℝ) (P : Polynomial ℂ), P.degree < N →
        ∫⁻ Z in D, ‖P.eval Z‖ₑ ^ 2 * expWeight Q N Z ∂area ≤ 1 →
        let v := vN Q σ E C₀ N a (scale c N) θ P
        (∀ (x : ℂ) (r : ℝ),
          ENNReal.ofReal (⨍ y in ball x r, |v y - ⨍ z in ball x r, v z|) ≤
            8 * eLpNorm (fderiv ℝ v) 2 (volume.restrict (ball x r)) ∧
          8 * eLpNorm (fderiv ℝ v) 2 (volume.restrict (ball x r)) ≤ ENNReal.ofReal C) ∧
        ∀ C' ≥ C, ∀ z, IsSubharmonic fun w ↦ v w + C' * ‖w - z‖ ^ 2 := by
  have this := @AKMW.Limit.exists_vN_steps
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq, ← IsSubharmonic.lib_eq] at this
  exact this hset hp hc

end StripUniversality.Limit

namespace StripUniversality.Potential

open MeasureTheory Filter Topology Set Metric Complex TopologicalSpace
open scoped ENNReal NNReal ContDiff Distributions
open TauCeti

/-- In the unrestricted setting `Q̂` is harmonic in `Dᶜ`. (Line 942.) -/
theorem droplet_harmonic_off {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} (h : FreeSetting Q σ D) :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ (hatQ Q σ z).toReal) Dᶜ := by
  have this := @AKMW.Potential.droplet_harmonic_off
  rw [← FreeSetting.lib_eq] at this
  exact this h

/-- The three relations of (3.5), in the unrestricted problem. For every center `z₀` and radius `r`,
`2 log 2 σ(B_r(z₀)) ≤ 2 ∫_{|w - z₀| < 2r} log (2r / |w - z₀|) dσ(w)`. The right side is the average
of `Q̂` over the circle of radius `2r` minus `Q̂(z₀)`. For `z₀ ∈ D` near `∂D` and small `r` it is at
most `C r²`, uniformly in `z₀`. (Lines 919-932.) -/
theorem jensen_display {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} (h : FreeSetting Q σ D) :
    (∀ (z₀ : ℂ) (r : ℝ), 0 < r →
      2 * Real.log 2 * σ.real (ball z₀ r) ≤
          2 * ∫ w in ball z₀ (2 * r), Real.log (2 * r / ‖w - z₀‖) ∂σ ∧
        2 * ∫ w in ball z₀ (2 * r), Real.log (2 * r / ‖w - z₀‖) ∂σ =
          1 / (2 * Real.pi) * (∫ θ in (0 : ℝ)..2 * Real.pi,
            (hatQ Q σ (z₀ + 2 * r * cexp (θ * I))).toReal) - (hatQ Q σ z₀).toReal) ∧
    ∃ V, IsOpen V ∧ frontier D ⊆ V ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, ∀ z₀ ∈ D ∩ V,
      ∀ r : ℝ, 0 < r → r < r₀ →
        1 / (2 * Real.pi) * (∫ θ in (0 : ℝ)..2 * Real.pi,
          (hatQ Q σ (z₀ + 2 * r * cexp (θ * I))).toReal) - (hatQ Q σ z₀).toReal ≤ C * r ^ 2 := by
  have this := @AKMW.Potential.jensen_display
  rw [← FreeSetting.lib_eq] at this
  exact this h

/-- In the unrestricted problem, near `∂D` the weak second derivative of `Q̂` exists, and `D² Q̂ =
D² Q` almost everywhere on `D`; the first derivatives agree there as well. (Lines 937-941.) -/
theorem weak_hessian_eq {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} (h : FreeSetting Q σ D) :
    ∃ W : Opens ℂ, frontier D ⊆ W ∧ IsC2On Q W ∧
      ContDiffOn ℝ 1 (fun z ↦ (hatQ Q σ z).toReal) W ∧
      ∃ H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ,
        HasWeakFDerivOn volume W (fderiv ℝ fun z ↦ (hatQ Q σ z).toReal) H ∧
        ∀ᵐ z ∂area.restrict (D ∩ W),
          fderiv ℝ (fun w ↦ (hatQ Q σ w).toReal) z = fderiv ℝ (fun w ↦ (Q w).toReal) z ∧
            H z = fderiv ℝ (fderiv ℝ fun w ↦ (Q w).toReal) z := by
  have this := @AKMW.Potential.weak_hessian_eq
  rw [← FreeSetting.lib_eq] at this
  exact this h

end StripUniversality.Potential

namespace StripUniversality.Potential

open scoped ENNReal

/-- Let `E = ℂ` in the unrestricted problem and `E = D` for a local droplet, and let `ν` be a
compactly supported probability measure on `E` with finite energy. (The cross term is then finite
too: this is the second conclusion.) The energy of `(1 - t) σ + t ν` is finite for `0 ≤ t ≤ 1`, its
derivative at `t = 0+` is `∫_E (Q(z) - 2 ∫_E log |z - w| dσ(w)) d(ν - σ)(z)`, which equals `∫_E (Q -
Q̂) dν`, and it is nonnegative. (Lines 873-878.) -/
theorem energy_derivative {Q : ℂ → EReal} {σ ν : Measure ℂ} {D : Set ℂ} {E : Set ℂ}
    (hset : (FreeSetting Q σ D ∧ E = univ) ∨ (LocalDroplet Q σ D ∧ E = D))
    (hp : IsProbabilityMeasure ν) (hc : IsCompact ν.support) (hE : ν Eᶜ = 0)
    (hf : energy Q ν ≠ ⊤) :
    (∀ t ∈ Icc (0 : ℝ) 1, energy Q (segment σ ν t) ≠ ⊤ ∧ energy Q (segment σ ν t) ≠ ⊥) ∧
    Integrable (fun x : ℂ × ℂ ↦ Real.log ‖x.1 - x.2‖) (σ.prod ν) ∧
    (∀ᵐ z ∂ν, Q z = ((Q z).toReal : EReal)) ∧
    IntegrableOn (fun z ↦ (Q z).toReal - 2 * ∫ w in E, Real.log ‖z - w‖ ∂σ) E ν ∧
    IntegrableOn (fun z ↦ (Q z).toReal - 2 * ∫ w in E, Real.log ‖z - w‖ ∂σ) E σ ∧
    HasDerivWithinAt (fun t ↦ (energy Q (segment σ ν t)).toReal)
      (∫ z in E, ((Q z).toReal - 2 * ∫ w in E, Real.log ‖z - w‖ ∂σ) ∂ν -
        ∫ z in E, ((Q z).toReal - 2 * ∫ w in E, Real.log ‖z - w‖ ∂σ) ∂σ) (Ici 0) 0 ∧
    ∫ z in E, ((Q z).toReal - 2 * ∫ w in E, Real.log ‖z - w‖ ∂σ) ∂ν -
        ∫ z in E, ((Q z).toReal - 2 * ∫ w in E, Real.log ‖z - w‖ ∂σ) ∂σ =
      ∫ z in E, ((Q z).toReal - (hatQ Q σ z).toReal) ∂ν ∧
    0 ≤ ∫ z in E, ((Q z).toReal - (hatQ Q σ z).toReal) ∂ν := by
  have this := @AKMW.Potential.energy_derivative
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq] at this
  exact this hset hp hc hE hf

end StripUniversality.Potential

namespace StripUniversality.Potential

open scoped ENNReal NNReal

/-- In the unrestricted problem `Q̂ - Q` is upper semicontinuous. (Lines 888-889.) -/
theorem upperSemicontinuous_hatQ_sub {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ}
    (h : FreeSetting Q σ D) :
    UpperSemicontinuous fun z ↦ hatQ Q σ z - Q z := by
  have this := @AKMW.Potential.upperSemicontinuous_hatQ_sub
  rw [← FreeSetting.lib_eq] at this
  exact this h

/-- In the unrestricted problem `Q̂ - Q` vanishes on a dense subset of the droplet `D`. (Lines
888-889.) -/
theorem dense_hatQ_eq {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} (h : FreeSetting Q σ D) :
    ∃ S ⊆ D, D ⊆ closure S ∧ ∀ z ∈ S, hatQ Q σ z - Q z = 0 := by
  have this := @AKMW.Potential.dense_hatQ_eq
  rw [← FreeSetting.lib_eq] at this
  exact this h

/-- In the unrestricted problem there is `ε > 0`, not depending on `λ`, such that for every finite
`λ`, `Q^(λ)(Z) ≥ (1 + ε λ) log |Z|² - O(1)` as `|Z| → ∞`; the constant depends on `λ`. (Lines
896-898.) -/
theorem interp_lower_bound {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} (h : FreeSetting Q σ D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ lam : ℝ≥0∞, lam ≠ ⊤ → ∃ C : ℝ, ∀ᶠ z in cocompact ℂ,
      (((1 + ε * lam.toReal) * Real.log (‖z‖ ^ 2) - C : ℝ) : EReal) ≤ interp Q σ lam z := by
  have this := @AKMW.Potential.interp_lower_bound
  rw [← FreeSetting.lib_eq] at this
  exact this h

end StripUniversality.Potential

namespace StripUniversality.Growth

open scoped ENNReal

/-- `σ` and `1_D dA` are mutually absolutely continuous near a boundary point `p` with `ΔQ(p) > 0`.
(Lines 945-947.) -/
theorem mutually_absolutelyContinuous {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) :
    ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧ σ.restrict U ≪ (area.restrict D).restrict U ∧
      (area.restrict D).restrict U ≪ σ.restrict U := by
  have this := @AKMW.Growth.mutually_absolutelyContinuous
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq] at this
  exact this hset hp hc

end StripUniversality.Growth

namespace StripUniversality.Growth

open MeasureTheory Filter Topology Set Metric

/-- `d_I²` is `C¹`. (Line 1043.) -/
theorem contDiff_dI_sq {S : Set ℝ} (hc : IsClosed S) (ho : S.OrdConnected) (hne : S.Nonempty) :
    ContDiff ℝ 1 fun x ↦ dI S x ^ 2 := by
  exact AKMW.Growth.contDiff_dI_sq hc ho hne

/-- `d_I²` is `C¹`, with second derivative `2 · 1_{ℝ \ I}` almost everywhere. (Lines 1043-1044.) -/
theorem dI_sq_second_derivative {S : Set ℝ} (hS : IsStripInterval S) :
    ContDiff ℝ 1 (fun x ↦ dI S x ^ 2) ∧
      ∀ᵐ x : ℝ, HasDerivAt (deriv fun y ↦ dI S y ^ 2) (Sᶜ.indicator (fun _ ↦ 2) x) x := by
  have this := @AKMW.Growth.dI_sq_second_derivative
  rw [← IsStripInterval.lib_eq] at this
  exact this hS

end StripUniversality.Growth

namespace StripUniversality.Growth

open scoped ENNReal NNReal symmDiff ContDiff

/-- The bound of a weighted polynomial at a point `Z` by its mass on a disc around `Z`: the three
inequalities of the display, on one disc, with the constant `e^{B/c}`, where `B` bounds the second
derivative of `Q` on the disc. (Lines 1129-1134.) -/
theorem collar_chain {Q : ℂ → EReal} {D U : Set ℂ} {B c s : ℝ} {N : ℕ} {Z : ℂ} {P : Polynomial ℂ}
    (hC : IsC2On Q U) (hs : 0 < s) (hNs : N * s ^ 2 = c⁻¹)
    (hDb : ball Z s ⊆ D) (hUb : ball Z s ⊆ U)
    (hB : ∀ w ∈ ball Z s, ‖fderiv ℝ (fderiv ℝ fun z ↦ (Q z).toReal) w‖ ≤ B)
    (hP : ∫⁻ W in D, ‖P.eval W‖ₑ ^ 2 * expWeight Q N W ∂area ≤ 1) :
    s ^ 2 * ‖P.eval Z‖ ^ 2 * Real.exp (-(N * (Q Z).toReal)) ≤
        ∫ W in ball Z s, ‖P.eval W‖ ^ 2 *
          Real.exp (-(N * ((Q Z).toReal + 2 * (dz (fieldC Q) Z * (W - Z)).re))) ∂area ∧
      ∫ W in ball Z s, ‖P.eval W‖ ^ 2 *
          Real.exp (-(N * ((Q Z).toReal + 2 * (dz (fieldC Q) Z * (W - Z)).re))) ∂area ≤
        Real.exp (B / c) *
          ∫ W in ball Z s, ‖P.eval W‖ ^ 2 * Real.exp (-(N * (Q W).toReal)) ∂area ∧
      Real.exp (B / c) *
          ∫ W in ball Z s, ‖P.eval W‖ ^ 2 * Real.exp (-(N * (Q W).toReal)) ∂area ≤
        Real.exp (B / c) := by
  exact AKMW.Growth.collar_chain hC hs hNs hDb hUb hB hP

/-- The same bound as printed, in the unrestricted problem. For small `d` there is one constant `C`,
independent of `N`, of the polynomial and of `Z`, for all large `N` and all `Z ∈ D` with `d ≤
dist(Z, ∂D) ≤ 2d`. (Lines 1123-1134.) -/
theorem collar_chain_free {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {c : ℝ} {p : ℂ}
    (h : FreeSetting Q σ D) (hp : p ∈ frontier D) (hc : 0 < c) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d : ℝ, 0 < d → d < d₀ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ P : Polynomial ℂ, ∫⁻ W in D, ‖P.eval W‖ₑ ^ 2 * expWeight Q N W ∂area ≤ 1 →
      ∀ Z ∈ D, d ≤ infDist Z (frontier D) → infDist Z (frontier D) ≤ 2 * d →
        scale c N ^ 2 * ‖P.eval Z‖ ^ 2 * Real.exp (-(N * (Q Z).toReal)) ≤
            ∫ W in ball Z (scale c N), ‖P.eval W‖ ^ 2 *
              Real.exp (-(N * ((Q Z).toReal + 2 * (dz (fieldC Q) Z * (W - Z)).re))) ∂area ∧
          ∫ W in ball Z (scale c N), ‖P.eval W‖ ^ 2 *
              Real.exp (-(N * ((Q Z).toReal + 2 * (dz (fieldC Q) Z * (W - Z)).re))) ∂area ≤
            C * ∫ W in ball Z (scale c N),
              ‖P.eval W‖ ^ 2 * Real.exp (-(N * (Q W).toReal)) ∂area ∧
          C * ∫ W in ball Z (scale c N),
              ‖P.eval W‖ ^ 2 * Real.exp (-(N * (Q W).toReal)) ∂area ≤ C := by
  have this := @AKMW.Growth.collar_chain_free
  rw [← FreeSetting.lib_eq] at this
  exact this h hp hc

/-- Bounds for the averages of the truncated logarithms `v_N`, along particle numbers `n j → ∞`, in
both settings. Let the rescaled droplets converge locally in area to `S_I`, and let `B = B_δ(z₀)`
have its closure in `S_I`. With constants `C` independent of the discs and `C_B` depending on `B`,
and `E_N = B ∩ D_N`: `|E_N| → |B| > 0`; `∫_{E_N} v_N dA ≤ C`; `|E_N| (v_N)_B ≤ ∫_{E_N} v_N dA + ∫_B
|v_N - (v_N)_B| dA ≤ C_B`; `(v_N)_B ≤ C_B`; and `|(v_N)_{B'} - (v_N)_{B''}| ≤ (4 / |B''|) ∫_{B''}
|v_N - (v_N)_{B''}| dA ≤ C` for all discs `B' ⊆ B''` with `|B''| ≤ 4 |B'|`. (Lines 1191-1204.) -/
theorem average_steps_along {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}
    (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) {S : Set ℝ}
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S)) :
    ∃ (E : Set ℂ) (C₀ C : ℝ), Eᶜ ∈ 𝓝 p ∧ 1 ≤ C₀ ∧ 0 < C ∧
      (∀ᶠ j : ℕ in atTop, ∀ P : Polynomial ℂ, P.degree < n j →
        ∫⁻ Z in D, ‖P.eval Z‖ₑ ^ 2 * expWeight Q (n j) Z ∂area ≤ 1 →
        let v := vN Q σ E C₀ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) P
        ∀ (x y : ℂ) (r t : ℝ), ball x r ⊆ ball y t →
          area.real (ball y t) ≤ 4 * area.real (ball x r) →
          |(⨍ z in ball x r, v z ∂area) - ⨍ z in ball y t, v z ∂area| ≤
              4 / area.real (ball y t) *
                ∫ z in ball y t, |v z - ⨍ w in ball y t, v w ∂area| ∂area ∧
            4 / area.real (ball y t) *
                ∫ z in ball y t, |v z - ⨍ w in ball y t, v w ∂area| ∂area ≤ C) ∧
      ∀ (z₀ : ℂ) (δ : ℝ), 0 < δ → closedBall z₀ δ ⊆ strip S →
        let EN := fun j ↦ ball z₀ δ ∩ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)
        0 < area.real (ball z₀ δ) ∧
        Tendsto (fun j ↦ area.real (EN j)) atTop (𝓝 (area.real (ball z₀ δ))) ∧
        ∃ CB : ℝ, 0 < CB ∧ ∀ᶠ j : ℕ in atTop, ∀ P : Polynomial ℂ, P.degree < n j →
          ∫⁻ Z in D, ‖P.eval Z‖ₑ ^ 2 * expWeight Q (n j) Z ∂area ≤ 1 →
          let v := vN Q σ E C₀ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) P
          ∫ z in EN j, v z ∂area ≤ C ∧
          area.real (EN j) * ⨍ z in ball z₀ δ, v z ∂area ≤
            (∫ z in EN j, v z ∂area) +
              ∫ z in ball z₀ δ, |v z - ⨍ w in ball z₀ δ, v w ∂area| ∂area ∧
          (∫ z in EN j, v z ∂area) +
              ∫ z in ball z₀ δ, |v z - ⨍ w in ball z₀ δ, v w ∂area| ∂area ≤ CB ∧
          ⨍ z in ball z₀ δ, v z ∂area ≤ CB := by
  have this := @AKMW.Growth.average_steps_along
  rw [← FreeSetting.lib_eq, ← LocalDroplet.lib_eq] at this
  exact this hset hp hc hn ha θ harea

end StripUniversality.Growth

namespace StripUniversality.Growth

open scoped ENNReal

/-- The formula `v_N + (N/2) Q̂ ∘ ζ_N = max{(N/2) Q̂ ∘ ζ_N, log (C₀⁻¹ s_N |P ∘ ζ_N|)}`, at the
points where `v_N` is defined by (3.22), with `log 0 = -∞`. (Lines 1160-1163.) -/
theorem vN_add_eq_max {Q : ℂ → EReal} {σ : Measure ℂ} {E : Set ℂ} {C₀ s θ : ℝ} {N : ℕ} {a z : ℂ}
    {P : Polynomial ℂ} (hC₀ : 0 < C₀) (hs : 0 < s) (hz : chart a s θ z ∉ E) :
    ((vN Q σ E C₀ N a s θ P z + N / 2 * (hatQ Q σ (chart a s θ z)).toReal : ℝ) : EReal) =
      max ((N / 2 * (hatQ Q σ (chart a s θ z)).toReal : ℝ) : EReal)
        (ENNReal.log (ENNReal.ofReal (C₀⁻¹ * s * ‖P.eval (chart a s θ z)‖))) := by
  exact AKMW.Growth.vN_add_eq_max hC₀ hs hz

/-- For a local droplet the function `v_N + (N/2) Q̂ ∘ ζ_N` is subharmonic on `ℂ`. (Lines
1158-1165.) -/
theorem vN_add_subharmonic_local {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {c C₀ : ℝ} {N : ℕ}
    (h : LocalDroplet Q σ D) (hc : 0 < c) (hN : 0 < N)
    (hC₀ : 0 < C₀) (a : ℂ) (θ : ℝ) (P : Polynomial ℂ) :
    IsSubharmonic fun z ↦ vN Q σ ∅ C₀ N a (scale c N) θ P z +
      N / 2 * (hatQ Q σ (chart a (scale c N) θ z)).toReal := by
  have this := @AKMW.Growth.vN_add_subharmonic_local
  rw [← LocalDroplet.lib_eq, ← IsSubharmonic.lib_eq] at this
  exact this h hc hN hC₀ a θ P

/-- In the unrestricted problem, for small `d`, the function `v_N + (N/2) Q̂ ∘ ζ_N` is subharmonic
off the preimage of the part of the droplet at distance at least `3d/2` from `∂D`, where `v_N` is
set to zero: it is continuous there, and at most its average over every disc whose closure avoids
this set. (Lines 1158-1165.) -/
theorem vN_add_subharmonic_free {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {c : ℝ} {p : ℂ}
    (h : FreeSetting Q σ D) (hp : p ∈ frontier D) (hc : 0 < c) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d : ℝ, 0 < d → d < d₀ → ∀ (N : ℕ), 0 < N → ∀ C₀ : ℝ, 0 < C₀ →
      ∀ (a : ℂ) (θ : ℝ) (P : Polynomial ℂ),
        ContinuousOn (fun z ↦ vN Q σ (deep D d) C₀ N a (scale c N) θ P z +
            N / 2 * (hatQ Q σ (chart a (scale c N) θ z)).toReal)
          (rescaledSet (deep D d) a (scale c N) θ)ᶜ ∧
        ∀ (z : ℂ) (r : ℝ), 0 < r → closedBall z r ⊆ (rescaledSet (deep D d) a (scale c N) θ)ᶜ →
          vN Q σ (deep D d) C₀ N a (scale c N) θ P z +
              N / 2 * (hatQ Q σ (chart a (scale c N) θ z)).toReal ≤
            ⨍ w in ball z r, (vN Q σ (deep D d) C₀ N a (scale c N) θ P w +
              N / 2 * (hatQ Q σ (chart a (scale c N) θ w)).toReal) ∂area := by
  have this := @AKMW.Growth.vN_add_subharmonic_free
  rw [← FreeSetting.lib_eq] at this
  exact this h hp hc

end StripUniversality.Growth

end
