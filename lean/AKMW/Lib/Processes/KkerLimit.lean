module

public import AKMW.Lib.Processes.LocalLimitLaw
public import AKMW.Lib.Processes.KkerUnique

/-!
# Local limits with the kernel `K_λ`

The process step of the main theorem for the kernels `K_λ` (paper 1606-1688), for a general sequence
`n j` of particle numbers, and the convergence of the Laplace functionals to those of any
determinantal process with kernel `K_λ` (paper 1684-1688).
-/

open MeasureTheory Filter Topology Set Polynomial
open scoped ENNReal

public section

namespace AKMW.Processes

open TauCeti

variable {S : Set ℝ} {lam : ℝ≥0∞}

theorem Kker_eq_weightedKernel (S : Set ℝ) (lam : ℝ≥0∞) :
    Kker S lam = weightedKernel (mLim S lam) (Lker S lam) := rfl

/-- For `λ < ∞` the weight `m_λ` is continuous. -/
theorem continuous_mLim_of_ne_top (S : Set ℝ) (h : lam ≠ ⊤) : Continuous (mLim S lam) := by
  have h1 : mLim S lam = fun z ↦
      Real.exp (-‖z‖ ^ 2 + 2 * (1 - lam.toReal) * dI S z.re ^ 2) :=
    funext (Fourier.mLim_of_ne_top S h)
  have h2 : Continuous fun z : ℂ ↦ dI S z.re :=
    (Fourier.continuous_dI S).comp Complex.continuous_re
  rw [h1]
  fun_prop

/-- The process step (1606-1688): convergence of the kernels `L^{(n j)}` and of the weights
`M_{n j}` gives the local limit with kernel `K_λ`, with locally uniform convergence of the `k`-point
functions for `λ < ∞`. -/
theorem localLimit_Kker (hS : IsStripInterval S) {n : ℕ → ℕ} {w : ℕ → ℂ → ℝ≥0∞} {a : ℕ → ℂ}
    {s θ : ℕ → ℝ} {Q : ℂ → EReal} {P : ∀ j, Fin (n j) → ℂ[X]}
    (hw : ∀ᶠ j in atTop, Measurable (w j)) (hfin : ∀ᶠ j in atTop, ∀ z, w j z ≠ ∞)
    (hs : ∀ᶠ j in atTop, 0 < s j) (hP : ∀ᶠ j in atTop, IsOrthonormalPoly (w j) (n j) (P j))
    (hL : TendstoLocallyUniformly
      (fun j (x : ℂ × ℂ) ↦ LN Q (n j) (a j) (s j) (θ j) (P j) x.1 x.2)
      (fun x ↦ Lker S lam x.1 x.2) atTop)
    (hMN : ∀ C : Set ℂ, IsCompact C → Tendsto (fun j ↦ ∫⁻ z in C,
      ‖(MN Q (w j) (n j) (a j) (s j) (θ j) z).toReal - mLim S lam z‖ₑ ∂area) atTop (𝓝 0))
    (hB : ∀ C : Set ℂ, IsCompact C → ∃ B : ℝ, ∀ᶠ j in atTop, ∀ᵐ z ∂area.restrict C,
      MN Q (w j) (n j) (a j) (s j) (θ j) z ≤ ENNReal.ofReal B)
    (hU : lam ≠ ⊤ → TendstoLocallyUniformly
      (fun j z ↦ (MN Q (w j) (n j) (a j) (s j) (θ j) z).toReal) (mLim S lam) atTop) :
    LocalLimit n w a s θ (Kker S lam) {_z | lam ≠ ⊤} := by
  rw [Kker_eq_weightedKernel]
  refine localLimit_of_kernels hw hfin hs hP hL
    (Fourier.measurable_mLim hS.closed.measurableSet lam) (Fourier.mLim_nonneg S lam) hMN hB ?_ ?_
  · by_cases h : lam = ⊤
    · intro u _ x hx
      exact absurd h hx
    · exact (hU h).tendstoLocallyUniformlyOn
  · intro x hx
    exact (continuous_mLim_of_ne_top S hx).continuousWithinAt

/-- Convergence of the Laplace functionals (1684-1688) to those of any determinantal process with
kernel `K_λ`, from the local limit. -/
theorem tendsto_laplace_of_localLimit (hS : IsStripInterval S) {n : ℕ → ℕ} {w : ℕ → ℂ → ℝ≥0∞}
    {a : ℕ → ℂ} {s θ : ℕ → ℝ} {U : Set ℂ} (hlim : LocalLimit n w a s θ (Kker S lam) U)
    {P : Measure (PointMeasure ℂ)} (hP : IsDeterminantal P id (Kker S lam) area)
    {h : ℂ → ℝ} (hh : Continuous h) (hhc : HasCompactSupport h) (hh0 : ∀ z, 0 ≤ h z) :
    Tendsto (fun j ↦ ∫ ξ : PointMeasure ℂ, Real.exp (-∫ z, h z ∂(ξ : Measure ℂ))
        ∂processLaw (w j) (n j) (a j) (s j) (θ j)) atTop
      (𝓝 (∫ ξ : PointMeasure ℂ, Real.exp (-∫ z, h z ∂(ξ : Measure ℂ)) ∂P)) := by
  obtain ⟨P', hP', hlaw, -, -⟩ := hlim
  rw [process_unique hS lam hP hP']
  exact tendsto_laplace_of_convergesInLaw hlaw hh hhc hh0

end AKMW.Processes

end
