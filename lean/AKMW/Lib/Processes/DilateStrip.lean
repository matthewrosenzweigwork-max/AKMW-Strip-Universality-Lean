module

public import AKMW.Lib.Processes.DilateLocalLimit
public import AKMW.Lib.Assembly.Singular

/-!
# The change of scale for the strip kernels (paper 720-742)

The `k`-point functions of the process with kernel `K_λ` are continuous on `ℂ^k` if `λ < ∞`, and on
`(ℂ ∖ ∂Σ)^k` if `λ = ∞` (724-727). So `localLimit_div` applies. The local limits with the scale
`(N ΔQ(a_N))^{-1/2}` follow from those with the scale `(N ΔQ(p))^{-1/2}` by the printed argument.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Processes

variable {S : Set ℝ} {lam : ℝ≥0∞} {n : ℕ → ℕ} {w : ℕ → ℂ → ℝ≥0∞} {a : ℕ → ℂ} {s θ κ : ℕ → ℝ}

/-- Continuity of the determinants of a weighted kernel where the weight is continuous. -/
theorem continuousOn_detK_weightedKernel {m : ℂ → ℝ} {L : ℂ → ℂ → ℂ} {U : Set ℂ}
    (hm : ∀ z, 0 ≤ m z) (hmU : ContinuousOn m U) (hL : Continuous fun x : ℂ × ℂ ↦ L x.1 x.2)
    (k : ℕ) : ContinuousOn (detK (weightedKernel m L) k) {z | ∀ i, z i ∈ U} := by
  have h1 : detK (weightedKernel m L) k = fun z ↦ (∏ i, m (z i)) * detK L k z :=
    funext (detK_weightedKernel hm L)
  rw [h1]
  refine ContinuousOn.mul (continuousOn_finsetProd _ fun i _ ↦ ?_)
    (continuous_detK hL k).continuousOn
  exact hmU.comp (continuous_apply i).continuousOn fun z hz ↦ hz i

/-- Source 720-742 for `λ < ∞`: change of the scale by `κ_N → 1`, with locally uniform convergence
on `ℂ^k`. -/
theorem localLimit_div_Kker (hS : IsStripInterval S) (hlam : lam ≠ ⊤)
    (hκ : Tendsto κ atTop (𝓝 1)) (h : LocalLimit n w a s θ (Kker S lam) univ) :
    LocalLimit n w a (fun j ↦ s j / κ j) θ (Kker S lam) univ :=
  localLimit_div isOpen_univ (fun k _ ↦ continuousOn_detK_weightedKernel (Fourier.mLim_nonneg S lam)
    (continuous_mLim_of_ne_top S hlam).continuousOn (Assembly.continuous_Lker hS lam) k) hκ h

/-- Source 720-742 for `λ = ∞`: change of the scale by `κ_N → 1`, with locally uniform convergence
on `(ℂ ∖ ∂Σ)^k`. -/
theorem localLimit_div_Kker_top (hS : IsStripInterval S) (hκ : Tendsto κ atTop (𝓝 1))
    (h : LocalLimit n w a s θ (Kker S ⊤) (frontier (strip S))ᶜ) :
    LocalLimit n w a (fun j ↦ s j / κ j) θ (Kker S ⊤) (frontier (strip S))ᶜ :=
  localLimit_div isClosed_frontier.isOpen_compl
    (fun k _ ↦ continuousOn_detK_weightedKernel (Fourier.mLim_nonneg S ⊤) (continuousOn_mLim_top S)
      (Assembly.continuous_Lker hS ⊤) k) hκ h

section Singular

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p τ : ℂ} {fm fp : ℝ → ℝ} {y₀ T r : ℝ}

/-- Source 720-742, free case, by the printed argument: the limit at the scale `(N ΔQ(p))^{-1/2}`
and `κ_N = (ΔQ(a_N) / ΔQ(p))^{1/2} → 1` give the limit at the scale `(N ΔQ(a_N))^{-1/2}`. -/
theorem singular_free_rescaled (hset : FreeSetting Q σ D) (hp : p ∈ frontier D)
    (hc : 0 < fieldLap Q p) (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀)
    (hT : 0 < T) (hr : 0 < r)
    (ha : ∀ᶠ N in atTop, IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p
      (T * scale (fieldLap Q p) N) (a N)) (hθ : AsymptoticallyTangent θ τ) :
    LocalLimit id (fun N ↦ expWeight Q N) a (fun N ↦ scale (fieldLap Q (a N)) N) θ (Kfree T)
      univ := by
  have hset' : FreeSetting Q σ D ∨ LocalDroplet Q σ D := Or.inl hset
  have hκ := Assembly.tendsto_kappa hset' hp hc
    (Assembly.tendsto_center (Assembly.isClosed_droplet hset') hB hT hr hc ha)
  have h := Assembly.singular_free hset hp hc hB hT hr ha hθ
  rw [← Fourier.Kker_strip_one hT] at h ⊢
  simp only [fun N ↦ Assembly.scale_eq_div (c' := fieldLap Q (a N)) hc N]
  exact localLimit_div_Kker (Assembly.isStripInterval_Icc hT) ENNReal.one_ne_top hκ h

/-- Source 720-742, hard case, by the printed argument. -/
theorem singular_hard_rescaled (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hT : 0 < T) (hr : 0 < r)
    (ha : ∀ᶠ N in atTop, IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p
      (T * scale (fieldLap Q p) N) (a N)) (hθ : AsymptoticallyTangent θ τ) :
    LocalLimit id (fun N ↦ D.indicator (expWeight Q N)) a (fun N ↦ scale (fieldLap Q (a N)) N) θ
      (Khard T) {z | |z.re| ≠ T} := by
  have hκ := Assembly.tendsto_kappa hset hp hc
    (Assembly.tendsto_center (Assembly.isClosed_droplet hset) hB hT hr hc ha)
  have h := Assembly.singular_hard hset hp hc hB hT hr ha hθ
  rw [← Fourier.Kker_strip_top hT, ← Assembly.compl_frontier_strip hT] at h ⊢
  simp only [fun N ↦ Assembly.scale_eq_div (c' := fieldLap Q (a N)) hc N]
  exact localLimit_div_Kker_top (Assembly.isStripInterval_Icc hT) hκ h

end Singular

end AKMW.Processes

end
