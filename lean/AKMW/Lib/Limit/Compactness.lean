module

public import AKMW.Lib.Limit.LimitPotential

/-!
# Subsequential limits of `Ψ_N` (1035-1042)

The assertions are stated as printed. The library proves the convergence of the whole sequence
directly (`Core.lean`), without extracting a subsequence, and they are deduced from it here.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal symmDiff

public section

namespace AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- (1035-1042), along particle numbers `n j → ∞`: every subsequence has a further subsequence
along which `Ψ_N` converges locally uniformly; and if `Ψ'` is a subsequential limit, then
`0 = 1_{D_N} (Ψ_N - V_N) → 1_{S_I} (Ψ' - |·|²)` in `L¹_loc`, the first equality being valid a.e. on
each compact set for large `N`, so that `1_{S_I} (Ψ' - |·|²) = 0`. -/
theorem subsequence_along (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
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
  intro Ψ V E
  obtain ⟨U, H⟩ := exists_seqData hset (densityNear_of_setting hset hp hc) hc hn ha θ hS harea
  have hΨ : TendstoLocallyUniformly Ψ (PsiLim S) atTop := H.PsiN_tendsto
  have hsub : ∀ m : ℕ → ℕ, Tendsto m atTop atTop →
      TendstoLocallyUniformly (fun i ↦ Ψ (m i)) (PsiLim S) atTop := fun m hm u hu x ↦ by
    obtain ⟨t, ht, h⟩ := hΨ u hu x
    exact ⟨t, ht, hm.eventually h⟩
  refine ⟨fun m hm ↦ ⟨id, strictMono_id, PsiLim S, hsub m hm.tendsto_atTop⟩,
    fun m hm Ψ' hΨ' ↦ ?_⟩
  have heq : Ψ' = PsiLim S := funext fun z ↦ tendsto_nhds_unique
    ((tendstoLocallyUniformlyOn_univ.2 hΨ').tendsto_at (mem_univ z))
    ((tendstoLocallyUniformlyOn_univ.2 (hsub m hm.tendsto_atTop)).tendsto_at (mem_univ z))
  have hzero : ∀ z, (strip S).indicator (fun z ↦ Ψ' z - ‖z‖ ^ 2) z = 0 := fun z ↦ by
    by_cases hz : z ∈ strip S
    · rw [indicator_of_mem hz, heq, PsiLim, dI_eq_zero (show z.re ∈ S from hz)]; ring
    · rw [indicator_of_notMem hz]
  refine ⟨fun K hK ↦ ?_, hzero⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have h1 : ∀ᶠ i in atTop, ∀ᵐ z ∂area.restrict K,
      (E (m i)).indicator (fun z ↦ Ψ (m i) z - V (m i) z) z = 0 := by
    filter_upwards [hm.tendsto_atTop.eventually (H.eventually_mem R)] with i hi
    filter_upwards [ae_restrict_of_ae (H.near.PsiN_eq_VN hi.1 (a (m i)) (θ (m i))),
      ae_restrict_mem hK.measurableSet] with z hz hzK
    by_cases hzE : z ∈ E (m i)
    · rw [indicator_of_mem hzE]
      exact sub_eq_zero.2 (hz ⟨hzE, hi.2 z (hR z hzK)⟩)
    · rw [indicator_of_notMem hzE]
  refine ⟨h1, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [h1] with i hi
  symm
  rw [lintegral_congr_ae (g := fun _ ↦ 0) (hi.mono fun z hz ↦ by simp only [hz, hzero z]; simp)]
  exact lintegral_zero

end AKMW.Limit

end
