module

public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
public import TauCeti.Analysis.Complex.RealIdentity
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Normal families on `ℂ²` and polarization (paper 1591-1604)

A locally bounded sequence of entire functions on `ℂ²` that converges at the points `(z, z̄)` to an
entire function converges locally uniformly on `ℂ²`.
-/

open Filter Topology Set Metric Complex
open scoped ComplexConjugate

public section

namespace AKMW.Assembly

/-- Montel's theorem for entire functions on `ℂ²` that are eventually bounded on each compact set
(1594-1596). -/
theorem exists_subseq_tendsto_two {F : ℕ → ℂ × ℂ → ℂ} (hF : ∀ i, Differentiable ℂ (F i))
    (hb : ∀ K : Set (ℂ × ℂ), IsCompact K → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K, ‖F i x‖ ≤ C) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ f : ℂ × ℂ → ℂ, Differentiable ℂ f ∧
      TendstoLocallyUniformly (fun i ↦ F (k i)) f atTop := by
  have h1 : TauCeti.IsLocallyBoundedOn F univ := by
    rw [TauCeti.isLocallyBoundedOn_def]
    intro K _ hK
    obtain ⟨C, hC⟩ := hb K hK
    obtain ⟨m, hm⟩ := eventually_atTop.1 hC
    choose B hB using fun i ↦ hK.exists_bound_of_continuousOn (hF i).continuous.continuousOn
    refine ⟨|C| + ∑ i ∈ Finset.range m, |B i|, fun i z hz ↦ ?_⟩
    have h0 : 0 ≤ ∑ i ∈ Finset.range m, |B i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rcases lt_or_ge i m with h | h
    · have h2 := Finset.single_le_sum (f := fun i ↦ |B i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 h)
      have h3 := (hB i z hz).trans (le_abs_self _)
      linarith [abs_nonneg C]
    · linarith [hm i h z hz, le_abs_self C]
  obtain ⟨k, g, hk, hd, hg⟩ := TauCeti.montel isOpen_univ (fun i ↦ (hF i).differentiableOn) h1
  exact ⟨k, hk, g, differentiableOn_univ.1 hd, tendstoLocallyUniformlyOn_univ.1 hg⟩

/-- Polarization (1597-1604): an entire function on `ℂ²` is determined by its values at the points
`(z, z̄)`. -/
theorem eq_of_diag_eq {F G : ℂ × ℂ → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (h : ∀ z, F (z, conj z) = G (z, conj z)) : F = G := by
  -- in the coordinates `z = u + iv`, `w = u - iv` the points `(z, z̄)` are the real points
  have h1 (u : ℝ) (v : ℂ) : F (u + v * I, u - v * I) = G (u + v * I, u - v * I) := by
    have hd : Differentiable ℂ fun v : ℂ ↦ ((u : ℂ) + v * I, (u : ℂ) - v * I) := by fun_prop
    refine congrFun ((hF.comp hd).eq_of_ofReal_eq (hG.comp hd) fun t ↦ ?_) v
    have h2 := h (u + t * I)
    simpa [sub_eq_add_neg] using h2
  have h2 (u v : ℂ) : F (u + v * I, u - v * I) = G (u + v * I, u - v * I) := by
    have hd : Differentiable ℂ fun u : ℂ ↦ (u + v * I, u - v * I) := by fun_prop
    exact congrFun ((hF.comp hd).eq_of_ofReal_eq (hG.comp hd) fun t ↦ h1 t v) u
  funext ⟨z, w⟩
  have h3 := h2 ((z + w) / 2) ((z - w) / (2 * I))
  have h4 : (z - w) / (2 * I) * I = (z - w) / 2 := by field_simp
  rw [h4] at h3
  convert h3 using 3 <;> ring

/-- Convergence at the points `(z, z̄)` together with local bounds gives locally uniform convergence
on `ℂ²` (1591-1604). -/
theorem tendstoLocallyUniformly_of_diag {F : ℕ → ℂ × ℂ → ℂ} {G : ℂ × ℂ → ℂ}
    (hF : ∀ i, Differentiable ℂ (F i)) (hG : Differentiable ℂ G)
    (hb : ∀ K : Set (ℂ × ℂ), IsCompact K → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K, ‖F i x‖ ≤ C)
    (h : ∀ z, Tendsto (fun i ↦ F i (z, conj z)) atTop (𝓝 (G (z, conj z)))) :
    TendstoLocallyUniformly F G atTop := by
  let F' : ℕ → C(ℂ × ℂ, ℂ) := fun i ↦ ⟨F i, (hF i).continuous⟩
  let G' : C(ℂ × ℂ, ℂ) := ⟨G, hG.continuous⟩
  suffices h1 : Tendsto F' atTop (𝓝 G') from
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 h1
  refine tendsto_of_subseq_tendsto fun m hm ↦ ?_
  obtain ⟨k, hk, f, hf, hkf⟩ := exists_subseq_tendsto_two (F := fun i ↦ F (m i))
    (fun i ↦ hF _) fun K hK ↦ by
      obtain ⟨C, hC⟩ := hb K hK
      exact ⟨C, hm.eventually hC⟩
  have h2 : f = G := eq_of_diag_eq hf hG fun z ↦ tendsto_nhds_unique
    ((tendstoLocallyUniformlyOn_univ.2 hkf).tendsto_at (mem_univ (z, conj z)))
    ((h z).comp (hm.comp hk.tendsto_atTop))
  subst h2
  exact ⟨k, ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 hkf⟩

end AKMW.Assembly

end
