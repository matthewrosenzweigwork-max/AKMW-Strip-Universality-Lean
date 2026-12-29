module

public import AKMW.Lib.Geometry.Depth

/-!
# The depth lemma (587-650)
-/

open Filter Topology Set Metric Complex

public section

namespace AKMW.Geometry

variable {D : Set ℂ} {p τ : ℂ} {fm fp : ℝ → ℝ} {y₀ r : ℝ}

/-- L1, `lem:depth` (587-597), with the exact equidistance shown in its proof (612-639). -/
theorem depth (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hr : 0 < r) :
    (∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∃ a, IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p δ a) ∧
    ∀ ε > 0, ∀ y₁ ∈ Ioo 0 y₀, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x y : ℝ,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p δ (p + τ * (x + y * I)) →
        δ ≤ ε * y ∧ |fp y - x - δ| ≤ ε * δ ∧ |fm y - x + δ| ≤ ε * δ ∧
        ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)),
          infDist (p + τ * (x + y * I)) (arcSet p τ f y₁) = δ := by
  obtain ⟨hτ, -, r₀, hr₀, h⟩ := exists_localBranch hD hB
  constructor
  · obtain ⟨δ₀, h0, h1⟩ := h.exists_isMin hr₀ hr
    filter_upwards [Ioc_mem_nhdsGT h0] with δ hδ
    obtain ⟨w, hw⟩ := h1 δ hδ
    exact ⟨_, (isClosestAtDepth_frame hτ w).2 hw⟩
  · intro ε hε y₁ hy₁
    have hm : 0 < min (ε / 2) (1 / 8) := by positivity
    obtain ⟨δ₀, h0, h1⟩ := isMin_sides h hr₀ hr hm (min_le_right _ _) hy₁.1
    have hle := min_le_left (ε / 2) (1 / 8 : ℝ)
    filter_upwards [Ioc_mem_nhdsGT h0] with δ hδ x y hxy
    obtain ⟨hg, h2, h3, h4, h5⟩ := h1 δ hδ _ ((isClosestAtDepth_frame hτ _).1 hxy)
    have hy := hg.im_pos
    have hre : (x + y * I : ℂ).re = x := by simp
    have him : (x + y * I : ℂ).im = y := by simp
    rw [him] at hy h2
    rw [hre, him] at h3 h4
    have hδ0 := hδ.1
    refine ⟨h2.trans (by gcongr; linarith), h3.trans (by gcongr; linarith),
      h4.trans (by gcongr; linarith), fun f hf ↦ ?_⟩
    rw [infDist_frame hτ, frame_preimage_arcSet hτ]
    exact h5 f hf

end AKMW.Geometry

end
