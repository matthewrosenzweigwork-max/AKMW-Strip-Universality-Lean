module

public import AKMW.Lib.Geometry.Strip

/-!
# The arcs within `2 δ` of the height of the center (706-708)
-/

open Filter Topology Set Metric Complex

public section

namespace AKMW.Geometry

variable {D : Set ℂ} {p τ : ℂ} {fm fp : ℝ → ℝ} {y₀ r : ℝ}

/-- (706-708) `f_±(t) - x_δ = O(δ)` for `|t - y_δ| ≤ 2 δ`, with constant `1 + o(1)`: `x_δ + i y_δ` is
a closest point to the tip at depth `δ`, in the frame `τ`. -/
theorem sides_range (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hr : 0 < r)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x y : ℝ,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p δ (p + τ * (x + y * I)) →
        ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)), ∀ t, |t - y| ≤ 2 * δ → |f t - x| ≤ (1 + ε) * δ := by
  obtain ⟨hτ, -, r₀, hr₀, h⟩ := exists_localBranch hD hB
  obtain ⟨s₀, h0, h1⟩ := h.uniform_sides hr₀ hr one_pos two_pos hε
  filter_upwards [Ioc_mem_nhdsGT h0] with δ hδ x y hxy f hf t ht
  rw [isClosestAtDepth_frame hτ] at hxy
  have hδ0 := hδ.1
  obtain ⟨-, -, h2⟩ := h1 δ hδ _ (by rw [one_mul]; exact hxy)
  have hre : (x + y * I : ℂ).re = x := by simp
  have him : (x + y * I : ℂ).im = y := by simp
  have hv : |(t - y) / δ| ≤ 2 := by rw [abs_div, abs_of_pos hδ0, div_le_iff₀ hδ0]; exact ht
  obtain ⟨a1, a2⟩ := h2 _ hv
  rw [hre, him, show y + δ * ((t - y) / δ) = t by field_simp; ring, abs_le] at a1 a2
  have key : |(f t - x) / δ| ≤ 1 + ε := by
    rcases hf with rfl | rfl
    · exact abs_le.2 ⟨by linarith [a2.1], by linarith [a2.2]⟩
    · exact abs_le.2 ⟨by linarith [a1.1], by linarith [a1.2]⟩
  rwa [abs_div, abs_of_pos hδ0, div_le_iff₀ hδ0] at key

end AKMW.Geometry

end
