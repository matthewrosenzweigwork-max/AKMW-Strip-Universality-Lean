module

public import AKMW.Lib.Geometry.Count

/-!
# `D` has density zero at a cusp or double point (105)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal symmDiff

public section

namespace AKMW.Geometry

variable {D : Set ℂ} {p : ℂ}

/-- (105) `D` has density zero at `p`: `area (D ∩ B_r(p)) / r² → 0` as `r ↓ 0`. The area of `B_r(p)`
is `r²`, since `dA = dx dy / π`. -/
theorem density_zero {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) :
    Tendsto (fun r : ℝ ↦ area (D ∩ ball p r) / ENNReal.ofReal (r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  have hτ : ‖τ‖ = 1 := hB.elim (fun h ↦ h.1) fun h ↦ h.1
  have hθ : exp (arg τ * I) = τ := by
    have := norm_mul_exp_arg_mul_I τ
    rwa [hτ, ofReal_one, one_mul] at this
  rw [ENNReal.tendsto_nhds_zero]
  intro κ hκ
  -- a thin strip about the imaginary axis has small area in the unit disc
  have key : AgreeAway (𝓝[>] (0 : ℝ)) (fun s ↦ rescaledSet D p s (arg τ)) fun z ↦ |z.re| := by
    intro R hR ε hε
    obtain ⟨ρ, hρ, h1⟩ := abs_re_le_near_tip hB (by positivity : 0 < ε / (2 * R))
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < ρ / R)] with s hs z hz
    have hs0 := hs.1
    refine ⟨fun h3 ↦ absurd (abs_nonneg z.re) (not_le.2 (by linarith)), fun h3 h4 ↦ ?_⟩
    have h4 : chart p s (arg τ) z ∈ D := h4
    rw [chart, hθ, show p + s * τ * z = p + τ * (s * z) by ring] at h4
    have h5 := h1 (s * z) (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      exact lt_of_le_of_lt (by gcongr) ((lt_div_iff₀ hR).1 hs.2)) h4
    rw [re_ofReal_mul, im_ofReal_mul, abs_mul, abs_mul, abs_of_pos hs0] at h5
    have h6 : s * |z.re| ≤ s * (ε / 2) := by
      calc _ ≤ ε / (2 * R) * (s * |z.im|) := h5
        _ ≤ ε / (2 * R) * (s * R) := by gcongr; exact (abs_im_le_norm z).trans hz
        _ = _ := by field_simp
    have h7 := le_of_mul_le_mul_left h6 hs0
    linarith
  have h0 : {z : ℂ | |z.re| = 0} = {z : ℂ | z.re = 0} := by
    ext z; exact abs_eq_zero (a := z.re)
  have hz : {z : ℂ | |z.re| ≤ 0} = {z : ℂ | z.re = 0} := by
    ext z; exact abs_nonpos_iff (a := z.re)
  have h1 := key.tendsto_area (by fun_prop) (by rw [h0, area_re_eq]) 1
  rw [hz] at h1
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h1 κ hκ, self_mem_nhdsWithin] with r h2 hr
  have hr : 0 < r := hr
  have hsc : scale (r ^ 2)⁻¹ 1 = r := by
    rw [scale, Nat.cast_one, one_mul, Real.sqrt_inv, Real.sqrt_sq hr.le]; simp
  have h3 := area_rescaled (D := D) (c := (r ^ 2)⁻¹) (by positivity) one_pos p (arg τ) 1
  rw [hsc, one_mul, Nat.cast_one, one_mul] at h3
  rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (by positivity), h3]
  refine le_trans ?_ h2
  calc _ ≤ area (((rescaledSet D p r (arg τ) ∆ {z : ℂ | z.re = 0}) ∩ ball 0 1) ∪
        {z : ℂ | z.re = 0}) := by
        refine measure_mono fun z hz ↦ ?_
        by_cases h4 : z.re = 0
        · exact Or.inr h4
        · exact Or.inl ⟨Or.inl ⟨hz.1, h4⟩, hz.2⟩
    _ ≤ _ := measure_union_le _ _
    _ = _ := by rw [area_re_eq, add_zero]

end AKMW.Geometry

end
