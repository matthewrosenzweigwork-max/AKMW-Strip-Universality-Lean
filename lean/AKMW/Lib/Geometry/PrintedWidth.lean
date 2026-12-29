module

public import AKMW.Lib.Assembly.Width

/-!
# The steps of the display at the critical distance from the tip (758-768)
-/

open Filter Topology Set Metric

public section

namespace AKMW.Geometry

variable {fm fp : ℝ → ℝ} {A m α u : ℝ} {s x y : ℕ → ℝ}

/-- (761-763), first step: `(f(y_N + s_N v) - x_N)/s_N = (f(y_N) - x_N)/s_N + o(1)`, uniformly for
`v` in bounded sets, if `s_N = o(y_N)` and `y_N → 0`. No limit of `(f(y_N) - x_N)/s_N` is assumed. -/
theorem window_step {f : ℝ → ℝ} (hf : Flat f) (hs : ∀ᶠ N in atTop, 0 < s N)
    (hs0 : Tendsto s atTop (𝓝 0)) (hy0 : Tendsto y atTop (𝓝 0))
    (hys : Tendsto (fun N ↦ y N / s N) atTop atTop) {R : ℝ} (hR : 0 < R) :
    TendstoUniformlyOn (fun N v ↦ (f (y N + s N * v) - x N) / s N - (f (y N) - x N) / s N)
      (fun _ ↦ 0) atTop (Icc (-R) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨η, hη, h1⟩ := hf.2 (ε / (2 * R)) (by positivity)
  have h2 : Tendsto (fun N ↦ y N + s N * R) atTop (𝓝 0) := by
    simpa using hy0.add (hs0.mul_const R)
  filter_upwards [hs, h2.eventually (gt_mem_nhds hη), hys.eventually_gt_atTop R]
    with N a1 a2 a3 v hv
  rw [lt_div_iff₀ a1] at a3
  have b1 : s N * v ≤ s N * R := by gcongr; exact hv.2
  have b2 : s N * -R ≤ s N * v := by gcongr; exact hv.1
  have b3 : 0 < s N * R := by positivity
  have b4 := h1 (y N + s N * v) ⟨by linarith, by linarith⟩ (y N) ⟨by linarith, by linarith⟩
  rw [add_sub_cancel_left, abs_mul, abs_of_pos a1] at b4
  have b5 : ε / (2 * R) * (s N * |v|) ≤ ε / 2 * s N := by
    have : |v| ≤ R := abs_le.2 hv
    calc ε / (2 * R) * (s N * |v|) ≤ ε / (2 * R) * (s N * R) := by gcongr
      _ = ε / 2 * s N := by field_simp
  rw [dist_zero_left, Real.norm_eq_abs, ← sub_div, sub_sub_sub_cancel_right, abs_div,
    abs_of_pos a1, div_lt_iff₀ a1]
  have b6 : ε / 2 * s N < ε * s N := by gcongr; linarith
  exact (b4.trans b5).trans_lt b6

/-- (760-768) The three steps of the display, under the hypotheses of the corollary: with
`f₊(y) - f₋(y) ~ A y^m`, `y_N / s_N^{1/m} → α` and `x_N = (f₊ + f₋)(y_N)/2 + u s_N + o(s_N)`,
* `(f_±(y_N + s_N v) - x_N)/s_N = (f_±(y_N) - x_N)/s_N + o(1)`, uniformly for `v` in bounded sets;
* `(f_±(y_N) - x_N)/s_N = ± (f₊(y_N) - f₋(y_N))/(2 s_N) - u + o(1)`;
* `(f₊(y_N) - f₋(y_N))/(2 s_N) → A α^m / 2`. -/
theorem width_steps (hm' : Flat fm) (hp' : Flat fp) (hA : 0 < A) (hm : 1 < m) (hα : 0 < α)
    (hw : Tendsto (fun y ↦ (fp y - fm y) / (A * y ^ m)) (𝓝[>] 0) (𝓝 1))
    (hs : ∀ᶠ N in atTop, 0 < s N) (hs0 : Tendsto s atTop (𝓝 0))
    (hy : Tendsto (fun N ↦ y N / s N ^ (1 / m)) atTop (𝓝 α))
    (hx : Tendsto (fun N ↦ (x N - (fp (y N) + fm (y N)) / 2) / s N) atTop (𝓝 u)) :
    (∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)), ∀ R > 0, TendstoUniformlyOn
      (fun N v ↦ (f (y N + s N * v) - x N) / s N - (f (y N) - x N) / s N) (fun _ ↦ 0) atTop
      (Icc (-R) R)) ∧
    Tendsto (fun N ↦ (fp (y N) - x N) / s N - ((fp (y N) - fm (y N)) / (2 * s N) - u)) atTop
      (𝓝 0) ∧
    Tendsto (fun N ↦ (fm (y N) - x N) / s N - (-((fp (y N) - fm (y N)) / (2 * s N)) - u)) atTop
      (𝓝 0) ∧
    Tendsto (fun N ↦ (fp (y N) - fm (y N)) / (2 * s N)) atTop (𝓝 (A * α ^ m / 2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := Assembly.width_height hm hα hs hs0 hy
  have hu : Tendsto (fun N ↦ -((x N - (fp (y N) + fm (y N)) / 2) / s N - u)) atTop (𝓝 0) := by
    simpa using (hx.sub_const u).neg
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro f (rfl | rfl) R hR
    · exact window_step hm' hs hs0 h2 h3 hR
    · exact window_step hp' hs hs0 h2 h3 hR
  · refine hu.congr' ?_
    filter_upwards [hs] with N a1
    field_simp; ring
  · refine hu.congr' ?_
    filter_upwards [hs] with N a1
    field_simp; ring
  · have h6 := ((hw.comp (tendsto_nhdsWithin_iff.2 ⟨h2, h1⟩)).mul (h4.const_mul A)).div_const 2
    rw [one_mul] at h6
    refine h6.congr' ?_
    filter_upwards [hs, h1] with N a1 a2
    have := (Real.rpow_pos_of_pos a2 m).ne'
    simp only [Function.comp_apply]
    field_simp

end AKMW.Geometry

end
