module

public import AKMW.Defs.IsC1BoundaryPoint
public import AKMW.Defs.RescaledSet
public import AKMW.Defs.Scale
public import AKMW.Defs.Strip
public import AKMW.Lib.Geometry.LocalBranch
public import AKMW.Lib.Geometry.Uniform

/-!
# The regular boundary: the half plane as local limit (532-535)

The source states this limit without computation. `regular_uniform` is the estimate, uniform in the
boundary point taken as the center.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Geometry

variable {D : Set ℂ} {p n : ℂ}

/-- A `C¹` function on `ℝ` with `g'(0) = 0` has small Lipschitz constants near `0`. -/
theorem lipschitz_of_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (h1 : deriv g 0 = 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ η > 0, ∀ y z, |y| < η → |z| < η → |g y - g z| ≤ ε * |y - z| := by
  have h2 := (hg.contDiffAt (x := 0)).hasStrictDerivAt_deriv one_ne_zero
  rw [h1] at h2
  obtain ⟨η, hη, h4⟩ := Metric.eventually_nhds_iff.1 (h2.hasStrictFDerivAt.isLittleO.def hε)
  refine ⟨η, hη, fun y z hy hz ↦ ?_⟩
  have h5 := h4 (y := (y, z)) (by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    simpa using ⟨hy, hz⟩)
  simpa using h5

/-- The boundary of `D` near a `C¹` boundary point is the graph. -/
theorem frontier_graph {g : ℝ → ℝ} {r : ℝ} (hn : ‖n‖ = 1) (hg : Continuous g)
    (h : ∀ x y : ℝ, ‖(x + y * I : ℂ)‖ < r → (p + n * (x + y * I) ∈ D ↔ x ≤ g y)) {w : ℂ}
    (hw : ‖w‖ < r) (hf : p + n * w ∈ frontier D) : w.re = g w.im := by
  have h' : ∀ z : ℂ, ‖z‖ < r → (z ∈ (fun w ↦ p + n * w) ⁻¹' D ↔ z.re ≤ g z.im) := by
    intro z hz
    have := h z.re z.im (by rwa [re_add_im])
    rwa [re_add_im] at this
  have hf' : w ∈ frontier ((fun w ↦ p + n * w) ⁻¹' D) := by rw [← frontier_frame hn]; exact hf
  have hball : ∀ᶠ z in 𝓝 w, ‖z‖ < r := continuous_norm.continuousAt.eventually_lt_const hw
  have c1 : ContinuousAt (fun z : ℂ ↦ g z.im) w := (hg.comp continuous_im).continuousAt
  rcases lt_trichotomy w.re (g w.im) with h1 | h1 | h1
  · refine absurd ?_ hf'.2
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hball, continuous_re.continuousAt.eventually_lt c1 h1] with z a1 a2
    exact (h' z a1).2 a2.le
  · exact h1
  · refine absurd hf'.1 ?_
    rw [mem_closure_iff_frequently, not_frequently]
    filter_upwards [hball, c1.eventually_lt continuous_re.continuousAt h1] with z a1 a2 a3
    exact absurd ((h' z a1).1 a3) (not_le.2 a2)

/-- (532-535, `regular#uniform`) Local convergence to the half plane, uniformly in the center: for
all boundary points `b` close to `p` and all small scales `s`, the set `D` rescaled about `b` by `s`
agrees with `{Re z ≤ 0}` on `|z| ≤ R` up to an error `ε` at the wall. The real axis is in the
direction of the outward normal `n` at `p`. -/
theorem regular_uniform (hn : IsC1BoundaryPoint D p n) {θ : ℝ} (hθ : exp (θ * I) = n) {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) : ∃ ρ > 0, ∃ s₀ > 0, ∀ b ∈ frontier D, dist b p < ρ →
      ∀ s ∈ Ioc 0 s₀, ∀ z : ℂ, ‖z‖ ≤ R →
        (z.re ≤ -ε → z ∈ rescaledSet D b s θ) ∧ (ε ≤ z.re → z ∉ rescaledSet D b s θ) := by
  obtain ⟨hn1, g, r, hr, hg, g0, g1, h⟩ := hn
  obtain ⟨η, hη, hL⟩ := lipschitz_of_contDiff hg g1 (by positivity : 0 < ε / (2 * R))
  refine ⟨min (r / 2) (η / 2), by positivity, min (r / 2) (η / 2) / R, by positivity,
    fun b hb hbp s hs z hz ↦ ?_⟩
  obtain ⟨w, rfl⟩ := exists_frame (p := p) hn1 b
  rw [dist_frame_tip hn1] at hbp
  have hs0 := hs.1
  have hsR : s * R ≤ min (r / 2) (η / 2) := (le_div_iff₀ hR).1 hs.2
  have hsz : s * ‖z‖ ≤ s * R := by gcongr
  have b1 : ‖w‖ < r / 2 := hbp.trans_le (min_le_left _ _)
  have b2 : ‖w‖ < η / 2 := hbp.trans_le (min_le_right _ _)
  have b3 : s * R ≤ r / 2 := hsR.trans (min_le_left _ _)
  have b4 : s * R ≤ η / 2 := hsR.trans (min_le_right _ _)
  have hwf := frontier_graph hn1 hg.continuous h (by linarith) hb
  have hnorm : ‖w + s * z‖ < r := by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]; linarith
  have hre : (w + s * z).re = w.re + s * z.re := by simp
  have him : (w + s * z).im = w.im + s * z.im := by simp
  have hmem : z ∈ rescaledSet D (p + n * w) s θ ↔ w.re + s * z.re ≤ g (w.im + s * z.im) := by
    have h1 := h (w + s * z).re (w + s * z).im (by rwa [re_add_im])
    rw [re_add_im, hre, him] at h1
    rw [← h1]
    change chart _ _ _ _ ∈ D ↔ _
    rw [chart, hθ, show p + n * w + s * n * z = p + n * (w + s * z) by ring]
  have hzi : |z.im| ≤ R := (abs_im_le_norm z).trans hz
  have hszi : |s * z.im| ≤ s * R := by rw [abs_mul, abs_of_pos hs0]; gcongr
  have hwi := abs_im_le_norm w
  have h2 := hL (w.im + s * z.im) w.im
    ((abs_add_le _ _).trans_lt (by linarith)) (by linarith)
  rw [add_sub_cancel_left, ← hwf] at h2
  have h3 : ε / (2 * R) * |s * z.im| ≤ s * (ε / 2) := by
    calc _ ≤ ε / (2 * R) * (s * R) := by gcongr
      _ = _ := by field_simp
  have h4 := abs_le.1 (h2.trans h3)
  have h5 : s * (ε / 2) < s * ε := by gcongr; linarith
  rw [hmem]
  constructor
  · intro h6
    have : s * z.re ≤ s * -ε := by gcongr
    linarith [h4.1]
  · intro h6
    have : s * ε ≤ s * z.re := by gcongr
    exact not_le.2 (by linarith [h4.2])

/-- A `C¹` boundary point is a boundary point. -/
theorem IsC1BoundaryPoint.mem_frontier (hn : IsC1BoundaryPoint D p n) : p ∈ frontier D := by
  obtain ⟨hn1, g, r, hr, -, g0, -, h⟩ := hn
  have h' : ∀ z : ℂ, ‖z‖ < r → (z ∈ (fun w ↦ p + n * w) ⁻¹' D ↔ z.re ≤ g z.im) := by
    intro z hz
    have := h z.re z.im (by rwa [re_add_im])
    rwa [re_add_im] at this
  have h1 : (0 : ℂ) ∈ frontier ((fun w ↦ p + n * w) ⁻¹' D) := by
    refine LocalBranch.mem_frontier_of_horizontal ((h' 0 (by simpa using hr)).2 (by simp [g0])) 1 ?_
    filter_upwards [LocalBranch.eventually_norm_add (0 : ℂ) (by simpa using hr) 1,
      self_mem_nhdsWithin] with t a1 a2
    have a2 : 0 < t := a2
    rw [h' _ a1]
    simp [g0, a2]
  rw [← frontier_frame hn1] at h1
  simpa using h1

/-- (532-535) Convergence along any boundary points `b_j → p` and scales `s_j → 0`: locally
uniformly off the wall, and locally in area. -/
theorem regular_along (hn : IsC1BoundaryPoint D p n) {θ : ℝ} (hθ : exp (θ * I) = n) {b : ℕ → ℂ}
    (hb : ∀ᶠ j in atTop, b j ∈ frontier D) (hbp : Tendsto b atTop (𝓝 p)) {s : ℕ → ℝ}
    (hs : ∀ᶠ j in atTop, 0 < s j) (hs0 : Tendsto s atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn (fun j ↦ (rescaledSet D (b j) (s j) θ).indicator fun _ ↦ (1 : ℝ))
      ((strip (Iic 0)).indicator fun _ ↦ 1) atTop (frontier (strip (Iic 0)))ᶜ ∧
    ConvergesInArea (fun j ↦ rescaledSet D (b j) (s j) θ) (strip (Iic 0)) := by
  have key : AgreeAway atTop (fun j ↦ rescaledSet D (b j) (s j) θ) fun z ↦ z.re := by
    intro R hR ε hε
    obtain ⟨ρ, hρ, s₀, hs₀, h⟩ := regular_uniform hn hθ hR hε
    filter_upwards [hb, Metric.tendsto_nhds.1 hbp ρ hρ, hs, hs0.eventually (ge_mem_nhds hs₀)]
      with j a1 a2 a3 a4 z hz
    exact h _ a1 a2 _ ⟨a3, a4⟩ z hz
  have hfr : frontier (strip (Iic 0)) = {z : ℂ | z.re = 0} := by
    have h1 : strip (Iic 0) = re ⁻¹' Iic 0 := rfl
    rw [h1, frontier_preimage_re, frontier_Iic]; rfl
  refine ⟨?_, fun R ↦ key.tendsto_area continuous_re (area_re_eq 0) R⟩
  rw [hfr]
  exact key.tendstoLocallyUniformlyOn continuous_re fun z hz ↦ hz

/-- N19 (532-535): the regular boundary. -/
theorem regular_area {c : ℝ} (hc : 0 < c) (hn : IsC1BoundaryPoint D p n) {θ : ℝ}
    (hθ : exp (θ * I) = n) :
    ConvergesInArea (fun N ↦ rescaledSet D p (scale c N) θ) (strip (Iic 0)) :=
  (regular_along hn hθ (b := fun _ ↦ p) (.of_forall fun _ ↦ IsC1BoundaryPoint.mem_frontier hn) tendsto_const_nhds
    ((eventually_gt_atTop 0).mono fun _ hN ↦ Limit.scale_pos hc hN) (Limit.tendsto_scale hc)).2

end AKMW.Geometry

end
