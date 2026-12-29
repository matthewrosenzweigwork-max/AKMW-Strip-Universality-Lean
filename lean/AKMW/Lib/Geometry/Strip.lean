module

public import AKMW.Defs.AsymptoticallyTangent
public import AKMW.Defs.RescaledSet
public import AKMW.Defs.Strip
public import AKMW.Lib.Geometry.Depth
public import AKMW.Lib.Geometry.Uniform

/-!
# The rescaled droplet converges to the strip (126-128, 678-691)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate symmDiff

public section

namespace AKMW.Geometry

variable {E D : Set ℂ} {fm fp : ℝ → ℝ} {r₀ y₀ r T : ℝ} {p τ : ℂ}

/-- eq:uniformsides (678-685) in coordinates: at the scale `s` of the center, with `δ = T s`, both
arcs are at distance `T` uniformly on bounded sets. Also `y / s` is large. -/
theorem LocalBranch.uniform_sides (h : LocalBranch E fm fp r₀) (hr₀ : r₀ < y₀) (hr : 0 < r)
    (hT : 0 < T) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ s₀ > 0, ∀ s ∈ Ioc 0 s₀, ∀ w, IsMin E fm fp y₀ r (T * s) w →
      ‖w‖ < r₀ / 2 ∧ 2 * R * s ≤ w.im ∧ ∀ v, |v| ≤ R →
        |(fp (w.im + s * v) - w.re) / s - T| ≤ ε ∧ |(fm (w.im + s * v) - w.re) / s + T| ≤ ε := by
  have hr0 := h.pos
  set e := min (1 / 8) (min (ε / (T + R)) (T / (4 * R))) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 8 := min_le_left _ _
  have he2 : e * (T + R) ≤ ε :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have he3 : e * (4 * R) ≤ T :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨δ₁, h1, h2⟩ := isMin_sides h hr₀ hr he0 he1 one_pos
  obtain ⟨δ₂, h3, h4⟩ := h.norm_lt_of_isMin hr₀ hr (half_pos hr0)
  refine ⟨min δ₁ δ₂ / T, by positivity, fun s hs w hw ↦ ?_⟩
  have hs0 := hs.1
  have hs1 : T * s ≤ min δ₁ δ₂ := by have := (le_div_iff₀ hT).1 hs.2; linarith
  have hs2 : 0 < T * s := by positivity
  obtain ⟨hg, a1, a2, a3, -⟩ := h2 _ ⟨hs2, hs1.trans (min_le_left _ _)⟩ w hw
  have hy := hg.im_pos
  have hRs : 2 * R * s ≤ w.im := by
    have : (e * (4 * R)) * s ≤ 2 * e * w.im := by
      calc (e * (4 * R)) * s ≤ T * s := by gcongr
        _ ≤ _ := a1
    have h5 : e * (2 * R * s) ≤ e * w.im := by linarith
    exact le_of_mul_le_mul_left h5 he0
  refine ⟨h4 _ ⟨hs2, hs1.trans (min_le_right _ _)⟩ w hw, hRs, fun v hv ↦ ?_⟩
  have hv2 := abs_le.1 hv
  have hsv : |s * v| ≤ R * s := by rw [abs_mul, abs_of_pos hs0]; nlinarith
  have hsv2 := abs_le.1 hsv
  have hmem : w.im + s * v ∈ Icc 0 (3 * w.im / 2) := ⟨by linarith, by linarith⟩
  have key : ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)), |f (w.im + s * v) - f w.im| ≤ e * (R * s) := by
    intro f hf
    rw [abs_sub_comm]
    refine (hg.lip f hf _ hmem).trans ?_
    gcongr
    rwa [show w.im - (w.im + s * v) = -(s * v) by ring, abs_neg]
  have b1 := abs_le.1 (key fp (by simp))
  have b2 := abs_le.1 (key fm (by simp))
  have b3 : e * (T * s) + e * (R * s) ≤ ε * s := by
    calc _ = (e * (T + R)) * s := by ring
      _ ≤ _ := by gcongr
  rw [abs_le] at a2 a3
  constructor
  · rw [div_sub' hs0.ne', abs_div, abs_of_pos hs0, div_le_iff₀ hs0, abs_le]
    constructor <;> linarith [a2.1, a2.2, b1.1, b1.2]
  · rw [div_add' _ _ _ hs0.ne', abs_div, abs_of_pos hs0, div_le_iff₀ hs0, abs_le]
    constructor <;> linarith [a3.1, a3.2, b2.1, b2.2]

/-- (686-687) Only the chosen branch meets a fixed rescaled disc, and there the rescaled droplet is
the strip up to an error `ε` at the walls. -/
theorem LocalBranch.mem_rescaled (h : LocalBranch E fm fp r₀) (hr₀ : r₀ < y₀) (hr : 0 < r)
    (hT : 0 < T) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ s₀ > 0, ∀ s ∈ Ioc 0 s₀, ∀ w, IsMin E fm fp y₀ r (T * s) w → ∀ z : ℂ, ‖z‖ ≤ R →
      (|z.re| ≤ T - ε → w + s * z ∈ E) ∧ (T + ε < |z.re| → w + s * z ∉ E) := by
  have hr0 := h.pos
  obtain ⟨s₀, h0, h1⟩ := h.uniform_sides hr₀ hr hT hR hε
  refine ⟨min s₀ (r₀ / (2 * R)), by positivity, fun s hs w hw z hz ↦ ?_⟩
  have hs0 := hs.1
  obtain ⟨a1, a2, a3⟩ := h1 s ⟨hs0, hs.2.trans (min_le_left _ _)⟩ w hw
  have a4 : s * (2 * R) ≤ r₀ := (le_div_iff₀ (by positivity)).1 (hs.2.trans (min_le_right _ _))
  obtain ⟨b1, b2⟩ := a3 z.im ((abs_im_le_norm z).trans hz)
  have hn : ‖w + s * z‖ < r₀ := by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    have : s * ‖z‖ ≤ s * R := by gcongr
    linarith
  have hre : (w + s * z).re = w.re + s * z.re := by simp
  have him : (w + s * z).im = w.im + s * z.im := by simp
  have hi : 0 < (w + s * z).im := by
    rw [him]
    have h2 := (abs_le.1 ((abs_im_le_norm z).trans hz)).1
    nlinarith [mul_pos hR hs0]
  rw [h.mem_iff_of_pos hn hi, hre, him]
  have c1 : fp (w.im + s * z.im) = w.re + s * ((fp (w.im + s * z.im) - w.re) / s) := by
    field_simp; ring
  have c2 : fm (w.im + s * z.im) = w.re + s * ((fm (w.im + s * z.im) - w.re) / s) := by
    field_simp; ring
  rw [abs_le] at b1 b2
  constructor
  · intro h2
    rw [abs_le] at h2
    rw [c1, c2]
    constructor <;> gcongr <;> linarith [h2.1, h2.2, b1.1, b2.2]
  · rintro h2 ⟨h3, h4⟩
    rw [c2] at h3
    rw [c1] at h4
    have h5 : (fm (w.im + s * z.im) - w.re) / s ≤ z.re :=
      le_of_mul_le_mul_left (by linarith) hs0
    have h6 : z.re ≤ (fp (w.im + s * z.im) - w.re) / s :=
      le_of_mul_le_mul_left (by linarith) hs0
    exact absurd h2 (not_lt.2 (abs_le.2 ⟨by linarith [b2.1], by linarith [b1.2]⟩))

/-- Rotations with `u² ≈ 1` change `|Re z|` little (688-689). -/
theorem abs_re_mul_sub_le {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    |(|(u * z).re| - |z.re|)| ≤ ‖u ^ 2 - 1‖ * ‖z‖ := by
  have h1 : ‖u ^ 2 - 1‖ = ‖u - 1‖ * ‖u + 1‖ := by rw [← norm_mul]; congr 1; ring
  have h2 : 2 ≤ ‖u - 1‖ + ‖u + 1‖ := by
    have := norm_sub_le (u + 1) (u - 1)
    rw [show u + 1 - (u - 1) = ((2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real] at this
    norm_num at this; linarith
  rcases le_or_gt 1 ‖u + 1‖ with h3 | h3
  · calc |(|(u * z).re| - |z.re|)| ≤ |(u * z).re - z.re| := abs_abs_sub_abs_le _ _
      _ = |((u - 1) * z).re| := by congr 1; rw [sub_mul, one_mul, sub_re]
      _ ≤ ‖(u - 1) * z‖ := abs_re_le_norm _
      _ = ‖u - 1‖ * 1 * ‖z‖ := by rw [norm_mul, mul_one]
      _ ≤ _ := by rw [h1]; gcongr
  · have h4 : 1 ≤ ‖u - 1‖ := by linarith
    calc |(|(u * z).re| - |z.re|)| = |(|(u * z).re| - |(-z).re|)| := by rw [neg_re, abs_neg z.re]
      _ ≤ |(u * z).re - (-z).re| := abs_abs_sub_abs_le _ _
      _ = |((u + 1) * z).re| := by congr 1; rw [add_mul, one_mul, add_re, neg_re]; ring
      _ ≤ ‖(u + 1) * z‖ := abs_re_le_norm _
      _ = 1 * ‖u + 1‖ * ‖z‖ := by rw [norm_mul, one_mul]
      _ ≤ _ := by rw [h1]; gcongr

/-- (686-691) On discs the rescaled droplets agree with the strip away from its walls. -/
theorem agreeAway_strip (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hT : 0 < T)
    (hr : 0 < r) {s : ℕ → ℝ} (hs : ∀ᶠ N in atTop, 0 < s N) (hs0 : Tendsto s atTop (𝓝 0))
    {a : ℕ → ℂ} (ha : ∀ᶠ N in atTop,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (T * s N) (a N))
    {θ : ℕ → ℝ} (hθ : AsymptoticallyTangent θ τ) :
    AgreeAway atTop (fun N ↦ rescaledSet D (a N) (s N) (θ N)) (fun z ↦ |z.re| - T) := by
  obtain ⟨hτ, -, r₀, hr₀, h⟩ := exists_localBranch hD hB
  intro R hR ε hε
  obtain ⟨s₀, h0, h1⟩ := h.mem_rescaled hr₀ hr hT hR (ε := ε / 4) (by positivity)
  have hu : Tendsto (fun N ↦ ‖(exp (θ N * I) * conj τ) ^ 2 - 1‖ * R) atTop (𝓝 0) := by
    have h2 : Tendsto (fun N ↦ exp (2 * (θ N * I)) * conj τ ^ 2) atTop (𝓝 (τ ^ 2 * conj τ ^ 2)) :=
      hθ.mul_const _
    have h3 : τ ^ 2 * conj τ ^ 2 = 1 := by
      rw [← mul_pow, mul_conj, normSq_eq_norm_sq, hτ]; simp
    rw [h3] at h2
    have h4 := ((h2.sub_const 1).norm).mul_const R
    simp only [sub_self, norm_zero, zero_mul] at h4
    refine h4.congr fun N ↦ ?_
    rw [mul_pow, ← exp_nat_mul]; norm_num
  filter_upwards [ha, hs, hs0.eventually (ge_mem_nhds h0), hu.eventually (ge_mem_nhds
    (by positivity : 0 < ε / 4))] with N a1 a2 a3 a4 z hz
  obtain ⟨w, hw⟩ := exists_frame (p := p) hτ (a N)
  rw [hw, isClosestAtDepth_frame hτ] at a1
  set u := exp (θ N * I) * conj τ with hudef
  have hun : ‖u‖ = 1 := by rw [hudef, norm_mul, Limit.norm_exp_mul_I, one_mul, norm_conj, hτ]
  have huz : ‖u * z‖ ≤ R := by rw [norm_mul, hun, one_mul]; exact hz
  obtain ⟨b1, b2⟩ := h1 _ ⟨a2, a3⟩ w a1 (u * z) huz
  have b3 := abs_le.1 ((abs_re_mul_sub_le hun z).trans
    ((mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans a4))
  have b4 : z ∈ rescaledSet D (a N) (s N) (θ N) ↔
      w + s N * (u * z) ∈ (fun w ↦ p + τ * w) ⁻¹' D := by
    have : chart (a N) (s N) (θ N) z = p + τ * (w + s N * (u * z)) := by
      have h3 : τ * conj τ = 1 := by rw [mul_conj, normSq_eq_norm_sq, hτ]; simp
      rw [chart, hw, hudef]
      linear_combination (-(s N * exp (θ N * I) * z)) * h3
    change chart _ _ _ _ ∈ D ↔ _
    rw [this]; rfl
  rw [b4]
  exact ⟨fun h2 ↦ b1 (by linarith [b3.2]), fun h2 ↦ b2 (by linarith [b3.1])⟩

/-- eq:uniformsides (678-685): for centers `a_N = p + τ (x_N + i y_N)` at depth `T s_N`, the
rescaled arcs tend to `±T` uniformly on bounded sets, and `y_N / s_N → ∞`. -/
theorem uniformsides (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hT : 0 < T)
    (hr : 0 < r) {s : ℕ → ℝ} (hs : ∀ᶠ N in atTop, 0 < s N) (hs0 : Tendsto s atTop (𝓝 0))
    {x y : ℕ → ℝ} (ha : ∀ᶠ N in atTop, IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p
      (T * s N) (p + τ * (x N + y N * I))) :
    (∀ R > 0, TendstoUniformlyOn (fun N v ↦ (fp (y N + s N * v) - x N) / s N) (fun _ ↦ T) atTop
        (Icc (-R) R) ∧
      TendstoUniformlyOn (fun N v ↦ (fm (y N + s N * v) - x N) / s N) (fun _ ↦ -T) atTop
        (Icc (-R) R)) ∧ Tendsto (fun N ↦ y N / s N) atTop atTop := by
  obtain ⟨hτ, -, r₀, hr₀, h⟩ := exists_localBranch hD hB
  have key : ∀ R > 0, ∀ ε > 0, ∀ᶠ N in atTop, 0 < s N ∧ 2 * R * s N ≤ y N ∧ ∀ v, |v| ≤ R →
      |(fp (y N + s N * v) - x N) / s N - T| ≤ ε ∧
      |(fm (y N + s N * v) - x N) / s N + T| ≤ ε := by
    intro R hR ε hε
    obtain ⟨s₀, h0, h1⟩ := h.uniform_sides hr₀ hr hT hR hε
    filter_upwards [ha, hs, hs0.eventually (ge_mem_nhds h0)] with N a1 a2 a3
    have a4 := (h1 _ ⟨a2, a3⟩ _ ((isClosestAtDepth_frame hτ _).1 a1)).2
    have hre : (x N + y N * I : ℂ).re = x N := by simp
    have him : (x N + y N * I : ℂ).im = y N := by simp
    rw [hre, him] at a4
    exact ⟨a2, a4⟩
  refine ⟨fun R hR ↦ ⟨?_, ?_⟩, tendsto_atTop.2 fun M ↦ ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [key R hR (ε / 2) (by positivity)] with N h2 v hv
    rw [dist_comm, Real.dist_eq]
    linarith [(h2.2.2 v (abs_le.2 hv)).1]
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [key R hR (ε / 2) (by positivity)] with N h2 v hv
    rw [dist_comm, Real.dist_eq, sub_neg_eq_add]
    linarith [(h2.2.2 v (abs_le.2 hv)).2]
  · filter_upwards [key (|M| + 1) (by positivity) 1 one_pos] with N h2
    rw [le_div_iff₀ h2.1]
    have := mul_le_mul_of_nonneg_right (le_abs_self M) h2.1.le
    nlinarith [h2.1, h2.2.1, abs_nonneg M, mul_nonneg (abs_nonneg M) h2.1.le]

/-- N04 (126-128, 686-691): local convergence of the rescaled droplet to `Σ_T`. -/
theorem droplet_tendsto_strip (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hT : 0 < T)
    (hr : 0 < r) {s : ℕ → ℝ} (hs : ∀ᶠ N in atTop, 0 < s N) (hs0 : Tendsto s atTop (𝓝 0))
    {a : ℕ → ℂ} (ha : ∀ᶠ N in atTop,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (T * s N) (a N))
    {θ : ℕ → ℝ} (hθ : AsymptoticallyTangent θ τ) :
    TendstoLocallyUniformlyOn (fun N ↦ (rescaledSet D (a N) (s N) (θ N)).indicator fun _ ↦ (1 : ℝ))
      ((strip (Icc (-T) T)).indicator fun _ ↦ 1) atTop (frontier (strip (Icc (-T) T)))ᶜ ∧
    ConvergesInArea (fun N ↦ rescaledSet D (a N) (s N) (θ N)) (strip (Icc (-T) T)) := by
  have h := agreeAway_strip hD hB hT hr hs hs0 ha hθ
  have hg : Continuous fun z : ℂ ↦ |z.re| - T := by fun_prop
  have hS : strip (Icc (-T) T) = {z | |z.re| - T ≤ 0} := by
    ext z
    change z.re ∈ Icc (-T) T ↔ |z.re| - T ≤ 0
    rw [sub_nonpos, abs_le]; rfl
  have hfr : frontier (strip (Icc (-T) T)) = {z | |z.re| - T = 0} := by
    have h1 : strip (Icc (-T) T) = re ⁻¹' Icc (-T) T := rfl
    rw [h1, frontier_preimage_re, frontier_Icc (by linarith)]
    ext z
    change z.re = -T ∨ z.re = T ↔ |z.re| - T = 0
    rw [sub_eq_zero, abs_eq hT.le, or_comm]
  refine ⟨?_, ?_⟩
  · rw [hfr, hS]
    exact h.tendstoLocallyUniformlyOn hg fun z hz ↦ hz
  · rw [hS]
    refine h.tendsto_area hg (measure_mono_null (t := {z : ℂ | z.re = T} ∪ {z : ℂ | z.re = -T})
      (fun z hz ↦ ?_) (measure_union_null (area_re_eq T) (area_re_eq (-T))))
    have hz : |z.re| - T = 0 := hz
    rw [sub_eq_zero, abs_eq hT.le] at hz
    exact hz

end AKMW.Geometry

end
