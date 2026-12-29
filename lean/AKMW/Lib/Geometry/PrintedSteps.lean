module

public import AKMW.Lib.Geometry.Center
public import AKMW.Lib.Geometry.DepthPrinted
public import AKMW.Lib.Geometry.Strip

/-!
# Printed steps in the proofs of the depth lemma and of eq:uniformsides (619-634, 680-685)

The scalar product `z · v` of the source is `Re (z * conj v)`. In the frame `τ` the vectors
`(1, -1)` and `(-1, -1)` are `τ (1 - i)` and `τ (-1 - i)`.
-/

open Filter Topology Set Metric Complex
open scoped ComplexConjugate

public section

namespace AKMW.Geometry

variable {D : Set ℂ} {p τ : ℂ} {fm fp : ℝ → ℝ} {y₀ r T : ℝ}

/-! ### Moving a point in a direction `v` (623-634) -/

theorem norm_add_mul_sq (z v : ℂ) (h : ℝ) :
    ‖z + h * v‖ ^ 2 = ‖z‖ ^ 2 + 2 * h * (z * conj v).re + h ^ 2 * ‖v‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im]
  ring

/-- (626-629), second inequality of the display:
`|a + h v - b|² ≥ δ² + 2 h (a - b)·v + h² |v|²` if `|a - b| ≥ δ`. -/
theorem sq_dist_move_ge {a b : ℂ} (v : ℂ) (h : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hab : δ ≤ ‖a - b‖) :
    δ ^ 2 + 2 * h * ((a - b) * conj v).re + h ^ 2 * ‖v‖ ^ 2 ≤ ‖a + h * v - b‖ ^ 2 := by
  rw [show a + h * v - b = a - b + h * v by ring, norm_add_mul_sq]
  have := pow_le_pow_left₀ hδ hab 2
  linarith

/-- (624-631) If `h_j ↓ 0` and `b_j ∈ F` satisfy `δ² ≥ |a + h_j v - b_j|²`, where `δ = dist(a, F)`,
then the display holds, and along a subsequence `b_j → b` for a nearest point `b`, with
`(a - b)·v ≤ 0`. -/
theorem exists_nearest_dot_nonpos {F : Set ℂ} (hF : IsClosed F) {a v : ℂ} {δ : ℝ}
    (hd : infDist a F = δ) {h : ℕ → ℝ} (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0))
    {b : ℕ → ℂ} (hb : ∀ j, b j ∈ F) (hle : ∀ j, ‖a + h j * v - b j‖ ^ 2 ≤ δ ^ 2) :
    (∀ j, δ ^ 2 + 2 * h j * ((a - b j) * conj v).re + h j ^ 2 * ‖v‖ ^ 2 ≤
      ‖a + h j * v - b j‖ ^ 2) ∧
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c ∈ F, Tendsto (b ∘ φ) atTop (𝓝 c) ∧ dist a c = δ ∧
      ((a - c) * conj v).re ≤ 0 := by
  have hδ : 0 ≤ δ := hd ▸ infDist_nonneg
  have hge : ∀ c ∈ F, δ ≤ ‖a - c‖ := fun c hc ↦ by
    rw [← dist_eq_norm, ← hd]; exact infDist_le_dist_of_mem hc
  have hdisp := fun j ↦ sq_dist_move_ge v (h j) hδ (hge _ (hb j))
  refine ⟨hdisp, ?_⟩
  have hn : ∀ j, ‖a + h j * v - b j‖ ≤ δ := fun j ↦ le_of_sq_le_sq (hle j) hδ
  have hmem : ∀ᶠ j in atTop, b j ∈ F ∩ closedBall a (δ + ‖v‖) := by
    filter_upwards [h0.eventually (ge_mem_nhds one_pos)] with j hj
    refine ⟨hb j, ?_⟩
    rw [mem_closedBall, dist_comm, dist_eq_norm,
      show a - b j = (a + h j * v - b j) - h j * v by ring]
    refine (norm_sub_le _ _).trans (add_le_add (hn j) ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos j).le]
    exact mul_le_of_le_one_left (norm_nonneg _) hj
  obtain ⟨c, hc, φ, hφ, hlim⟩ :=
    ((isCompact_closedBall a (δ + ‖v‖)).inter_left hF).tendsto_subseq' hmem.frequently
  have hcF : c ∈ F := hc.1
  have hsub : Tendsto (fun j ↦ a - (b ∘ φ) j) atTop (𝓝 (a - c)) := tendsto_const_nhds.sub hlim
  refine ⟨φ, hφ, c, hcF, hlim, ?_, ?_⟩
  · refine le_antisymm ?_ (by rw [dist_eq_norm]; exact hge c hcF)
    have h1 : Tendsto (fun j ↦ ‖a + h (φ j) * v - b (φ j)‖) atTop (𝓝 ‖a + (0 : ℝ) * v - c‖) :=
      ((tendsto_const_nhds.add (((continuous_ofReal.tendsto 0).comp
        (h0.comp hφ.tendsto_atTop)).mul_const v)).sub hlim).norm
    rw [ofReal_zero, zero_mul, add_zero] at h1
    rw [dist_eq_norm]
    exact le_of_tendsto h1 (.of_forall fun j ↦ hn (φ j))
  · have h1 : Tendsto (fun j ↦ ((a - (b ∘ φ) j) * conj v).re) atTop (𝓝 ((a - c) * conj v).re) :=
      (continuous_re.tendsto _).comp (hsub.mul_const _)
    refine le_of_tendsto h1 (.of_forall fun j ↦ ?_)
    have h2 := (hdisp (φ j)).trans (hle (φ j))
    have h3 : 0 ≤ h (φ j) ^ 2 * ‖v‖ ^ 2 := by positivity
    by_contra hcon
    push Not at hcon
    have h4 : 0 < h (φ j) * ((a - b (φ j)) * conj v).re := mul_pos (hpos _) hcon
    nlinarith

/-- (623-631) If `(a - b)·v > 0` for every nearest point `b ∈ F` of `a`, then
`dist(a + h v, F) > dist(a, F)` for all sufficiently small `h > 0`. -/
theorem eventually_lt_infDist_move {F : Set ℂ} (hF : IsClosed F) (hne : F.Nonempty) {a v : ℂ}
    {δ : ℝ} (hd : infDist a F = δ) (hv : ∀ b ∈ F, dist a b = δ → 0 < ((a - b) * conj v).re) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, δ < infDist (a + h * v) F := by
  by_contra hcon
  have hfr : ∃ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ infDist (a + h * v) F ≤ δ := by
    refine ((not_eventually.1 hcon).and_eventually self_mem_nhdsWithin).mono fun h hh ↦ ?_
    exact ⟨hh.2, not_lt.1 hh.1⟩
  obtain ⟨h, hlim, hh⟩ := exists_seq_forall_of_frequently hfr
  choose b hb hbd using fun j ↦ hF.exists_infDist_eq_dist hne (a + h j * v)
  obtain ⟨-, φ, -, c, hc, -, h1, h2⟩ := exists_nearest_dot_nonpos (v := v) hF hd
    (fun j ↦ (hh j).1) (tendsto_nhdsWithin_iff.1 hlim).1 hb fun j ↦ by
      have h3 := (hh j).2
      rw [hbd j, dist_eq_norm] at h3
      exact pow_le_pow_left₀ (norm_nonneg _) h3 2
  exact absurd (hv c hc h1) (not_lt.2 h2)

/-- (634) If `a·v < 0`, then `|a + h v| < |a|` for all sufficiently small `h > 0`. -/
theorem eventually_norm_move_lt {a v : ℂ} (hv : (a * conj v).re < 0) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ‖a + h * v‖ < ‖a‖ := by
  have h1 : Tendsto (fun h : ℝ ↦ 2 * (a * conj v).re + h * ‖v‖ ^ 2) (𝓝[>] 0)
      (𝓝 (2 * (a * conj v).re + 0 * ‖v‖ ^ 2)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually (gt_mem_nhds (by linarith : _ < (0 : ℝ))), self_mem_nhdsWithin]
    with h h2 h3
  have h3 : 0 < h := h3
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [norm_add_mul_sq]
  nlinarith [mul_neg_of_pos_of_neg h3 h2]

/-! ### The two choices of `v` at a closest point (615-634) -/

theorem dot_of_near {z v : ℂ} {δ : ℝ} (hδ : 0 < δ) {e : ℂ} (hz : ‖z / δ - e‖ ≤ 1 / 4)
    (hv : ‖v‖ ≤ 2) (he : (e * conj v).re = 1) : 0 < (z * conj v).re := by
  have h1 : z * conj v = δ * (z / δ * conj v) := by
    have : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    field_simp
  rw [h1, re_ofReal_mul]
  refine mul_pos hδ ?_
  have h2 : (z / δ * conj v).re = 1 + ((z / δ - e) * conj v).re := by
    rw [← he, ← add_re]; congr 1; ring
  have h3 : ‖(z / δ - e) * conj v‖ ≤ 1 / 4 * 2 := by
    rw [norm_mul, RCLike.norm_conj]; gcongr
  have h4 := (abs_le.1 ((abs_re_le_norm _).trans h3)).1
  rw [h2]; linarith

/-- (619-622) For all sufficiently small `δ` and every closest point `a = p + τ (x + i y)` at depth
`δ`: `(a - b)·v > 0` for every nearest point `b` on the left graph and `(a - p)·v = x - y < 0`, where
`v = (1, -1)`. For nearest points on the right graph the same holds with `v = (-1, -1)`. -/
theorem nearest_dot_pos (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hr : 0 < r) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x y : ℝ,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p δ (p + τ * (x + y * I)) →
      ((τ * (x + y * I)) * conj (τ * (1 - I))).re = x - y ∧ x - y < 0 ∧
      ((τ * (x + y * I)) * conj (τ * (-1 - I))).re = -x - y ∧ -x - y < 0 ∧
      ∀ b ∈ frontier D, dist (p + τ * (x + y * I)) b = δ → ∀ t ∈ Ioo 0 y₀,
        (b = p + τ * (fm t + t * I) →
          0 < ((p + τ * (x + y * I) - b) * conj (τ * (1 - I))).re) ∧
        (b = p + τ * (fp t + t * I) →
          0 < ((p + τ * (x + y * I) - b) * conj (τ * (-1 - I))).re) := by
  obtain ⟨hτ, hy₀, r₀, hr₀, h⟩ := exists_localBranch hD hB
  have hA := isArcPair_of hB
  have hττ : τ * conj τ = 1 := by rw [mul_conj, normSq_eq_norm_sq, hτ]; simp
  obtain ⟨δ₀, h0, h1⟩ := isMin_sides h hr₀ hr (by norm_num : (0 : ℝ) < 1 / 8) le_rfl one_pos
  have hv1 : ‖τ * (1 - I)‖ ≤ 2 := by
    rw [norm_mul, hτ, one_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_I]; norm_num
  have hv2 : ‖τ * (-1 - I)‖ ≤ 2 := by
    rw [norm_mul, hτ, one_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_one, norm_I]; norm_num
  have hdot : ∀ z u : ℂ, (τ * z) * conj (τ * u) = z * conj u := fun z u ↦ by
    rw [map_mul]; linear_combination (z * conj u) * hττ
  filter_upwards [Ioc_mem_nhdsGT h0, nearest_normal hD hB hr (by norm_num : (0 : ℝ) < 1 / 4)]
    with δ hδ hN x y hxy
  obtain ⟨hg, -⟩ := h1 δ hδ _ ((isClosestAtDepth_frame hτ _).1 hxy)
  have hre : (x + y * I : ℂ).re = x := by simp
  have him : (x + y * I : ℂ).im = y := by simp
  have hy := hg.im_pos
  have hx := hg.re_le
  rw [hre, him] at hx
  rw [him] at hy
  rw [abs_le] at hx
  refine ⟨by rw [hdot]; simp, by linarith [hx.2], by rw [hdot]; simp,
    by linarith [hx.1], fun b hb hbd t ht ↦ ?_⟩
  -- the graphs do not meet
  have hdisj : ∀ s ∈ Ioo 0 y₀, p + τ * (fm t + t * I) = p + τ * (fp s + s * I) → False := by
    intro s hs heq
    have h2 : (fm t + t * I : ℂ) = fp s + s * I := (frame p τ hτ).injective heq
    have h3 := congrArg Complex.im h2
    have h4 := congrArg Complex.re h2
    simp at h3 h4
    subst h3
    exact (hA.lt t ht).ne h4
  have hdisj' : ∀ s ∈ Ioo 0 y₀, p + τ * (fp t + t * I) = p + τ * (fm s + s * I) → False := by
    intro s hs heq
    have h2 : (fp t + t * I : ℂ) = fm s + s * I := (frame p τ hτ).injective heq
    have h3 := congrArg Complex.im h2
    have h4 := congrArg Complex.re h2
    simp at h3 h4
    subst h3
    exact (hA.lt t ht).ne' h4
  obtain ⟨s, hs0, hs1, -, h2⟩ := hN x y hxy b hb hbd
  constructor
  · intro hbl
    rcases h2 with ⟨-, -, h3⟩ | ⟨h3, -⟩
    · refine dot_of_near hδ.1 h3 hv1 ?_
      have := hdot 1 (1 - I)
      rw [mul_one] at this; rw [this]; simp
    · exact (hdisj s ⟨hs0, hs1⟩ (hbl.symm.trans h3)).elim
  · intro hbr
    rcases h2 with ⟨h3, -⟩ | ⟨-, -, h3⟩
    · exact (hdisj' s ⟨hs0, hs1⟩ (hbr.symm.trans h3)).elim
    · refine dot_of_near hδ.1 (e := -τ) (by rwa [sub_neg_eq_add]) hv2 ?_
      have := hdot (-1) (-1 - I)
      rw [mul_neg_one] at this; rw [this]; simp

/-- (619-634) The claim in the proof of the depth lemma. For all sufficiently small `δ` and every
closest point `a` at depth `δ`: if all the nearest boundary points lie on the left graph, then for
`v = (1, -1)` and all sufficiently small `h > 0`, `dist(a + h v, ∂D) > δ` and
`|a + h v - p| < |a - p|`. If all lie on the right graph, the same holds with `v = (-1, -1)`. -/
theorem one_sided_move (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hr : 0 < r) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x y : ℝ,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p δ (p + τ * (x + y * I)) →
      ∀ f v, (f = fm ∧ v = τ * (1 - I) ∨ f = fp ∧ v = τ * (-1 - I)) →
        (∀ b ∈ frontier D, dist (p + τ * (x + y * I)) b = δ →
          ∃ t ∈ Ioo 0 y₀, b = p + τ * (f t + t * I)) →
        ∀ᶠ h : ℝ in 𝓝[>] 0, δ < infDist (p + τ * (x + y * I) + h * v) (frontier D) ∧
          dist (p + τ * (x + y * I) + h * v) p < dist (p + τ * (x + y * I)) p := by
  obtain ⟨hτ, -, r₀, -, h⟩ := exists_localBranch hD hB
  have hne : (frontier D).Nonempty := by
    refine ⟨p + τ * 0, ?_⟩
    have h1 := h.zero_mem_frontier
    rwa [← frontier_frame hτ] at h1
  filter_upwards [nearest_dot_pos hD hB hr] with δ h1 x y hxy f v hfv hall
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1 x y hxy
  have hd : infDist (p + τ * (x + y * I)) (frontier D) = δ := hxy.2.1
  have hneg : ((τ * (x + y * I)) * conj v).re < 0 := by
    rcases hfv with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rwa [a1]
    · rwa [a3]
  filter_upwards [eventually_lt_infDist_move (v := v) isClosed_frontier hne hd fun b hb hbd ↦ by
      obtain ⟨t, ht, hbt⟩ := hall b hb hbd
      rcases hfv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (a5 b hb hbd t ht).1 hbt
      · exact (a5 b hb hbd t ht).2 hbt,
    eventually_norm_move_lt hneg] with s h2 h3
  refine ⟨h2, ?_⟩
  rwa [dist_eq_norm, dist_eq_norm, show p + τ * (x + y * I) + s * v - p =
    τ * (x + y * I) + s * v by ring, add_sub_cancel_left]

/-! ### The estimate in eq:uniformsides (680-685) -/

/-- The mean value theorem on the window `|t - y| ≤ R s`. -/
theorem window_mean_value {f : ℝ → ℝ} {y s R K : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hf : ∀ t ∈ Icc (y - R * s) (y + R * s), DifferentiableAt ℝ f t)
    (hK : ∀ t ∈ Icc (y - R * s) (y + R * s), |deriv f t| ≤ K) {v : ℝ} (hv : |v| ≤ R) :
    |(f (y + s * v) - f y) / s| ≤
      R * sSup ((fun t ↦ |deriv f t|) '' Icc (y - R * s) (y + R * s)) := by
  have hRs : 0 < R * s := by positivity
  have hbdd : BddAbove ((fun t ↦ |deriv f t|) '' Icc (y - R * s) (y + R * s)) :=
    ⟨K, by rintro _ ⟨u, hu, rfl⟩; exact hK u hu⟩
  set M := sSup ((fun t ↦ |deriv f t|) '' Icc (y - R * s) (y + R * s)) with hM
  have hsv : |s * v| ≤ R * s := by
    rw [abs_mul, abs_of_pos hs, mul_comm]; exact mul_le_mul_of_nonneg_right hv hs.le
  have hsv' := abs_le.1 hsv
  have hy : y ∈ Icc (y - R * s) (y + R * s) := ⟨by linarith, by linarith⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (le_csSup hbdd ⟨y, hy, rfl⟩)
  have h1 := (convex_Icc (y - R * s) (y + R * s)).norm_image_sub_le_of_norm_deriv_le (f := f)
    (C := M) hf (fun u hu ↦ le_csSup hbdd ⟨u, hu, rfl⟩) hy
    (y := y + s * v) ⟨by linarith [hsv'.1], by linarith [hsv'.2]⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at h1
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
  calc _ ≤ M * |s * v| := h1
    _ ≤ M * (R * s) := by gcongr
    _ = R * M * s := by ring

/-- eq:uniformsides (680-685), the display itself. The `o(1)` is a sequence `e` independent of `R`
and `v`; for `|v| ≤ R` the error is at most `e_N + R sup_{|t - y_N| ≤ R s_N} |f_±'(t)|`, and the
supremum tends to `0`. Here `δ = T s_N`. -/
theorem uniformsides_bound (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hT : 0 < T)
    (hr : 0 < r) {s : ℕ → ℝ} (hs : ∀ᶠ N in atTop, 0 < s N) (hs0 : Tendsto s atTop (𝓝 0))
    {x y : ℕ → ℝ} (ha : ∀ᶠ N in atTop, IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p
      (T * s N) (p + τ * (x N + y N * I))) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ R > 0,
      ∀ f T', (f = fm ∧ T' = -T ∨ f = fp ∧ T' = T) →
        (∀ᶠ N in atTop, ∀ v, |v| ≤ R → |(f (y N + s N * v) - x N) / s N - T'| ≤
          e N + R * sSup ((fun t ↦ |deriv f t|) '' Icc (y N - R * s N) (y N + R * s N))) ∧
        Tendsto (fun N ↦ sSup ((fun t ↦ |deriv f t|) '' Icc (y N - R * s N) (y N + R * s N)))
          atTop (𝓝 0) := by
  obtain ⟨hτ, hy₀, r₀, hr₀, h⟩ := exists_localBranch hD hB
  have hA := isArcPair_of hB
  obtain ⟨hU, hys⟩ := uniformsides hD hB hT hr hs hs0 ha
  -- the heights tend to `0`
  have hy0 : Tendsto y atTop (𝓝 0) := by
    obtain ⟨w, hwa, hw0, -⟩ := exists_seq hD hB hr (δ := fun N ↦ T * s N)
      (hs.mono fun N hN ↦ mul_pos hT hN) (by simpa using hs0.const_mul T) ha
    refine ((continuous_im.tendsto' 0 0 rfl).comp hw0).congr fun N ↦ ?_
    have h1 : (x N + y N * I : ℂ) = w N := (frame p τ hτ).injective (hwa N)
    rw [Function.comp_apply, ← h1]; simp
  have hwin : ∀ R > 0, ∀ η > 0, ∀ᶠ N in atTop,
      Icc (y N - R * s N) (y N + R * s N) ⊆ Ioo 0 η := by
    intro R hR η hη
    have h1 : Tendsto (fun N ↦ y N + R * s N) atTop (𝓝 0) := by
      simpa using hy0.add (hs0.const_mul R)
    filter_upwards [hs, h1.eventually (gt_mem_nhds hη), hys.eventually_gt_atTop R] with N a1 a2 a3 t ht
    rw [lt_div_iff₀ a1] at a3
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨fun N ↦ max |(fm (y N) - x N) / s N + T| |(fp (y N) - x N) / s N - T|, ?_,
    fun R hR f T' hf ↦ ?_⟩
  · have h1 := (hU 1 one_pos).1.tendsto_at (x := 0) ⟨by norm_num, by norm_num⟩
    have h2 := (hU 1 one_pos).2.tendsto_at (x := 0) ⟨by norm_num, by norm_num⟩
    simp only [mul_zero, add_zero] at h1 h2
    have h3 := (h2.add_const T).abs.max (h1.sub_const T).abs
    simpa using h3
  have hfmem : f ∈ ({fm, fp} : Set (ℝ → ℝ)) := by
    rcases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have hflat : Flat f := by
    rcases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact h.flat_left
    · exact h.flat_right
  have hsmall : ∀ ε > 0, ∀ᶠ N in atTop, ∀ t ∈ Icc (y N - R * s N) (y N + R * s N),
      DifferentiableAt ℝ f t ∧ |deriv f t| ≤ ε := by
    intro ε hε
    obtain ⟨η, hη, h1⟩ := hflat.abs_deriv_le hε
    filter_upwards [hwin R hR (min η y₀) (by positivity)] with N h2 t ht
    have h3 := h2 ht
    exact ⟨hA.differentiableAt hfmem ⟨h3.1, h3.2.trans_le (min_le_right _ _)⟩,
      h1 t ⟨h3.1, h3.2.trans_le (min_le_left _ _)⟩⟩
  constructor
  · filter_upwards [hs, hsmall 1 one_pos] with N a1 a2 v hv
    have h1 := window_mean_value a1 hR (fun t ht ↦ (a2 t ht).1) (fun t ht ↦ (a2 t ht).2) hv
    have h2 : (f (y N + s N * v) - x N) / s N - T' =
        ((f (y N) - x N) / s N - T') + (f (y N + s N * v) - f (y N)) / s N := by ring
    rw [h2]
    refine (abs_add_le _ _).trans (add_le_add ?_ h1)
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [sub_neg_eq_add]; exact le_max_left _ _
    · exact le_max_right _ _
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hs, hsmall (ε / 2) (half_pos hε)] with N a1 a2
    have hRs : 0 < R * s N := by positivity
    have hne : ((fun t ↦ |deriv f t|) '' Icc (y N - R * s N) (y N + R * s N)).Nonempty :=
      ⟨_, y N, ⟨by linarith, by linarith⟩, rfl⟩
    have h1 : sSup ((fun t ↦ |deriv f t|) '' Icc (y N - R * s N) (y N + R * s N)) ≤ ε / 2 :=
      csSup_le hne (by rintro _ ⟨t, ht, rfl⟩; exact (a2 t ht).2)
    have h2 : 0 ≤ sSup ((fun t ↦ |deriv f t|) '' Icc (y N - R * s N) (y N + R * s N)) :=
      Real.sSup_nonneg (by rintro _ ⟨t, ht, rfl⟩; exact abs_nonneg _)
    rw [dist_zero_right, Real.norm_of_nonneg h2]
    linarith

end AKMW.Geometry

end
