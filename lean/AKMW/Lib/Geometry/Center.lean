module

public import AKMW.Defs.Scale
public import AKMW.Lib.Geometry.Depth
public import AKMW.Lib.Limit.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The distance of the centers from the singularity (130-141, 771-780)
-/

open Filter Topology Set Metric Complex
open scoped ComplexConjugate

public section

namespace AKMW.Geometry

variable {D : Set ℂ} {p τ : ℂ} {fm fp : ℝ → ℝ} {y₀ r : ℝ}

/-- A sequence of closest points at depths `δ N → 0`, in coordinates: L1 along the sequence. -/
theorem exists_seq (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hr : 0 < r)
    {δ : ℕ → ℝ} (hδ : ∀ᶠ N in atTop, 0 < δ N) (hδ0 : Tendsto δ atTop (𝓝 0)) {a : ℕ → ℂ}
    (ha : ∀ᶠ N in atTop, IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (δ N) (a N)) :
    ∃ w : ℕ → ℂ, (∀ N, a N = p + τ * w N) ∧ Tendsto w atTop (𝓝 0) ∧
      ∀ ε, 0 < ε → ε ≤ 1 / 8 → ∀ y₁ > 0, ∀ᶠ N in atTop,
        Good ((fun w ↦ p + τ * w) ⁻¹' D) fm fp y₁ ε (w N) ∧
        infDist (w N) (frontier ((fun w ↦ p + τ * w) ⁻¹' D)) = δ N ∧
        δ N ≤ 2 * ε * (w N).im ∧ |fp (w N).im - (w N).re - δ N| ≤ ε * δ N ∧
        |fm (w N).im - (w N).re + δ N| ≤ ε * δ N ∧
        ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)), infDist (w N) (arc f y₁) = δ N := by
  obtain ⟨hτ, -, r₀, hr₀, h⟩ := exists_localBranch hD hB
  choose w hw using fun N ↦ exists_frame (p := p) hτ (a N)
  refine ⟨w, hw, ?_, fun ε hε hε1 y₁ hy₁ ↦ ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ρ hρ
    obtain ⟨δ₀, h0, h1⟩ := h.norm_lt_of_isMin hr₀ hr hρ
    filter_upwards [ha, hδ, hδ0.eventually (ge_mem_nhds h0)] with N a1 a2 a3
    rw [hw, isClosestAtDepth_frame hτ] at a1
    rw [dist_zero_right]
    exact h1 _ ⟨a2, a3⟩ _ a1
  · obtain ⟨δ₀, h0, h1⟩ := isMin_sides h hr₀ hr hε hε1 hy₁
    filter_upwards [ha, hδ, hδ0.eventually (ge_mem_nhds h0)] with N a1 a2 a3
    rw [hw, isClosestAtDepth_frame hτ] at a1
    obtain ⟨b1, b2⟩ := h1 _ ⟨a2, a3⟩ _ a1
    exact ⟨b1, a1.2.2.1, b2⟩

/-- (771-775) For any depths `δ N → 0`: `f₊ - f₋ ~ 2 δ` at the height `y` of the center,
`|a - p| ~ y`, and `|a - p| ~ (2 δ / A)^{1/m}`; moreover `δ = o(|a - p|)`. -/
theorem center_asymptotics (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hr : 0 < r)
    {A m : ℝ} (hA : 0 < A) (hm : 1 < m)
    (hw : Tendsto (fun y ↦ (fp y - fm y) / (A * y ^ m)) (𝓝[>] 0) (𝓝 1))
    {δ : ℕ → ℝ} (hδ : ∀ᶠ N in atTop, 0 < δ N) (hδ0 : Tendsto δ atTop (𝓝 0)) {a : ℕ → ℂ}
    (ha : ∀ᶠ N in atTop, IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (δ N) (a N)) :
    ∃ y : ℕ → ℝ, (∀ᶠ N in atTop, 0 < y N) ∧ Tendsto y atTop (𝓝 0) ∧
      Tendsto (fun N ↦ (fp (y N) - fm (y N)) / (2 * δ N)) atTop (𝓝 1) ∧
      Tendsto (fun N ↦ A * y N ^ m / (2 * δ N)) atTop (𝓝 1) ∧
      Tendsto (fun N ↦ dist (a N) p / y N) atTop (𝓝 1) ∧
      Tendsto (fun N ↦ dist (a N) p / (2 * δ N / A) ^ (1 / m)) atTop (𝓝 1) ∧
      Tendsto (fun N ↦ δ N / dist (a N) p) atTop (𝓝 0) := by
  obtain ⟨hτ, -, -⟩ := exists_localBranch hD hB
  obtain ⟨w, hwa, hw0, hs⟩ := exists_seq hD hB hr hδ hδ0 ha
  have hd : ∀ N, dist (a N) p = ‖w N‖ := fun N ↦ by rw [hwa, dist_frame_tip hτ]
  have hpos : ∀ᶠ N in atTop, 0 < (w N).im :=
    (hs (1 / 8) (by norm_num) le_rfl 1 one_pos).mono fun N h ↦ h.1.im_pos
  have hy0 : Tendsto (fun N ↦ (w N).im) atTop (𝓝 0) := by
    exact (continuous_im.tendsto' 0 0 rfl).comp hw0
  have h1 : Tendsto (fun N ↦ (fp (w N).im - fm (w N).im) / (2 * δ N)) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hδ, hs (min (ε / 2) (1 / 8)) (by positivity) (min_le_right _ _) 1 one_pos]
      with N b1 b9
    obtain ⟨-, -, -, b2, b3, -⟩ := b9
    have h2 : min (ε / 2) (1 / 8) * δ N ≤ ε / 2 * δ N := by gcongr; exact min_le_left _ _
    rw [abs_le] at b2 b3
    rw [Real.dist_eq, div_sub_one (by positivity), abs_div, abs_of_pos (by positivity : 0 < 2 * δ N),
      div_lt_iff₀ (by positivity), abs_lt]
    constructor <;> nlinarith [b2.1, b2.2, b3.1, b3.2, mul_pos hε b1]
  have h2 : Tendsto (fun N ↦ (fp (w N).im - fm (w N).im) / (A * (w N).im ^ m)) atTop (𝓝 1) :=
    hw.comp (tendsto_nhdsWithin_iff.2 ⟨hy0, hpos⟩)
  have h3 : Tendsto (fun N ↦ A * (w N).im ^ m / (2 * δ N)) atTop (𝓝 1) := by
    have h4 := h1.div h2 one_ne_zero
    rw [div_one] at h4
    refine h4.congr' ?_
    filter_upwards [hδ, hpos, h2.eventually_ne one_ne_zero] with N b1 b2 b3
    have b4 : fp (w N).im - fm (w N).im ≠ 0 := fun h ↦ b3 (by rw [h, zero_div])
    have b5 : (w N).im ^ m ≠ 0 := (Real.rpow_pos_of_pos b2 m).ne'
    simp only [Pi.div_apply]
    field_simp
  have h4 : Tendsto (fun N ↦ dist (a N) p / (w N).im) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hpos, hs (min (ε / 2) (1 / 8)) (by positivity) (min_le_right _ _) 1 one_pos]
      with N b1 b9
    obtain ⟨b2, -⟩ := b9
    have h5 : min (ε / 2) (1 / 8) * (w N).im ≤ ε / 2 * (w N).im := by
      gcongr; exact min_le_left _ _
    have h6 := norm_le_re_im (w N)
    have h7 := (le_abs_self _).trans (abs_im_le_norm (w N))
    have h8 := b2.re_le
    rw [abs_of_pos b1] at h6
    rw [hd, Real.dist_eq, div_sub_one b1.ne', abs_div, abs_of_pos b1, div_lt_iff₀ b1, abs_lt]
    constructor <;> nlinarith [mul_pos hε b1]
  have h5 : Tendsto (fun N ↦ dist (a N) p / (2 * δ N / A) ^ (1 / m)) atTop (𝓝 1) := by
    have h6 := h4.mul (h3.rpow_const (p := 1 / m) (Or.inl one_ne_zero))
    rw [Real.one_rpow, one_mul] at h6
    refine h6.congr' ?_
    filter_upwards [hδ, hpos] with N b1 b2
    have b3 : A * (w N).im ^ m / (2 * δ N) = (w N).im ^ m / (2 * δ N / A) := by field_simp
    have b4 : ((w N).im ^ m) ^ (1 / m) = (w N).im := by
      rw [← Real.rpow_mul b2.le, mul_one_div_cancel (by linarith), Real.rpow_one]
    rw [b3, Real.div_rpow (Real.rpow_nonneg b2.le _) (by positivity), b4]
    have b5 : (2 * δ N / A) ^ (1 / m) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp
  refine ⟨fun N ↦ (w N).im, hpos, hy0, h1, h3, h4, h5, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hpos, hδ, hs (min (ε / 4) (1 / 8)) (by positivity) (min_le_right _ _) 1 one_pos]
    with N b1 b2 b9
  obtain ⟨-, -, b3, -⟩ := b9
  have h6 := (le_abs_self _).trans (abs_im_le_norm (w N))
  have h7 : 0 < ‖w N‖ := b1.trans_le h6
  rw [hd, dist_zero_right, Real.norm_of_nonneg (by positivity), div_lt_iff₀ h7]
  have h8 : 2 * min (ε / 4) (1 / 8) * (w N).im ≤ 2 * (ε / 4) * (w N).im := by
    gcongr; exact min_le_left _ _
  nlinarith [mul_pos hε h7]

/-- N05 (130-141, 771-780). `m = 2` gives `N^{-1/4}` and `m = 3/2` gives `N^{-1/3}`. -/
theorem center_distance (hD : IsClosed D) {c : ℝ} (hc : 0 < c)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) {T : ℝ} (hT : 0 < T)
    {A m : ℝ} (hA : 0 < A) (hm : 1 < m)
    (hw : Tendsto (fun y ↦ (fp y - fm y) / (A * y ^ m)) (𝓝[>] 0) (𝓝 1))
    (hr : 0 < r) {a : ℕ → ℂ} (ha : ∀ᶠ N in atTop,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (T * scale c N) (a N)) :
    Tendsto (fun N ↦ dist (a N) p / (2 * T * scale c N / A) ^ (1 / m)) atTop (𝓝 1) ∧
    Tendsto (fun N ↦ scale c N / dist (a N) p) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / (2 * m)) * dist (a N) p) atTop
      (𝓝 ((2 * T / (A * Real.sqrt c)) ^ (1 / m))) := by
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < T * scale c N :=
    (eventually_gt_atTop 0).mono fun N hN ↦ mul_pos hT (Limit.scale_pos hc hN)
  have h0 : Tendsto (fun N ↦ T * scale c N) atTop (𝓝 0) := by
    simpa using (Limit.tendsto_scale hc).const_mul T
  obtain ⟨-, -, -, -, -, -, h1, h2⟩ := center_asymptotics hD hB hr hA hm hw hpos h0 ha
  have h1' : Tendsto (fun N ↦ dist (a N) p / (2 * T * scale c N / A) ^ (1 / m)) atTop (𝓝 1) := by
    simpa only [mul_assoc] using h1
  refine ⟨h1', ?_, ?_⟩
  · have h3 := h2.div_const T
    rw [zero_div] at h3
    exact h3.congr fun N ↦ by rw [mul_div_assoc, mul_div_cancel_left₀ _ hT.ne']
  · have h3 := h1'.mul_const ((2 * T / (A * Real.sqrt c)) ^ (1 / m))
    rw [one_mul] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hc' := Real.sqrt_pos.2 hc
    have hs := Real.sqrt_pos.2 hN'
    have h4 : 2 * T * scale c N / A = 2 * T / (A * Real.sqrt c) / Real.sqrt N := by
      rw [scale, Real.sqrt_mul hN'.le]; field_simp
    have h5 : Real.sqrt N ^ (1 / m) = (N : ℝ) ^ (1 / (2 * m)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN'.le]; congr 1; field_simp
    rw [h4, Real.div_rpow (by positivity) hs.le, h5]
    have h6 : (N : ℝ) ^ (1 / (2 * m)) ≠ 0 := (Real.rpow_pos_of_pos hN' _).ne'
    have h7 : (2 * T / (A * Real.sqrt c)) ^ (1 / m) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp

end AKMW.Geometry

end
