module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import AKMW.Lib.Geometry.Mass
public import AKMW.Lib.Geometry.Regular

/-!
# Expected numbers of particles near a boundary point (101-108)

`N σ(B_{R s_N}(p))` tends to `1/2` at a regular point (`R = 1`) and to `0` at a cusp or double
point.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal symmDiff

public section

namespace AKMW.Geometry

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- Rescaling of area: `N c · area (D ∩ B_{R s_N}(p)) = area (D_N ∩ B_R)`. -/
theorem area_rescaled {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 0 < N) (a : ℂ) (θ R : ℝ) :
    (N : ℝ≥0∞) * ENNReal.ofReal c * area (D ∩ ball a (R * scale c N)) =
      area (rescaledSet D a (scale c N) θ ∩ ball 0 R) := by
  have hs := Limit.scale_pos hc hN
  have hs2 := Limit.mul_scale_sq hc hN
  have h1 : area.map (chart a (scale c N) θ) (D ∩ ball a (R * scale c N)) =
      area (chart a (scale c N) θ ⁻¹' (D ∩ ball a (R * scale c N))) :=
    (Limit.chartHomeo a hs.ne' θ).toMeasurableEquiv.map_apply _
  rw [Limit.map_chart_area a hs.ne'] at h1
  have h2 : chart a (scale c N) θ ⁻¹' (D ∩ ball a (R * scale c N)) =
      rescaledSet D a (scale c N) θ ∩ ball 0 R := by
    ext z
    refine and_congr Iff.rfl ?_
    rw [mem_ball, dist_eq_norm, Limit.norm_chart_sub_center a hs.le, mem_ball_zero_iff,
      mul_comm, mul_lt_mul_iff_left₀ hs]
  rw [← h2, ← h1, Measure.smul_apply, smul_eq_mul]
  congr 1
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN'.le]
  congr 1
  field_simp at hs2 ⊢
  linarith

/-- If `m N` is squeezed between `(1 ± ε) x N` for every `ε`, it has the same limit. -/
theorem tendsto_of_squeeze_mul {x m : ℕ → ℝ≥0∞} {L : ℝ≥0∞} (hL : L ≠ ∞) (hx : Tendsto x atTop (𝓝 L))
    (h : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ᶠ N in atTop,
      ENNReal.ofReal (1 - ε) * x N ≤ m N ∧ m N ≤ ENNReal.ofReal (1 + ε) * x N) :
    Tendsto m atTop (𝓝 L) := by
  have key : ∀ κ : ℝ, Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (1 + κ * ε) * L) (𝓝[>] 0) (𝓝 L) := by
    intro κ
    have h1 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (1 + κ * ε)) (𝓝[>] 0) (𝓝 1) := by
      have : Continuous fun ε : ℝ ↦ ENNReal.ofReal (1 + κ * ε) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have h2 := this.tendsto 0
      rw [mul_zero, add_zero, ENNReal.ofReal_one] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hL)
  have hx' : ∀ κ : ℝ, Tendsto (fun N ↦ ENNReal.ofReal κ * x N) atTop (𝓝 (ENNReal.ofReal κ * L)) :=
    fun κ ↦ ENNReal.Tendsto.const_mul hx (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨ε, h1, h2⟩ := (((key (-1)).eventually (lt_mem_nhds hb)).and
      (Ioo_mem_nhdsGT one_pos)).exists
    filter_upwards [(hx' (1 - ε)).eventually (lt_mem_nhds (by convert h1 using 3; ring)), h ε h2]
      with N a1 a2
    exact a1.trans_le a2.1
  · obtain ⟨ε, h1, h2⟩ := (((key 1).eventually (gt_mem_nhds hb)).and
      (Ioo_mem_nhdsGT one_pos)).exists
    filter_upwards [(hx' (1 + ε)).eventually (gt_mem_nhds (by convert h1 using 3; ring)), h ε h2]
      with N a1 a2
    exact a2.2.trans_lt a1

/-- The number of particles in a microscopic disc is the area of the rescaled droplet there, in the
limit. -/
theorem count_tendsto (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (hp : p ∈ frontier D)
    (hc : 0 < fieldLap Q p) (θ : ℝ) {R : ℝ} {L : ℝ≥0∞} (hL : L ≠ ∞)
    (h : Tendsto (fun N ↦ area (rescaledSet D p (scale (fieldLap Q p) N) θ ∩ ball 0 R)) atTop
      (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ≥0∞) * σ (ball p (R * scale (fieldLap Q p) N))) atTop (𝓝 L) := by
  refine tendsto_of_squeeze_mul hL h fun ε hε ↦ ?_
  obtain ⟨ρ, hρ, h1⟩ := sigma_bounds hset hp hc hε.1
  have h2 : Tendsto (fun N ↦ R * scale (fieldLap Q p) N) atTop (𝓝 0) := by
    simpa using (Limit.tendsto_scale hc).const_mul R
  filter_upwards [h2.eventually (ge_mem_nhds hρ), eventually_gt_atTop 0] with N a1 a2
  obtain ⟨b1, b2⟩ := h1 _ measurableSet_ball (ball_subset_ball a1)
  rw [← area_rescaled hc a2 p θ R]
  rw [ENNReal.ofReal_mul (by linarith [hε.2])] at b1
  rw [ENNReal.ofReal_mul (by linarith [hε.1])] at b2
  constructor
  · calc _ = (N : ℝ≥0∞) * (ENNReal.ofReal (1 - ε) * ENNReal.ofReal (fieldLap Q p) *
        area (D ∩ ball p (R * scale (fieldLap Q p) N))) := by ring
      _ ≤ _ := by gcongr
  · calc _ ≤ (N : ℝ≥0∞) * (ENNReal.ofReal (1 + ε) * ENNReal.ofReal (fieldLap Q p) *
        area (D ∩ ball p (R * scale (fieldLap Q p) N))) := by gcongr
      _ = _ := by ring

/-- `area (A ∩ B)` follows `area (S ∩ B)` when the symmetric difference is small. -/
theorem tendsto_area_inter {A : ℕ → Set ℂ} {S : Set ℂ} {R : ℝ}
    (h : Tendsto (fun N ↦ area ((A N ∆ S) ∩ ball 0 R)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ area (A N ∩ ball 0 R)) atTop (𝓝 (area (S ∩ ball 0 R))) := by
  have hfin : ∀ T : Set ℂ, area (T ∩ ball 0 R) ≠ ∞ := fun T ↦
    measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne
  have h1 : ∀ N, area (S ∩ ball 0 R) - area ((A N ∆ S) ∩ ball 0 R) ≤ area (A N ∩ ball 0 R) := by
    intro N
    rw [tsub_le_iff_right]
    refine (measure_mono fun z hz ↦ ?_).trans (measure_union_le _ _)
    by_cases hA : z ∈ A N
    · exact Or.inl ⟨hA, hz.2⟩
    · exact Or.inr ⟨Or.inr ⟨hz.1, hA⟩, hz.2⟩
  have h2 : ∀ N, area (A N ∩ ball 0 R) ≤ area (S ∩ ball 0 R) + area ((A N ∆ S) ∩ ball 0 R) := by
    intro N
    refine (measure_mono fun z hz ↦ ?_).trans (measure_union_le _ _)
    by_cases hS : z ∈ S
    · exact Or.inl ⟨hS, hz.2⟩
    · exact Or.inr ⟨Or.inl ⟨hz.1, hS⟩, hz.2⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_ h1 h2
  · simpa using ENNReal.Tendsto.sub tendsto_const_nhds h (Or.inl (hfin S))
  · simpa using tendsto_const_nhds.add h

/-- Half of the unit disc has area `1/2`, for `dA = dx dy / π`. -/
theorem area_half_disc : area (strip (Iic 0) ∩ ball 0 1) = 1 / 2 := by
  have hb : area (ball (0 : ℂ) 1) = 1 := by
    rw [area, Measure.smul_apply, Complex.volume_ball, smul_eq_mul, ENNReal.ofReal_one, one_pow,
      one_mul, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    simp [Real.pi_ne_zero]
  have hm : ∀ T : Set ℝ, MeasurableSet T → MeasurableSet (strip T ∩ ball 0 1) := fun T hT ↦
    (hT.preimage measurable_re).inter measurableSet_ball
  have hneg : area (strip (Ici 0) ∩ ball 0 1) = area (strip (Iic 0) ∩ ball 0 1) := by
    rw [← Measure.measure_preimage_neg]
    congr 1; ext z
    change (0 ≤ (-z).re ∧ -z ∈ ball (0 : ℂ) 1) ↔ (z.re ≤ 0 ∧ z ∈ ball (0 : ℂ) 1)
    simp
  have hio : area (strip (Ioi 0) ∩ ball 0 1) = area (strip (Ici 0) ∩ ball 0 1) := by
    refine le_antisymm (measure_mono fun z hz ↦ ⟨(show 0 < z.re from hz.1).le, hz.2⟩) ?_
    calc _ ≤ area ((strip (Ioi 0) ∩ ball 0 1) ∪ {z : ℂ | z.re = 0}) := by
          refine measure_mono fun z hz ↦ ?_
          rcases (show 0 ≤ z.re from hz.1).eq_or_lt with h | h
          · exact Or.inr h.symm
          · exact Or.inl ⟨h, hz.2⟩
      _ ≤ _ := measure_union_le _ _
      _ = _ := by rw [area_re_eq, add_zero]
  have hsum : area (strip (Iic 0) ∩ ball 0 1) + area (strip (Ioi 0) ∩ ball 0 1) = 1 := by
    rw [← measure_union _ (hm _ measurableSet_Ioi), ← hb]
    · congr 1; ext z
      constructor
      · rintro (h | h) <;> exact h.2
      · intro h
        rcases le_or_gt z.re 0 with h1 | h1
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h1, h⟩
    · rw [Set.disjoint_left]
      rintro z ⟨h1, -⟩ ⟨h2, -⟩
      exact absurd (show 0 < z.re from h2) (not_lt.2 h1)
  rw [hio, hneg, ← two_mul] at hsum
  rw [one_div]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])

/-- N02 (101). -/
theorem regular_count (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (hp : p ∈ frontier D)
    (hc : 0 < fieldLap Q p) {n : ℂ} (hn : IsC1BoundaryPoint D p n) :
    Tendsto (fun N : ℕ ↦ (N : ℝ≥0∞) * σ (ball p (scale (fieldLap Q p) N))) atTop (𝓝 (1 / 2)) := by
  have hθ : exp (arg n * I) = n := by
    have := norm_mul_exp_arg_mul_I n
    rwa [hn.1, ofReal_one, one_mul] at this
  have h1 := tendsto_area_inter (regular_area hc hn hθ 1)
  rw [area_half_disc] at h1
  simpa using count_tendsto hset hp hc (arg n) (by simp) h1

/-- (105-106) `D` has density zero at a cusp or double point: near the tip it lies in arbitrarily
thin double cones about the tangent. -/
theorem abs_re_le_near_tip {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ w : ℂ, ‖w‖ < ρ → p + τ * w ∈ D → |w.re| ≤ ε * |w.im| := by
  have key : ∀ {f g : ℝ → ℝ} {y : ℝ}, IsArcPair f g y → ∃ η > 0, ∀ t ∈ Icc 0 η, ∀ x,
      f t ≤ x → x ≤ g t → |x| ≤ ε * t := by
    intro f g y h
    obtain ⟨η₁, h1, h2⟩ :=
      (flat_of_contDiffOn h.pos h.smooth_left h.left_zero h.left_deriv).abs_le hε
    obtain ⟨η₂, h3, h4⟩ :=
      (flat_of_contDiffOn h.pos h.smooth_right h.right_zero h.right_deriv).abs_le hε
    refine ⟨min η₁ η₂, by positivity, fun t ht x hx hx' ↦ ?_⟩
    have a1 := abs_le.1 (h2 t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩)
    have a2 := abs_le.1 (h4 t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩)
    exact abs_le.2 ⟨by linarith [a1.1], by linarith [a2.2]⟩
  have hball : ∀ {r : ℝ} {w : ℂ}, ‖τ‖ = 1 → ‖w‖ < r → p + τ * w ∈ ball p r := fun hτ hw ↦ by
    rwa [mem_ball, dist_frame_tip hτ]
  have htip : ∀ {w : ℂ}, ‖τ‖ = 1 → p + τ * w = p → w = 0 := fun hτ hw ↦ by
    rwa [← dist_eq_zero, dist_frame_tip hτ, norm_eq_zero] at hw
  rcases hB with ⟨hτ, hA, r, hr, h⟩ | ⟨hτ, hA, gm, gp, y₁, hA', r, hr, h⟩
  · obtain ⟨η, hη, h1⟩ := key hA
    refine ⟨min r η, by positivity, fun w hw hD ↦ ?_⟩
    have hwη : |w.im| < η := (abs_im_le_norm w).trans_lt (hw.trans_le (min_le_right _ _))
    have h2 := (Set.ext_iff.1 h (p + τ * w)).1 ⟨hD, hball hτ (hw.trans_le (min_le_left _ _))⟩
    rcases h2.1 with h3 | h3
    · rw [htip hτ h3]; simp
    · obtain ⟨a1, -, a3, a4⟩ := (frame_mem_branch hτ w).1 h3
      rw [abs_of_pos a1] at hwη ⊢
      exact h1 _ ⟨a1.le, hwη.le⟩ _ a3 a4
  · obtain ⟨η, hη, h1⟩ := key hA
    obtain ⟨η', hη', h1'⟩ := key hA'
    refine ⟨min r (min η η'), by positivity, fun w hw hD ↦ ?_⟩
    have hwη : |w.im| < min η η' := (abs_im_le_norm w).trans_lt (hw.trans_le (min_le_right _ _))
    have h2 := (Set.ext_iff.1 h (p + τ * w)).1 ⟨hD, hball hτ (hw.trans_le (min_le_left _ _))⟩
    rcases h2.1 with (h3 | h3) | h3
    · rw [htip hτ h3]; simp
    · obtain ⟨a1, -, a3, a4⟩ := (frame_mem_branch hτ w).1 h3
      rw [abs_of_pos a1] at hwη ⊢
      exact h1 _ ⟨a1.le, hwη.le.trans (min_le_left _ _)⟩ _ a3 a4
    · obtain ⟨a1, -, a3, a4⟩ := (frame_mem_branch_neg hτ w).1 h3
      rw [← abs_neg, abs_of_pos a1] at hwη
      rw [← abs_neg w.im, abs_of_pos a1, ← abs_neg w.re]
      exact h1' _ ⟨a1.le, hwη.le.trans (min_le_right _ _)⟩ _ a3 a4

/-- N03 (105-108). -/
theorem singular_count (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (hp : p ∈ frontier D)
    (hc : 0 < fieldLap Q p) {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (R : ℝ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ≥0∞) * σ (ball p (R * scale (fieldLap Q p) N))) atTop (𝓝 0) := by
  have hτ : ‖τ‖ = 1 := hB.elim (fun h ↦ h.1) fun h ↦ h.1
  have hθ : exp (arg τ * I) = τ := by
    have := norm_mul_exp_arg_mul_I τ
    rwa [hτ, ofReal_one, one_mul] at this
  refine count_tendsto hset hp hc (arg τ) ENNReal.zero_ne_top ?_
  have key : AgreeAway atTop (fun N ↦ rescaledSet D p (scale (fieldLap Q p) N) (arg τ))
      fun z ↦ |z.re| := by
    intro R hR ε hε
    obtain ⟨ρ, hρ, h1⟩ := abs_re_le_near_tip hB (by positivity : 0 < ε / (2 * R))
    have h2 : Tendsto (fun N ↦ scale (fieldLap Q p) N * R) atTop (𝓝 0) := by
      simpa using (Limit.tendsto_scale hc).mul_const R
    filter_upwards [h2.eventually (gt_mem_nhds hρ), eventually_gt_atTop 0] with N a1 a2 z hz
    have hs := Limit.scale_pos hc a2
    refine ⟨fun h3 ↦ absurd (abs_nonneg z.re) (not_le.2 (by linarith)), fun h3 h4 ↦ ?_⟩
    have h4 : chart p (scale (fieldLap Q p) N) (arg τ) z ∈ D := h4
    set s := scale (fieldLap Q p) N
    rw [chart, hθ, show p + s * τ * z = p + τ * (s * z) by ring] at h4
    have h5 := h1 (s * z) (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
      exact lt_of_le_of_lt (by gcongr) a1) h4
    rw [re_ofReal_mul, im_ofReal_mul, abs_mul, abs_mul, abs_of_pos hs] at h5
    have h6 : s * |z.re| ≤ s * (ε / 2) := by
      calc _ ≤ ε / (2 * R) * (s * |z.im|) := h5
        _ ≤ ε / (2 * R) * (s * R) := by gcongr; exact (abs_im_le_norm z).trans hz
        _ = _ := by field_simp
    have h7 := le_of_mul_le_mul_left h6 hs
    linarith
  have hz : {z : ℂ | |z.re| ≤ 0} = {z : ℂ | z.re = 0} := by ext z; exact abs_nonpos_iff (a := z.re)
  have h0 : {z : ℂ | |z.re| = 0} = {z : ℂ | z.re = 0} := by ext z; exact abs_eq_zero (a := z.re)
  have h1 := tendsto_area_inter (key.tendsto_area (by fun_prop) (by rw [h0, area_re_eq]) R)
  rwa [hz, measure_mono_null inter_subset_left (area_re_eq 0)] at h1

end AKMW.Geometry

end
