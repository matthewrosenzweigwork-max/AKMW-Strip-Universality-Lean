module

public import AKMW.Lib.Geometry.Good
import TauCeti.Topology.Frontier

/-!
# The depth lemma in coordinates (587-650)

The route is the printed one: a point of the branch in the interior of `E` can be moved along the
segment to the tip until its depth is `δ`; a closest point tends to the tip; if one of the arcs
were farther than `δ`, the point could be moved down and away from the other arc. For this last
step an explicit inequality (`sq_lt_of_move`) replaces the printed compactness argument (623-631).
-/

open Filter Topology Set Metric Complex

public section

namespace AKMW.Geometry

variable {E : Set ℂ} {fm fp : ℝ → ℝ} {r₀ y₀ y₁ ε δ r : ℝ} {w : ℂ}

namespace LocalBranch

theorem infDist_zero (h : LocalBranch E fm fp r₀) : infDist 0 (frontier E) = 0 :=
  infDist_zero_of_mem h.zero_mem_frontier

/-- Following the segment to the tip (634-637): it contains a point of the branch at depth `δ`. -/
theorem exists_on_segment (h : LocalBranch E fm fp r₀) (hw : ‖w‖ < r₀) (hi : 0 < w.im)
    (hE : w ∈ E) (hδ : 0 < δ) (hd : δ ≤ infDist w (frontier E)) :
    ∃ v : ℂ, ‖v‖ ≤ ‖w‖ ∧ 0 < v.im ∧ v.im ≤ w.im ∧ fm v.im ≤ v.re ∧ v.re ≤ fp v.im ∧
      infDist v (frontier E) = δ := by
  set φ : ℝ → ℝ := fun t ↦ infDist ((t : ℂ) * w) (frontier E) with hφ
  have hc : Continuous φ := (continuous_infDist_pt _).comp (by fun_prop)
  have h0 : φ 0 = 0 := by simp [hφ, h.infDist_zero]
  have h1 : δ ≤ φ 1 := by simpa [hφ] using hd
  have hK : IsCompact (Icc (0 : ℝ) 1 ∩ φ ⁻¹' {δ}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  have hne : (Icc (0 : ℝ) 1 ∩ φ ⁻¹' {δ}).Nonempty := by
    obtain ⟨t, ht, h2⟩ := intermediate_value_Icc zero_le_one hc.continuousOn ⟨h0.trans_le hδ.le, h1⟩
    exact ⟨t, ht, h2⟩
  obtain ⟨t, ⟨ht, hte⟩, hmax⟩ := hK.exists_isGreatest hne
  have hte : φ t = δ := hte
  have ht0 : 0 < t := ht.1.lt_of_ne fun h2 ↦ by rw [← h2, h0] at hte; exact hδ.ne hte
  have hge : ∀ u ∈ Icc t 1, δ ≤ φ u := by
    intro u hu
    by_contra hlt
    push Not at hlt
    obtain ⟨v, hv, h2⟩ := intermediate_value_Icc hu.2 hc.continuousOn ⟨hlt.le, h1⟩
    have h3 : v ≤ t := hmax ⟨⟨ht.1.trans (hu.1.trans hv.1), hv.2⟩, h2⟩
    have h4 : u = t := le_antisymm (hv.1.trans h3) hu.1
    rw [h4, hte] at hlt
    exact lt_irrefl _ hlt
  have hpre : IsPreconnected ((fun u : ℝ ↦ (u : ℂ) * w) '' Icc t 1) :=
    isPreconnected_Icc.image _ (by fun_prop)
  have hmem : (t : ℂ) * w ∈ E := by
    by_contra hn
    obtain ⟨z, ⟨u, hu, rfl⟩, hz⟩ := hpre.inter_frontier_nonempty
      ⟨_, ⟨1, ⟨ht.2, le_rfl⟩, rfl⟩, by simpa using hE⟩ ⟨_, ⟨t, ⟨le_rfl, ht.2⟩, rfl⟩, hn⟩
    have h2 := hge u hu
    rw [hφ] at h2
    simp only [infDist_zero_of_mem hz] at h2
    exact hδ.not_ge h2
  have hn : ‖(t : ℂ) * w‖ ≤ ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have him : 0 < ((t : ℂ) * w).im := by simpa using mul_pos ht0 hi
  obtain ⟨a1, a2⟩ := (h.mem_iff_of_pos (hn.trans_lt hw) him).1 hmem
  exact ⟨_, hn, him, by simpa using mul_le_of_le_one_left hi.le ht.2, a1, a2, hte⟩

/-- The point of height `y` on the graph of `(f₊ + f₋)/2`. -/
@[expose] noncomputable def _root_.AKMW.Geometry.mid (fm fp : ℝ → ℝ) (y : ℝ) : ℂ :=
  (((fm y + fp y) / 2 : ℝ) : ℂ) + y * I

theorem _root_.AKMW.Geometry.mid_re (y : ℝ) : (mid fm fp y).re = (fm y + fp y) / 2 := by
  simp [mid]

theorem _root_.AKMW.Geometry.mid_im (y : ℝ) : (mid fm fp y).im = y := by simp [mid]

theorem exists_norm_mid_le (h : LocalBranch E fm fp r₀) :
    ∃ η > 0, ∀ y ∈ Icc 0 η, ‖mid fm fp y‖ ≤ 2 * y := by
  obtain ⟨η₁, h1, h2⟩ := h.flat_left.abs_le one_pos
  obtain ⟨η₂, h3, h4⟩ := h.flat_right.abs_le one_pos
  refine ⟨min η₁ η₂, by positivity, fun y hy ↦ ?_⟩
  have a1 := abs_le.1 (h2 y ⟨hy.1, hy.2.trans (min_le_left _ _)⟩)
  have a2 := abs_le.1 (h4 y ⟨hy.1, hy.2.trans (min_le_right _ _)⟩)
  refine (norm_le_re_im _).trans ?_
  rw [mid_re, mid_im, abs_of_nonneg hy.1]
  have : |(fm y + fp y) / 2| ≤ y := abs_le.2 ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩
  linarith

/-- (599-601) Along the graph of `(f₊ + f₋)/2` the distance to the boundary is continuous, strictly
positive for `y > 0`, and tends to zero as `y ↓ 0`. -/
theorem midline (h : LocalBranch E fm fp r₀) :
    ∃ η > 0, ContinuousOn (fun y ↦ infDist (mid fm fp y) (frontier E)) (Icc 0 η) ∧
      (∀ y ∈ Ioc 0 η, 0 < infDist (mid fm fp y) (frontier E)) ∧
      Tendsto (fun y ↦ infDist (mid fm fp y) (frontier E)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨η, hη, h1⟩ := h.exists_norm_mid_le
  have hr := h.pos
  refine ⟨min η (r₀ / 4), by positivity, ?_, fun y hy ↦ ?_, ?_⟩
  · refine (continuous_infDist_pt _).comp_continuousOn ?_
    have hs : Icc 0 (min η (r₀ / 4)) ⊆ Icc 0 r₀ := Icc_subset_Icc_right
      ((min_le_right _ _).trans (by linarith))
    unfold mid
    exact (continuous_ofReal.comp_continuousOn
      (((h.cont_left.mono hs).add (h.cont_right.mono hs)).div_const 2)).add
      (by fun_prop)
  · have hy1 : y ≤ r₀ / 4 := hy.2.trans (min_le_right _ _)
    have hn : ‖mid fm fp y‖ < r₀ := by
      have := h1 y ⟨hy.1.le, hy.2.trans (min_le_left _ _)⟩; linarith
    have hlt := h.lt y ⟨hy.1, by linarith⟩
    have hi := h.mem_interior hn (by rw [mid_im]; exact hy.1) (by rw [mid_re, mid_im]; linarith)
      (by rw [mid_re, mid_im]; linarith)
    exact (isClosed_frontier.notMem_iff_infDist_pos ⟨0, h.zero_mem_frontier⟩).1 fun hf ↦ hf.2 hi
  · refine squeeze_zero' (.of_forall fun _ ↦ infDist_nonneg) (g := fun y ↦ 2 * y) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hη] with y hy
      refine (infDist_le_dist_of_mem h.zero_mem_frontier).trans ?_
      rw [dist_zero_right]
      exact h1 y ⟨hy.1.le, hy.2.le⟩
    · have : Tendsto (fun y : ℝ ↦ 2 * y) (𝓝 0) (𝓝 (2 * 0)) :=
        Continuous.tendsto (by fun_prop) 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds

/-- (601-603) For every `ρ > 0`, the branch has points at depth `δ` in the disc of radius `ρ`, for
all small `δ`. -/
theorem exists_depth_eq (h : LocalBranch E fm fp r₀) (hr₀ : r₀ < y₀) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀, ∃ v ∈ region fm fp y₀, ‖v‖ < ρ ∧ infDist v (frontier E) = δ := by
  obtain ⟨η, hη, -, h2, -⟩ := h.midline
  obtain ⟨η', hη', h3⟩ := h.exists_norm_mid_le
  have hr := h.pos
  obtain ⟨y, hy0, hy⟩ : ∃ y, 0 < y ∧ y < min (min η η') (min (ρ / 4) (r₀ / 4)) :=
    exists_between (by positivity)
  have b1 : y < η := hy.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have b2 : y < η' := hy.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have b3 : y < ρ / 4 := hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have b4 : y < r₀ / 4 := hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hn := h3 y ⟨hy0.le, b2.le⟩
  have hlt := h.lt y ⟨hy0, by linarith⟩
  have hnr : ‖mid fm fp y‖ < r₀ := by linarith
  have him : 0 < (mid fm fp y).im := by rw [mid_im]; exact hy0
  have hE : mid fm fp y ∈ E := (h.mem_iff_of_pos hnr him).2
    ⟨by rw [mid_re, mid_im]; linarith, by rw [mid_re, mid_im]; linarith⟩
  refine ⟨_, h2 y ⟨hy0, b1.le⟩, fun δ hδ ↦ ?_⟩
  obtain ⟨v, c1, c2, c3, c4, c5, c6⟩ := h.exists_on_segment hnr him hE hδ.1 hδ.2
  exact ⟨v, ⟨c2, (im_lt (c1.trans_lt hnr)).trans hr₀, c4, c5⟩, by linarith, c6⟩

/-- (604-606) Closest points tend to the tip. -/
theorem norm_lt_of_isMin (h : LocalBranch E fm fp r₀) (hr₀ : r₀ < y₀) (hr : 0 < r) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀, ∀ w, IsMin E fm fp y₀ r δ w → ‖w‖ < ρ := by
  obtain ⟨δ₀, h0, h1⟩ := h.exists_depth_eq hr₀ (ρ := min ρ r) (by positivity)
  refine ⟨δ₀, h0, fun δ hδ w hw ↦ ?_⟩
  obtain ⟨v, a1, a2, a3⟩ := h1 δ hδ
  exact (hw.2.2.2 v a1 (a2.le.trans (min_le_right _ _)) a3).trans_lt (a2.trans_le (min_le_left _ _))

/-- (601-605) Existence of closest points. -/
theorem exists_isMin (h : LocalBranch E fm fp r₀) (hr₀ : r₀ < y₀) (hr : 0 < r) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀, ∃ w, IsMin E fm fp y₀ r δ w := by
  have hr0 := h.pos
  set ρ := min r (r₀ / 2) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < r₀ := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨δ₀, h0, h1⟩ := h.exists_depth_eq hr₀ hρ0
  refine ⟨δ₀, h0, fun δ hδ ↦ ?_⟩
  obtain ⟨v, a1, a2, a3⟩ := h1 δ hδ
  set K := closedBall (0 : ℂ) ρ ∩ (E ∩ {z | 0 ≤ z.im} ∩ {z | infDist z (frontier E) = δ})
  have hK : IsCompact K := (isCompact_closedBall 0 ρ).inter_right
    ((h.closed.inter (isClosed_le continuous_const continuous_im)).inter
      (isClosed_eq (continuous_infDist_pt _) continuous_const))
  have hsub : ∀ z ∈ region fm fp y₀, ‖z‖ ≤ ρ → infDist z (frontier E) = δ → z ∈ K := by
    intro z hz hz2 hz3
    exact ⟨by simpa using hz2, ⟨(h.mem_iff_of_pos (hz2.trans_lt hρ1) hz.1).2 hz.2.2, hz.1.le⟩, hz3⟩
  obtain ⟨w, ⟨b1, ⟨b2, b3⟩, b4⟩, hmin⟩ := hK.exists_isMinOn ⟨v, hsub v a1 a2.le a3⟩
    continuous_norm.continuousOn
  have b1 : ‖w‖ ≤ ρ := by simpa using b1
  have b3 : 0 ≤ w.im := b3
  have b4 : infDist w (frontier E) = δ := b4
  have hne : w ≠ 0 := by
    rintro rfl
    rw [h.infDist_zero] at b4
    exact hδ.1.ne b4
  have b5 := ((h.mem_iff w (b1.trans_lt hρ1) b3).1 b2).resolve_left hne
  refine ⟨w, ⟨b5.1, (im_lt (b1.trans_lt hρ1)).trans hr₀, b5.2⟩, b1.trans (min_le_left _ _), b4,
    fun z hz hz2 hz3 ↦ ?_⟩
  rcases le_or_gt ‖z‖ ρ with h5 | h5
  · exact hmin (hsub z hz h5 hz3)
  · exact b1.trans h5.le

end LocalBranch

/-- The computation behind (619-633): with `X` the horizontal and `s` the vertical offset from a
point of an arc with Lipschitz constant `1/8`, moving by `h (1, -1)` leaves the disc. -/
theorem sq_lt_of_move {X s h : ℝ} (hδ : 0 < δ) (h0 : 0 < h) (h1 : h ≤ δ / 9)
    (hX : δ - |s| / 8 ≤ X) (hd : δ ^ 2 ≤ X ^ 2 + s ^ 2) : δ ^ 2 < (X + h) ^ 2 + (s - h) ^ 2 := by
  rcases le_or_gt s (δ / 2) with hs | hs
  · have : 0 < X - s := by
      rcases abs_cases s with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2] at hX <;> linarith
    nlinarith [mul_pos h0 this]
  · have hs0 : 0 < s := by linarith
    rw [abs_of_pos hs0] at hX
    have h3 : h * (9 / 8 * s - δ) ≤ δ / 9 * (9 / 8 * s) := by
      have : h * (9 / 8 * s - δ) ≤ h * (9 / 8 * s) := by nlinarith
      exact this.trans (by gcongr)
    have h4 : h * (δ - 9 / 8 * s) ≤ h * (X - s) :=
      mul_le_mul_of_nonneg_left (by linarith) h0.le
    have h5 : (X + h) ^ 2 + (s - h) ^ 2 = X ^ 2 + s ^ 2 + 2 * (h * (X - s)) + 2 * h ^ 2 := by ring
    rcases le_or_gt s (8 * δ) with h6 | h6
    · have h7 : (δ - s / 8) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith) hX 2
      nlinarith [mul_pos hδ hs0]
    · nlinarith [sq_nonneg X, mul_pos hδ hs0]

/-- (619-633) Moving down and away from the arc `f` increases the depth, if the points of the
other arc `g` are at distance at least `ρ > δ`. Here `s₀ = 1` when `f` is the left arc and `-1`
when it is the right arc. -/
theorem eventually_lt_infDist {f g : ℝ → ℝ} {s₀ ρ : ℝ} (hne : (frontier E).Nonempty)
    (hs : s₀ = 1 ∨ s₀ = -1) (hδ : 0 < δ) (hd : infDist w (frontier E) = δ)
    (hcase : ∀ b ∈ frontier E, dist w b ≤ 2 * δ → |f w.im - f b.im| ≤ |w.im - b.im| / 8 ∧
      (b.re = f b.im ∨ b.re = g b.im))
    (hside : δ ≤ s₀ * (w.re - f w.im)) (hρ : δ < ρ)
    (hfar : ∀ b ∈ frontier E, dist w b ≤ 2 * δ → b.re = g b.im → ρ ≤ dist w b) :
    ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), δ < infDist (w + (h : ℂ) * (s₀ - I)) (frontier E) := by
  have hpos : 0 < min (δ / 9) ((ρ - δ) / 3) := by
    have : 0 < ρ - δ := by linarith
    positivity
  filter_upwards [Ioo_mem_nhdsGT hpos] with h hh
  have h1 : h < δ / 9 := hh.2.trans_le (min_le_left _ _)
  have h2 : h < (ρ - δ) / 3 := hh.2.trans_le (min_le_right _ _)
  have h0 : 0 < h := hh.1
  have hs2 : s₀ ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨b, hb, hbd⟩ := isClosed_frontier.exists_infDist_eq_dist hne (w + (h : ℂ) * (s₀ - I))
  rw [hbd]
  by_contra hle
  push Not at hle
  have h3 : dist w (w + (h : ℂ) * (s₀ - I)) ≤ 2 * h := by
    refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
    rw [sq_dist]
    simp only [add_re, mul_re, ofReal_re, sub_re, I_re, sub_zero, ofReal_im, sub_im, I_im,
      zero_mul, add_im, mul_im]
    nlinarith
  have h4 := dist_triangle w (w + (h : ℂ) * (s₀ - I)) b
  have h5 : dist w b ≤ 2 * δ := by linarith
  obtain ⟨c1, c2⟩ := hcase b hb h5
  rcases c2 with c2 | c2
  · have h6 : δ ≤ dist w b := hd ▸ infDist_le_dist_of_mem hb
    have h7 : δ ^ 2 ≤ (s₀ * (w.re - b.re)) ^ 2 + (w.im - b.im) ^ 2 := by
      rw [mul_pow, hs2, one_mul, ← sq_dist]; gcongr
    have h8 : δ - |w.im - b.im| / 8 ≤ s₀ * (w.re - b.re) := by
      rw [c2]
      have := abs_le.1 c1
      rcases hs with rfl | rfl <;> linarith [this.1, this.2]
    have h9 := sq_lt_of_move hδ h0 h1.le h8 h7
    have h10 : dist (w + (h : ℂ) * (s₀ - I)) b ^ 2 =
        (s₀ * (w.re - b.re) + h) ^ 2 + (w.im - b.im - h) ^ 2 := by
      rw [sq_dist]
      simp only [add_re, mul_re, ofReal_re, sub_re, I_re, sub_zero, ofReal_im, sub_im, I_im,
        zero_mul, add_im, mul_im]
      linear_combination (h ^ 2 - (w.re - b.re) ^ 2) * hs2
    rw [← h10] at h9
    exact absurd (pow_le_pow_left₀ dist_nonneg hle 2) (not_le.2 h9)
  · have := hfar b hb h5 c2
    linarith

/-- (619-639) A closest point close to the tip has distance at most `δ` to the arc `g`, which is
either of the two arcs. The equality for both is in `isMin_sides`. -/
theorem IsMin.infDist_arc_le (h : LocalBranch E fm fp r₀) (hδ : 0 < δ)
    (hw : IsMin E fm fp y₀ r δ w) (hn : ‖w‖ < r₀) (hg : Good E fm fp y₁ ε w) (hε : ε ≤ 1 / 8)
    {f g : ℝ → ℝ} {s₀ : ℝ} (hfg : f = fm ∧ g = fp ∧ s₀ = 1 ∨ f = fp ∧ g = fm ∧ s₀ = -1) :
    infDist w (arc g y₁) ≤ δ := by
  obtain ⟨hw1, hw2, hw3, hw4⟩ := hw
  have hi := hg.im_pos
  by_contra hlt
  push Not at hlt
  have hs : s₀ = 1 ∨ s₀ = -1 := by tauto
  have hf : f ∈ ({fm, fp} : Set (ℝ → ℝ)) := by
    rcases hfg with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have hdy : 2 * δ ≤ w.im / 2 := by
    have h1 := hg.depth_le
    rw [hw3] at h1
    nlinarith
  have hev := eventually_lt_infDist (E := E) (f := f) (g := g) (w := w) (s₀ := s₀)
    ⟨0, h.zero_mem_frontier⟩ hs hδ hw3
    (fun b hb hb2 ↦ by
      obtain ⟨c1, c2⟩ := hg.near b hb (hb2.trans hdy)
      refine ⟨(hg.lip f hf b.im ⟨by linarith [c1.1], c1.2⟩).trans ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_right hε (abs_nonneg (w.im - b.im)); linarith
      · rcases hfg with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
        · exact c2
        · exact c2.symm)
    (by
      have h1 := hg.depth_le_left
      have h2 := hg.depth_le_right
      rw [hw3] at h1 h2
      rcases hfg with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ <;> linarith) hlt
    (fun b hb hb2 hb3 ↦ infDist_le_dist_of_mem
      ⟨b.im, ⟨by linarith [(hg.near b hb (hb2.trans hdy)).1.1],
        (hg.near b hb (hb2.trans hdy)).1.2.trans hg.height_le⟩, by
          change (g b.im + b.im * I : ℂ) = b
          rw [← hb3, re_add_im]⟩)
  have hint : w ∈ interior E := by
    by_contra h1
    have : w ∈ frontier E := ⟨subset_closure hg.mem, h1⟩
    rw [infDist_zero_of_mem this] at hw3
    exact hδ.ne hw3
  have hT : Tendsto (fun h : ℝ ↦ w + (h : ℂ) * (s₀ - I)) (𝓝[>] 0) (𝓝 w) := by
    have : ContinuousAt (fun h : ℝ ↦ w + (h : ℂ) * (s₀ - I)) 0 := by fun_prop
    have h2 := this.tendsto
    simp only [ofReal_zero, zero_mul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hre := abs_le.1 hg.re_le
  have hre1 : ε * w.im ≤ w.im / 8 := by nlinarith
  obtain ⟨t, ⟨c1, c2⟩, c3, c4, c5⟩ := (((hev.and (hT.eventually
    (mem_interior_iff_mem_nhds.1 hint))).and ((hT.eventually
      (continuous_im.continuousAt.eventually (lt_mem_nhds hi))).and
      (Ioo_mem_nhdsGT (by linarith : 0 < w.im / 4))))).exists
  set v : ℂ := w + (t : ℂ) * (s₀ - I) with hv
  have hvn : ‖v‖ < ‖w‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply, hv]
    simp only [add_re, mul_re, ofReal_re, sub_re, I_re, sub_zero, ofReal_im, sub_im, I_im,
      zero_mul, add_im, mul_im]
    have hk : s₀ * w.re ≤ w.im / 8 := by
      rcases hs with rfl | rfl <;> linarith [hre.1, hre.2]
    have hs2 : s₀ ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have c5 : t < w.im / 4 := c5
    nlinarith [mul_pos c4 hi, mul_le_mul_of_nonneg_left hk c4.le, mul_pos c4 c4]
  obtain ⟨u, d1, d2, d3, d4, d5, d6⟩ := h.exists_on_segment (hvn.trans hn) c3 c2 hδ c1.le
  have hvi : v.im ≤ w.im := by
    rw [hv]; simp only [add_im, mul_im, ofReal_re, sub_im, ofReal_im, I_im, zero_mul]; linarith
  have := hw4 u ⟨d2, by linarith [hw1.2.1], d4, d5⟩ ((d1.trans hvn.le).trans hw2) d6
  linarith

/-- L1 in coordinates (591-597 and the equidistance of 612-639), together with the facts about
points near the tip. -/
theorem isMin_sides (h : LocalBranch E fm fp r₀) (hr₀ : r₀ < y₀) (hr : 0 < r) (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 8) (hy₁ : 0 < y₁) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀, ∀ w, IsMin E fm fp y₀ r δ w → Good E fm fp y₁ ε w ∧
      δ ≤ 2 * ε * w.im ∧ |fp w.im - w.re - δ| ≤ ε * δ ∧ |fm w.im - w.re + δ| ≤ ε * δ ∧
      ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)), infDist w (arc f y₁) = δ := by
  obtain ⟨η, hη, h1⟩ := h.exists_good hε (by linarith) hy₁
  have hr0 := h.pos
  obtain ⟨δ₀, h2, h3⟩ := h.norm_lt_of_isMin (y₀ := y₀) hr₀ hr (ρ := min η r₀) (by positivity)
  refine ⟨δ₀, h2, fun δ hδ w hw ↦ ?_⟩
  have h4 := h3 δ hδ w hw
  have hg := h1 w hw.1.1 hw.1.2.2.1 hw.1.2.2.2 (h4.trans_le (min_le_left _ _))
  have hn := h4.trans_le (min_le_right _ _)
  have hR := hw.infDist_arc_le h hδ.1 hn hg hε1 (Or.inl ⟨rfl, rfl, rfl⟩)
  have hL := hw.infDist_arc_le h hδ.1 hn hg hε1 (Or.inr ⟨rfl, rfl, rfl⟩)
  have hd := hg.depth_le
  rw [hw.2.2.1] at hd
  have hi := hg.im_pos
  have hd4 : δ ≤ w.im / 4 := by nlinarith
  have k1 := hg.abs_le_of_arc hε (f := fp) (by simp) hd4 hR
  have k2 := hg.abs_le_of_arc hε (f := fm) (by simp) hd4 hL
  have k3 := hg.depth_le_left
  have k4 := hg.depth_le_right
  rw [hw.2.2.1] at k3 k4
  rw [abs_le] at k1 k2
  refine ⟨hg, hd, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · linarith [mul_pos hε hδ.1]
  · linarith [k1.1]
  · linarith [k2.2]
  · linarith [mul_pos hε hδ.1]
  · intro f hf
    have h5 := hg.depth_le_arc hε1 hf
    rw [hw.2.2.1] at h5
    refine le_antisymm ?_ h5
    rcases hf with rfl | rfl
    · exact hL
    · exact hR

end AKMW.Geometry

end
