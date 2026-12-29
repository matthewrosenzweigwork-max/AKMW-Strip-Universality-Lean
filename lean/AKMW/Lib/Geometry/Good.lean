module

public import Mathlib.Tactic
public import AKMW.Lib.Geometry.LocalBranch

/-!
# Points of the branch near the tip

`Good E fm fp y₁ ε w` collects what is true of every point `w = x + i y` of the branch close
enough to the tip (612-618): `|x| ≤ ε y`, the depth is at most `2 ε y`, the boundary near `w`
consists of the two arcs, and these are `ε`-Lipschitz up to height `3y/2`.
-/

open Filter Topology Set Metric Complex

public section

namespace AKMW.Geometry

variable {E : Set ℂ} {fm fp : ℝ → ℝ} {r₀ y₁ ε : ℝ} {w : ℂ}

/-- The arc `x = f(y)`, `0 ≤ y ≤ y₁`, in coordinates. -/
@[expose] def arc (f : ℝ → ℝ) (y₁ : ℝ) : Set ℂ := (fun y : ℝ ↦ (f y + y * I : ℂ)) '' Icc 0 y₁

theorem norm_le_re_im (w : ℂ) : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w

theorem sq_dist (z w : ℂ) : dist z w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [dist_eq_norm, ← normSq_eq_norm_sq, normSq_apply]; simp; ring

theorem abs_im_sub_le (z w : ℂ) : |z.im - w.im| ≤ dist z w := by
  rw [dist_eq_norm, ← sub_im]; exact abs_im_le_norm _

theorem abs_re_sub_le (z w : ℂ) : |z.re - w.re| ≤ dist z w := by
  rw [dist_eq_norm, ← sub_re]; exact abs_re_le_norm _

/-- Properties of a point of the branch close to the tip. -/
structure Good (E : Set ℂ) (fm fp : ℝ → ℝ) (y₁ ε : ℝ) (w : ℂ) : Prop where
  im_pos : 0 < w.im
  left : fm w.im ≤ w.re
  right : w.re ≤ fp w.im
  mem : w ∈ E
  re_le : |w.re| ≤ ε * w.im
  gap_le : fp w.im - fm w.im ≤ 2 * ε * w.im
  depth_le : infDist w (frontier E) ≤ 2 * ε * w.im
  near : ∀ b ∈ frontier E, dist w b ≤ w.im / 2 → b.im ∈ Icc (w.im / 2) (3 * w.im / 2) ∧
    (b.re = fm b.im ∨ b.re = fp b.im)
  lip : ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)), ∀ y ∈ Icc 0 (3 * w.im / 2),
    |f w.im - f y| ≤ ε * |w.im - y|
  arc_mem : ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)), ∀ y ∈ Icc 0 (3 * w.im / 2),
    (f y + y * I : ℂ) ∈ frontier E
  height_le : 3 * w.im / 2 ≤ y₁

/-- Every point of the branch close enough to the tip is good. -/
theorem LocalBranch.exists_good (h : LocalBranch E fm fp r₀) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hy₁ : 0 < y₁) : ∃ η > 0, ∀ w : ℂ, 0 < w.im → fm w.im ≤ w.re → w.re ≤ fp w.im → ‖w‖ < η →
      Good E fm fp y₁ ε w := by
  obtain ⟨η₁, hη₁, h1⟩ := h.flat_left.2 ε hε
  obtain ⟨η₂, hη₂, h2⟩ := h.flat_right.2 ε hε
  have hr := h.pos
  set η := min (min η₁ η₂) (min r₀ y₁) with hηdef
  have hη : 0 < η := by positivity
  have e1 : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : η ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : η ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have e4 : η ≤ y₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hL : ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)), f 0 = 0 ∧
      ∀ y ∈ Icc 0 η, ∀ z ∈ Icc 0 η, |f y - f z| ≤ ε * |y - z| := by
    rintro f (rfl | rfl)
    · exact ⟨h.flat_left.1, fun y hy z hz ↦ h1 y ⟨hy.1, hy.2.trans e1⟩ z ⟨hz.1, hz.2.trans e1⟩⟩
    · exact ⟨h.flat_right.1, fun y hy z hz ↦ h2 y ⟨hy.1, hy.2.trans e2⟩ z ⟨hz.1, hz.2.trans e2⟩⟩
  have hA : ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)), ∀ y ∈ Icc 0 η, |f y| ≤ ε * y := by
    intro f hf y hy
    have := (hL f hf).2 y hy 0 ⟨le_rfl, hη.le⟩
    rwa [(hL f hf).1, sub_zero, sub_zero, abs_of_nonneg hy.1] at this
  refine ⟨η / 4, by positivity, fun w hi hl hr' hw ↦ ?_⟩
  have him : w.im < η / 4 := ((le_abs_self _).trans (abs_im_le_norm w)).trans_lt hw
  have hmem : w.im ∈ Icc 0 η := ⟨hi.le, by linarith⟩
  have a1 := abs_le.1 (hA fm (by simp) _ hmem)
  have a2 := abs_le.1 (hA fp (by simp) _ hmem)
  have harc : ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)), ∀ y ∈ Icc 0 (3 * w.im / 2),
      (f y + y * I : ℂ) ∈ frontier E := by
    intro f hf y hy
    rcases hy.1.eq_or_lt with h0 | h0
    · rw [← h0, (hL f hf).1]; simpa using h.zero_mem_frontier
    · have hy' : y ∈ Icc 0 η := ⟨hy.1, by linarith [hy.2]⟩
      have hn : ‖(f y + y * I : ℂ)‖ < r₀ := by
        have b1 := norm_le_re_im (f y + y * I : ℂ)
        have b2 := hA f hf y hy'
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, add_im, mul_im, zero_add, abs_of_pos h0] at b1
        have b3 : ε * y ≤ 1 * y := by gcongr
        linarith [hy.2]
      rcases hf with rfl | rfl
      · exact h.left_mem_frontier hn (by simpa using h0) (by simp)
      · exact h.right_mem_frontier hn (by simpa using h0) (by simp)
  have hwE : w ∈ E := (h.mem_iff_of_pos (by linarith) hi).2 ⟨hl, hr'⟩
  refine ⟨hi, hl, hr', hwE, abs_le.2 ⟨by linarith [a1.1], by linarith [a2.2]⟩,
    by linarith [a1.1, a2.2], ?_, ?_, ?_, harc, by linarith⟩
  · refine (infDist_le_dist_of_mem (harc fp (by simp) w.im ⟨hi.le, by linarith⟩)).trans ?_
    rw [dist_eq_norm, show w - (fp w.im + w.im * I) = ((w.re - fp w.im : ℝ) : ℂ) by
      apply Complex.ext <;> simp, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [a1.1, a2.2, mul_pos hε hi]
  · intro b hb hd
    have c1 := abs_le.1 ((abs_im_sub_le w b).trans hd)
    have c2 : ‖b‖ < r₀ := by
      have := dist_triangle b w 0
      rw [dist_zero_right, dist_zero_right, dist_comm] at this
      linarith
    exact ⟨⟨by linarith [c1.2], by linarith [c1.1]⟩,
      h.frontier_cases c2 (by linarith [c1.2]) hb⟩
  · intro f hf y hy
    exact (hL f hf).2 _ hmem _ ⟨hy.1, by linarith [hy.2]⟩

namespace Good

theorem dist_arc (f : ℝ → ℝ) (y : ℝ) (w : ℂ) :
    dist w (f y + y * I) ^ 2 = (w.re - f y) ^ 2 + (w.im - y) ^ 2 := by
  rw [sq_dist]; simp

theorem dist_arc_self (f : ℝ → ℝ) (w : ℂ) : dist w (f w.im + w.im * I) = |w.re - f w.im| := by
  rw [← abs_of_nonneg (dist_nonneg (x := w)), ← sq_eq_sq_iff_abs_eq_abs, dist_arc]; ring

/-- The depth is at most the horizontal distance to either arc. -/
theorem depth_le_abs (h : Good E fm fp y₁ ε w) {f : ℝ → ℝ}
    (hf : f ∈ ({fm, fp} : Set (ℝ → ℝ))) : infDist w (frontier E) ≤ |w.re - f w.im| := by
  rw [← dist_arc_self]
  exact infDist_le_dist_of_mem (h.arc_mem f hf _ ⟨h.im_pos.le, by linarith [h.im_pos]⟩)

theorem depth_le_left (h : Good E fm fp y₁ ε w) : infDist w (frontier E) ≤ w.re - fm w.im := by
  simpa [abs_of_nonneg (sub_nonneg.2 h.left)] using h.depth_le_abs (f := fm) (by simp)

theorem depth_le_right (h : Good E fm fp y₁ ε w) : infDist w (frontier E) ≤ fp w.im - w.re := by
  simpa [abs_of_nonpos (sub_nonpos.2 h.right)] using h.depth_le_abs (f := fp) (by simp)

theorem depth_le_arc (h : Good E fm fp y₁ ε w) (hε : ε ≤ 1 / 8) {f : ℝ → ℝ}
    (hf : f ∈ ({fm, fp} : Set (ℝ → ℝ))) : infDist w (frontier E) ≤ infDist w (arc f y₁) := by
  have hi := h.im_pos
  have hne : (arc f y₁).Nonempty := ⟨_, 0, ⟨le_rfl, by linarith [h.height_le]⟩, rfl⟩
  refine (le_infDist hne).2 ?_
  rintro _ ⟨y, hy, rfl⟩
  rcases le_or_gt y (3 * w.im / 2) with h1 | h1
  · exact infDist_le_dist_of_mem (h.arc_mem f hf y ⟨hy.1, h1⟩)
  · have h2 := abs_im_sub_le w (f y + y * I)
    have h3 := h.depth_le
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add] at h2
    have h4 := (abs_le.1 h2).1
    nlinarith

/-- If the arc comes within the depth, the horizontal distance to it is at most `(1 + ε)` times
the depth. -/
theorem abs_le_of_arc (h : Good E fm fp y₁ ε w) (hε0 : 0 < ε) {f : ℝ → ℝ}
    (hf : f ∈ ({fm, fp} : Set (ℝ → ℝ))) {δ : ℝ} (hδ : δ ≤ w.im / 4)
    (hd : infDist w (arc f y₁) ≤ δ) : |w.re - f w.im| ≤ (1 + ε) * δ := by
  have hi := h.im_pos
  have hne : (arc f y₁).Nonempty := ⟨_, 0, ⟨le_rfl, by linarith [h.height_le]⟩, rfl⟩
  have key : ∀ t, 0 < t → t < w.im / 4 → |w.re - f w.im| ≤ (1 + ε) * (δ + t) := by
    intro t ht ht2
    obtain ⟨_, ⟨y, hy, rfl⟩, h1⟩ := (infDist_lt_iff hne).1 (lt_of_le_of_lt hd (by linarith : δ < δ + t))
    have h2 := abs_im_sub_le w (f y + y * I)
    have h3 := abs_re_sub_le w (f y + y * I)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add, add_re, mul_re, sub_self] at h2 h3
    have h4 := h.lip f hf y ⟨hy.1, by linarith [(abs_le.1 h2).1]⟩
    have h5 : ε * |w.im - y| ≤ ε * (δ + t) := by gcongr; exact h2.trans h1.le
    have h6 : |w.re - f w.im| ≤ |w.re - f y| + |f w.im - f y| := by
      rw [abs_sub_comm (f w.im)]; exact abs_sub_le _ _ _
    linarith
  have hT : Tendsto (fun t : ℝ ↦ (1 + ε) * (δ + t)) (𝓝[>] 0) (𝓝 ((1 + ε) * (δ + 0))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [add_zero] at hT
  refine ge_of_tendsto hT ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < w.im / 4)] with t ht
  exact key t ht.1 ht.2

end Good

end AKMW.Geometry

end
