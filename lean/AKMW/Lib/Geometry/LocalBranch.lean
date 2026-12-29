module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import AKMW.Defs.HasOneBranch
public import AKMW.Defs.HasTwoBranches
public import AKMW.Lib.Geometry.Coord

/-!
# The local form at a cusp or double point

`Flat f`: `f 0 = 0` and `f` has small Lipschitz constants near `0`; this is all that is used of
`f ∈ C¹`, `f(0) = f'(0) = 0` in (247-250). `LocalBranch E fm fp r₀`: in the half disc
`|w| < r₀`, `Im w ≥ 0`, the closed set `E` consists of `0` and of the region between the arcs.
-/

open Filter Topology Set Metric Complex

public section

namespace AKMW.Geometry

/-- `f(0) = 0`, and `f` is Lipschitz near `0` with arbitrarily small constant. -/
@[expose] def Flat (f : ℝ → ℝ) : Prop :=
  f 0 = 0 ∧ ∀ ε > 0, ∃ η > 0, ∀ y ∈ Icc 0 η, ∀ z ∈ Icc 0 η, |f y - f z| ≤ ε * |y - z|

/-- The derivative of a `C¹` function on `[0, y₀)` with `f'(0) = 0` is small near `0`. -/
theorem flat_of_contDiffOn {f : ℝ → ℝ} {y₀ : ℝ} (hy₀ : 0 < y₀) (hf : ContDiffOn ℝ 1 f (Ico 0 y₀))
    (h0 : f 0 = 0) (h1 : HasDerivWithinAt f 0 (Ico 0 y₀) 0) : Flat f := by
  refine ⟨h0, fun ε hε ↦ ?_⟩
  have hu : UniqueDiffOn ℝ (Ico 0 y₀) := uniqueDiffOn_Ico 0 y₀
  have hmem : (0 : ℝ) ∈ Ico 0 y₀ := ⟨le_rfl, hy₀⟩
  have hc := hf.continuousOn_derivWithin hu le_rfl
  have h2 : derivWithin f (Ico 0 y₀) 0 = 0 := h1.derivWithin (hu 0 hmem)
  obtain ⟨η, hη, h3⟩ := Metric.continuousWithinAt_iff.1 (hc 0 hmem) ε hε
  refine ⟨min (η / 2) (y₀ / 2), by positivity, fun y hy z hz ↦ ?_⟩
  have hsub : Icc 0 (min (η / 2) (y₀ / 2)) ⊆ Ico 0 y₀ := fun x hx ↦
    ⟨hx.1, by have := hx.2.trans (min_le_right _ _); linarith⟩
  have h4 := (convex_Icc 0 (min (η / 2) (y₀ / 2))).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := derivWithin f (Ico 0 y₀)) (C := ε)
    (fun x hx ↦ ((hf.differentiableOn one_ne_zero x (hsub hx)).hasDerivWithinAt).mono hsub)
    (fun x hx ↦ by
      have h5 := h3 (hsub hx) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
        have := hx.2.trans (min_le_left _ _); linarith)
      rw [h2, dist_zero_right] at h5
      exact h5.le) hz hy
  simpa [Real.norm_eq_abs] using h4

namespace Flat

variable {f : ℝ → ℝ}

theorem abs_le (h : Flat f) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ y ∈ Icc 0 η, |f y| ≤ ε * y := by
  obtain ⟨η, hη, h1⟩ := h.2 ε hε
  refine ⟨η, hη, fun y hy ↦ ?_⟩
  have := h1 y hy 0 ⟨le_rfl, hη.le⟩
  rwa [h.1, sub_zero, sub_zero, abs_of_nonneg hy.1] at this

end Flat

/-- The local form of `E` at the origin in the closed upper half plane. -/
structure LocalBranch (E : Set ℂ) (fm fp : ℝ → ℝ) (r₀ : ℝ) : Prop where
  pos : 0 < r₀
  closed : IsClosed E
  flat_left : Flat fm
  flat_right : Flat fp
  cont_left : ContinuousOn fm (Icc 0 r₀)
  cont_right : ContinuousOn fp (Icc 0 r₀)
  lt : ∀ y ∈ Ioc 0 r₀, fm y < fp y
  mem_iff : ∀ w : ℂ, ‖w‖ < r₀ → 0 ≤ w.im →
    (w ∈ E ↔ w = 0 ∨ (0 < w.im ∧ fm w.im ≤ w.re ∧ w.re ≤ fp w.im))

/-- Both geometric assumptions give the local form. -/
theorem exists_localBranch {D : Set ℂ} {p τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ} (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) :
    ‖τ‖ = 1 ∧ 0 < y₀ ∧
      ∃ r₀, r₀ < y₀ ∧ LocalBranch ((fun w ↦ p + τ * w) ⁻¹' D) fm fp r₀ := by
  have key : ‖τ‖ = 1 ∧ IsArcPair fm fp y₀ ∧ ∃ r > 0, ∀ w : ℂ, ‖w‖ < r → 0 ≤ w.im →
      (p + τ * w ∈ D ↔ w = 0 ∨ p + τ * w ∈ branch p τ fm fp y₀) := by
    rcases hB with ⟨h1, h2, r, hr, h3⟩ | ⟨h1, h2, gm, gp, y₁, -, r, hr, h3⟩
    · refine ⟨h1, h2, r, hr, fun w hw _ ↦ ?_⟩
      have hb : p + τ * w ∈ ball p r := by rwa [mem_ball, dist_frame_tip h1]
      have hz : p + τ * w = p ↔ w = 0 := by
        rw [← dist_eq_zero, dist_frame_tip h1, norm_eq_zero]
      have := Set.ext_iff.1 h3 (p + τ * w)
      simpa [hb, hz] using this
    · refine ⟨h1, h2, r, hr, fun w hw hi ↦ ?_⟩
      have hb : p + τ * w ∈ ball p r := by rwa [mem_ball, dist_frame_tip h1]
      have hz : p + τ * w = p ↔ w = 0 := by
        rw [← dist_eq_zero, dist_frame_tip h1, norm_eq_zero]
      have hn : p + τ * w ∉ branch p (-τ) gm gp y₁ := fun h ↦ by
        have := ((frame_mem_branch_neg h1 w).1 h).1; linarith
      have := Set.ext_iff.1 h3 (p + τ * w)
      simpa [hb, hz, hn] using this
  obtain ⟨h1, h2, r, hr, h3⟩ := key
  have hy₀ := h2.pos
  have hlt : min r (y₀ / 2) < y₀ := (min_le_right _ _).trans_lt (by linarith)
  have hsub : Icc 0 (min r (y₀ / 2)) ⊆ Ico 0 y₀ := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hlt⟩
  refine ⟨h1, hy₀, min r (y₀ / 2), hlt, ⟨by positivity, hD.preimage (by fun_prop),
    flat_of_contDiffOn hy₀ h2.smooth_left h2.left_zero h2.left_deriv,
    flat_of_contDiffOn hy₀ h2.smooth_right h2.right_zero h2.right_deriv,
    h2.smooth_left.continuousOn.mono hsub, h2.smooth_right.continuousOn.mono hsub,
    fun y hy ↦ h2.lt y ⟨hy.1, hy.2.trans_lt hlt⟩, fun w hw hi ↦ ?_⟩⟩
  have hw2 : w.im < y₀ := ((le_abs_self _).trans (abs_im_le_norm w)).trans_lt (hw.trans hlt)
  rw [mem_preimage, h3 w (hw.trans_le (min_le_left _ _)) hi, frame_mem_branch h1]
  simp [hw2]

namespace LocalBranch

variable {E : Set ℂ} {fm fp : ℝ → ℝ} {r₀ : ℝ}

theorem im_lt {w : ℂ} (hw : ‖w‖ < r₀) : w.im < r₀ :=
  ((le_abs_self _).trans (abs_im_le_norm w)).trans_lt hw

theorem mem_iff_of_pos (h : LocalBranch E fm fp r₀) {w : ℂ} (hw : ‖w‖ < r₀) (hi : 0 < w.im) :
    w ∈ E ↔ fm w.im ≤ w.re ∧ w.re ≤ fp w.im := by
  rw [h.mem_iff w hw hi.le]
  have : w ≠ 0 := fun h0 ↦ by simp [h0] at hi
  simp [this, hi]

theorem zero_mem (h : LocalBranch E fm fp r₀) : (0 : ℂ) ∈ E :=
  (h.mem_iff 0 (by simpa using h.pos) le_rfl).2 (Or.inl rfl)

theorem continuousAt_left (h : LocalBranch E fm fp r₀) {y : ℝ} (hy : 0 < y) (hy2 : y < r₀) :
    ContinuousAt fm y := h.cont_left.continuousAt (Icc_mem_nhds hy hy2)

theorem continuousAt_right (h : LocalBranch E fm fp r₀) {y : ℝ} (hy : 0 < y) (hy2 : y < r₀) :
    ContinuousAt fp y := h.cont_right.continuousAt (Icc_mem_nhds hy hy2)

/-- Points strictly between the arcs are interior points of `E`. -/
theorem mem_interior (h : LocalBranch E fm fp r₀) {w : ℂ} (hw : ‖w‖ < r₀) (hi : 0 < w.im)
    (h1 : fm w.im < w.re) (h2 : w.re < fp w.im) : w ∈ interior E := by
  rw [mem_interior_iff_mem_nhds]
  have c1 : ContinuousAt (fun z : ℂ ↦ fm z.im) w :=
    ContinuousAt.comp (f := fun z : ℂ ↦ z.im) (h.continuousAt_left hi (im_lt hw))
      continuous_im.continuousAt
  have c2 : ContinuousAt (fun z : ℂ ↦ fp z.im) w :=
    ContinuousAt.comp (f := fun z : ℂ ↦ z.im) (h.continuousAt_right hi (im_lt hw))
      continuous_im.continuousAt
  filter_upwards [c1.eventually_lt continuous_re.continuousAt h1,
    continuous_re.continuousAt.eventually_lt c2 h2,
    continuous_im.continuousAt.eventually (lt_mem_nhds hi),
    continuous_norm.continuousAt.eventually (gt_mem_nhds hw)] with z a1 a2 a3 a4
  exact (h.mem_iff_of_pos a4 a3).2 ⟨a1.le, a2.le⟩

theorem mem_of_frontier (h : LocalBranch E fm fp r₀) {w : ℂ} (hw : w ∈ frontier E) : w ∈ E :=
  h.closed.frontier_subset hw

/-- Boundary points at positive height lie on one of the two arcs. -/
theorem frontier_cases (h : LocalBranch E fm fp r₀) {w : ℂ} (hw : ‖w‖ < r₀) (hi : 0 < w.im)
    (hf : w ∈ frontier E) : w.re = fm w.im ∨ w.re = fp w.im := by
  obtain ⟨h1, h2⟩ := (h.mem_iff_of_pos hw hi).1 (h.mem_of_frontier hf)
  by_contra hne
  push Not at hne
  exact hf.2 (h.mem_interior hw hi (lt_of_le_of_ne h1 hne.1.symm) (lt_of_le_of_ne h2 hne.2))

/-- A point of `E` is a boundary point if points outside `E` come arbitrarily close along a
horizontal line. -/
theorem mem_frontier_of_horizontal {w : ℂ} (hw : w ∈ E) (s : ℝ)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), w + ((s * t : ℝ) : ℂ) ∉ E) : w ∈ frontier E := by
  refine ⟨subset_closure hw, fun hi ↦ ?_⟩
  have hc : Tendsto (fun t : ℝ ↦ w + ((s * t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 w) := by
    have : ContinuousAt (fun t : ℝ ↦ w + ((s * t : ℝ) : ℂ)) 0 := by fun_prop
    have h2 := this.tendsto
    simp only [mul_zero, ofReal_zero, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨t, h1, h2⟩ := (h.and (hc.eventually (mem_interior_iff_mem_nhds.1 hi))).exists
  exact h1 h2

theorem eventually_norm_add (w : ℂ) (hw : ‖w‖ < r₀) (s : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖w + ((s * t : ℝ) : ℂ)‖ < r₀ := by
  have : ContinuousAt (fun t : ℝ ↦ ‖w + ((s * t : ℝ) : ℂ)‖) 0 := by fun_prop
  have h2 := this.tendsto
  simp only [mul_zero, ofReal_zero, add_zero] at h2
  exact (h2.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hw)

/-- The tip is a boundary point. -/
theorem zero_mem_frontier (h : LocalBranch E fm fp r₀) : (0 : ℂ) ∈ frontier E := by
  refine mem_frontier_of_horizontal h.zero_mem 1 ?_
  filter_upwards [eventually_norm_add 0 (by simpa using h.pos) 1, self_mem_nhdsWithin] with t h1 h2
  rw [h.mem_iff _ h1 (by simp)]
  have h2 : 0 < t := h2
  simp [h2.ne']

/-- Points of the left arc are boundary points. -/
theorem left_mem_frontier (h : LocalBranch E fm fp r₀) {w : ℂ} (hw : ‖w‖ < r₀) (hi : 0 < w.im)
    (he : w.re = fm w.im) : w ∈ frontier E := by
  refine mem_frontier_of_horizontal ((h.mem_iff_of_pos hw hi).2
    ⟨he.ge, he.le.trans (h.lt _ ⟨hi, (im_lt hw).le⟩).le⟩) (-1) ?_
  filter_upwards [eventually_norm_add w hw (-1), self_mem_nhdsWithin] with t h1 h2
  have h2 : 0 < t := h2
  rw [h.mem_iff_of_pos h1 (by simpa using hi)]
  simp [he, h2]

/-- Points of the right arc are boundary points. -/
theorem right_mem_frontier (h : LocalBranch E fm fp r₀) {w : ℂ} (hw : ‖w‖ < r₀) (hi : 0 < w.im)
    (he : w.re = fp w.im) : w ∈ frontier E := by
  refine mem_frontier_of_horizontal ((h.mem_iff_of_pos hw hi).2
    ⟨(h.lt _ ⟨hi, (im_lt hw).le⟩).le.trans he.ge, he.le⟩) 1 ?_
  filter_upwards [eventually_norm_add w hw 1, self_mem_nhdsWithin] with t h1 h2
  have h2 : 0 < t := h2
  rw [h.mem_iff_of_pos h1 (by simpa using hi)]
  simp [he, h2]

end LocalBranch

end AKMW.Geometry

end
