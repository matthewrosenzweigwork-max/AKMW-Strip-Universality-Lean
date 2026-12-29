module

public import AKMW.Lib.Geometry.LocalBranch
public import AKMW.Defs.IsLocalBranch

/-!
# The local branches at a singular point (paper 118-120, 241-254, 653-676)

If `D` is near `p` the union of `p` and one or two branches between arcs, then for small `r` the
local branches of `D` at `p` (components of `(D ∩ closedBall p r) \ {p}` with `p` in the closure)
are exactly the intersections of these branches with the closed disc.
-/

open Filter Topology Set Metric Complex

public section

namespace AKMW.Assembly

open Geometry

variable {D : Set ℂ} {p τ : ℂ} {fm fp gm gp : ℝ → ℝ} {y₀ y₁ r : ℝ}

/-- The convex combinations of two flat functions satisfy `|g(t)| ≤ |g(y)| + (y - t)`, and more
precisely `g(t)² + t² ≤ g(y)² + y²` for `t ≤ y` small. -/
theorem sq_add_sq_le {f g : ℝ → ℝ} (hf : Flat f) (hg : Flat g) :
    ∃ η > 0, ∀ l ∈ Icc (0 : ℝ) 1, ∀ t y : ℝ, 0 ≤ t → t ≤ y → y ≤ η →
      ((1 - l) * f t + l * g t) ^ 2 + t ^ 2 ≤ ((1 - l) * f y + l * g y) ^ 2 + y ^ 2 := by
  obtain ⟨η₁, h1, h2⟩ := hf.2 1 one_pos
  obtain ⟨η₂, h3, h4⟩ := hg.2 1 one_pos
  refine ⟨min η₁ η₂, by positivity, fun l hl t y ht hty hy ↦ ?_⟩
  have hy1 := hy.trans (min_le_left _ _)
  have hy2 := hy.trans (min_le_right _ _)
  have hy0 := ht.trans hty
  -- `u` and `v` are the difference and the sum of the two values
  have key {a b : ℝ} (hab : |a - b| ≤ y - t) (hab' : |a| ≤ t) (hb : |b| ≤ y) :
      |b - a| ≤ y - t ∧ |b + a| ≤ y + t :=
    ⟨by rwa [abs_sub_comm], (abs_add_le _ _).trans (by linarith)⟩
  have a1 := h2 t ⟨ht, by linarith⟩ y ⟨hy0, hy1⟩
  have a2 := h2 t ⟨ht, by linarith⟩ 0 ⟨le_rfl, h1.le⟩
  have a3 := h2 y ⟨hy0, hy1⟩ 0 ⟨le_rfl, h1.le⟩
  have b1 := h4 t ⟨ht, by linarith⟩ y ⟨hy0, hy2⟩
  have b2 := h4 t ⟨ht, by linarith⟩ 0 ⟨le_rfl, h3.le⟩
  have b3 := h4 y ⟨hy0, hy2⟩ 0 ⟨le_rfl, h3.le⟩
  rw [hf.1, sub_zero, sub_zero, one_mul, abs_of_nonneg ht] at a2
  rw [hf.1, sub_zero, sub_zero, one_mul, abs_of_nonneg hy0] at a3
  rw [hg.1, sub_zero, sub_zero, one_mul, abs_of_nonneg ht] at b2
  rw [hg.1, sub_zero, sub_zero, one_mul, abs_of_nonneg hy0] at b3
  rw [one_mul, abs_sub_comm t y, abs_of_nonneg (by linarith : 0 ≤ y - t)] at a1 b1
  obtain ⟨c1, c2⟩ := key a1 a2 a3
  obtain ⟨d1, d2⟩ := key b1 b2 b3
  have comb {u v M : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M) : |(1 - l) * u + l * v| ≤ M := by
    rw [abs_le] at hu hv ⊢
    constructor <;> nlinarith [hl.1, hl.2]
  have e1 := comb c1 d1
  have e2 := comb c2 d2
  have e3 := mul_le_mul e1 e2 (abs_nonneg _) (by linarith)
  rw [← abs_mul] at e3
  have e4 := neg_abs_le (((1 - l) * (f y - f t) + l * (g y - g t)) *
    ((1 - l) * (f y + f t) + l * (g y + g t)))
  nlinarith

/-- In the frame at the tip, the part of a branch in a small closed disc. -/
@[expose] def sector (fm fp : ℝ → ℝ) (r : ℝ) : Set ℂ :=
  {w | 0 < w.im ∧ fm w.im ≤ w.re ∧ w.re ≤ fp w.im ∧ ‖w‖ ≤ r}

theorem norm_le_iff_sq (hr : 0 ≤ r) (w : ℂ) : ‖w‖ ≤ r ↔ w.re ^ 2 + w.im ^ 2 ≤ r ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg w) hr, ← normSq_eq_norm_sq, normSq_apply, ← sq, ← sq]

/-- The part of a branch in a small closed disc is connected. -/
theorem isPreconnected_sector (hm : Flat fm) (hp : Flat fp) (hy₀ : 0 < y₀)
    (cm : ContinuousOn fm (Ico 0 y₀)) (cp : ContinuousOn fp (Ico 0 y₀))
    (hlt : ∀ y ∈ Ioo 0 y₀, fm y < fp y) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, IsPreconnected (sector fm fp r) := by
  obtain ⟨η, hη, h⟩ := sq_add_sq_le hm hp
  refine ⟨min η y₀, by positivity, fun r hr ↦ isPreconnected_of_forall_pair fun w hw v hv ↦ ?_⟩
  have hr0 : 0 ≤ r := hr.1.le
  have im_le {w : ℂ} (hw : ‖w‖ ≤ r) : w.im ≤ r :=
    ((le_abs_self _).trans (abs_im_le_norm w)).trans hw
  have hrη : r ≤ η := hr.2.le.trans (min_le_left _ _)
  have hry : r < y₀ := hr.2.trans_le (min_le_right _ _)
  -- the curve through `w` down to a height `t`
  have curve : ∀ w ∈ sector fm fp r, ∀ t, 0 < t → t ≤ w.im → ∃ s ⊆ sector fm fp r,
      IsPreconnected s ∧ w ∈ s ∧ ∃ u ∈ s, u.im = t := by
    intro w hw t ht htw
    obtain ⟨w1, w2, w3, w4⟩ := hw
    obtain ⟨l, hl, hlw⟩ : ∃ l ∈ Icc (0 : ℝ) 1, (1 - l) * fm w.im + l * fp w.im = w.re := by
      have h1 : w.re ∈ segment ℝ (fm w.im) (fp w.im) := by
        rw [segment_eq_Icc (w2.trans w3)]; exact ⟨w2, w3⟩
      rw [segment_eq_image] at h1
      obtain ⟨l, hl, h1⟩ := h1
      exact ⟨l, hl, by simpa [smul_eq_mul] using h1⟩
    set g : ℝ → ℂ := fun y ↦ (((1 - l) * fm y + l * fp y : ℝ) : ℂ) + y * I with hg
    have hre (y : ℝ) : (g y).re = (1 - l) * fm y + l * fp y := by simp [hg]
    have him (y : ℝ) : (g y).im = y := by simp [hg]
    have hwy : w.im < y₀ := (im_le w4).trans_lt hry
    have hsub : Icc t w.im ⊆ Ico 0 y₀ := fun y hy ↦ ⟨ht.le.trans hy.1, hy.2.trans_lt hwy⟩
    refine ⟨g '' Icc t w.im, ?_, isPreconnected_Icc.image _ ?_, ⟨w.im, ⟨htw, le_rfl⟩, ?_⟩,
      g t, ⟨t, ⟨le_rfl, htw⟩, rfl⟩, him t⟩
    · rintro _ ⟨y, hy, rfl⟩
      have hy0 : 0 < y := ht.trans_le hy.1
      have hn : (g y).re ^ 2 + (g y).im ^ 2 ≤ r ^ 2 := by
        rw [hre, him]
        refine (h l hl y w.im hy0.le hy.2 ((im_le w4).trans hrη)).trans ?_
        rw [hlw]; exact (norm_le_iff_sq hr0 w).1 w4
      have hle : fm y ≤ fp y := (hlt y ⟨hy0, hy.2.trans_lt hwy⟩).le
      refine ⟨by rwa [him], ?_, ?_, (norm_le_iff_sq hr0 _).2 hn⟩
      · rw [hre, him]; nlinarith [hl.1, hl.2]
      · rw [hre, him]; nlinarith [hl.1, hl.2]
    · have c1 := cm.mono hsub
      have c2 := cp.mono hsub
      exact (continuous_ofReal.comp_continuousOn ((c1.const_mul _).add (c2.const_mul _))).add
        (by fun_prop)
    · exact Complex.ext ((hre _).trans hlw) (him _)
  set t := min w.im v.im with ht
  have ht0 : 0 < t := lt_min hw.1 hv.1
  obtain ⟨s₁, a1, a2, a3, u₁, a4, a5⟩ := curve w hw t ht0 (min_le_left _ _)
  obtain ⟨s₂, b1, b2, b3, u₂, b4, b5⟩ := curve v hv t ht0 (min_le_right _ _)
  have hseg : segment ℝ u₁ u₂ ⊆ sector fm fp r := by
    intro z hz
    have h1 : z.im = t := by
      have hc : Convex ℝ {z : ℂ | z.im = t} := convex_hyperplane imLm.isLinear t
      exact hc.segment_subset a5 b5 hz
    have h2 : z.re ∈ Icc (fm t) (fp t) := by
      have hc : Convex ℝ (re ⁻¹' Icc (fm t) (fp t)) := (convex_Icc _ _).is_linear_preimage
        reLm.isLinear
      refine hc.segment_subset ?_ ?_ hz
      · have := a1 a4; exact ⟨a5 ▸ this.2.1, a5 ▸ this.2.2.1⟩
      · have := b1 b4; exact ⟨b5 ▸ this.2.1, b5 ▸ this.2.2.1⟩
    have h3 : z ∈ closedBall (0 : ℂ) r := (convex_closedBall 0 r).segment_subset
      (mem_closedBall_zero_iff.2 (a1 a4).2.2.2) (mem_closedBall_zero_iff.2 (b1 b4).2.2.2) hz
    exact ⟨h1 ▸ ht0, h1 ▸ h2.1, h1 ▸ h2.2, mem_closedBall_zero_iff.1 h3⟩
  refine ⟨s₁ ∪ segment ℝ u₁ u₂ ∪ s₂, union_subset (union_subset a1 hseg) b1, Or.inl (Or.inl a3),
    Or.inr b3, ?_⟩
  exact (a2.union u₁ a4 (left_mem_segment ℝ u₁ u₂) (convex_segment u₁ u₂).isPreconnected).union u₂
    (Or.inr (right_mem_segment ℝ u₁ u₂)) b4 b2

/-- A connected piece that is separated from the rest is a component. -/
theorem connectedComponentIn_of_separated {X : Type*} [TopologicalSpace X] {A B U V : Set X}
    {z : X} (hA : IsPreconnected A) (hz : z ∈ A) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (hAU : A ⊆ U) (hBV : B ⊆ V) :
    connectedComponentIn (A ∪ B) z = A := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (hA.subset_connectedComponentIn hz subset_union_left)
  have h1 := connectedComponentIn_subset (A ∪ B) z hx
  have h2 : connectedComponentIn (A ∪ B) z ⊆ U :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV hUV
      ((connectedComponentIn_subset _ _).trans
        (union_subset_union hAU hBV)) ⟨z, mem_connectedComponentIn (Or.inl hz), hAU hz⟩
  exact h1.resolve_right fun h3 ↦ hUV.le_bot ⟨h2 hx, hBV h3⟩

/-- The branch in a small closed disc, in the frame at the tip. -/
theorem branch_inter_closedBall (hτ : ‖τ‖ = 1) (hr : r < y₀) :
    branch p τ fm fp y₀ ∩ closedBall p r = (fun w ↦ p + τ * w) '' sector fm fp r := by
  have hn (w : ℂ) : ‖p + τ * w - p‖ = ‖w‖ := by rw [add_sub_cancel_left, norm_mul, hτ, one_mul]
  ext z
  constructor
  · rintro ⟨⟨x, y, h1, h2, h3, h4, rfl⟩, h5⟩
    rw [mem_closedBall_iff_norm, hn] at h5
    exact ⟨x + y * I, ⟨by simpa using h1, by simpa using h3, by simpa using h4, h5⟩, rfl⟩
  · rintro ⟨w, ⟨h1, h2, h3, h4⟩, rfl⟩
    refine ⟨⟨w.re, w.im, h1, ?_, h2, h3, by rw [re_add_im]⟩, by
      rw [mem_closedBall_iff_norm]; exact (hn w).trans_le h4⟩
    exact ((le_abs_self _).trans (abs_im_le_norm w)).trans_lt (h4.trans_lt hr)

/-- The facts about one branch used below: for small `r` its part in the closed disc is
preconnected, nonempty, and has `p` in its closure. -/
theorem branch_facts (hτ : ‖τ‖ = 1) (h : IsArcPair fm fp y₀) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, IsPreconnected (branch p τ fm fp y₀ ∩ closedBall p r) ∧
      p ∈ closure (branch p τ fm fp y₀ ∩ closedBall p r) := by
  have hm := flat_of_contDiffOn h.pos h.smooth_left h.left_zero h.left_deriv
  have hp := flat_of_contDiffOn h.pos h.smooth_right h.right_zero h.right_deriv
  obtain ⟨r₀, h1, h2⟩ := isPreconnected_sector hm hp h.pos h.smooth_left.continuousOn
    h.smooth_right.continuousOn h.lt
  refine ⟨min r₀ y₀, lt_min h1 h.pos, fun r hr ↦ ?_⟩
  have hr1 : r < y₀ := hr.2.trans_le (min_le_right _ _)
  rw [branch_inter_closedBall hτ hr1]
  refine ⟨(h2 r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩).image _ (by fun_prop), ?_⟩
  -- the points on the left arc tend to the tip
  have c1 : Tendsto fm (𝓝[>] 0) (𝓝 0) := by
    have := (h.smooth_left.continuousOn 0 ⟨le_rfl, h.pos⟩).tendsto
    rw [h.left_zero] at this
    exact this.mono_left (nhdsWithin_le_of_mem
      (mem_of_superset (Ioo_mem_nhdsGT h.pos) Ioo_subset_Ico_self))
  have c2 : Tendsto (fun y : ℝ ↦ (fm y : ℂ) + y * I) (𝓝[>] 0) (𝓝 0) := by
    have d1 := (continuous_ofReal.tendsto 0).comp c1
    have d2 : Tendsto (fun y : ℝ ↦ (y : ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun y : ℝ ↦ (y : ℂ) * I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using d1.add d2
  have c3 : Tendsto (fun y : ℝ ↦ p + τ * ((fm y : ℂ) + y * I)) (𝓝[>] 0) (𝓝 p) := by
    simpa using (c2.const_mul τ).const_add p
  refine mem_closure_of_tendsto c3 ?_
  have c4 := c2.norm
  rw [norm_zero] at c4
  filter_upwards [c4.eventually (gt_mem_nhds hr.1), Ioo_mem_nhdsGT h.pos] with y d1 d2
  exact ⟨fm y + y * I, ⟨by simpa using d2.1, by simp, by simpa using (h.lt y d2).le, d1.le⟩, rfl⟩

/-- The local half plane that contains a branch. -/
@[expose] def side (p τ : ℂ) : Set ℂ := {z | 0 < ((z - p) / τ).im}

theorem isOpen_side : IsOpen (side p τ) :=
  isOpen_lt continuous_const (by fun_prop)

theorem disjoint_side : Disjoint (side p τ) (side p (-τ)) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  have h1 : 0 < ((z - p) / τ).im := h1
  have h2 : 0 < ((z - p) / -τ).im := h2
  rw [div_neg, neg_im] at h2
  linarith

theorem branch_subset_side (hτ : ‖τ‖ = 1) : branch p τ fm fp y₀ ⊆ side p τ := by
  rintro _ ⟨x, y, h1, -, -, -, rfl⟩
  have h0 : τ ≠ 0 := by rintro rfl; simp at hτ
  change 0 < ((p + τ * (x + y * I) - p) / τ).im
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ h0]
  simpa using h1

theorem notMem_side : p ∉ side p τ := fun h ↦ by
  have h : 0 < ((p - p) / τ).im := h
  simp at h

/-- (118-120, 653-663): at a point with one branch, the local branch is unique. -/
theorem isLocalBranch_one (h : HasOneBranch D p τ fm fp y₀) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∀ B, IsLocalBranch D p r B ↔
      B = branch p τ fm fp y₀ ∩ closedBall p r := by
  obtain ⟨hτ, ha, r₁, hr₁, hD⟩ := h
  obtain ⟨r₂, hr₂, h2⟩ := branch_facts (p := p) hτ ha
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun r hr B ↦ ?_⟩
  obtain ⟨h3, h4⟩ := h2 r ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
  have hsub : closedBall p r ⊆ ball p r₁ := closedBall_subset_ball (hr.2.trans_le (min_le_left _ _))
  have hE : (D ∩ closedBall p r) \ {p} = branch p τ fm fp y₀ ∩ closedBall p r ∪ ∅ := by
    ext z
    have h5 : z ∈ closedBall p r → (z ∈ D ↔ z = p ∨ z ∈ branch p τ fm fp y₀) := fun hz ↦ by
      have := congrArg (z ∈ ·) hD
      simpa [hsub hz] using this
    have h6 : z ∈ branch p τ fm fp y₀ → z ≠ p := fun h ↦ by
      rintro rfl; exact notMem_side (branch_subset_side hτ h)
    simp only [Set.mem_sdiff, mem_inter_iff, mem_singleton_iff, union_empty]
    constructor
    · rintro ⟨⟨d1, d2⟩, d3⟩
      exact ⟨((h5 d2).1 d1).resolve_left d3, d2⟩
    · rintro ⟨d1, d2⟩
      exact ⟨⟨(h5 d2).2 (Or.inr d1), d2⟩, h6 d1⟩
  have hcomp : ∀ z ∈ branch p τ fm fp y₀ ∩ closedBall p r,
      connectedComponentIn ((D ∩ closedBall p r) \ {p}) z =
        branch p τ fm fp y₀ ∩ closedBall p r := fun z hz ↦ by
    rw [hE]
    exact connectedComponentIn_of_separated h3 hz isOpen_side (isOpen_side (τ := -τ)) disjoint_side
      (inter_subset_left.trans (branch_subset_side hτ)) (empty_subset _)
  constructor
  · rintro ⟨-, z, hz, rfl⟩
    exact hcomp z (by simpa [hE] using hz)
  · rintro rfl
    obtain ⟨z, hz⟩ := closure_nonempty_iff.1 ⟨p, h4⟩
    exact ⟨h4, z, by rw [hE]; exact Or.inl hz, (hcomp z hz).symm⟩

/-- (118-120, 665-676): at a point with two branches, these are the two local branches. -/
theorem isLocalBranch_two (hτ : ‖τ‖ = 1) (ha : IsArcPair fm fp y₀) (hb : IsArcPair gm gp y₁)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hD : D ∩ ball p r₁ =
      ({p} ∪ branch p τ fm fp y₀ ∪ branch p (-τ) gm gp y₁) ∩ ball p r₁) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∀ B, IsLocalBranch D p r B ↔
      B = branch p τ fm fp y₀ ∩ closedBall p r ∨ B = branch p (-τ) gm gp y₁ ∩ closedBall p r := by
  have hτ' : ‖-τ‖ = 1 := by rwa [norm_neg]
  obtain ⟨r₂, hr₂, h2⟩ := branch_facts (p := p) hτ ha
  obtain ⟨r₃, hr₃, k2⟩ := branch_facts (p := p) hτ' hb
  refine ⟨min r₁ (min r₂ r₃), by positivity, fun r hr B ↦ ?_⟩
  obtain ⟨h3, h4⟩ := h2 r ⟨hr.1, hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨k3, k4⟩ := k2 r ⟨hr.1, hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hsub : closedBall p r ⊆ ball p r₁ := closedBall_subset_ball (hr.2.trans_le (min_le_left _ _))
  have hE : (D ∩ closedBall p r) \ {p} = branch p τ fm fp y₀ ∩ closedBall p r ∪
      branch p (-τ) gm gp y₁ ∩ closedBall p r := by
    ext z
    have h5 : z ∈ closedBall p r → (z ∈ D ↔
        (z = p ∨ z ∈ branch p τ fm fp y₀) ∨ z ∈ branch p (-τ) gm gp y₁) := fun hz ↦ by
      have := congrArg (z ∈ ·) hD
      simpa only [mem_inter_iff, hsub hz, and_true, mem_union, mem_singleton_iff, eq_iff_iff]
        using this
    have h6 : z ∈ branch p τ fm fp y₀ → z ≠ p := fun h ↦ by
      rintro rfl; exact notMem_side (branch_subset_side hτ h)
    have h7 : z ∈ branch p (-τ) gm gp y₁ → z ≠ p := fun h ↦ by
      rintro rfl; exact notMem_side (branch_subset_side hτ' h)
    simp only [Set.mem_sdiff, mem_inter_iff, mem_singleton_iff, mem_union]
    constructor
    · rintro ⟨⟨d1, d2⟩, d3⟩
      rcases (h5 d2).1 d1 with (d4 | d4) | d4
      · exact absurd d4 d3
      · exact Or.inl ⟨d4, d2⟩
      · exact Or.inr ⟨d4, d2⟩
    · rintro (⟨d1, d2⟩ | ⟨d1, d2⟩)
      · exact ⟨⟨(h5 d2).2 (Or.inl (Or.inr d1)), d2⟩, h6 d1⟩
      · exact ⟨⟨(h5 d2).2 (Or.inr d1), d2⟩, h7 d1⟩
  have s1 := inter_subset_left (t := closedBall p r) |>.trans
    (branch_subset_side (p := p) (fm := fm) (fp := fp) (y₀ := y₀) hτ)
  have s2 := inter_subset_left (t := closedBall p r) |>.trans
    (branch_subset_side (p := p) (fm := gm) (fp := gp) (y₀ := y₁) hτ')
  have c1 : ∀ z ∈ branch p τ fm fp y₀ ∩ closedBall p r,
      connectedComponentIn ((D ∩ closedBall p r) \ {p}) z =
        branch p τ fm fp y₀ ∩ closedBall p r := fun z hz ↦ by
    rw [hE]
    exact connectedComponentIn_of_separated h3 hz isOpen_side isOpen_side disjoint_side s1 s2
  have c2 : ∀ z ∈ branch p (-τ) gm gp y₁ ∩ closedBall p r,
      connectedComponentIn ((D ∩ closedBall p r) \ {p}) z =
        branch p (-τ) gm gp y₁ ∩ closedBall p r := fun z hz ↦ by
    rw [hE, union_comm]
    exact connectedComponentIn_of_separated k3 hz isOpen_side isOpen_side disjoint_side.symm s2 s1
  constructor
  · rintro ⟨-, z, hz, rfl⟩
    rw [hE] at hz
    exact hz.imp (c1 z) (c2 z)
  · rintro (rfl | rfl)
    · obtain ⟨z, hz⟩ := closure_nonempty_iff.1 ⟨p, h4⟩
      exact ⟨h4, z, by rw [hE]; exact Or.inl hz, (c1 z hz).symm⟩
    · obtain ⟨z, hz⟩ := closure_nonempty_iff.1 ⟨p, k4⟩
      exact ⟨k4, z, by rw [hE]; exact Or.inr hz, (c2 z hz).symm⟩

end AKMW.Assembly

end
