module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import AKMW.Lib.Geometry.Depth

/-!
# Printed intermediate claims of the depth lemma

* `nearest_normal` (613-618): every nearest boundary point lies on one of the two graphs at
  positive height, and `(a - b)/δ` is the unit normal there; it is `±(1, 0) + o(1)`, uniformly.
* `sides_normal_formula` (640-648): nearest points exist on each graph, and
  `f_±(y) - x = ± δ / √(1 + f_±'(y_±)²) + O(δ sup |f_±'|)`.
-/

open Filter Topology Set Metric Complex

public section

namespace AKMW.Geometry

variable {E D : Set ℂ} {fm fp : ℝ → ℝ} {y₀ y₁ ε δ r : ℝ} {p τ w : ℂ}

theorem isArcPair_of (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) :
    IsArcPair fm fp y₀ := hB.elim (fun h ↦ h.2.1) fun h ↦ h.2.1

theorem _root_.AKMW.IsArcPair.differentiableAt (h : IsArcPair fm fp y₀) {f : ℝ → ℝ}
    (hf : f ∈ ({fm, fp} : Set (ℝ → ℝ))) {t : ℝ} (ht : t ∈ Ioo 0 y₀) : DifferentiableAt ℝ f t := by
  have hs : ContDiffOn ℝ 1 f (Ico 0 y₀) := by
    rcases hf with rfl | rfl
    · exact h.smooth_left
    · exact h.smooth_right
  exact (hs.contDiffAt (Ico_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero

/-- The slopes of a flat function are small near `0`. -/
theorem Flat.abs_deriv_le {f : ℝ → ℝ} (h : Flat f) (hε : 0 < ε) :
    ∃ η > 0, ∀ t ∈ Ioo 0 η, |deriv f t| ≤ ε := by
  obtain ⟨η, hη, h1⟩ := h.2 ε hε
  refine ⟨η, hη, fun t ht ↦ ?_⟩
  have h2 : LipschitzOnWith (Real.toNNReal ε) f (Icc 0 η) :=
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hε.le]; exact h1 y hy z hz
  have h3 := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) h2
  rwa [Real.coe_toNNReal _ hε.le] at h3

/-- The unit normal `(1, -m)/√(1 + m²)` of a graph `x = f(y)` of slope `m`, pointing to the
right. -/
@[expose] noncomputable def unitNormal (m : ℝ) : ℂ := (1 - m * I) / (√(1 + m ^ 2) : ℝ)

theorem norm_unitNormal_sub_one_le (m : ℝ) : ‖unitNormal m - 1‖ ≤ |m| := by
  set q := √(1 + m ^ 2) with hq
  have hq2 : q ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hq1 : 1 ≤ q := by nlinarith [sq_nonneg m]
  refine abs_le_of_sq_le_sq ?_ (abs_nonneg m) |> fun h ↦ (le_abs_self _).trans h
  have h1 : unitNormal m - 1 = ((1 / q - 1 : ℝ) : ℂ) + ((-m / q : ℝ) : ℂ) * I := by
    rw [unitNormal, ← hq]; push_cast
    have : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
    field_simp
    ring
  rw [h1, ← normSq_eq_norm_sq, normSq_add_mul_I, sq_abs]
  have h2 : (1 / q - 1) ^ 2 + (-m / q) ^ 2 = 2 - 2 / q := by
    field_simp; nlinarith
  rw [h2]
  have h3 : 2 - 2 / q ≤ q ^ 2 - 1 := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hq0]
    nlinarith [mul_nonneg (sub_nonneg.2 hq1) (by nlinarith : 0 ≤ q ^ 2 + q - 2)]
  linarith

/-- The point of an arc nearest to `w`, at positive height: the connecting vector is normal. -/
theorem Good.normal (hg : Good E fm fp y₁ ε w) (hε : ε ≤ 1 / 8) (hδ : 0 < δ)
    (hd : infDist w (frontier E) = δ) {f : ℝ → ℝ} (hf : f ∈ ({fm, fp} : Set (ℝ → ℝ))) {t : ℝ}
    (ht : t ∈ Ioo 0 (3 * w.im / 2)) (hdf : DifferentiableAt ℝ f t)
    (hn : dist w (f t + t * I) = δ) :
    (f = fm → w.re - f t = δ / √(1 + deriv f t ^ 2) ∧
      (w - (f t + t * I)) / δ = unitNormal (deriv f t)) ∧
    (f = fp → w.re - f t = -(δ / √(1 + deriv f t ^ 2)) ∧
      (w - (f t + t * I)) / δ = -unitNormal (deriv f t)) := by
  have hmin : IsLocalMin (fun s ↦ (w.re - f s) ^ 2 + (w.im - s) ^ 2) t := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [← Good.dist_arc, ← Good.dist_arc, hn, ← hd]
    exact pow_le_pow_left₀ infDist_nonneg
      (infDist_le_dist_of_mem (hg.arc_mem f hf s ⟨hs.1.le, hs.2.le⟩)) 2
  have hder : HasDerivAt (fun s ↦ (w.re - f s) ^ 2 + (w.im - s) ^ 2)
      (2 * (w.re - f t) * (-deriv f t) + 2 * (w.im - t) * (-1)) t := by
    have h1 := (hdf.hasDerivAt.const_sub w.re).fun_pow 2
    have h2 := ((hasDerivAt_id' t).const_sub w.im).fun_pow 2
    refine (h1.fun_add h2).congr_deriv ?_
    norm_num
  have hcrit := hmin.hasDerivAt_eq_zero hder
  set m := deriv f t with hm
  set X := w.re - f t with hX
  have hY : w.im - t = -(X * m) := by linarith
  have hsq : δ ^ 2 = X ^ 2 * (1 + m ^ 2) := by
    have := Good.dist_arc f t w
    rw [hn, ← hX, hY] at this
    rw [this]; ring
  set q := √(1 + m ^ 2) with hq
  have hq2 : q ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hvec : w - (f t + t * I) = (X : ℂ) * (1 - m * I) := by
    have h2 : (w.im : ℂ) - t = -(X * m) := by exact_mod_cast hY
    conv_lhs => rw [← re_add_im w]
    have h3 : (X : ℂ) = w.re - f t := by rw [hX]; push_cast; rfl
    linear_combination I * h2 - h3
  have hlt : |f w.im - f t| ≤ δ / 8 := by
    have h1 := abs_im_sub_le w (f t + t * I)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add, hn] at h1
    calc _ ≤ ε * |w.im - t| := hg.lip f hf t ⟨ht.1.le, ht.2.le⟩
      _ ≤ 1 / 8 * δ := by gcongr
      _ = _ := by ring
  have hlt2 := abs_le.1 hlt
  constructor
  · rintro rfl
    have h1 := hg.depth_le_left
    rw [hd] at h1
    have hXpos : 0 < X := by linarith [hlt2.1]
    have h2 : δ = X * q := by
      refine (pow_left_inj₀ hδ.le (by positivity) two_ne_zero).1 ?_
      rw [mul_pow, hq2, hsq]
    have h3 : X = δ / q := by rw [h2]; field_simp
    refine ⟨h3, ?_⟩
    rw [hvec, unitNormal, ← hq, h2]
    have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hXpos.ne'
    push_cast
    field_simp
  · rintro rfl
    have h1 := hg.depth_le_right
    rw [hd] at h1
    have hXneg : X < 0 := by linarith [hlt2.2]
    have h2 : δ = -X * q := by
      refine (pow_left_inj₀ hδ.le (mul_nonneg (by linarith) hq0.le) two_ne_zero).1 ?_
      rw [mul_pow, hq2, hsq, neg_sq]
    have h3 : X = -(δ / q) := by rw [h2]; field_simp
    refine ⟨h3, ?_⟩
    rw [hvec, unitNormal, ← hq, h2]
    have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hXneg.ne
    push_cast
    field_simp

/-- (613-618) For small `δ` and every closest point `a` at depth `δ`: every nearest boundary point
`b` lies on one of the two graphs, at positive height `t` with `|t - y| ≤ δ`; `(a - b)/δ` is the
unit normal of that graph pointing into the branch, and it differs from the horizontal direction
`±τ` by at most `ε`. The bound on `δ` depends on `ε` only, not on `a` or `b`. -/
theorem nearest_normal (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x y : ℝ,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p δ (p + τ * (x + y * I)) →
      ∀ b ∈ frontier D, dist (p + τ * (x + y * I)) b = δ → ∃ t, 0 < t ∧ t < y₀ ∧ |t - y| ≤ δ ∧
        ((b = p + τ * (fm t + t * I) ∧
            (p + τ * (x + y * I) - b) / δ = τ * unitNormal (deriv fm t) ∧
            ‖(p + τ * (x + y * I) - b) / δ - τ‖ ≤ ε) ∨
          (b = p + τ * (fp t + t * I) ∧
            (p + τ * (x + y * I) - b) / δ = -(τ * unitNormal (deriv fp t)) ∧
            ‖(p + τ * (x + y * I) - b) / δ + τ‖ ≤ ε)) := by
  obtain ⟨hτ, hy₀, r₀, hr₀, h⟩ := exists_localBranch hD hB
  have hA := isArcPair_of hB
  obtain ⟨η₁, hη₁, e1⟩ := h.flat_left.abs_deriv_le hε
  obtain ⟨η₂, hη₂, e2⟩ := h.flat_right.abs_deriv_le hε
  set y₁ := min (y₀ / 2) (min (η₁ / 2) (η₂ / 2)) with hy₁
  have hy₁0 : 0 < y₁ := by positivity
  have l1 : y₁ ≤ y₀ / 2 := min_le_left _ _
  have l2 : y₁ ≤ η₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have l3 : y₁ ≤ η₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ₀, h0, h1⟩ := isMin_sides h hr₀ hr (by norm_num : (0 : ℝ) < 1 / 8) le_rfl hy₁0
  filter_upwards [Ioc_mem_nhdsGT h0] with δ hδ x y hxy b hb hbd
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = x + y * I := ⟨_, rfl⟩
  have him : w.im = y := by simp [hw]
  rw [← hw] at hxy hbd ⊢
  rw [isClosestAtDepth_frame hτ] at hxy
  obtain ⟨hg, h2, -⟩ := h1 δ hδ w hxy
  obtain ⟨c, rfl⟩ := exists_frame (p := p) hτ b
  rw [dist_frame hτ] at hbd
  have hc : c ∈ frontier ((fun w ↦ p + τ * w) ⁻¹' D) := by rw [← frontier_frame hτ]; exact hb
  have hi := hg.im_pos
  obtain ⟨⟨h3, h4⟩, h5⟩ := hg.near c hc (by rw [hbd]; linarith)
  have h6 := abs_im_sub_le w c
  rw [hbd] at h6
  have hlt : c.im < 3 * w.im / 2 := by
    have := (abs_le.1 h6).1; linarith [h2]
  have ht0 : 0 < c.im := by linarith
  have hle := hg.height_le
  have hct : c.im ∈ Ioo 0 y₀ := ⟨ht0, by linarith⟩
  have hvec : (p + τ * w - (p + τ * c)) / δ = τ * ((w - c) / δ) := by ring
  refine ⟨c.im, ht0, hct.2, by rw [← him, abs_sub_comm]; exact h6, ?_⟩
  rcases h5 with h5 | h5
  · left
    have hce : c = fm c.im + c.im * I := by rw [← h5, re_add_im]
    have hN := ((hg.normal le_rfl hδ.1 hxy.2.2.1 (f := fm) (by simp) ⟨ht0, hlt⟩
      (hA.differentiableAt (by simp) hct) (by rw [← hce]; exact hbd)).1 rfl).2
    rw [← hce] at hN
    refine ⟨by rw [← hce], by rw [hvec, hN], ?_⟩
    rw [hvec, hN, show τ * unitNormal (deriv fm c.im) - τ = τ * (unitNormal (deriv fm c.im) - 1) by
      ring, norm_mul, hτ, one_mul]
    exact (norm_unitNormal_sub_one_le _).trans (e1 _ ⟨ht0, by linarith⟩)
  · right
    have hce : c = fp c.im + c.im * I := by rw [← h5, re_add_im]
    have hN := ((hg.normal le_rfl hδ.1 hxy.2.2.1 (f := fp) (by simp) ⟨ht0, hlt⟩
      (hA.differentiableAt (by simp) hct) (by rw [← hce]; exact hbd)).2 rfl).2
    rw [← hce] at hN
    refine ⟨by rw [← hce], by rw [hvec, hN, mul_neg], ?_⟩
    rw [hvec, hN, show τ * -unitNormal (deriv fp c.im) + τ =
      -(τ * (unitNormal (deriv fp c.im) - 1)) by ring, norm_neg, norm_mul, hτ, one_mul]
    exact (norm_unitNormal_sub_one_le _).trans (e2 _ ⟨ht0, by linarith⟩)

/-- (640-648) For small `δ` and every closest point `a = (x, y)` at depth `δ`: each graph has a
nearest boundary point `(f_±(y_±), y_±)`, with `|y_± - y| ≤ δ`, and
`f_±(y) - x = ± δ / √(1 + f_±'(y_±)²)` up to `δ sup_{|t - y| ≤ δ} |f_±'(t)|`, which is at most
`ε δ`. -/
theorem sides_normal_formula (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x y : ℝ,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p δ (p + τ * (x + y * I)) →
      Icc (y - δ) (y + δ) ⊆ Ioo 0 y₀ ∧
      ∀ f s, (f = fm ∧ s = -1 ∨ f = fp ∧ s = (1 : ℝ)) →
        (∀ t ∈ Icc (y - δ) (y + δ), |deriv f t| ≤ ε) ∧
        ∃ t ∈ Icc (y - δ) (y + δ), p + τ * (f t + t * I) ∈ frontier D ∧
          dist (p + τ * (x + y * I)) (p + τ * (f t + t * I)) = δ ∧
          |f y - x - s * (δ / √(1 + deriv f t ^ 2))| ≤
            δ * sSup ((fun t ↦ |deriv f t|) '' Icc (y - δ) (y + δ)) := by
  obtain ⟨hτ, hy₀, r₀, hr₀, h⟩ := exists_localBranch hD hB
  have hA := isArcPair_of hB
  obtain ⟨η₁, hη₁, e1⟩ := h.flat_left.abs_deriv_le hε
  obtain ⟨η₂, hη₂, e2⟩ := h.flat_right.abs_deriv_le hε
  have hr₀0 := h.pos
  set y₁ := min (r₀ / 2) (min (η₁ / 2) (η₂ / 2)) with hy₁
  have hy₁0 : 0 < y₁ := by positivity
  have l1 : y₁ ≤ r₀ / 2 := min_le_left _ _
  have l2 : y₁ ≤ η₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have l3 : y₁ ≤ η₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ₀, h0, h1⟩ := isMin_sides h hr₀ hr (by norm_num : (0 : ℝ) < 1 / 8) le_rfl hy₁0
  filter_upwards [Ioc_mem_nhdsGT h0] with δ hδ x y hxy
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = x + y * I := ⟨_, rfl⟩
  have him : w.im = y := by simp [hw]
  have hre : w.re = x := by simp [hw]
  rw [← hw] at hxy ⊢
  rw [isClosestAtDepth_frame hτ] at hxy
  obtain ⟨hg, h2, -, -, h3⟩ := h1 δ hδ w hxy
  rw [← him, ← hre]
  have hi := hg.im_pos
  have hle := hg.height_le
  have hδ0 := hδ.1
  have hsub : Icc (w.im - δ) (w.im + δ) ⊆ Ioo 0 (3 * w.im / 2) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨fun t ht ↦ ⟨(hsub ht).1, by linarith [(hsub ht).2]⟩, fun f s hfs ↦ ?_⟩
  have hf : f ∈ ({fm, fp} : Set (ℝ → ℝ)) := by
    rcases hfs with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have hslope : ∀ t ∈ Icc (w.im - δ) (w.im + δ), |deriv f t| ≤ ε := by
    intro t ht
    have h5 := hsub ht
    rcases hfs with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact e1 t ⟨h5.1, by linarith [h5.2]⟩
    · exact e2 t ⟨h5.1, by linarith [h5.2]⟩
  refine ⟨hslope, ?_⟩
  have hcont : ContinuousOn f (Icc 0 y₁) := by
    have hs : Icc 0 y₁ ⊆ Icc 0 r₀ := Icc_subset_Icc_right (by linarith)
    rcases hfs with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact h.cont_left.mono hs
    · exact h.cont_right.mono hs
  have hK : IsCompact (arc f y₁) := isCompact_Icc.image_of_continuousOn
    ((continuous_ofReal.comp_continuousOn hcont).add (by fun_prop))
  obtain ⟨_, ⟨t, ht, rfl⟩, h4⟩ := hK.exists_infDist_eq_dist
    ⟨_, 0, ⟨le_rfl, hy₁0.le⟩, rfl⟩ w
  rw [h3 f hf] at h4
  have h4 : dist w (f t + t * I) = δ := h4.symm
  have h5 := abs_im_sub_le w (f t + t * I)
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add, h4] at h5
  rw [abs_le] at h5
  have htI : t ∈ Icc (w.im - δ) (w.im + δ) := ⟨by linarith [h5.2], by linarith [h5.1]⟩
  have htO := hsub htI
  have hdf : ∀ u ∈ Icc (w.im - δ) (w.im + δ), DifferentiableAt ℝ f u := fun u hu ↦
    hA.differentiableAt hf ⟨(hsub hu).1, by linarith [(hsub hu).2]⟩
  refine ⟨t, htI, ?_, by rw [dist_frame hτ]; exact h4, ?_⟩
  · have := hg.arc_mem f hf t ⟨htO.1.le, htO.2.le⟩
    rw [← frontier_frame hτ] at this
    exact this
  have hbdd : BddAbove ((fun t ↦ |deriv f t|) '' Icc (w.im - δ) (w.im + δ)) :=
    ⟨ε, by rintro _ ⟨u, hu, rfl⟩; exact hslope u hu⟩
  set M := sSup ((fun t ↦ |deriv f t|) '' Icc (w.im - δ) (w.im + δ)) with hM
  have hMV : |f w.im - f t| ≤ M * |w.im - t| := by
    have hy : w.im ∈ Icc (w.im - δ) (w.im + δ) := ⟨by linarith, by linarith⟩
    have := (convex_Icc (w.im - δ) (w.im + δ)).norm_image_sub_le_of_norm_deriv_le (f := f) (C := M)
      hdf (fun u hu ↦ le_csSup hbdd ⟨u, hu, rfl⟩) htI hy
    simpa [Real.norm_eq_abs] using this
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (le_csSup hbdd ⟨t, htI, rfl⟩)
  have hMV2 : |f w.im - f t| ≤ δ * M := by
    refine hMV.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [h5.1], h5.2⟩) hM0
  have hN := hg.normal le_rfl hδ0 hxy.2.2.1 hf htO (hdf t htI) h4
  have hfin : f w.im - w.re - s * (δ / √(1 + deriv f t ^ 2)) = f w.im - f t := by
    rcases hfs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith [(hN.1 rfl).1]
    · linarith [(hN.2 rfl).1]
  rw [hfin]
  exact hMV2

end AKMW.Geometry

end
