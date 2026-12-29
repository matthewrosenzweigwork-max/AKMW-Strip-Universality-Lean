module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import AKMW.Defs.IsArcPair
public import AKMW.Lib.Geometry.LocalBranch
public import AKMW.Lib.Geometry.SqrtArc

/-!
# From the square root coordinate to the two graphs of a cusp (657-663)

In the coordinate `ζ = s + i σ` with `w = x + i y = i ζ²`, that is `x = -2 s σ`, `y = s² - σ²`, the
complement of the droplet is the image of `{σ > -F(s)}`, with `F` analytic and `F(0) = F'(0) = 0`.
Then the droplet is the region between two graphs `x = g(±√y)`, `g(t) = O(t³)`.
-/

open Filter Topology Set Metric Complex

public section

namespace AKMW.Geometry

theorem flat_of_analyticAt {F : ℝ → ℝ} (h : AnalyticAt ℝ F 0) (h0 : F 0 = 0) (h1 : deriv F 0 = 0) :
    Flat F := by
  refine ⟨h0, fun ε hε ↦ ?_⟩
  have h2 := h.hasStrictDerivAt
  rw [h1] at h2
  have h3 := h2.hasStrictFDerivAt.isLittleO.def hε
  obtain ⟨η, hη, h4⟩ := Metric.eventually_nhds_iff.1 h3
  refine ⟨η / 2, by positivity, fun y hy z hz ↦ ?_⟩
  have h5 := h4 (y := (y, z)) (by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
    rw [abs_of_nonneg hy.1, abs_of_nonneg hz.1]
    exact ⟨by linarith [hy.2], by linarith [hz.2]⟩)
  simpa using h5

/-- On a level `s² - σ² = y > 0` with `s > 0`, the product `s σ` increases with `σ`. -/
theorem mul_le_mul_iff_of_level {s s' σ σ' : ℝ} (hs : 0 < s) (hs' : 0 < s')
    (h : s ^ 2 - σ ^ 2 = s' ^ 2 - σ' ^ 2) : s * σ ≤ s' * σ' ↔ σ ≤ σ' := by
  have ha : 0 < s + s' := by positivity
  have key : 2 * (s + s') * (s' * σ' - s * σ) =
      (σ' - σ) * ((s + s') ^ 2 + (σ + σ') ^ 2) := by linear_combination (-(σ + σ')) * h
  have hP : 0 < (s + s') ^ 2 + (σ + σ') ^ 2 := by positivity
  constructor
  · intro h1
    by_contra h2
    push Not at h2
    nlinarith [mul_pos (sub_pos.2 h2) hP, mul_nonneg ha.le (sub_nonneg.2 h1)]
  · intro h1
    by_contra h2
    push Not at h2
    nlinarith [mul_nonneg (sub_nonneg.2 h1) hP.le, mul_pos ha (sub_pos.2 h2)]

theorem abs_sub_le_of_level {s s' σ σ' : ℝ} (hs : 0 < s) (hs' : 0 < s')
    (h : s ^ 2 - σ ^ 2 = s' ^ 2 - σ' ^ 2) (hy : 0 < s ^ 2 - σ ^ 2) : |s - s'| ≤ |σ - σ'| := by
  have ha : 0 < s + s' := by positivity
  have h1 : |σ| ≤ s := abs_le_of_sq_le_sq (by linarith) hs.le
  have h2 : |σ'| ≤ s' := abs_le_of_sq_le_sq (by linarith) hs'.le
  have h3 : |s - s'| * (s + s') = |σ - σ'| * |σ + σ'| := by
    rw [← abs_of_pos ha, ← abs_mul, ← abs_mul]
    congr 1; linear_combination h
  have h4 : |σ + σ'| ≤ s + s' := (abs_add_le _ _).trans (add_le_add h1 h2)
  have h5 : |s - s'| * (s + s') ≤ |σ - σ'| * (s + s') := by rw [h3]; gcongr
  exact le_of_mul_le_mul_right h5 ha

/-- On the level `y`, the side of the curve `σ = -F(s)` is decided by `x = -2 s σ`. -/
theorem side_iff {F : ℝ → ℝ} {η s s' σ : ℝ}
    (hL : ∀ a ∈ Icc 0 η, ∀ b ∈ Icc 0 η, |F a - F b| ≤ 1 / 4 * |a - b|) (hs : s ∈ Ioc 0 η)
    (hs' : s' ∈ Ioc 0 η) (hy : 0 < s ^ 2 - σ ^ 2) (h : s ^ 2 - σ ^ 2 = s' ^ 2 - F s' ^ 2) :
    σ ≤ -F s ↔ 2 * s' * F s' ≤ -2 * s * σ := by
  have h' : s ^ 2 - σ ^ 2 = s' ^ 2 - (-F s') ^ 2 := by rw [neg_sq]; exact h
  have h1 := mul_le_mul_iff_of_level hs.1 hs'.1 h'
  have h2 := abs_sub_le_of_level hs.1 hs'.1 h' hy
  have h3 := abs_le.1 (hL s ⟨hs.1.le, hs.2⟩ s' ⟨hs'.1.le, hs'.2⟩)
  have h4 : 2 * s' * F s' ≤ -2 * s * σ ↔ s * σ ≤ s' * -F s' := by
    constructor <;> intro <;> linarith
  rw [h4, h1]
  constructor
  · intro h5
    by_contra h6
    push Not at h6
    rw [abs_of_pos (by linarith : 0 < σ - -F s')] at h2
    linarith [h3.1]
  · intro h5
    by_contra h6
    push Not at h6
    rw [abs_of_nonpos (by linarith : σ - -F s' ≤ 0)] at h2
    linarith [h3.2]

/-- (657-663) The two graphs at a cusp. -/
theorem cusp_graph {F : ℝ → ℝ} {E : Set ℂ} (hF : AnalyticAt ℝ F 0) (h0 : F 0 = 0)
    (h1 : deriv F 0 = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hE : ∀ w : ℂ, ‖w‖ < ρ → (w ∈ E ↔ ∀ ζ : ℂ, w = I * ζ ^ 2 → ζ.im ≤ -F ζ.re))
    (hJ : ∀ s σ : ℝ, |s| < ρ → |σ| < ρ → -F s ≤ σ → σ ≤ F (-s) → s = 0) :
    ∃ fm fp : ℝ → ℝ, (∃ ρ' > 0, ∀ w : ℂ, ‖w‖ < ρ' →
        (w ∈ E ↔ w = 0 ∨ (0 < w.im ∧ fm w.im ≤ w.re ∧ w.re ≤ fp w.im))) ∧
      ∃ Y > 0, ∃ C, ∀ y₁ ∈ Ioc 0 Y, IsArcPair fm fp y₁ ∧
        ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)), AnalyticOnNhd ℝ f (Ioo 0 y₁) ∧
          ∀ y ∈ Ioo 0 y₁, |deriv (deriv f) y| ≤ C / y := by
  obtain ⟨B, hB, hB0, hBS, q, hq, hBq⟩ := exists_sqrt_param hF h0 h1
  -- the reflected function
  have hneg : AnalyticAt ℝ (fun s : ℝ ↦ -s) 0 := by fun_prop
  have hF' : AnalyticAt ℝ (fun s ↦ F (-s)) 0 :=
    AnalyticAt.fun_comp (by simpa using hF) hneg
  obtain ⟨η₁, hη₁, hL₁⟩ := (flat_of_analyticAt hF h0 h1).2 (1 / 4) (by norm_num)
  obtain ⟨η₂, hη₂, hL₂⟩ := (flat_of_analyticAt hF' (by simpa using h0)
    (by rw [deriv_comp_neg, neg_zero, h1, neg_zero])).2 (1 / 4) (by norm_num)
  set η := min (min η₁ η₂) (ρ / 2) with hη
  have hη0 : 0 < η := by positivity
  have e1 : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : η ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : η ≤ ρ / 2 := min_le_right _ _
  have hL₁ : ∀ a ∈ Icc 0 η, ∀ b ∈ Icc 0 η, |F a - F b| ≤ 1 / 4 * |a - b| := fun a ha b hb ↦
    hL₁ a ⟨ha.1, ha.2.trans e1⟩ b ⟨hb.1, hb.2.trans e1⟩
  have hL₂ : ∀ a ∈ Icc 0 η, ∀ b ∈ Icc 0 η, |F (-a) - F (-b)| ≤ 1 / 4 * |a - b| := fun a ha b hb ↦
    hL₂ a ⟨ha.1, ha.2.trans e2⟩ b ⟨hb.1, hb.2.trans e2⟩
  have hF₁ : ∀ s ∈ Icc 0 η, |F s| ≤ s / 4 := by
    intro s hs
    have := hL₁ s hs 0 ⟨le_rfl, hη0.le⟩
    rw [h0, sub_zero, sub_zero, abs_of_nonneg hs.1] at this; linarith
  have hF₂ : ∀ s ∈ Icc 0 η, |F (-s)| ≤ s / 4 := by
    intro s hs
    have := hL₂ s hs 0 ⟨le_rfl, hη0.le⟩
    rw [neg_zero, h0, sub_zero, sub_zero, abs_of_nonneg hs.1] at this; linarith
  have hBT : Tendsto B (𝓝 0) (𝓝 0) := by
    have := hB.continuousAt.tendsto
    rwa [hB0] at this
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.eventually_nhds_iff.1
    ((hBS.and hBq).and (hBT.eventually (Metric.ball_mem_nhds 0 hη0)))
  set δ := min δ₀ η with hδdef
  have hδ0 : 0 < δ := by positivity
  -- the two parameters at height `y`
  have hp : ∀ y, 0 < y → √y < δ → B √y ∈ Ioc 0 η ∧ B √y ^ 2 - F (B √y) ^ 2 = y ∧
      2 * B √y * F (B √y) = √y ^ 3 * q √y ∧ -B (-√y) ∈ Ioc 0 η ∧
      (-B (-√y)) ^ 2 - F (B (-√y)) ^ 2 = y ∧
      2 * B (-√y) * F (B (-√y)) = √y ^ 3 * -q (-√y) := by
    intro y hy hyδ
    have hs : 0 < √y := Real.sqrt_pos.2 hy
    have hs2 : √y ^ 2 = y := Real.sq_sqrt hy.le
    have hyδ₀ : √y < δ₀ := hyδ.trans_le (min_le_left _ _)
    obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := hδ (y := √y) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs]; exact hyδ₀)
    obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := hδ (y := -√y) (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hs]; exact hyδ₀)
    have a4 : |B √y| < η := by simpa using a4
    have b4 : |B (-√y)| < η := by simpa using b4
    rw [neg_sq] at b1
    have a5 : 0 < B √y := by
      refine lt_of_le_of_ne (nonneg_of_mul_nonneg_right a2 hs) fun h ↦ ?_
      rw [← h, h0, hs2] at a1; norm_num at a1; exact hy.ne a1
    have b5 : 0 < -B (-√y) := by
      refine lt_of_le_of_ne ?_ fun h ↦ ?_
      · exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ √y * -B (-√y)) hs
      · have h' : B (-√y) = 0 := by linarith
        rw [h', h0, hs2] at b1; norm_num at b1; exact hy.ne b1
    refine ⟨⟨a5, (le_abs_self _).trans a4.le⟩, by rw [a1, hs2], a3,
      ⟨b5, (neg_le_abs _).trans b4.le⟩, by rw [neg_sq, b1, hs2], by rw [b3]; ring⟩
  set fm : ℝ → ℝ := fun y ↦ √y ^ 3 * q √y with hfm
  set fp : ℝ → ℝ := fun y ↦ √y ^ 3 * -q (-√y) with hfp
  -- the sides at height `y`
  have hside : ∀ s σ, s ∈ Ioc 0 η → 0 < s ^ 2 - σ ^ 2 → √(s ^ 2 - σ ^ 2) < δ →
      (σ ≤ -F s ↔ fm (s ^ 2 - σ ^ 2) ≤ -2 * s * σ) ∧
      (-σ ≤ -F (-s) ↔ -2 * s * σ ≤ fp (s ^ 2 - σ ^ 2)) := by
    intro s σ hs hy hyδ
    obtain ⟨a1, a2, a3, b1, b2, b3⟩ := hp _ hy hyδ
    have c1 := side_iff hL₁ hs a1 hy a2.symm
    have c2 := side_iff (F := fun s ↦ F (-s)) hL₂ hs b1 (σ := -σ) (by rwa [neg_sq])
      (by simp only [neg_neg]; rw [b2, neg_sq])
    simp only [neg_neg] at c2
    refine ⟨by rw [c1, a3], ?_⟩
    rw [c2, hfp]
    simp only
    rw [← b3]
    constructor <;> intro <;> linarith
  have hlt : ∀ y, 0 < y → √y < δ → fm y < fp y := by
    intro y hy hyδ
    obtain ⟨a1, a2, a3, b1, b2, b3⟩ := hp y hy hyδ
    have hFs := hF₁ _ ⟨a1.1.le, a1.2⟩
    have k1 : F (-B √y) < -F (B √y) := by
      by_contra hcon
      push Not at hcon
      refine a1.1.ne' (hJ (B √y) (-F (B √y)) ?_ ?_ le_rfl hcon)
      · rw [abs_of_pos a1.1]; linarith [a1.2]
      · rw [abs_neg]; linarith [a1.2, a1.1]
    have hlev : B √y ^ 2 - (-F (B √y)) ^ 2 = y := by rw [neg_sq, a2]
    have k2 := (hside (B √y) (-F (B √y)) a1 (by rw [hlev]; exact hy) (by rw [hlev]; exact hyδ)).2
    rw [hlev] at k2
    have k3 : -2 * B √y * -F (B √y) = fm y := by rw [hfm]; simp only; rw [← a3]; ring
    rw [k3] at k2
    refine lt_of_le_of_ne (k2.1 (by linarith)) fun heq ↦ ?_
    have hlev2 : B √y ^ 2 - (-F (B √y)) ^ 2 = (-B (-√y)) ^ 2 - F (B (-√y)) ^ 2 := by
      rw [hlev, b2]
    have hprod : B √y * -F (B √y) = -B (-√y) * F (B (-√y)) := by
      have h3 : fp y = 2 * B (-√y) * F (B (-√y)) := b3.symm
      rw [← k3, h3] at heq; linarith
    have m1 := (mul_le_mul_iff_of_level a1.1 b1.1 hlev2).1 hprod.le
    have m2 := (mul_le_mul_iff_of_level b1.1 a1.1 hlev2.symm).1 hprod.ge
    have m3 : -F (B √y) = F (B (-√y)) := le_antisymm m1 m2
    have m4 : B √y = -B (-√y) := by
      rw [m3] at hlev2
      exact (pow_left_inj₀ a1.1.le b1.1.le two_ne_zero).1 (by linarith)
    rw [m4, neg_neg, ← m3] at k1
    rw [← m4] at k1
    exact lt_irrefl _ k1
  refine ⟨fm, fp, ⟨min ρ (δ ^ 2), by positivity, fun w hw ↦ ?_⟩, ?_⟩
  · -- the set
    obtain ⟨ζ, hζ, hre⟩ : ∃ ζ : ℂ, w = I * ζ ^ 2 ∧ 0 ≤ ζ.re := by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-(I * w)) (two_pos)
      have hz' : w = I * z ^ 2 := by rw [hz]; linear_combination w * I_sq
      rcases le_total 0 z.re with h2 | h2
      · exact ⟨z, hz', h2⟩
      · exact ⟨-z, by rw [neg_sq]; exact hz', by simpa using h2⟩
    have hwre : w.re = -2 * ζ.re * ζ.im := by rw [hζ, sq]; simp; ring
    have hwim : w.im = ζ.re ^ 2 - ζ.im ^ 2 := by rw [hζ, sq]; simp; ring
    have hnorm : ‖ζ‖ < δ := by
      have h2 : ‖w‖ = ‖ζ‖ ^ 2 := by rw [hζ, norm_mul, norm_I, one_mul, norm_pow]
      have h3 := hw.trans_le (min_le_right _ _)
      rw [h2] at h3
      exact lt_of_pow_lt_pow_left₀ 2 hδ0.le h3
    have hsη : ζ.re ≤ η := ((le_abs_self _).trans (abs_re_le_norm ζ)).trans
      (hnorm.le.trans (min_le_right _ _))
    have hyδ : √(ζ.re ^ 2 - ζ.im ^ 2) < δ := by
      refine lt_of_le_of_lt ?_ ((abs_re_le_norm ζ).trans_lt hnorm)
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ζ.im])
    have hmem : w ∈ E ↔ ζ.im ≤ -F ζ.re ∧ -ζ.im ≤ -F (-ζ.re) := by
      rw [hE w (hw.trans_le (min_le_left _ _))]
      constructor
      · intro h2
        exact ⟨h2 ζ hζ, by simpa using h2 (-ζ) (by rw [neg_sq]; exact hζ)⟩
      · rintro ⟨h2, h3⟩ ζ' hζ'
        rw [hζ] at hζ'
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 (mul_left_cancel₀ I_ne_zero hζ') with h4 | h4
        · rw [← h4]; exact h2
        · have : ζ' = -ζ := by rw [h4, neg_neg]
          rw [this]; simpa using h3
    rw [hmem]
    have hmain : 0 < ζ.re → 0 < ζ.re ^ 2 - ζ.im ^ 2 →
        ((ζ.im ≤ -F ζ.re ∧ -ζ.im ≤ -F (-ζ.re)) ↔ fm w.im ≤ w.re ∧ w.re ≤ fp w.im) := by
      intro h2 h3
      obtain ⟨h4, h5⟩ := hside ζ.re ζ.im ⟨h2, hsη⟩ h3 hyδ
      rw [hwim, hwre, h4, h5]
    constructor
    · rintro ⟨h2, h3⟩
      rcases hre.eq_or_lt with h4 | h4
      · rw [← h4, h0] at h2
        rw [← h4, neg_zero, h0] at h3
        have : ζ = 0 := Complex.ext h4.symm (le_antisymm (by simpa using h2) (by simpa using h3))
        left; rw [hζ, this]; simp
      · right
        have h5 := abs_le.1 (hF₁ ζ.re ⟨hre, hsη⟩)
        have h6 := abs_le.1 (hF₂ ζ.re ⟨hre, hsη⟩)
        have h7 : 0 < ζ.re ^ 2 - ζ.im ^ 2 := by
          have a1 : ζ.im ≤ ζ.re / 4 := by linarith [h5.1]
          have a2 : -(ζ.re / 4) ≤ ζ.im := by linarith [h6.1]
          nlinarith
        exact ⟨by rw [hwim]; exact h7, (hmain h4 h7).1 ⟨h2, h3⟩⟩
    · rintro (h2 | ⟨h2, h3⟩)
      · have : ζ = 0 := by
          rw [h2] at hζ
          simpa using hζ.symm
        simp [this, h0]
      · rw [hwim] at h2
        have h4 : 0 < ζ.re := lt_of_le_of_ne hre fun h ↦ by
          rw [← h] at h2; nlinarith [sq_nonneg ζ.im]
        exact (hmain h4 h2).2 h3
  · -- regularity
    have hq' : AnalyticAt ℝ (fun S ↦ -q (-S)) 0 :=
      (AnalyticAt.fun_comp (by simpa using hq) hneg).neg
    obtain ⟨Y₁, hY₁, C₁, c1⟩ := sqrt_arc (f := fm) hq (pow_pos hδ0 2) fun y _ ↦ rfl
    obtain ⟨Y₂, hY₂, C₂, c2⟩ := sqrt_arc (f := fp) hq' (pow_pos hδ0 2) fun y _ ↦ rfl
    refine ⟨min Y₁ Y₂, lt_min hY₁.1 hY₂.1, max C₁ C₂, fun y₁ hy₁ ↦ ?_⟩
    obtain ⟨d1, d2, d3, d4, d5⟩ := c1 y₁ ⟨hy₁.1, hy₁.2.trans (min_le_left _ _)⟩
    obtain ⟨g1, g2, g3, g4, g5⟩ := c2 y₁ ⟨hy₁.1, hy₁.2.trans (min_le_right _ _)⟩
    refine ⟨⟨hy₁.1, d1, g1, d2, g2, d3, g3, fun y hy ↦ hlt y hy.1 ?_⟩, ?_⟩
    · rw [Real.sqrt_lt' hδ0]
      exact hy.2.trans_le ((hy₁.2.trans (min_le_left _ _)).trans hY₁.2.le)
    · rintro f (rfl | rfl)
      · exact ⟨d4, fun y hy ↦ (d5 y hy).trans (div_le_div_of_nonneg_right (le_max_left _ _) hy.1.le)⟩
      · exact ⟨g4, fun y hy ↦ (g5 y hy).trans (div_le_div_of_nonneg_right (le_max_right _ _) hy.1.le)⟩

end AKMW.Geometry

end
