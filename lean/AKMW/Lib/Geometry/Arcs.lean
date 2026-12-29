module

public import AKMW.Lib.Geometry.Cusp
public import AKMW.Lib.Geometry.Double

/-!
# Regularity of the arcs at an AKMW singularity (657-662, 669-672, 705-706)

The arcs in the arcs hypothesis are determined by `D`, up to the reflection `τ ↦ -τ` at a double
point. So near the tip any admissible arcs coincide with the constructed ones, which are analytic
for `y > 0` with second derivative `O(1/y)`.
-/

open Filter Topology Set Metric Complex
open scoped ComplexConjugate

public section

namespace AKMW.Geometry

variable {D : Set ℂ} {p : ℂ}

/-- `f` is analytic on some `(0, Y)` with `f'' = O(1/y)` there (705-706). -/
@[expose] def ArcRegular (f : ℝ → ℝ) : Prop :=
  ∃ Y > 0, ∃ C, AnalyticOnNhd ℝ f (Ioo 0 Y) ∧ ∀ y ∈ Ioo 0 Y, |deriv (deriv f) y| ≤ C / y

theorem ArcRegular.congr {f g : ℝ → ℝ} (hg : ArcRegular g) (h : ∀ᶠ y in 𝓝[>] 0, f y = g y) :
    ArcRegular f := by
  obtain ⟨Y, hY, C, h1, h2⟩ := hg
  obtain ⟨η, hη, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  have hη : 0 < η := hη
  have h4 : ∀ y ∈ Ioo 0 η, f =ᶠ[𝓝 y] g := fun y hy ↦
    Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) h3
  refine ⟨min Y η, by positivity, C, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · exact (h1 y ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩).congr
      (h4 y ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩).symm
  · rw [(h4 y ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩).deriv.deriv_eq]
    exact h2 y ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩

theorem arcRegular_of_analyticAt {f : ℝ → ℝ} (h : AnalyticAt ℝ f 0) : ArcRegular f := by
  obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff.1 (h.eventually_analyticAt.and
    (h.deriv.deriv.continuousAt.abs.eventually_lt_const (lt_add_one _)))
  refine ⟨min η 1, by positivity, |deriv (deriv f) 0| + 1, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · exact (h1 (by rw [dist_zero_right, Real.norm_of_nonneg hy.1.le]
                  exact hy.2.trans_le (min_le_left _ _))).1
  · refine (h1 (by rw [dist_zero_right, Real.norm_of_nonneg hy.1.le]
                   exact hy.2.trans_le (min_le_left _ _))).2.le.trans ?_
    rw [le_div_iff₀ hy.1]
    exact mul_le_of_le_one_right (by positivity) (hy.2.le.trans (min_le_right _ _))

/-- If `D` lies in arbitrarily thin double cones about the imaginary axis of the frame `τ'`, any
branch of `D` at `p` has direction `±τ'`. -/
theorem direction_eq {τ τ' : ℂ} (hτ : ‖τ‖ = 1) (hτ' : ‖τ'‖ = 1) {fm fp : ℝ → ℝ} {r₀ : ℝ}
    (h : LocalBranch ((fun w ↦ p + τ * w) ⁻¹' D) fm fp r₀)
    (hcone : ∀ ε > 0, ∃ ρ > 0, ∀ w : ℂ, ‖w‖ < ρ → p + τ' * w ∈ D → |w.re| ≤ ε * |w.im|) :
    τ = τ' ∨ τ = -τ' := by
  set u : ℂ := conj τ' * τ with hu
  have huτ : τ = τ' * u := by
    rw [hu, ← mul_assoc, mul_conj, normSq_eq_norm_sq, hτ']; simp
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_mul, RCLike.norm_conj, hτ, hτ', one_mul]
  set m : ℝ → ℝ := fun y ↦ (fm y + fp y) / 2 with hm
  have hm0 : ∀ ε > 0, ∀ᶠ y in 𝓝[>] (0 : ℝ), |m y| ≤ ε * y := by
    intro ε hε
    obtain ⟨η₁, h1, h2⟩ := h.flat_left.abs_le hε
    obtain ⟨η₂, h3, h4⟩ := h.flat_right.abs_le hε
    filter_upwards [Ioo_mem_nhdsGT (lt_min h1 h3)] with y hy
    have a1 := abs_le.1 (h2 y ⟨hy.1.le, hy.2.le.trans (min_le_left _ _)⟩)
    have a2 := abs_le.1 (h4 y ⟨hy.1.le, hy.2.le.trans (min_le_right _ _)⟩)
    exact abs_le.2 ⟨by simp only [hm]; linarith [a1.1, a2.1],
      by simp only [hm]; linarith [a1.2, a2.2]⟩
  have hlim : Tendsto (fun y : ℝ ↦ u * (((m y / y : ℝ) : ℂ) + I)) (𝓝[>] 0) (𝓝 (u * I)) := by
    have h1 : Tendsto (fun y ↦ m y / y) (𝓝[>] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hm0 (ε / 2) (by positivity), self_mem_nhdsWithin] with y h1 h2
      have h2 : 0 < y := h2
      rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos h2, div_lt_iff₀ h2]
      nlinarith
    have h2 := (((continuous_ofReal.tendsto 0).comp h1).add_const I).const_mul u
    simpa using h2
  have hle : ∀ ε > 0, |(u * I).re| ≤ ε * |(u * I).im| := by
    intro ε hε
    obtain ⟨ρ, hρ, h1⟩ := hcone ε hε
    refine le_of_tendsto_of_tendsto ((continuous_re.tendsto _).comp hlim).abs
      (((continuous_im.tendsto _).comp hlim).abs.const_mul ε) ?_
    have hr := h.pos
    filter_upwards [hm0 1 one_pos, Ioo_mem_nhdsGT (by positivity : 0 < min r₀ ρ / 2)] with y a1 a2
    have hy := a2.1
    set w : ℂ := (m y : ℂ) + y * I with hw
    have hre : w.re = m y := by simp [hw]
    have him : w.im = y := by simp [hw]
    have hn : ‖w‖ < min r₀ ρ := by
      have := norm_le_abs_re_add_abs_im w
      rw [hre, him, abs_of_pos hy] at this; linarith [a2.2]
    have hlt := h.lt y ⟨hy, by linarith [a2.2, min_le_left r₀ ρ]⟩
    have hwE := (h.mem_iff_of_pos (w := w) (hn.trans_le (min_le_left _ _)) (by rwa [him])).2
      (by rw [him, hre]; constructor <;> simp only [hm] <;> linarith)
    have h2 := h1 (u * w) (by rw [norm_mul, hu1, one_mul]; exact hn.trans_le (min_le_right _ _))
      (by have h3 : p + τ * w ∈ D := hwE
          rwa [huτ, mul_assoc] at h3)
    have h3 : u * w = y * (u * (((m y / y : ℝ) : ℂ) + I)) := by
      rw [hw]; push_cast
      have : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
      field_simp
    rw [h3, re_ofReal_mul, im_ofReal_mul, abs_mul, abs_mul, abs_of_pos hy] at h2
    have h4 : y * |(u * (((m y / y : ℝ) : ℂ) + I)).re| ≤
        y * (ε * |(u * (((m y / y : ℝ) : ℂ) + I)).im|) := by linarith
    exact le_of_mul_le_mul_left h4 hy
  have h0 : u.im = 0 := by
    have h1 : |(u * I).re| ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h2 := hle ε hε
      have h3 : |(u * I).im| ≤ 1 := (abs_im_le_norm _).trans (by rw [norm_mul, hu1, norm_I, one_mul])
      nlinarith
    simpa using abs_nonpos_iff.1 h1
  have h1 : u = (u.re : ℂ) := by apply Complex.ext <;> simp [h0]
  have h2 : |u.re| = 1 := by rw [h1, Complex.norm_real] at hu1; exact hu1
  rcases (abs_eq one_pos.le).1 h2 with h3 | h3
  · left; rw [huτ, h1, h3]; simp
  · right; rw [huτ, h1, h3]; simp

/-- The arcs are determined by the horizontal slices of the set. -/
theorem slices_eq {E : Set ℂ} {fm fp : ℝ → ℝ} {r₀ : ℝ} (h : LocalBranch E fm fp r₀) {a b : ℝ → ℝ}
    (ha : Tendsto a (𝓝[>] 0) (𝓝 0)) (hb : Tendsto b (𝓝[>] 0) (𝓝 0))
    (hab : ∀ᶠ y in 𝓝[>] 0, a y ≤ b y) {ρ : ℝ} (hρ : 0 < ρ)
    (hE : ∀ w : ℂ, ‖w‖ < ρ → 0 < w.im → (w ∈ E ↔ a w.im ≤ w.re ∧ w.re ≤ b w.im)) :
    ∀ᶠ y in 𝓝[>] 0, fm y = a y ∧ fp y = b y := by
  have hr := h.pos
  have ht : ∀ {f : ℝ → ℝ}, Flat f → Tendsto f (𝓝[>] 0) (𝓝 0) := by
    intro f hf
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨η, h1, h2⟩ := hf.abs_le one_pos
    filter_upwards [Ioo_mem_nhdsGT (lt_min h1 hε)] with y hy
    rw [dist_zero_right, Real.norm_eq_abs]
    have := h2 y ⟨hy.1.le, hy.2.le.trans (min_le_left _ _)⟩
    linarith [hy.2.trans_le (min_le_right _ _)]
  set κ := min r₀ ρ / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  have hsm : ∀ {f : ℝ → ℝ}, Tendsto f (𝓝[>] 0) (𝓝 0) → ∀ᶠ y in 𝓝[>] 0, |f y| < κ := fun hf ↦ by
    simpa using hf.eventually (ball_mem_nhds 0 hκ0)
  filter_upwards [hab, hsm ha, hsm hb, hsm (ht h.flat_left), hsm (ht h.flat_right),
    Ioo_mem_nhdsGT hκ0] with y h1 h2 h3 h4 h5 h6
  have key : ∀ x : ℝ, |x| < κ → ((fm y ≤ x ∧ x ≤ fp y) ↔ (a y ≤ x ∧ x ≤ b y)) := by
    intro x hx
    have hre : (x + y * I : ℂ).re = x := by simp
    have him : (x + y * I : ℂ).im = y := by simp
    have hn : ‖(x + y * I : ℂ)‖ < min r₀ ρ := by
      have := norm_le_abs_re_add_abs_im (x + y * I : ℂ)
      rw [hre, him, abs_of_pos h6.1] at this; linarith [h6.2]
    have k1 := h.mem_iff_of_pos (hn.trans_le (min_le_left _ _)) (by rw [him]; exact h6.1)
    have k2 := hE _ (hn.trans_le (min_le_right _ _)) (by rw [him]; exact h6.1)
    rw [hre, him] at k1 k2
    exact k1.symm.trans k2
  have hlt := (h.lt y ⟨h6.1, by linarith [h6.2, min_le_left r₀ ρ]⟩).le
  have c1 := (key _ h4).1 ⟨le_rfl, hlt⟩
  have c2 := (key _ h5).1 ⟨hlt, le_rfl⟩
  have c3 := (key _ h2).2 ⟨le_rfl, h1⟩
  have c4 := (key _ h3).2 ⟨h1, le_rfl⟩
  exact ⟨le_antisymm c3.1 c1.1, le_antisymm c2.2 c4.2⟩

/-- An analytic function with `F(0) = F'(0) = 0` is `o(y)`. -/
theorem abs_le_of_deriv_zero {F : ℝ → ℝ} (h : AnalyticAt ℝ F 0) (h0 : F 0 = 0)
    (h1 : deriv F 0 = 0) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ y, |y| < η → |F y| ≤ ε * |y| := by
  have h2 := h.differentiableAt.hasDerivAt
  rw [h1] at h2
  obtain ⟨η, hη, h3⟩ := Metric.eventually_nhds_iff.1 (h2.hasFDerivAt.isLittleO.def hε)
  refine ⟨η, hη, fun y hy ↦ ?_⟩
  have := h3 (y := y) (by simpa using hy)
  simpa [h0] using this

/-- (657-662, 705-706) The arcs at a cusp are regular. -/
theorem cusp_arcs (hD : IsClosed D) (hc : IsConformalCusp D p) {τ : ℂ} (hτ : ‖τ‖ = 1)
    {fm fp : ℝ → ℝ} {r₀ : ℝ} (h : LocalBranch ((fun w ↦ p + τ * w) ⁻¹' D) fm fp r₀) :
    ArcRegular fm ∧ ArcRegular fp := by
  obtain ⟨τ', hτ', gm, gp, ⟨ρ, hρ, h1⟩, Y, hY, C, h2⟩ := cusp_structure hD hc
  obtain ⟨hA, h3⟩ := h2 Y ⟨hY, le_rfl⟩
  have fl1 := flat_of_contDiffOn hY hA.smooth_left hA.left_zero hA.left_deriv
  have fl2 := flat_of_contDiffOn hY hA.smooth_right hA.right_zero hA.right_deriv
  have hcone : ∀ ε > 0, ∃ ρ > 0, ∀ w : ℂ, ‖w‖ < ρ → p + τ' * w ∈ D → |w.re| ≤ ε * |w.im| := by
    intro ε hε
    obtain ⟨η₁, k1, k2⟩ := fl1.abs_le hε
    obtain ⟨η₂, k3, k4⟩ := fl2.abs_le hε
    refine ⟨min ρ (min η₁ η₂), by positivity, fun w hw hwD ↦ ?_⟩
    rcases (h1 w (hw.trans_le (min_le_left _ _))).1 hwD with rfl | ⟨b1, b2, b3⟩
    · simp
    · have b4 : w.im ≤ min η₁ η₂ :=
        ((le_abs_self _).trans (abs_im_le_norm w)).trans (hw.le.trans (min_le_right _ _))
      have a1 := abs_le.1 (k2 _ ⟨b1.le, b4.trans (min_le_left _ _)⟩)
      have a2 := abs_le.1 (k4 _ ⟨b1.le, b4.trans (min_le_right _ _)⟩)
      rw [abs_of_pos b1]
      exact abs_le.2 ⟨by linarith [a1.1], by linarith [a2.2]⟩
  have hr := h.pos
  have hττ : τ = τ' := by
    rcases direction_eq hτ hτ' h hcone with h4 | h4
    · exact h4
    · exfalso
      obtain ⟨η₁, k1, k2⟩ := h.flat_left.abs_le one_pos
      obtain ⟨y, hy0, hy⟩ : ∃ y, 0 < y ∧ y < min η₁ (min r₀ ρ / 2) := exists_between (by positivity)
      have k3 := k2 y ⟨hy0.le, hy.le.trans (min_le_left _ _)⟩
      have k4 := hy.trans_le (min_le_right _ _)
      set w : ℂ := (fm y : ℂ) + y * I with hw
      have hre : w.re = fm y := by simp [hw]
      have him : w.im = y := by simp [hw]
      have hn : ‖w‖ < min r₀ ρ := by
        have := norm_le_abs_re_add_abs_im w
        rw [hre, him, abs_of_pos hy0] at this; linarith
      have k5 : p + τ * w ∈ D := (h.mem_iff_of_pos (hn.trans_le (min_le_left _ _))
        (by rwa [him])).2 (by rw [him, hre]; exact ⟨le_rfl, (h.lt y ⟨hy0, by
          linarith [min_le_left r₀ ρ]⟩).le⟩)
      rw [h4, neg_mul, ← mul_neg] at k5
      rcases (h1 (-w) (by rw [norm_neg]; exact hn.trans_le (min_le_right _ _))).1 k5 with k6 | k6
      · have := congrArg Complex.im k6
        rw [neg_im, him, zero_im] at this; linarith
      · have := k6.1
        rw [neg_im, him] at this; linarith
  subst hττ
  have ht : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 1 f (Ico 0 Y) → f 0 = 0 → Tendsto f (𝓝[>] 0) (𝓝 0) := by
    intro f hf hf0
    have k1 := (hf.continuousOn 0 ⟨le_rfl, hY⟩).tendsto
    rw [hf0] at k1
    refine k1.mono_left (nhdsWithin_le_iff.2 ?_)
    exact mem_of_superset (Ioo_mem_nhdsGT hY) fun y hy ↦ ⟨hy.1.le, hy.2⟩
  have h5 := slices_eq h (ht hA.smooth_left hA.left_zero) (ht hA.smooth_right hA.right_zero)
    (mem_of_superset (Ioo_mem_nhdsGT hY) fun y hy ↦ (hA.lt y hy).le) hρ (fun w hw hi ↦ by
      have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hi
      rw [mem_preimage, h1 w hw]; simp [hw0, hi])
  exact ⟨ArcRegular.congr ⟨Y, hY, C, h3 gm (by simp)⟩ (h5.mono fun _ h ↦ h.1),
    ArcRegular.congr ⟨Y, hY, C, h3 gp (by simp)⟩ (h5.mono fun _ h ↦ h.2)⟩

/-- (669-672) The arcs at a double point are regular. -/
theorem double_arcs (hd : IsDoublePoint D p) {τ : ℂ} (hτ : ‖τ‖ = 1)
    {fm fp : ℝ → ℝ} {r₀ : ℝ} (h : LocalBranch ((fun w ↦ p + τ * w) ⁻¹' D) fm fp r₀) :
    ArcRegular fm ∧ ArcRegular fp := by
  obtain ⟨τ', hτ', F₁, F₂, a1, a2, z1, z2, d1, d2, hle, ρ, hρ, h1⟩ := doublePoint_structure hd
  have hcone : ∀ ε > 0, ∃ ρ > 0, ∀ w : ℂ, ‖w‖ < ρ → p + τ' * w ∈ D → |w.re| ≤ ε * |w.im| := by
    intro ε hε
    obtain ⟨η₁, k1, k2⟩ := abs_le_of_deriv_zero a1 z1 d1 hε
    obtain ⟨η₂, k3, k4⟩ := abs_le_of_deriv_zero a2 z2 d2 hε
    refine ⟨min ρ (min η₁ η₂), by positivity, fun w hw hwD ↦ ?_⟩
    obtain ⟨b2, b3⟩ := (h1 w (hw.trans_le (min_le_left _ _))).1 hwD
    have b4 : |w.im| < min η₁ η₂ := (abs_im_le_norm w).trans_lt (hw.trans_le (min_le_right _ _))
    have c1 := abs_le.1 (k2 _ (b4.trans_le (min_le_left _ _)))
    have c2 := abs_le.1 (k4 _ (b4.trans_le (min_le_right _ _)))
    exact abs_le.2 ⟨by linarith [c1.1], by linarith [c2.2]⟩
  have ht : ∀ {f : ℝ → ℝ}, AnalyticAt ℝ f 0 → f 0 = 0 → Tendsto f (𝓝[>] 0) (𝓝 0) := by
    intro f hf hf0
    have := hf.continuousAt.tendsto
    rw [hf0] at this
    exact this.mono_left nhdsWithin_le_nhds
  rcases direction_eq hτ hτ' h hcone with rfl | rfl
  · have h5 := slices_eq h (ht a1 z1) (ht a2 z2) (hle.filter_mono nhdsWithin_le_nhds) hρ
      (fun w hw _ ↦ h1 w hw)
    exact ⟨(arcRegular_of_analyticAt a1).congr (h5.mono fun _ h ↦ h.1),
      (arcRegular_of_analyticAt a2).congr (h5.mono fun _ h ↦ h.2)⟩
  · have hneg : ∀ {f : ℝ → ℝ}, AnalyticAt ℝ f 0 → AnalyticAt ℝ (fun y ↦ -f (-y)) 0 := fun hf ↦
      (AnalyticAt.fun_comp (f := fun y : ℝ ↦ -y) (by simpa using hf) (by fun_prop)).neg
    have hle' : ∀ᶠ y in 𝓝 (0 : ℝ), F₁ (-y) ≤ F₂ (-y) := by
      have : Tendsto (fun y : ℝ ↦ -y) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0 : ℝ))
      exact this.eventually hle
    have h5 := slices_eq h (a := fun y ↦ -F₂ (-y)) (b := fun y ↦ -F₁ (-y))
      (ht (hneg a2) (by simp [z2])) (ht (hneg a1) (by simp [z1]))
      ((hle'.mono fun _ h ↦ neg_le_neg h).filter_mono nhdsWithin_le_nhds) hρ (fun w hw _ ↦ by
        have h6 := h1 (-w) (by rwa [norm_neg])
        rw [mem_preimage, neg_mul, ← mul_neg, h6, neg_re, neg_im]
        constructor
        · rintro ⟨k1, k2⟩; exact ⟨by linarith, by linarith⟩
        · rintro ⟨k1, k2⟩; exact ⟨by linarith, by linarith⟩)
    exact ⟨(arcRegular_of_analyticAt (hneg a2)).congr (h5.mono fun _ h ↦ h.1),
      (arcRegular_of_analyticAt (hneg a1)).congr (h5.mono fun _ h ↦ h.2)⟩

/-- N22, addendum (657-662, 700-707): the arcs of an AKMW singularity are analytic for `y > 0`
with `f'' = O(1/y)`. -/
theorem singularity_arcs_regular (hD : IsClosed D) {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (h : IsConformalCusp D p ∧ HasOneBranch D p τ fm fp y₀ ∨
      IsDoublePoint D p ∧ HasTwoBranches D p τ fm fp y₀) :
    ∃ y₁ ∈ Ioo 0 y₀, ∃ C, ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)),
      AnalyticOnNhd ℝ f (Ioo 0 y₁) ∧ ∀ y ∈ Ioo 0 y₁, |deriv (deriv f) y| ≤ C / y := by
  obtain ⟨hτ, hy₀, r₀, -, hL⟩ := exists_localBranch hD (h.imp And.right And.right)
  have key : ArcRegular fm ∧ ArcRegular fp := by
    rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact cusp_arcs hD h1 hτ hL
    · exact double_arcs h1 hτ hL
  obtain ⟨⟨Y₁, hY₁, C₁, a1, a2⟩, Y₂, hY₂, C₂, b1, b2⟩ := key
  have e1 : min (y₀ / 2) (min Y₁ Y₂) ≤ Y₁ := (min_le_right _ _).trans (min_le_left _ _)
  have e2 : min (y₀ / 2) (min Y₁ Y₂) ≤ Y₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min (y₀ / 2) (min Y₁ Y₂), ⟨by positivity, (min_le_left _ _).trans_lt (by linarith)⟩,
    max C₁ C₂, ?_⟩
  rintro f (rfl | rfl)
  · refine ⟨a1.mono (Ioo_subset_Ioo_right e1), fun y hy ↦ ?_⟩
    refine (a2 y ⟨hy.1, hy.2.trans_le e1⟩).trans ?_
    have := hy.1
    gcongr; exact le_max_left _ _
  · refine ⟨b1.mono (Ioo_subset_Ioo_right e2), fun y hy ↦ ?_⟩
    refine (b2 y ⟨hy.1, hy.2.trans_le e2⟩).trans ?_
    have := hy.1
    gcongr; exact le_max_right _ _

end AKMW.Geometry

end
