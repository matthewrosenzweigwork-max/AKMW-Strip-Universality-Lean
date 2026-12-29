module

public import AKMW.Lib.Geometry.Good
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Nearest points on an arc (705-716)

For a center at distance `δ = o(y)` from the arc `x = f(y)`, with `f'' = O(1/y)`, the squared
distance along the arc has second derivative `2 + o(1)` for heights within `2 δ` of the center. So
the nearest point is unique and depends smoothly on the center, by the implicit function theorem.
-/

open Filter Topology Set Metric Complex
open scoped ContDiff

public section

namespace AKMW.Geometry

variable {f : ℝ → ℝ} {y₁ C δ : ℝ} {w : ℂ}

/-- (712) First derivative of the squared distance along the graph. -/
theorem hasDerivAt_sq_dist (x y : ℝ) {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    HasDerivAt (fun t ↦ (f t - x) ^ 2 + (t - y) ^ 2) (2 * ((f t - x) * deriv f t + (t - y))) t := by
  have h1 := (hf.hasDerivAt.sub_const x).fun_pow 2
  have h2 := ((hasDerivAt_id t).sub_const y).fun_pow 2
  refine (h1.fun_add h2).congr_deriv ?_
  simp; ring

/-- (712) Half the second derivative of the squared distance along the graph. -/
theorem hasDerivAt_crit (x y : ℝ) {t : ℝ} (hf : AnalyticAt ℝ f t) :
    HasDerivAt (fun t ↦ (f t - x) * deriv f t + (t - y))
      (1 + deriv f t ^ 2 + (f t - x) * deriv (deriv f) t) t := by
  have h1 := (hf.differentiableAt.hasDerivAt.sub_const x).fun_mul
    hf.deriv.differentiableAt.hasDerivAt
  refine (h1.fun_add ((hasDerivAt_id t).sub_const y)).congr_deriv ?_
  ring

/-- (711-713) The displayed formula for the second derivative of the squared distance. -/
theorem second_deriv_sq_dist (x y : ℝ) {t : ℝ} (hf : AnalyticAt ℝ f t) :
    deriv (deriv fun t ↦ (f t - x) ^ 2 + (t - y) ^ 2) t =
      2 + 2 * deriv f t ^ 2 + 2 * (f t - x) * deriv (deriv f) t := by
  have h1 : (deriv fun t ↦ (f t - x) ^ 2 + (t - y) ^ 2) =ᶠ[𝓝 t]
      fun t ↦ 2 * ((f t - x) * deriv f t + (t - y)) := by
    filter_upwards [hf.eventually_analyticAt] with s hs
    exact (hasDerivAt_sq_dist x y hs.differentiableAt).deriv
  rw [h1.deriv_eq, ((hasDerivAt_crit x y hf).const_mul 2).deriv]
  ring

/-- (709-713) `|f(t) - x| |f''(t)|` is small for `|t - y| ≤ 2 δ`, for centers near `w`. -/
theorem second_term_le (hf2 : ∀ y ∈ Ioo 0 y₁, |deriv (deriv f) y| ≤ C / y) (hδ : 0 < δ)
    (h8 : 8 * δ ≤ w.im) (hy₁ : 3 * w.im / 2 ≤ y₁)
    (hlip : ∀ y ∈ Icc 0 (3 * w.im / 2), |f w.im - f y| ≤ |w.im - y|)
    (hx : |w.re - f w.im| ≤ 2 * δ) {z : ℂ} (hz : dist z w ≤ δ) {t : ℝ}
    (ht : t ∈ Icc (w.im - 2 * δ) (w.im + 2 * δ)) :
    |(f t - z.re) * deriv (deriv f) t| ≤ 10 * C * δ / w.im := by
  have hy : 0 < w.im := by linarith
  have ht0 : w.im / 2 ≤ t := by linarith [ht.1]
  have a1 := hlip t ⟨by linarith, by linarith [ht.2]⟩
  have a2 : |w.im - t| ≤ 2 * δ := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have a3 := (abs_re_sub_le z w).trans hz
  have a4 : |f t - z.re| ≤ 5 * δ := by
    rw [abs_le] at a1 a2 a3 hx ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, hx.1, hx.2,
      abs_nonneg (w.im - t), (abs_le.2 a2)]
  have a5 := hf2 t ⟨by linarith, by linarith [ht.2]⟩
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans a5
    by_contra hcon
    push Not at hcon
    exact absurd this (not_le.2 (div_neg_of_neg_of_pos hcon (by linarith)))
  rw [abs_mul]
  calc _ ≤ 5 * δ * (C / t) := by gcongr
    _ ≤ 5 * δ * (C / (w.im / 2)) := by gcongr
    _ = _ := by field_simp; ring

/-- (713-714) The nearest point on the arc is unique and depends smoothly on the center: it is the
point at height `T z`. -/
theorem nearest_smooth (hfc : ContinuousOn f (Icc 0 y₁)) (hfa : AnalyticOnNhd ℝ f (Ioo 0 y₁))
    (hf2 : ∀ y ∈ Ioo 0 y₁, |deriv (deriv f) y| ≤ C / y) (hδ : 0 < δ)
    (h8 : 8 * δ ≤ w.im) (hCδ : 20 * C * δ ≤ w.im) (hy₁ : 3 * w.im / 2 ≤ y₁)
    (hlip : ∀ y ∈ Icc 0 (3 * w.im / 2), |f w.im - f y| ≤ |w.im - y|)
    (hx : |w.re - f w.im| ≤ 2 * δ) (hd : infDist w (arc f y₁) = δ) :
    ∃ T : ℂ → ℝ, ContDiffAt ℝ ω T w ∧ ∀ᶠ z in 𝓝 w, T z ∈ Ioo 0 y₁ ∧
      ∀ t ∈ Icc 0 y₁, t ≠ T z → dist z (f (T z) + T z * I) < dist z (f t + t * I) := by
  have hy : 0 < w.im := by linarith
  set J := Icc (w.im - 2 * δ) (w.im + 2 * δ) with hJ
  have hJs : J ⊆ Ioo 0 y₁ := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set G : ℂ × ℝ → ℝ := fun v ↦ (f v.2 - v.1.re) * deriv f v.2 + (v.2 - v.1.im) with hG
  have hGpos : ∀ z, dist z w ≤ δ → ∀ t ∈ J,
      0 < 1 + deriv f t ^ 2 + (f t - z.re) * deriv (deriv f) t := by
    intro z hz t ht
    have h1 := (second_term_le hf2 hδ h8 hy₁ hlip hx hz ht)
    have h2 : 10 * C * δ / w.im ≤ 1 / 2 := by rw [div_le_iff₀ hy]; linarith
    have h3 := (abs_le.1 (h1.trans h2)).1
    nlinarith [sq_nonneg (deriv f t)]
  have hmono : ∀ z, dist z w ≤ δ → StrictMonoOn (fun t ↦ G (z, t)) J := by
    intro z hz
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht ↦
      (hasDerivAt_crit z.re z.im (hfa t (hJs ht))).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    have ht' := interior_subset ht
    rw [(hasDerivAt_crit z.re z.im (hfa t (hJs ht'))).deriv]
    exact hGpos z hz t ht'
  -- minimizers exist, lie well inside `J`, and are critical
  have hcont : ∀ z : ℂ, ContinuousOn (fun t : ℝ ↦ dist z (f t + t * I)) (Icc 0 y₁) := fun z ↦
    (continuous_const.dist continuous_id).comp_continuousOn (f := fun t : ℝ ↦ (f t + t * I : ℂ))
      ((continuous_ofReal.comp_continuousOn hfc).add (by fun_prop))
  have hy₁0 : 0 ≤ y₁ := by linarith
  have hne : (arc f y₁).Nonempty := ⟨_, 0, ⟨le_rfl, hy₁0⟩, rfl⟩
  have hcrit : ∀ z, dist z w ≤ δ / 4 → ∀ t ∈ Icc 0 y₁,
      (∀ s ∈ Icc 0 y₁, dist z (f t + t * I) ≤ dist z (f s + s * I)) →
      t ∈ Ioo (w.im - 2 * δ) (w.im + 2 * δ) ∧ G (z, t) = 0 := by
    intro z hz t ht hmin
    have h1 : dist z (f t + t * I) ≤ infDist z (arc f y₁) := by
      refine (le_infDist hne).2 ?_
      rintro _ ⟨s, hs, rfl⟩
      exact hmin s hs
    have h2 : infDist z (arc f y₁) ≤ δ + δ / 4 := by
      rw [← hd]; exact infDist_le_infDist_add_dist.trans (by rw [hd]; linarith)
    have h3 := abs_im_sub_le z (f t + t * I)
    have h4 := (abs_im_sub_le z w).trans hz
    have him : (f t + t * I : ℂ).im = t := by simp
    rw [him] at h3
    have h5 := abs_le.1 (h3.trans (h1.trans h2))
    have h6 := abs_le.1 h4
    have ht' : t ∈ Ioo (w.im - 2 * δ) (w.im + 2 * δ) :=
      ⟨by linarith [h5.2, h6.1], by linarith [h5.1, h6.2]⟩
    refine ⟨ht', ?_⟩
    have ht0 := hJs (Ioo_subset_Icc_self ht')
    have hloc : IsLocalMin (fun t ↦ (f t - z.re) ^ 2 + (t - z.im) ^ 2) t := by
      filter_upwards [Ioo_mem_nhds ht0.1 ht0.2] with s hs
      have h7 := pow_le_pow_left₀ dist_nonneg (hmin s ⟨hs.1.le, hs.2.le⟩) 2
      rw [Good.dist_arc, Good.dist_arc] at h7
      linarith
    have h8 := hloc.hasDerivAt_eq_zero
      (hasDerivAt_sq_dist z.re z.im (hfa t ht0).differentiableAt)
    simp only [hG]; linarith
  obtain ⟨t₀, ht₀, hmin₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hy₁0) (hcont w)
  obtain ⟨htJ, hG0⟩ := hcrit w (by rw [dist_self]; positivity) t₀ ht₀ fun s hs ↦ hmin₀ hs
  have ha0 := hfa t₀ (hJs (Ioo_subset_Icc_self htJ))
  -- the implicit function
  have hc : ContDiffAt ℝ ω G (w, t₀) := by
    have h1 : ContDiffAt ℝ ω (fun v : ℂ × ℝ ↦ f v.2) (w, t₀) :=
      ContDiffAt.comp (w, t₀) (g := f) (f := fun v : ℂ × ℝ ↦ v.2) ha0.contDiffAt contDiffAt_snd
    have h2 : ContDiffAt ℝ ω (fun v : ℂ × ℝ ↦ deriv f v.2) (w, t₀) :=
      ContDiffAt.comp (w, t₀) (g := deriv f) (f := fun v : ℂ × ℝ ↦ v.2) ha0.deriv.contDiffAt
        contDiffAt_snd
    have h3 : ContDiffAt ℝ ω (fun v : ℂ × ℝ ↦ v.1.re) (w, t₀) :=
      reCLM.contDiff.contDiffAt.comp (w, t₀) contDiffAt_fst
    have h4 : ContDiffAt ℝ ω (fun v : ℂ × ℝ ↦ v.1.im) (w, t₀) :=
      imCLM.contDiff.contDiffAt.comp (w, t₀) contDiffAt_fst
    exact ((h1.sub h3).mul h2).add (contDiffAt_snd.sub h4)
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hinv : (fderiv ℝ G (w, t₀) ∘L .inr ℝ ℂ ℝ).IsInvertible := by
    have h1 : HasDerivAt (fun t : ℝ ↦ ((w, t) : ℂ × ℝ)) (0, 1) t₀ :=
      (hasDerivAt_const t₀ w).prodMk (hasDerivAt_id t₀)
    have h2 := (hc.differentiableAt hn).hasFDerivAt.comp_hasDerivAt t₀ h1
    have h3 := h2.unique (hasDerivAt_crit w.re w.im ha0)
    have h4 := hGpos w (by simpa using hδ.le) t₀ (Ioo_subset_Icc_self htJ)
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h4.ne'), ?_⟩
    ext
    simp [h3]
  set T := hc.implicitFunction hn hinv with hT
  have hT0 : T w = t₀ := hc.implicitFunction_apply_self hn hinv
  have hTs : ContDiffAt ℝ ω T w := hc.contDiffAt_implicitFunction hn hinv
  have hTz : ∀ᶠ z in 𝓝 w, G (z, T z) = G (w, t₀) := hc.eventually_apply_implicitFunction hn hinv
  refine ⟨T, hTs, ?_⟩
  filter_upwards [hTz, hTs.continuousAt.eventually_mem (by rw [hT0]; exact Ioo_mem_nhds htJ.1 htJ.2),
    Metric.closedBall_mem_nhds w (by positivity : 0 < δ / 4)] with z h1 h2 h3
  have h3 : dist z w ≤ δ / 4 := h3
  have key : ∀ t ∈ Icc 0 y₁, (∀ s ∈ Icc 0 y₁, dist z (f t + t * I) ≤ dist z (f s + s * I)) →
      t = T z := by
    intro t ht hmin
    obtain ⟨h4, h5⟩ := hcrit z h3 t ht hmin
    exact (hmono z (by linarith)).injOn (Ioo_subset_Icc_self h4) (Ioo_subset_Icc_self h2)
      (h5.trans (hG0.symm.trans h1.symm))
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hy₁0) (hcont z)
  have hmin : ∀ s ∈ Icc 0 y₁, dist z (f t + t * I) ≤ dist z (f s + s * I) := fun s hs ↦ hmin hs
  have htT := key t ht hmin
  refine ⟨hJs (Ioo_subset_Icc_self h2), fun s hs hsT ↦ ?_⟩
  rw [← htT]
  refine lt_of_le_of_ne (hmin s hs) fun heq ↦ hsT (key s hs fun s' hs' ↦ ?_)
  rw [← heq]; exact hmin s' hs'

/-- (715-716) The distance to the arc is smooth at the center, and its gradient is the unit vector
from the nearest point `b` to the center. -/
theorem infDist_arc_smooth (hfa : AnalyticOnNhd ℝ f (Ioo 0 y₁)) (hδ : 0 < δ)
    (hd : infDist w (arc f y₁) = δ) {T : ℂ → ℝ} (hT : ContDiffAt ℝ ω T w)
    (h : ∀ᶠ z in 𝓝 w, T z ∈ Ioo 0 y₁ ∧
      ∀ t ∈ Icc 0 y₁, t ≠ T z → dist z (f (T z) + T z * I) < dist z (f t + t * I)) :
    ContDiffAt ℝ ω (fun z ↦ (f (T z) + T z * I : ℂ)) w ∧
    dist w (f (T w) + T w * I) = δ ∧
    ContDiffAt ℝ ω (fun z ↦ infDist z (arc f y₁)) w ∧
    ∀ v : ℂ, δ * fderiv ℝ (fun z ↦ infDist z (arc f y₁)) w v =
      (w.re - f (T w)) * v.re + (w.im - T w) * v.im := by
  have hle : ∀ᶠ z in 𝓝 w, infDist z (arc f y₁) = dist z (f (T z) + T z * I) := by
    filter_upwards [h] with z ⟨h1, h2⟩
    have hm : (f (T z) + T z * I : ℂ) ∈ arc f y₁ := ⟨T z, Ioo_subset_Icc_self h1, rfl⟩
    refine le_antisymm (infDist_le_dist_of_mem hm) ((le_infDist ⟨_, hm⟩).2 ?_)
    rintro _ ⟨t, ht, rfl⟩
    by_cases h3 : t = T z
    · rw [h3]
    · exact (h2 t ht h3).le
  have hTw := h.self_of_nhds.1
  have hof : ContDiff ℝ ω (fun x : ℝ ↦ (x : ℂ)) := ofRealCLM.contDiff
  have hfT : ContDiffAt ℝ ω (fun z ↦ f (T z)) w :=
    ContDiffAt.comp w (g := f) (hfa _ hTw).contDiffAt hT
  have hg : ContDiffAt ℝ ω (fun z ↦ (f (T z) + T z * I : ℂ)) w :=
    (hof.contDiffAt.comp w hfT).add ((hof.contDiffAt.comp w hT).mul contDiffAt_const)
  have hdw : dist w (f (T w) + T w * I) = δ := by rw [← hle.self_of_nhds, hd]
  have hs : ContDiffAt ℝ ω (fun z ↦ infDist z (arc f y₁)) w := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ hle
    exact ContDiffAt.dist ℝ contDiffAt_id hg fun h0 ↦ by
      have h0 : w = f (T w) + T w * I := h0
      rw [← h0, dist_self] at hdw; exact hδ.ne hdw
  refine ⟨hg, hdw, hs, fun v ↦ ?_⟩
  -- `dist(z, b)² - infDist(z)²` is minimal at `z = w`
  have hline : HasDerivAt (fun s : ℝ ↦ w + s * v) v 0 := by
    simpa using ((ofRealCLM.hasDerivAt (x := 0)).mul_const v).const_add w
  have hF : HasFDerivAt (fun z ↦ infDist z (arc f y₁))
      (fderiv ℝ (fun z ↦ infDist z (arc f y₁)) w) (w + ((0 : ℝ) : ℂ) * v) := by
    simpa using (hs.differentiableAt (by simp)).hasFDerivAt
  have h1 := (hF.comp_hasDerivAt (0 : ℝ) hline).fun_pow 2
  have h2 : HasDerivAt (fun s : ℝ ↦ (w.re + s * v.re - f (T w)) ^ 2 +
      (w.im + s * v.im - T w) ^ 2)
      (2 * ((w.re - f (T w)) * v.re + (w.im - T w) * v.im)) 0 := by
    have a1 := ((((hasDerivAt_id (0 : ℝ)).mul_const v.re).const_add w.re).sub_const
      (f (T w))).fun_pow 2
    have a2 := ((((hasDerivAt_id (0 : ℝ)).mul_const v.im).const_add w.im).sub_const (T w)).fun_pow 2
    refine (a1.fun_add a2).congr_deriv ?_
    simp; ring
  have h3 := h2.fun_sub h1
  have hmin : IsLocalMin (fun s : ℝ ↦ (w.re + s * v.re - f (T w)) ^ 2 +
      (w.im + s * v.im - T w) ^ 2 -
      ((fun z ↦ infDist z (arc f y₁)) ∘ fun s : ℝ ↦ w + s * v) s ^ 2) 0 := by
    refine .of_forall fun s ↦ ?_
    have hdist : ∀ z : ℂ, infDist z (arc f y₁) ^ 2 ≤ (z.re - f (T w)) ^ 2 + (z.im - T w) ^ 2 := by
      intro z
      rw [← Good.dist_arc]
      exact pow_le_pow_left₀ infDist_nonneg
        (infDist_le_dist_of_mem (show (f (T w) + T w * I : ℂ) ∈ arc f y₁ from
          ⟨T w, Ioo_subset_Icc_self hTw, rfl⟩)) 2
    have e0 : (w.re + 0 * v.re - f (T w)) ^ 2 + (w.im + 0 * v.im - T w) ^ 2 -
        ((fun z ↦ infDist z (arc f y₁)) ∘ fun s : ℝ ↦ w + s * v) 0 ^ 2 = 0 := by
      simp only [Function.comp, ofReal_zero, zero_mul, add_zero, hd]
      rw [← hdw, Good.dist_arc]; ring
    refine e0.le.trans ?_
    have := hdist (w + s * v)
    simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul] at this
    simp only [Function.comp]
    linarith
  have h4 := hmin.hasDerivAt_eq_zero h3
  simp only [Function.comp, ofReal_zero, zero_mul, add_zero, hd] at h4
  norm_num at h4
  linarith

end AKMW.Geometry

end
