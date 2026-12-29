module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import AKMW.Lib.Geometry.Arcs
public import AKMW.Lib.Geometry.Center
public import AKMW.Lib.Geometry.CuspParam

/-!
# The distance to the singularity at a quadratic gap and at a (3,2)-cusp (254-255, 774-778)

At a conformal cusp the arcs are `f_-(y) = g(√y)`, `f_+(y) = g(-√y)` with `g` analytic and
`g(t) = O(t³)` (`cusp_param`). A **(3,2)-cusp** is one with nonzero third Taylor coefficient of `g`:
the boundary is parametrized by `(g(t), t²)`, with components of order exactly 3 and 2. By
`cusp_param_unique` this does not depend on the choice of `g`. The gap is then `~ A y^{3/2}`, and the
distance of the centers from the tip is of order `N^{-1/3}`.

A **quadratic gap** is a gap `f_+(y) - f_-(y) ~ A y²`, `A > 0`, at a cusp or a double point. At a
double point both arcs are analytic at `y = 0`, and the gap is quadratic if their contact is of
order two, that is `(f_+ - f_-)''(0) ≠ 0`. The distance is then of order `N^{-1/4}`.
-/

open Filter Topology Set Metric Complex
open scoped Nat

public section

namespace AKMW.Geometry

variable {D : Set ℂ} {p τ : ℂ} {fm fp g : ℝ → ℝ} {y₀ : ℝ}

/-- An analytic function which is `O(tⁿ)` is `tⁿ q(t)` with `q` analytic. -/
theorem exists_factor_of_bound {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) {n : ℕ}
    (h : ∃ C, ∀ᶠ t in 𝓝 0, |f t| ≤ C * |t| ^ n) :
    ∃ q : ℝ → ℝ, AnalyticAt ℝ q 0 ∧ ∀ᶠ t in 𝓝 0, f t = t ^ n * q t := by
  obtain ⟨C, hC⟩ := h
  have hle : (n : ℕ∞) ≤ analyticOrderAt f 0 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hlt.ne_top
    rw [← hk] at hlt
    have hkn : k < n := by exact_mod_cast hlt
    obtain ⟨u, hu, hu0, hfu⟩ := hf.analyticOrderAt_eq_natCast.1 hk.symm
    have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |u t| ≤ C * |t| ^ (n - k) := by
      filter_upwards [nhdsWithin_le_nhds hC, nhdsWithin_le_nhds hfu, self_mem_nhdsWithin]
        with t a1 a2 a3
      have a3 : 0 < |t| := abs_pos.2 a3
      rw [a2, sub_zero, smul_eq_mul, abs_mul, abs_pow, ← Nat.add_sub_cancel' hkn.le, pow_add] at a1
      exact le_of_mul_le_mul_left (by linarith) (pow_pos a3 k)
    have h2 : Tendsto (fun t : ℝ ↦ C * |t| ^ (n - k)) (𝓝[≠] 0) (𝓝 0) := by
      have h3 : Continuous fun t : ℝ ↦ C * |t| ^ (n - k) := by fun_prop
      have h4 := h3.tendsto 0
      rw [abs_zero, zero_pow (Nat.sub_pos_of_lt hkn).ne', mul_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    have h3 := le_of_tendsto_of_tendsto
      (hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).abs h2 h1
    exact hu0 (abs_nonpos_iff.1 h3)
  obtain ⟨q, hq, h1⟩ := (natCast_le_analyticOrderAt hf).1 hle
  exact ⟨q, hq, by simpa using h1⟩

/-- The leading Taylor coefficient of `tⁿ q(t)`. -/
theorem iteratedDeriv_factor {f q : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hq : AnalyticAt ℝ q 0) {n : ℕ}
    (h : ∀ᶠ t in 𝓝 0, f t = t ^ n * q t) : iteratedDeriv n f 0 = n ! * q 0 := by
  have hid : AnalyticAt ℝ (fun t : ℝ ↦ t) 0 := analyticAt_id
  have hpow : AnalyticAt ℝ (fun t : ℝ ↦ q 0 * t ^ n) 0 := analyticAt_const.mul (hid.pow n)
  obtain ⟨r, hr, hqr⟩ : ∃ r : ℝ → ℝ, AnalyticAt ℝ r 0 ∧ ∀ᶠ t in 𝓝 0, q t - q 0 = t * r t := by
    have hs : AnalyticAt ℝ (fun t ↦ q t - q 0) 0 := hq.sub analyticAt_const
    have h2 : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun t ↦ q t - q 0) 0 := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hs]
      intro i hi
      interval_cases i
      simp
    obtain ⟨r, hr, h3⟩ := (natCast_le_analyticOrderAt hs).1 h2
    exact ⟨r, hr, by simpa using h3⟩
  have hd : AnalyticAt ℝ (f - fun t ↦ q 0 * t ^ n) 0 := hf.sub hpow
  have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (f - fun t ↦ q 0 * t ^ n) 0 := by
    refine (natCast_le_analyticOrderAt hd).2 ⟨r, hr, ?_⟩
    filter_upwards [h, hqr] with t a1 a2
    rw [Pi.sub_apply, a1, sub_zero, smul_eq_mul, pow_succ]
    linear_combination t ^ n * a2
  have h2 := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hd).1 h1 n (Nat.lt_succ_self n)
  rw [iteratedDeriv_sub hf.contDiffAt hpow.contDiffAt, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_pow_zero, if_pos rfl] at h2
  linarith

/-- The function `g` of `cusp_param` is determined by the arcs, so its Taylor coefficients are. -/
theorem cusp_param_unique {g₁ g₂ : ℝ → ℝ} (h₁ : AnalyticAt ℝ g₁ 0) (h₂ : AnalyticAt ℝ g₂ 0)
    (ha₁ : ∀ᶠ y in 𝓝[>] 0, fm y = g₁ √y) (ha₂ : ∀ᶠ y in 𝓝[>] 0, fm y = g₂ √y) :
    ∀ᶠ t in 𝓝 0, g₁ t = g₂ t := by
  refine (h₁.frequently_eq_iff_eventually_eq h₂).1 ?_
  have hT : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : Continuous fun t : ℝ ↦ t ^ 2 := by fun_prop
      exact (h3.tendsto' 0 0 (by norm_num)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact pow_pos (show 0 < t from ht) 2
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), g₁ t = g₂ t := by
    filter_upwards [hT.eventually ha₁, hT.eventually ha₂, self_mem_nhdsWithin] with t a1 a2 a3
    rw [Real.sqrt_sq (show 0 < t from a3).le] at a1 a2
    exact a1.symm.trans a2
  exact h3.frequently.filter_mono (nhdsWithin_mono 0 fun t ht ↦ (show 0 < t from ht).ne')

/-- (254-255, 776-778) At a (3,2)-cusp the gap is `~ A y^{3/2}` with `A = -g'''(0)/3 > 0`. The
hypotheses on `g` are the conclusions of `cusp_param`; `g'''(0) ≠ 0` is the definition of a
(3,2)-cusp. -/
theorem three_two_cusp_gap (hg : AnalyticAt ℝ g 0) (hO : ∃ C, ∀ᶠ t in 𝓝 0, |g t| ≤ C * |t| ^ 3)
    (harc : ∀ᶠ y in 𝓝[>] 0, fm y = g √y ∧ fp y = g (-√y) ∧ g √y < g (-√y))
    (h3 : iteratedDeriv 3 g 0 ≠ 0) :
    0 < -iteratedDeriv 3 g 0 / 3 ∧
      Tendsto (fun y ↦ (fp y - fm y) / (-iteratedDeriv 3 g 0 / 3 * y ^ (3 / 2 : ℝ))) (𝓝[>] 0)
        (𝓝 1) := by
  obtain ⟨q, hq, hgq⟩ := exists_factor_of_bound hg hO
  have hA : -iteratedDeriv 3 g 0 / 3 = -2 * q 0 := by
    rw [iteratedDeriv_factor hg hq hgq]; norm_num [Nat.factorial]; ring
  have hq0 : q 0 ≠ 0 := fun h ↦ h3 (by rw [iteratedDeriv_factor hg hq hgq, h, mul_zero])
  rw [hA]
  have hs : Tendsto (fun y : ℝ ↦ √y) (𝓝[>] 0) (𝓝 0) := by
    have := Real.continuous_sqrt.tendsto 0
    rw [Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hs' : Tendsto (fun y : ℝ ↦ -√y) (𝓝[>] 0) (𝓝 0) := by simpa using hs.neg
  have hform : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y ^ (3 / 2 : ℝ) ∧
      fp y - fm y = y ^ (3 / 2 : ℝ) * -(q (-√y) + q √y) ∧ 0 < fp y - fm y := by
    filter_upwards [harc, hs.eventually hgq, hs'.eventually hgq, self_mem_nhdsWithin]
      with y ⟨a1, a2, a3⟩ a4 a5 a6
    have a6 : 0 < y := a6
    have a7 : y ^ (3 / 2 : ℝ) = √y ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul a6.le]; norm_num
    refine ⟨Real.rpow_pos_of_pos a6 _, ?_, by rw [a1, a2]; linarith⟩
    rw [a1, a2, a4, a5, a7]; ring
  have hlim : Tendsto (fun y ↦ -(q (-√y) + q √y)) (𝓝[>] 0) (𝓝 (-2 * q 0)) := by
    have h1 := ((hq.continuousAt.tendsto.comp hs').add (hq.continuousAt.tendsto.comp hs)).neg
    rw [show -(q 0 + q 0) = -2 * q 0 by ring] at h1
    exact h1
  have hpos : 0 < -2 * q 0 := by
    refine lt_of_le_of_ne (ge_of_tendsto hlim ?_) fun h ↦ hq0 (by linarith)
    filter_upwards [hform] with y ⟨a1, a2, a3⟩
    rw [a2] at a3
    exact (pos_of_mul_pos_right a3 a1.le).le
  refine ⟨hpos, ?_⟩
  have h1 := hlim.div_const (-2 * q 0)
  rw [div_self hpos.ne'] at h1
  refine h1.congr' ?_
  filter_upwards [hform] with y ⟨a1, a2, _⟩
  have a3 := a1.ne'
  rw [a2]
  field_simp

/-- (776-778) At a (3,2)-cusp the distance of the centers from the tip is of order `N^{-1/3}`:
`N^{1/3} |a_N - p|` tends to a positive constant. Here `c = ΔQ(p)`, the depth is `T s_N`, and `g` is
the function of `cusp_param`, with `g'''(0) ≠ 0`. -/
theorem three_two_cusp_distance (hD : IsClosed D) {c : ℝ} (hc : 0 < c)
    (hB : HasOneBranch D p τ fm fp y₀) (hg : AnalyticAt ℝ g 0)
    (hO : ∃ C, ∀ᶠ t in 𝓝 0, |g t| ≤ C * |t| ^ 3)
    (harc : ∀ᶠ y in 𝓝[>] 0, fm y = g √y ∧ fp y = g (-√y) ∧ g √y < g (-√y))
    (h3 : iteratedDeriv 3 g 0 ≠ 0) {T : ℝ} (hT : 0 < T) {r : ℝ} (hr : 0 < r) {a : ℕ → ℂ}
    (ha : ∀ᶠ N in atTop,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (T * scale c N) (a N)) :
    0 < (2 * T / (-iteratedDeriv 3 g 0 / 3 * √c)) ^ (2 / 3 : ℝ) ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 3 : ℝ) * dist (a N) p) atTop
        (𝓝 ((2 * T / (-iteratedDeriv 3 g 0 / 3 * √c)) ^ (2 / 3 : ℝ))) := by
  obtain ⟨hA, hgap⟩ := three_two_cusp_gap hg hO harc h3
  have hc' := Real.sqrt_pos.2 hc
  refine ⟨Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  have h := (center_distance hD hc (Or.inl hB) hT hA (by norm_num : (1 : ℝ) < 3 / 2) hgap hr ha).2.2
  rw [show 1 / (2 * (3 / 2) : ℝ) = 1 / 3 by norm_num, show 1 / (3 / 2 : ℝ) = 2 / 3 by norm_num] at h
  exact h

/-- (254-255, 776-778) For every conformal cusp there is a `g` as in `cusp_param`; if it is a
(3,2)-cusp, `g'''(0) ≠ 0`, the distance is of order `N^{-1/3}` for every depth `T s_N`. -/
theorem conformal_cusp_distance (hD : IsClosed D) (hcusp : IsConformalCusp D p)
    (hB : HasOneBranch D p τ fm fp y₀) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ (∀ᶠ y in 𝓝[>] 0, fm y = g √y ∧ fp y = g (-√y)) ∧
      (iteratedDeriv 3 g 0 ≠ 0 → ∀ c > 0, ∀ T > 0, ∀ r > 0, ∀ a : ℕ → ℂ, (∀ᶠ N in atTop,
        IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (T * scale c N) (a N)) →
        ∃ L > 0, Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 3 : ℝ) * dist (a N) p) atTop (𝓝 L)) := by
  obtain ⟨g, h1, h2, h3, -⟩ := cusp_param hD hcusp hB
  refine ⟨g, h1, h3.mono fun y h ↦ ⟨h.1, h.2.1⟩, fun h4 c hc T hT r hr a ha ↦ ?_⟩
  exact ⟨_, three_two_cusp_distance hD hc hB h1 h2 h3 h4 hT hr ha⟩

/-- (776-777) For any quadratic gap `f_+(y) - f_-(y) ~ A y²`, at a cusp or a double point, the
distance of the centers from the tip is of order `N^{-1/4}`: `N^{1/4} |a_N - p|` tends to a positive
constant. -/
theorem quadratic_gap_distance (hD : IsClosed D) {c : ℝ} (hc : 0 < c)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) {A : ℝ} (hA : 0 < A)
    (hgap : Tendsto (fun y ↦ (fp y - fm y) / (A * y ^ 2)) (𝓝[>] 0) (𝓝 1)) {T : ℝ} (hT : 0 < T)
    {r : ℝ} (hr : 0 < r) {a : ℕ → ℂ} (ha : ∀ᶠ N in atTop,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (T * scale c N) (a N)) :
    0 < (2 * T / (A * √c)) ^ (1 / 2 : ℝ) ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ) * dist (a N) p) atTop
        (𝓝 ((2 * T / (A * √c)) ^ (1 / 2 : ℝ))) := by
  have hc' := Real.sqrt_pos.2 hc
  refine ⟨Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  have h := (center_distance hD hc hB hT hA one_lt_two (by simpa using hgap) hr ha).2.2
  rw [show 1 / (2 * 2 : ℝ) = 1 / 4 by norm_num] at h
  exact h

/-- (669-672) At a double point the arcs are the restrictions to `y > 0` of functions `F₁`, `F₂`
analytic at `0`. -/
theorem double_arcs_analytic (hD : IsClosed D) (hd : IsDoublePoint D p)
    (hB : HasTwoBranches D p τ fm fp y₀) :
    ∃ F₁ F₂ : ℝ → ℝ, AnalyticAt ℝ F₁ 0 ∧ AnalyticAt ℝ F₂ 0 ∧ F₁ 0 = 0 ∧ F₂ 0 = 0 ∧
      deriv F₁ 0 = 0 ∧ deriv F₂ 0 = 0 ∧ ∀ᶠ y in 𝓝[>] 0, fm y = F₁ y ∧ fp y = F₂ y := by
  obtain ⟨hτ, -, r₀, -, h⟩ := exists_localBranch hD (Or.inr hB)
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
  · exact ⟨F₁, F₂, a1, a2, z1, z2, d1, d2, slices_eq h (ht a1 z1) (ht a2 z2)
      (hle.filter_mono nhdsWithin_le_nhds) hρ fun w hw _ ↦ h1 w hw⟩
  · have hneg : ∀ {f : ℝ → ℝ}, AnalyticAt ℝ f 0 → AnalyticAt ℝ (fun y ↦ -f (-y)) 0 := fun hf ↦
      (AnalyticAt.fun_comp (f := fun y : ℝ ↦ -y) (by simpa using hf) (by fun_prop)).neg
    have hdn : ∀ {f : ℝ → ℝ}, deriv f 0 = 0 → deriv (fun y ↦ -f (-y)) 0 = 0 := fun {f} hf ↦ by
      rw [deriv.fun_neg, deriv_comp_neg, neg_zero, hf, neg_zero, neg_zero]
    have hle' : ∀ᶠ y in 𝓝 (0 : ℝ), F₁ (-y) ≤ F₂ (-y) := by
      have : Tendsto (fun y : ℝ ↦ -y) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0 : ℝ))
      exact this.eventually hle
    refine ⟨fun y ↦ -F₂ (-y), fun y ↦ -F₁ (-y), hneg a2, hneg a1, by simp [z2], by simp [z1],
      hdn d2, hdn d1, slices_eq h (ht (hneg a2) (by simp [z2])) (ht (hneg a1) (by simp [z1]))
      ((hle'.mono fun _ h ↦ neg_le_neg h).filter_mono nhdsWithin_le_nhds) hρ fun w hw _ ↦ ?_⟩
    have h6 := h1 (-w) (by rwa [norm_neg])
    rw [mem_preimage, neg_mul, ← mul_neg, h6, neg_re, neg_im]
    constructor
    · rintro ⟨k1, k2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨k1, k2⟩; exact ⟨by linarith, by linarith⟩

/-- (776-777) At a double point with contact of order two, `(F₂ - F₁)''(0) ≠ 0`, the gap is quadratic
with `A = (F₂ - F₁)''(0)/2 > 0`. The functions `F₁`, `F₂` are those of `double_arcs_analytic`. -/
theorem double_point_gap {F₁ F₂ : ℝ → ℝ} (h₁ : AnalyticAt ℝ F₁ 0) (h₂ : AnalyticAt ℝ F₂ 0)
    (z₁ : F₁ 0 = 0) (z₂ : F₂ 0 = 0) (d₁ : deriv F₁ 0 = 0) (d₂ : deriv F₂ 0 = 0)
    (harc : ∀ᶠ y in 𝓝[>] 0, fm y = F₁ y ∧ fp y = F₂ y) (hlt : ∀ᶠ y in 𝓝[>] 0, fm y < fp y)
    (h3 : iteratedDeriv 2 (fun y ↦ F₂ y - F₁ y) 0 ≠ 0) :
    0 < iteratedDeriv 2 (fun y ↦ F₂ y - F₁ y) 0 / 2 ∧
      Tendsto (fun y ↦ (fp y - fm y) / (iteratedDeriv 2 (fun y ↦ F₂ y - F₁ y) 0 / 2 * y ^ 2))
        (𝓝[>] 0) (𝓝 1) := by
  have hG : AnalyticAt ℝ (fun y ↦ F₂ y - F₁ y) 0 := h₂.sub h₁
  obtain ⟨q, hq, hGq⟩ := sq_factor hG (by simp [z₁, z₂]) (by
    rw [deriv_fun_sub h₂.differentiableAt h₁.differentiableAt, d₁, d₂, sub_zero])
  have hA : iteratedDeriv 2 (fun y ↦ F₂ y - F₁ y) 0 = 2 * q 0 := by
    rw [iteratedDeriv_factor hG hq hGq]; norm_num [Nat.factorial]
  rw [hA, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  have hq0 : q 0 ≠ 0 := fun h ↦ h3 (by rw [hA, h, mul_zero])
  have hlim : Tendsto q (𝓝[>] 0) (𝓝 (q 0)) := hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hform : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y ^ 2 ∧ fp y - fm y = y ^ 2 * q y ∧ 0 < fp y - fm y := by
    filter_upwards [harc, hlt, hGq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with y a1 a2 a3 a4
    exact ⟨pow_pos (show 0 < y from a4) 2, by rw [a1.1, a1.2, a3], sub_pos.2 a2⟩
  have hpos : 0 < q 0 := by
    refine lt_of_le_of_ne (ge_of_tendsto hlim ?_) hq0.symm
    filter_upwards [hform] with y ⟨a1, a2, a3⟩
    rw [a2] at a3
    exact (pos_of_mul_pos_right a3 a1.le).le
  refine ⟨hpos, ?_⟩
  have h1 := hlim.div_const (q 0)
  rw [div_self hq0] at h1
  refine h1.congr' ?_
  filter_upwards [hform] with y ⟨a1, a2, _⟩
  have a3 : y ≠ 0 := fun h ↦ by simp [h] at a1
  rw [a2]
  field_simp

/-- (776-777) At a double point the arcs extend to analytic `F₁`, `F₂`; if their contact is of order
two, `(F₂ - F₁)''(0) ≠ 0`, the distance is of order `N^{-1/4}` for every depth `T s_N`. -/
theorem double_point_distance (hD : IsClosed D) (hd : IsDoublePoint D p)
    (hB : HasTwoBranches D p τ fm fp y₀) :
    ∃ F₁ F₂ : ℝ → ℝ, AnalyticAt ℝ F₁ 0 ∧ AnalyticAt ℝ F₂ 0 ∧
      (∀ᶠ y in 𝓝[>] 0, fm y = F₁ y ∧ fp y = F₂ y) ∧
      (iteratedDeriv 2 (fun y ↦ F₂ y - F₁ y) 0 ≠ 0 → ∀ c > 0, ∀ T > 0, ∀ r > 0, ∀ a : ℕ → ℂ,
        (∀ᶠ N in atTop,
          IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (T * scale c N) (a N)) →
        ∃ L > 0, Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ) * dist (a N) p) atTop (𝓝 L)) := by
  obtain ⟨F₁, F₂, h1, h2, z1, z2, d1, d2, h3⟩ := double_arcs_analytic hD hd hB
  refine ⟨F₁, F₂, h1, h2, h3, fun h4 c hc T hT r hr a ha ↦ ?_⟩
  have hA := hB.2.1
  obtain ⟨h5, h6⟩ := double_point_gap h1 h2 z1 z2 d1 d2 h3
    (mem_of_superset (Ioo_mem_nhdsGT hA.pos) fun y hy ↦ hA.lt y hy) h4
  exact ⟨_, quadratic_gap_distance hD hc (Or.inr hB) h5 h6 hT hr ha⟩

end AKMW.Geometry

end
