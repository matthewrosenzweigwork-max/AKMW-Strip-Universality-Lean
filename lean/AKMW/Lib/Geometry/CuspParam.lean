module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import AKMW.Lib.Geometry.Count
public import AKMW.Lib.Geometry.Cusp

/-!
# The graphs at a cusp are `x = g(±√y)` (654-661)
-/

open Filter Topology Set Metric Complex
open scoped ComplexConjugate

public section

namespace AKMW.Geometry

variable {D : Set ℂ} {p τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}

/-- (654-657) In the frame `τ` of the cusp, the real analytic boundary parametrization has
tangential component `t² k(t)`, `k(0) > 0`, of order exactly two, and normal component `t³ m(t)`, of
order greater than two. It is injective and runs in the boundary of `D`. -/
theorem cusp_components (hD : IsClosed D) (hc : IsConformalCusp D p)
    (hB : HasOneBranch D p τ fm fp y₀) :
    ∃ (Ψ : ℝ → ℂ) (m k : ℝ → ℝ), AnalyticAt ℝ m 0 ∧ AnalyticAt ℝ k 0 ∧ 0 < k 0 ∧
      (∃ ρ > 0, InjOn Ψ (Ioo (-ρ) ρ)) ∧ ∀ᶠ t in 𝓝 0, Ψ t ∈ frontier D ∧
        Ψ t = p + τ * ((t ^ 3 * m t : ℝ) + (t ^ 2 * k t : ℝ) * I) := by
  obtain ⟨Ψ, hΨ, hΨ0, hΨd, ρ₀, hρ₀, hinj, hloc⟩ := cusp_map hD hc
  have hτ := hB.1
  have hττ : τ * conj τ = 1 := by rw [mul_conj, normSq_eq_norm_sq, hτ]; simp
  have hg : AnalyticAt ℂ (fun z ↦ Ψ z - Ψ 0) 0 := hΨ.sub analyticAt_const
  obtain ⟨h, hh, hh0, hfac⟩ :=
    (hg.analyticOrderAt_eq_natCast).1 (order_eq_two hΨ hΨd hρ₀ hinj)
  have hT : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using continuous_ofReal.tendsto 0
  set K : ℂ → ℂ := fun z ↦ conj τ * h z with hK
  have hKa : AnalyticAt ℂ K ((0 : ℝ) : ℂ) := by
    rw [ofReal_zero]; exact analyticAt_const.mul hh
  have hK0 : K 0 ≠ 0 := mul_ne_zero (fun h0 ↦ by simp [h0] at hττ) hh0
  have hform : ∀ᶠ t : ℝ in 𝓝 0, Ψ t = p + τ * ((t : ℂ) ^ 2 * K t) := by
    filter_upwards [hT.eventually hfac] with t ht
    rw [hΨ0, sub_zero, smul_eq_mul] at ht
    simp only [hK]
    linear_combination ht - ((t : ℂ) ^ 2 * h t) * hττ
  -- points of the parametrization are boundary points
  obtain ⟨ε, hε, hl⟩ := hloc ρ₀ ⟨hρ₀, le_rfl⟩
  have hcont : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt Ψ z ∧ Ψ z ∈ ball p ε ∧ ‖z‖ < ρ₀ := by
    refine (hΨ.eventually_analyticAt.mono fun z hz ↦ hz.continuousAt).and (Filter.Eventually.and
      (hΨ.continuousAt.eventually (by rw [hΨ0]; exact ball_mem_nhds p hε)) ?_)
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ₀] with z hz using by simpa using hz
  have hmemD : ∀ t : ℝ, Ψ t ∈ ball p ε → ‖(t : ℂ)‖ < ρ₀ → Ψ t ∈ D := by
    intro t h1 h2
    by_contra h3
    obtain ⟨z, hz, hzρ, hzv⟩ := (hl _ h1).1 h3
    have := hinj ⟨hz.le, by simpa using hzρ⟩ ⟨by simp, by simpa using h2⟩ hzv
    rw [this, ofReal_im] at hz; exact lt_irrefl _ hz
  have hfront : ∀ᶠ t : ℝ in 𝓝 0, Ψ t ∈ frontier D := by
    filter_upwards [hT.eventually hcont] with t ⟨h1, h2, h3⟩
    refine ⟨subset_closure (hmemD t h2 h3), fun hint ↦ ?_⟩
    have h4 : Tendsto (fun s : ℝ ↦ (t : ℂ) + s * I) (𝓝[>] 0) (𝓝 t) := by
      have : ContinuousAt (fun s : ℝ ↦ (t : ℂ) + s * I) 0 := by fun_prop
      have h5 := this.tendsto
      simp only [ofReal_zero, zero_mul, add_zero] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    obtain ⟨s, ⟨⟨a1, a2⟩, a3⟩, a4⟩ := ((((h1.tendsto.comp h4).eventually
      (inter_mem (mem_interior_iff_mem_nhds.1 hint) (isOpen_ball.mem_nhds h2))).and
      (h4.eventually (continuous_norm.continuousAt.eventually_lt_const h3))).and
      self_mem_nhdsWithin).exists
    have a4 : 0 < s := a4
    exact (hl _ a2).2 ⟨_, by simpa using a4, a3, rfl⟩ a1
  -- the direction of the leading coefficient
  set kr : ℝ → ℝ := fun t ↦ (K t).re with hkr
  set ki : ℝ → ℝ := fun t ↦ (K t).im with hki
  have hKr : AnalyticAt ℝ (fun t : ℝ ↦ K t) 0 :=
    AnalyticAt.fun_comp (f := fun t : ℝ ↦ (t : ℂ)) hKa.restrictScalars (ofRealCLM.analyticAt 0)
  have hkra : AnalyticAt ℝ kr 0 := (reCLM.analyticAt _).fun_comp hKr
  have hkia : AnalyticAt ℝ ki 0 := (imCLM.analyticAt _).fun_comp hKr
  have hcone : ∀ ε > 0, ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < ki t ∧ |kr t| ≤ ε * ki t := by
    intro κ hκ
    obtain ⟨ρ, hρ, h1⟩ := abs_re_le_near_tip (Or.inl hB) hκ
    obtain ⟨-, -, r, hr, h2⟩ := hB
    have hKn : ∀ᶠ t : ℝ in 𝓝 0, K t ≠ 0 :=
      (hKa.continuousAt.comp continuous_ofReal.continuousAt).eventually_ne (by simpa using hK0)
    have hsm : ∀ᶠ t : ℝ in 𝓝 0, ‖(t : ℂ) ^ 2 * K t‖ < min ρ r := by
      have h3 : ContinuousAt (fun t : ℝ ↦ ‖(t : ℂ) ^ 2 * K t‖) 0 :=
        ((continuous_ofReal.continuousAt.pow 2).mul
          (hKa.continuousAt.comp continuous_ofReal.continuousAt)).norm
      exact h3.eventually_lt_const (by simpa using lt_min hρ hr)
    filter_upwards [nhdsWithin_le_nhds hform, nhdsWithin_le_nhds hKn, nhdsWithin_le_nhds hsm,
      nhdsWithin_le_nhds (hT.eventually hcont), self_mem_nhdsWithin] with t a1 a2 a3 a4 a5
    have a5 : t ≠ 0 := a5
    have ht2 : 0 < t ^ 2 := by positivity
    have b1 : p + τ * ((t : ℂ) ^ 2 * K t) ∈ D := by rw [← a1]; exact hmemD t a4.2.1 a4.2.2
    have b2 := (Set.ext_iff.1 h2 _).1 ⟨b1, by
      rw [mem_ball, dist_frame_tip hτ]; exact a3.trans_le (min_le_right _ _)⟩
    have hre : ((t : ℂ) ^ 2 * K t).re = t ^ 2 * kr t := by
      rw [← ofReal_pow, re_ofReal_mul]
    have him : ((t : ℂ) ^ 2 * K t).im = t ^ 2 * ki t := by
      rw [← ofReal_pow, im_ofReal_mul]
    have b3 : 0 < t ^ 2 * ki t := by
      rcases b2.1 with h3 | h3
      · exfalso
        have h4 : dist (p + τ * ((t : ℂ) ^ 2 * K t)) p = 0 := dist_eq_zero.2 h3
        rw [dist_frame_tip hτ, norm_eq_zero] at h4
        exact mul_ne_zero (pow_ne_zero 2 (by exact_mod_cast a5)) a2 h4
      · rw [← him]; exact ((frame_mem_branch hτ _).1 h3).1
    have b4 := h1 _ (a3.trans_le (min_le_left _ _)) b1
    rw [hre, him, abs_of_pos b3, abs_mul, abs_of_pos ht2] at b4
    exact ⟨pos_of_mul_pos_right b3 ht2.le, le_of_mul_le_mul_left (by linarith) ht2⟩
  have hkrT : Tendsto kr (𝓝[≠] 0) (𝓝 (kr 0)) := hkra.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hkiT : Tendsto ki (𝓝[≠] 0) (𝓝 (ki 0)) := hkia.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hki0 : 0 ≤ ki 0 := ge_of_tendsto hkiT ((hcone 1 one_pos).mono fun t h ↦ h.1.le)
  have hkr0 : kr 0 = 0 := by
    refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun κ hκ ↦ ?_)
    have h1 := le_of_tendsto_of_tendsto hkrT.abs (hkiT.const_mul (κ / (ki 0 + 1)))
      ((hcone _ (by positivity)).mono fun t h ↦ h.2)
    refine h1.trans ?_
    rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hki1 : 0 < ki 0 := by
    refine lt_of_le_of_ne hki0 fun h1 ↦ hK0 ?_
    apply Complex.ext
    · simpa [hkr] using hkr0
    · simpa [hki] using h1.symm
  obtain ⟨m, hm, hmf⟩ : ∃ m : ℝ → ℝ, AnalyticAt ℝ m 0 ∧ ∀ᶠ t in 𝓝 0, kr t = t * m t := by
    have h2 : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt kr 0 := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hkra]
      intro i hi
      interval_cases i
      simpa using hkr0
    obtain ⟨m, hm, h3⟩ := (natCast_le_analyticOrderAt hkra).1 h2
    exact ⟨m, hm, by simpa using h3⟩
  refine ⟨fun t ↦ Ψ t, m, ki, hm, hkia, hki1, ⟨ρ₀, hρ₀, fun s hs t ht hst ↦ ?_⟩, ?_⟩
  · have hn : ∀ {s : ℝ}, s ∈ Ioo (-ρ₀) ρ₀ → (s : ℂ) ∈ ball (0 : ℂ) ρ₀ := fun hs ↦ by
      simpa using abs_lt.2 hs
    exact_mod_cast hinj ⟨by simp, hn hs⟩ ⟨by simp, hn ht⟩ hst
  · filter_upwards [hfront, hform, hmf] with t h1 h2 h3
    refine ⟨h1, ?_⟩
    rw [h2]
    have h4 : (t : ℂ) ^ 2 * K t = (t ^ 3 * m t : ℝ) + (t ^ 2 * ki t : ℝ) * I := by
      apply Complex.ext
      · rw [← ofReal_pow, re_ofReal_mul]
        simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul, sub_zero,
          add_zero]
        change t ^ 2 * kr t = _
        rw [h3]; ring
      · rw [← ofReal_pow, im_ofReal_mul]
        simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, mul_zero, mul_one, zero_add,
          add_zero]
        rfl
    rw [h4]

/-- (657-661) At a conformal cusp the two arcs are `x = g(±√y)` for small `y > 0`, with `g` real
analytic, `g(t) = O(t³)`, and the odd part of `g` is not identically zero near `0`. The arcs are
strictly separated. -/
theorem cusp_param (hD : IsClosed D) (hc : IsConformalCusp D p) (hB : HasOneBranch D p τ fm fp y₀) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ (∃ C, ∀ᶠ t in 𝓝 0, |g t| ≤ C * |t| ^ 3) ∧
      (∀ᶠ y in 𝓝[>] 0, fm y = g √y ∧ fp y = g (-√y) ∧ g √y < g (-√y)) ∧
      ¬ ∀ᶠ t in 𝓝 0, g t - g (-t) = 0 := by
  obtain ⟨Ψ, m, k, hm, hk, hk0, ⟨ρ, hρ, hinj⟩, hΨ⟩ := cusp_components hD hc hB
  obtain ⟨hτ, -, r₀, -, h⟩ := exists_localBranch hD (Or.inl hB)
  have hr₀ := h.pos
  -- the signed square root of the height as parameter
  set A : ℝ → ℝ := fun t ↦ t * √(k t) with hA
  have hid : AnalyticAt ℝ (fun s : ℝ ↦ s) 0 := analyticAt_id
  have hsq : AnalyticAt ℝ (fun s ↦ √(k s)) 0 := (hk.contDiffAt.sqrt hk0.ne').analyticAt
  have hAan : AnalyticAt ℝ A 0 := hid.mul hsq
  have hA0 : A 0 = 0 := by simp [hA]
  have hAd : HasDerivAt A √(k 0) 0 := by
    have := (hasDerivAt_id' (0 : ℝ)).fun_mul hsq.differentiableAt.hasDerivAt
    simpa [hA] using this
  have hAd' : deriv A 0 ≠ 0 := by rw [hAd.deriv]; exact (Real.sqrt_pos.2 hk0).ne'
  set B := hAan.hasStrictDerivAt.localInverse _ _ _ hAd' with hBdef
  have hBan : AnalyticAt ℝ B 0 := by
    have := hAan.analyticAt_localInverse hAd'
    rwa [hA0] at this
  have hB0 : B 0 = 0 := by
    have : B (A 0) = 0 := HasStrictFDerivAt.localInverse_apply_image ..
    rwa [hA0] at this
  have hAB : ∀ᶠ S in 𝓝 0, A (B S) = S := by
    have : ∀ᶠ S in 𝓝 (A 0), A (B S) = S := HasStrictDerivAt.eventually_right_inverse ..
    rwa [hA0] at this
  have hBT : Tendsto B (𝓝 0) (𝓝 0) := by
    have := hBan.continuousAt.tendsto
    rwa [hB0] at this
  set g : ℝ → ℝ := fun S ↦ B S ^ 3 * m (B S) with hg
  have hmB : AnalyticAt ℝ (fun S ↦ m (B S)) 0 :=
    AnalyticAt.fun_comp (by rwa [hB0]) hBan
  have hgan : AnalyticAt ℝ g 0 := (hBan.pow 3).mul hmB
  have hg0 : g 0 = 0 := by simp [hg, hB0]
  have hgO : ∃ C, ∀ᶠ t in 𝓝 0, |g t| ≤ C * |t| ^ 3 := by
    obtain ⟨c, hc1⟩ := hBan.differentiableAt.isBigO_sub.bound
    refine ⟨c ^ 3 * (|m (B 0)| + 1), ?_⟩
    filter_upwards [hc1, hmB.continuousAt.abs.eventually_lt_const (lt_add_one _)] with t h1 h2
    rw [hB0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    calc |g t| = |B t| ^ 3 * |m (B t)| := by simp only [hg]; rw [abs_mul, abs_pow]
      _ ≤ (c * |t|) ^ 3 * (|m (B 0)| + 1) := by
        gcongr
        exact pow_nonneg ((abs_nonneg _).trans h1) 3
      _ = _ := by ring
  -- the boundary points at parameter `S`
  have hpt : ∀ᶠ S in 𝓝 0, Ψ (B S) ∈ frontier D ∧ Ψ (B S) = p + τ * (g S + (S ^ 2 : ℝ) * I) ∧
      B S ∈ Ioo (-ρ) ρ := by
    filter_upwards [hBT.eventually hΨ, hAB, hBT.eventually (hk.continuousAt.eventually
      (lt_mem_nhds hk0)), hBT.eventually (Ioo_mem_nhds (neg_lt_zero.2 hρ) hρ)] with S a1 a2 a3 a4
    refine ⟨a1.1, ?_, a4⟩
    have a5 : B S ^ 2 * k (B S) = S ^ 2 := by
      conv_rhs => rw [← a2]
      simp only [hA]; rw [mul_pow, Real.sq_sqrt a3.le]
    rw [a1.2, a5]
  have hnorm : ∀ᶠ S in 𝓝 (0 : ℝ), ‖(g S + (S ^ 2 : ℝ) * I : ℂ)‖ < r₀ := by
    have h1 : ContinuousAt (fun S : ℝ ↦ ‖(g S + (S ^ 2 : ℝ) * I : ℂ)‖) 0 :=
      ((continuous_ofReal.continuousAt.comp hgan.continuousAt).add (by fun_prop)).norm
    exact h1.eventually_lt_const (by simpa [hg0] using hr₀)
  obtain ⟨η, hη, hall⟩ := Metric.eventually_nhds_iff.1 (hpt.and (hnorm.and
    (hAB.and hgan.eventually_analyticAt)))
  have hside : ∀ S, S ≠ 0 → |S| < η → S ^ 2 < r₀ ∧ (g S = fm (S ^ 2) ∨ g S = fp (S ^ 2)) := by
    intro S hS hSη
    obtain ⟨⟨a1, a2, -⟩, a3, -⟩ := hall (y := S) (by simpa using hSη)
    have a4 : (g S + (S ^ 2 : ℝ) * I : ℂ) ∈ frontier ((fun w ↦ p + τ * w) ⁻¹' D) := by
      rw [← frontier_frame hτ, mem_preimage, ← a2]; exact a1
    have hi : (g S + (S ^ 2 : ℝ) * I : ℂ).im = S ^ 2 := by
      simp only [add_im, ofReal_im, mul_im, I_im, ofReal_re, mul_one, I_re, mul_zero, add_zero,
        zero_add]
    have hre : (g S + (S ^ 2 : ℝ) * I : ℂ).re = g S := by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
    have := h.frontier_cases a3 (by rw [hi]; positivity) a4
    have h5 := LocalBranch.im_lt a3
    rw [hi] at this h5; rw [hre] at this
    exact ⟨h5, this⟩
  have hneq : ∀ S, S ≠ 0 → |S| < η → g S ≠ g (-S) := by
    intro S hS hSη heq
    obtain ⟨⟨-, a2, a3⟩, -, a4, -⟩ := hall (y := S) (by simpa using hSη)
    obtain ⟨⟨-, b2, b3⟩, -, b4, -⟩ := hall (y := -S) (by simpa using hSη)
    rw [neg_sq, ← heq, ← a2] at b2
    have h1 := hinj b3 a3 b2
    rw [h1, a4] at b4
    exact hS (by linarith)
  -- one sign belongs to one arc
  have hdich : (∀ S ∈ Ioo 0 η, g S = fm (S ^ 2)) ∨ ∀ S ∈ Ioo 0 η, g S = fp (S ^ 2) := by
    have hS : ∀ S ∈ Ioo 0 η, S ≠ 0 ∧ |S| < η := fun S hS ↦
      ⟨hS.1.ne', by rw [abs_of_pos hS.1]; exact hS.2⟩
    have hcf : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 r₀) →
        ContinuousOn (fun S : ℝ ↦ f (S ^ 2)) (Ioo 0 η) := fun hf ↦
      hf.comp (by fun_prop) fun S hS' ↦
        ⟨sq_nonneg S, (hside S (hS S hS').1 (hS S hS').2).1.le⟩
    have hcg : ContinuousOn g (Ioo 0 η) := fun S hS' ↦
      (hall (y := S) (by simpa using (hS S hS').2)).2.2.2.continuousAt.continuousWithinAt
    have h1 := isPreconnected_Ioo.eq_or_eq_neg_of_sq_eq
      (f := fun S ↦ 2 * g S - fm (S ^ 2) - fp (S ^ 2)) (g := fun S ↦ fp (S ^ 2) - fm (S ^ 2))
      (((continuousOn_const.mul hcg).sub (hcf h.cont_left)).sub (hcf h.cont_right))
      ((hcf h.cont_right).sub (hcf h.cont_left)) (fun S hS' ↦ by
        simp only [Pi.pow_apply]
        rcases (hside S (hS S hS').1 (hS S hS').2).2 with h2 | h2 <;> rw [h2] <;> ring)
      (fun {S} hS' ↦ by
        obtain ⟨a1, -⟩ := hside S (hS S hS').1 (hS S hS').2
        have := h.lt (S ^ 2) ⟨pow_pos hS'.1 2, a1.le⟩
        exact (sub_pos.2 this).ne')
    rcases h1 with h1 | h1
    · right; intro S hS'
      have : 2 * g S - fm (S ^ 2) - fp (S ^ 2) = fp (S ^ 2) - fm (S ^ 2) := h1 hS'
      linarith
    · left; intro S hS'
      have : 2 * g S - fm (S ^ 2) - fp (S ^ 2) = -(fp (S ^ 2) - fm (S ^ 2)) := h1 hS'
      linarith
  have hroot : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < √y ∧ √y < η ∧ √y ^ 2 = y ∧ y < r₀ := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min (pow_pos hη 2) hr₀)] with y hy
    exact ⟨Real.sqrt_pos.2 hy.1, (Real.sqrt_lt' hη).2 (hy.2.trans_le (min_le_left _ _)),
      Real.sq_sqrt hy.1.le, hy.2.trans_le (min_le_right _ _)⟩
  have hodd : ∀ g' : ℝ → ℝ, (∀ S, S ≠ 0 → |S| < η → g' S ≠ g' (-S)) →
      ¬ ∀ᶠ t in 𝓝 0, g' t - g' (-t) = 0 := by
    intro g' hg' hcon
    obtain ⟨t, h1, h2⟩ := ((hcon.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
      (Ioo_mem_nhdsGT hη)).exists
    exact hg' t h2.1.ne' (by rw [abs_of_pos h2.1]; exact h2.2) (sub_eq_zero.1 h1)
  rcases hdich with h1 | h1
  · refine ⟨g, hgan, hgO, ?_, hodd g hneq⟩
    filter_upwards [hroot] with y ⟨a1, a2, a3, a4⟩
    have b1 := h1 _ ⟨a1, a2⟩
    have b2 := (hside (-√y) (by linarith) (by rw [abs_neg, abs_of_pos a1]; exact a2)).2
    have b3 := hneq √y a1.ne' (by rw [abs_of_pos a1]; exact a2)
    rw [neg_sq] at b2
    rw [a3] at b1 b2
    have b4 : g (-√y) = fp y := b2.resolve_left fun h2 ↦ b3 (b1.trans h2.symm)
    refine ⟨b1.symm, b4.symm, ?_⟩
    rw [b1, b4]; exact h.lt y ⟨by rw [← a3]; positivity, a4.le⟩
  · refine ⟨fun S ↦ g (-S), AnalyticAt.fun_comp (f := fun y : ℝ ↦ -y) (by simpa using hgan)
      (by fun_prop), ?_, ?_, hodd _ fun S hS hSη ↦ hneq (-S) (neg_ne_zero.2 hS) (by rwa [abs_neg])⟩
    · obtain ⟨C, hC⟩ := hgO
      have h2 : Tendsto (fun y : ℝ ↦ -y) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0 : ℝ)
      exact ⟨C, (h2.eventually hC).mono fun t ht ↦ by rwa [abs_neg] at ht⟩
    · filter_upwards [hroot] with y ⟨a1, a2, a3, a4⟩
      have b1 := h1 _ ⟨a1, a2⟩
      have b2 := (hside (-√y) (by linarith) (by rw [abs_neg, abs_of_pos a1]; exact a2)).2
      have b3 := hneq √y a1.ne' (by rw [abs_of_pos a1]; exact a2)
      rw [neg_sq] at b2
      rw [a3] at b1 b2
      have b4 : g (-√y) = fm y := b2.resolve_right fun h2 ↦ b3 (b1.trans h2.symm)
      refine ⟨b4.symm, by rw [neg_neg]; exact b1.symm, ?_⟩
      rw [neg_neg, b1, b4]; exact h.lt y ⟨by rw [← a3]; positivity, a4.le⟩

/-- (657-663) Near a conformal cusp, in a suitable frame, `D` is the tip and the region
`g(√y) ≤ x ≤ g(-√y)`, `y > 0`, with `g` real analytic and `g(t) = O(t³)`. -/
theorem cusp_set_param (hD : IsClosed D) (hc : IsConformalCusp D p) :
    ∃ τ : ℂ, ‖τ‖ = 1 ∧ ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ (∃ C, ∀ᶠ t in 𝓝 0, |g t| ≤ C * |t| ^ 3) ∧
      (∀ᶠ y in 𝓝[>] 0, g √y < g (-√y)) ∧ (¬ ∀ᶠ t in 𝓝 0, g t - g (-t) = 0) ∧
      ∃ ρ > 0, ∀ w : ℂ, ‖w‖ < ρ → (p + τ * w ∈ D ↔
        w = 0 ∨ (0 < w.im ∧ g √w.im ≤ w.re ∧ w.re ≤ g (-√w.im))) := by
  obtain ⟨τ, hτ, fm, fp, ⟨ρ, hρ, h1⟩, Y, hY, C, h2⟩ := cusp_structure hD hc
  have hA := (h2 Y ⟨hY, le_rfl⟩).1
  have hB : HasOneBranch D p τ fm fp Y := by
    refine ⟨hτ, hA, min ρ Y, by positivity, ?_⟩
    ext Z
    refine and_congr_left fun hZ ↦ ?_
    obtain ⟨w, rfl⟩ := exists_frame (p := p) hτ Z
    rw [mem_ball, dist_frame_tip hτ] at hZ
    have hi : w.im < Y := ((le_abs_self _).trans (abs_im_le_norm w)).trans_lt
      (hZ.trans_le (min_le_right _ _))
    have hw0 : p + τ * w ∈ ({p} : Set ℂ) ↔ w = 0 := by
      rw [mem_singleton_iff, ← dist_eq_zero, dist_frame_tip hτ, norm_eq_zero]
    rw [mem_union, hw0, frame_mem_branch hτ, h1 w (hZ.trans_le (min_le_left _ _))]
    simp [hi]
  obtain ⟨g, g1, g2, g3, g4⟩ := cusp_param hD hc hB
  obtain ⟨η, hη, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 g3
  have hη : 0 < η := hη
  refine ⟨τ, hτ, g, g1, g2, g3.mono fun y h ↦ h.2.2, g4, min ρ η, by positivity, fun w hw ↦ ?_⟩
  rw [h1 w (hw.trans_le (min_le_left _ _))]
  refine or_congr_right (and_congr_right fun hi ↦ ?_)
  obtain ⟨e1, e2, -⟩ := h3 ⟨hi, ((le_abs_self _).trans (abs_im_le_norm w)).trans_lt
    (hw.trans_le (min_le_right _ _))⟩
  rw [e1, e2]

end AKMW.Geometry

end
