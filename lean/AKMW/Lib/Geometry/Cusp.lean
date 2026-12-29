module

public import AKMW.Lib.Geometry.CuspGraph
public import AKMW.Lib.Geometry.CuspMap

/-!
# Conformal cusps satisfy the arcs hypothesis (653-663)
-/

open Filter Topology Set Metric Complex

public section

namespace AKMW.Geometry

variable {D : Set ℂ} {p : ℂ}

/-- (653-663, 705-706) Near a conformal cusp, in a suitable frame, `D` consists of the tip and the
region between two graphs over `y > 0`; these are `C¹` up to the tip with zero slope there, analytic
for `y > 0`, and their second derivatives are `O(1/y)`. -/
theorem cusp_structure (hD : IsClosed D) (h : IsConformalCusp D p) :
    ∃ τ : ℂ, ‖τ‖ = 1 ∧ ∃ fm fp : ℝ → ℝ, (∃ ρ > 0, ∀ w : ℂ, ‖w‖ < ρ →
        (p + τ * w ∈ D ↔ w = 0 ∨ (0 < w.im ∧ fm w.im ≤ w.re ∧ w.re ≤ fp w.im))) ∧
      ∃ Y > 0, ∃ C, ∀ y₁ ∈ Ioc 0 Y, IsArcPair fm fp y₁ ∧
        ∀ f ∈ ({fm, fp} : Set (ℝ → ℝ)), AnalyticOnNhd ℝ f (Ioo 0 y₁) ∧
          ∀ y ∈ Ioo 0 y₁, |deriv (deriv f) y| ≤ C / y := by
  obtain ⟨Ψ, hΨ, hΨ0, hΨd, ρ₀, hρ₀, hinj, hloc⟩ := cusp_map hD h
  obtain ⟨e, he0, he00, hesub, hea, hes, hpow⟩ := hΨ.exists_openPartialHomeomorph_sub_eq_pow
    two_pos (order_eq_two hΨ hΨd hρ₀ hinj) (ball_mem_nhds 0 hρ₀)
  rw [hΨ0] at hpow
  have ht0 : (0 : ℂ) ∈ e.target := by rw [← he00]; exact e.map_source he0
  have hs0 : e.symm 0 = 0 := by
    have := e.left_inv he0; rwa [he00] at this
  have hb : deriv e.symm 0 ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hes.differentiableOn
    e.open_target e.symm.injOn ht0
  set b := deriv e.symm 0 with hbdef
  have hbn : 0 < ‖b‖ := norm_pos_iff.2 hb
  set v : ℂ := ‖b‖ / b with hv
  have hv1 : ‖v‖ = 1 := by
    rw [hv, norm_div, Complex.norm_real, norm_norm, div_self hbn.ne']
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv1]; exact one_ne_zero)
  set τ : ℂ := -I * v ^ 2 with hτ
  have hτ1 : ‖τ‖ = 1 := by rw [hτ, norm_mul, norm_neg, norm_I, norm_pow, hv1]; norm_num
  -- the square root coordinate
  have hsq : ∀ w ζ : ℂ, w = I * ζ ^ 2 ↔ τ * w = (v * ζ) ^ 2 := by
    intro w ζ
    have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv0
    constructor
    · rintro rfl; rw [hτ]; linear_combination (-(v ^ 2 * ζ ^ 2)) * I_sq
    · intro h1
      refine mul_left_cancel₀ hv2 ?_
      rw [hτ] at h1
      linear_combination I * h1 + (v ^ 2 * w) * I_sq
  have hGa : AnalyticAt ℂ (fun u ↦ e.symm (v * (-I * u))) 0 :=
    AnalyticAt.fun_comp (by simpa using hes 0 ht0) (by fun_prop)
  have hGd : deriv (fun u ↦ e.symm (v * (-I * u))) 0 = -(I * ‖b‖) := by
    have h1 : HasDerivAt (fun u : ℂ ↦ v * (-I * u)) (v * -I) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (-I)).const_mul v
    have h2 : HasDerivAt e.symm b (v * (-I * 0)) := by
      have h3 : v * (-I * 0) = 0 := by simp
      rw [h3]; exact (hes 0 ht0).differentiableAt.hasDerivAt
    have h3 := (HasDerivAt.comp (0 : ℂ) (h := fun u : ℂ ↦ v * (-I * u)) h2 h1).deriv
    refine h3.trans ?_
    rw [hv]; field_simp
  obtain ⟨F, hF, hF0, hFd, ρF, hρF, hside⟩ := exists_analytic_graph hGa (by simp [hs0]) hbn hGd
  obtain ⟨δ₁, hδ₁, hδt⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds ht0)
  set δ := min δ₁ ρF with hδ
  have hδ0 : 0 < δ := by positivity
  have htgt : ∀ ζ : ℂ, ‖ζ‖ < δ → v * ζ ∈ e.target := fun ζ hζ ↦ hδt (by
    rw [mem_ball_zero_iff, norm_mul, hv1, one_mul]; exact hζ.trans_le (min_le_left _ _))
  have hsd : ∀ ζ : ℂ, ‖ζ‖ < δ → (0 < (e.symm (v * ζ)).im ↔ -F ζ.re < ζ.im) ∧
      (0 ≤ (e.symm (v * ζ)).im ↔ -F ζ.re ≤ ζ.im) := by
    intro ζ hζ
    have h1 := hside (I * ζ) (by
      rw [norm_mul, norm_I, one_mul]; exact hζ.trans_le (min_le_right _ _))
    have h2 : -I * (I * ζ) = ζ := by linear_combination (-ζ) * I_sq
    simp only [h2, I_mul_re, I_mul_im] at h1
    refine ⟨h1.1.trans neg_lt, ?_⟩
    rw [← not_lt, h1.2, not_lt]
    exact neg_le
  have hval : ∀ ζ : ℂ, ‖ζ‖ < δ → Ψ (e.symm (v * ζ)) = p + (v * ζ) ^ 2 := by
    intro ζ hζ
    have h1 := hpow _ (e.map_target (htgt ζ hζ))
    rw [e.right_inv (htgt ζ hζ)] at h1
    linear_combination h1
  have hballs : ∀ ζ : ℂ, ‖ζ‖ < δ → e.symm (v * ζ) ∈ ball (0 : ℂ) ρ₀ := fun ζ hζ ↦
    hesub (e.map_target (htgt ζ hζ))
  -- small `z` have small coordinate
  obtain ⟨ρ₁, hρ₁, hnear⟩ : ∃ ρ₁ > 0, ∀ z : ℂ, ‖z‖ < ρ₁ → z ∈ e.source ∧ ‖e z‖ < δ := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ e.source ∧ ‖e z‖ < δ := by
      refine Filter.Eventually.and (p := fun z ↦ z ∈ e.source) (e.open_source.mem_nhds he0) ?_
      exact (hea 0 he0).continuousAt.norm.eventually_lt_const (by
        change ‖e 0‖ < δ; rw [he00, norm_zero]; exact hδ0)
    obtain ⟨ρ₁, h2, h3⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨ρ₁, h2, fun z hz ↦ h3 (by rwa [dist_zero_right])⟩
  obtain ⟨ε₀, hε₀, hl0⟩ := hloc ρ₀ ⟨hρ₀, le_rfl⟩
  obtain ⟨ε₁, hε₁, hl1⟩ := hloc (min ρ₁ ρ₀) ⟨by positivity, min_le_right _ _⟩
  set ρ := min (min (δ ^ 2) (δ / 2)) (min ε₀ ε₁) with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨fm, fp, h1, h2⟩ := cusp_graph (E := (fun w ↦ p + τ * w) ⁻¹' D) hF hF0 hFd hρ0
    (fun w hw ↦ by
      have k1 : ‖w‖ < δ ^ 2 := hw.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have k2 : p + τ * w ∈ ball p ε₀ := by
        rw [mem_ball, dist_frame_tip hτ1]
        exact hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have k3 : p + τ * w ∈ ball p ε₁ := by
        rw [mem_ball, dist_frame_tip hτ1]
        exact hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      rw [mem_preimage]
      constructor
      · intro hwD ζ hζ
        by_contra hcon
        push Not at hcon
        have hζn : ‖ζ‖ < δ := by
          rw [hζ, norm_mul, norm_I, one_mul, norm_pow] at k1
          exact lt_of_pow_lt_pow_left₀ 2 hδ0.le k1
        refine (hl0 _ k2).2 ⟨e.symm (v * ζ), (hsd ζ hζn).1.2 hcon, by simpa using hballs ζ hζn, ?_⟩
          hwD
        rw [hval ζ hζn, (hsq w ζ).1 hζ]
      · intro hall
        by_contra hwD
        obtain ⟨z, hz, hzρ, hzv⟩ := (hl1 _ k3).1 hwD
        obtain ⟨hzs, hzδ⟩ := hnear z (hzρ.trans_le (min_le_left _ _))
        have hvz : v * (e z / v) = e z := mul_div_cancel₀ _ hv0
        have hzn : ‖e z / v‖ < δ := by rw [norm_div, hv1, div_one]; exact hzδ
        have h3 := hall (e z / v) ((hsq _ _).2 (by
          rw [hvz, ← hpow z hzs, hzv]; ring))
        have h4 := (hsd _ hzn).1.1 (by rw [hvz, e.left_inv hzs]; exact hz)
        exact absurd h3 (not_le.2 h4))
    (fun s σ hs hσ k1 k2 ↦ by
      have hρδ : ρ ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have hre : (s + σ * I : ℂ).re = s := by simp
      have him : (s + σ * I : ℂ).im = σ := by simp
      have hn : ‖(s + σ * I : ℂ)‖ < δ := by
        have := norm_le_abs_re_add_abs_im (s + σ * I : ℂ)
        rw [hre, him] at this; linarith
      have hn' : ‖-(s + σ * I : ℂ)‖ < δ := by rwa [norm_neg]
      have a1 := (hsd _ hn).2.2 (by rw [hre, him]; exact k1)
      have a2 := (hsd _ hn').2.2 (by rw [neg_re, neg_im, hre, him]; linarith)
      have a3 := hinj ⟨a1, hballs _ hn⟩ ⟨a2, hballs _ hn'⟩ (by
        rw [hval _ hn, hval _ hn']; ring)
      have a4 := mul_left_cancel₀ hv0 (e.symm.injOn (htgt _ hn) (htgt _ hn') a3)
      have a5 := congrArg Complex.re a4
      rw [neg_re, hre] at a5
      linarith)
  exact ⟨τ, hτ1, fm, fp, h1, h2⟩

/-- N22, cusps (653-663): a conformal cusp of AKMW satisfies the arcs hypothesis. -/
theorem cusp_hasOneBranch (hD : IsClosed D) (h : IsConformalCusp D p) :
    ∃ (τ : ℂ) (fm fp : ℝ → ℝ) (y₀ : ℝ), HasOneBranch D p τ fm fp y₀ := by
  obtain ⟨τ, hτ, fm, fp, ⟨ρ, hρ, h1⟩, Y, hY, C, h2⟩ := cusp_structure hD h
  refine ⟨τ, fm, fp, Y, hτ, (h2 Y ⟨hY, le_rfl⟩).1, min ρ Y, by positivity, ?_⟩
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

end AKMW.Geometry

end
