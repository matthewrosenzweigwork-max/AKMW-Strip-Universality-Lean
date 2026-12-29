module

public import AKMW.Lib.Fourier.PartialFourier
public import AKMW.Defs.FourierU
public import Mathlib.Analysis.Distribution.TemperedDistribution

/-!
# The differential equations for the partial Fourier transform (1291-1296)

`gfun f` is `g(z) = e^{z²/2} f(z)`, and `ĝ(x, ·)`, tested against `η`, is `∫ g(x + iy) η̂(y) dy`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate ContDiff SchwartzMap

public section

namespace AKMW.Fourier

variable {f : ℂ → ℂ} {C A : ℝ} {η : ℝ → ℂ}

/-- 1291-1292: `x ↦ g(x + i·)` is continuous with values in `𝓢'(ℝ)`, with the topology of pointwise
convergence on `𝓢'(ℝ)`. -/
theorem exists_continuous_tempered (S : Set ℝ) (hf : Differentiable ℂ f)
    (h : ∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A) :
    ∃ G : ℝ → 𝓢'(ℝ, ℂ), Continuous G ∧ ∀ (x : ℝ) (φ : 𝓢(ℝ, ℂ)),
      Integrable (fun y : ℝ ↦ gfun f (x + y * I) * φ y) ∧
      G x φ = ∫ y : ℝ, gfun f (x + y * I) * φ y := by
  have hi (φ : 𝓢(ℝ, ℂ)) (x : ℝ) := (continuous_gfun_schwartz S hf h φ).1 x
  obtain ⟨K, n, hK, hg⟩ := exists_norm_gfun_le S h
  let L (x : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] ℂ := SchwartzMap.mkCLMtoNormedSpace
    (fun φ : 𝓢(ℝ, ℂ) ↦ ∫ y : ℝ, gfun f (x + y * I) * φ y)
    (fun φ ψ ↦ by
      rw [← integral_add (hi φ x) (hi ψ x)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [add_apply]; ring)
    (fun a φ ↦ by
      rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [smul_apply, smul_eq_mul]; ring)
    (by
      set D := K * ((2 + |x|) ^ n * Real.exp (x ^ 2 - dI S x ^ 2)) with hD
      have hD0 : 0 ≤ D := by positivity
      refine ⟨Finset.Iic (n + 2, 0), D * 2 ^ (n + 2) * ∫ y : ℝ, ((1 + |y|) ^ 2)⁻¹,
        by positivity, fun φ ↦ ?_⟩
      set N := (Finset.Iic (n + 2, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) φ with hN
      have hb (y : ℝ) : ‖gfun f (x + y * I) * φ y‖ ≤ D * 2 ^ (n + 2) * N * ((1 + |y|) ^ 2)⁻¹ := by
        have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (n + 2, 0))
          (k := n + 2) (n := 0) le_rfl le_rfl φ y
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), norm_mul]
        calc _ ≤ D * (1 + |y|) ^ n * ‖φ y‖ * (1 + |y|) ^ 2 := by
              gcongr
              exact hg x y
          _ = D * ((1 + |y|) ^ (n + 2) * ‖φ y‖) := by ring
          _ ≤ D * (2 ^ (n + 2) * N) := mul_le_mul_of_nonneg_left h1 hD0
          _ = _ := by ring
      refine (norm_integral_le_of_norm_le (integrable_one_add_abs.const_mul _)
        (ae_of_all _ hb)).trans (le_of_eq ?_)
      rw [integral_const_mul]; ring)
  refine ⟨fun x ↦ (L x).toPointwiseConvergenceCLM _ _ _ _, ?_, fun x φ ↦ ⟨hi φ x, rfl⟩⟩
  exact PointwiseConvergenceCLM.continuous_of_continuous_eval
    fun φ ↦ (continuous_gfun_schwartz S hf h φ).2

theorem hasDerivAt_laplaceU (hη : Continuous η) (hc : HasCompactSupport η) (z₀ : ℂ) :
    HasDerivAt (laplaceU η) (-laplaceU (fun t ↦ t * η t) z₀) z₀ := by
  have hb : Integrable fun t : ℝ ↦ Real.exp ((‖z₀‖ + 1) * |t|) * ‖η t‖ :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport hc.norm.mul_left
  have h := TauCeti.hasDerivAt_integral_of_dominated_of_differentiableOn (μ := volume)
    (F := fun z (t : ℝ) ↦ exp (-(z * t)) * η t)
    (bound := fun t ↦ Real.exp ((‖z₀‖ + 1) * |t|) * ‖η t‖) isOpen_ball
    (mem_ball_self (x := z₀) one_pos)
    (fun z _ ↦ (integrable_exp_mul_test hη hc z).aestronglyMeasurable)
    (ae_of_all _ fun t z hz ↦ by
      rw [norm_mul, norm_exp]
      gcongr
      refine (re_le_norm _).trans ?_
      rw [norm_neg, norm_mul, norm_real, Real.norm_eq_abs]
      gcongr
      have h1 := norm_le_norm_add_norm_sub' z z₀
      have h2 := (mem_ball_iff_norm.1 hz).le
      linarith) hb
    (ae_of_all _ fun t ↦ by fun_prop)
  have hd (t : ℝ) : deriv (fun z : ℂ ↦ exp (-(z * t)) * η t) z₀ =
      -(exp (-(z₀ * t)) * (t * η t)) := by
    have h1 : HasDerivAt (fun z : ℂ ↦ -(z * t)) (-t) z₀ := by
      simpa using ((hasDerivAt_id z₀).mul_const (t : ℂ)).fun_neg
    rw [(h1.cexp.mul_const (η t)).deriv]
    ring
  simp only [hd] at h
  rw [integral_neg] at h
  refine (h.const_mul (Real.sqrt (2 * Real.pi) : ℂ)⁻¹).congr_deriv ?_
  rw [laplaceU]; ring

/-- An integrable bound for `g(x₀ + iy) H(iy - s)`, uniform for real `|s| ≤ 1`. -/
theorem exists_shift_bound (S : Set ℝ)
    (h : ∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (x₀ : ℝ) :
    ∃ B : ℝ, ∀ s : ℝ, |s| ≤ 1 → ∀ y : ℝ,
      ‖gfun f (x₀ + y * I) * laplaceU η (y * I - s)‖ ≤ B * ((1 + |y|) ^ 2)⁻¹ := by
  obtain ⟨K, n, hK, hg⟩ := exists_norm_gfun_le S h
  obtain ⟨D, hD, hH⟩ := exists_norm_laplaceU_le (n + 2) hη hc
  obtain ⟨T, hT⟩ := hc.isCompact.isBounded.exists_norm_le
  set E := K * ((2 + |x₀|) ^ n * Real.exp (x₀ ^ 2 - dI S x₀ ^ 2)) with hE
  refine ⟨E * (D * Real.exp T), fun s hs y ↦ ?_⟩
  have h1 := hH (y * I - s) T fun t ht ↦ by
    have e1 : (y * I - s : ℂ).re = -s := by simp
    rw [e1, neg_mul, neg_neg]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (hT t ht)
  have e1 : (y * I - s : ℂ).im = y := by simp
  rw [e1] at h1
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), norm_mul]
  calc _ ≤ E * (1 + |y|) ^ n * ‖laplaceU η (y * I - s)‖ * (1 + |y|) ^ 2 := by
        gcongr
        exact hg x₀ y
    _ = E * ((1 + |y|) ^ (n + 2) * ‖laplaceU η (y * I - s)‖) := by ring
    _ ≤ _ := by gcongr

theorem fourierU_eq_laplaceU (η : ℝ → ℂ) (y : ℝ) : fourierU η y = laplaceU η (y * I) := by
  simp only [fourierU, laplaceU, mul_comm (y : ℂ) I]

/-- 1292-1294: `∂_x ĝ = t ĝ`, tested against `η ∈ C_c^∞`. The integrals converge. -/
theorem hasDerivAt_partial_fourier (S : Set ℝ) (hf : Differentiable ℂ f)
    (h : ∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (x : ℝ) :
    Integrable (fun y : ℝ ↦ gfun f (x + y * I) * fourierU η y) ∧
    Integrable (fun y : ℝ ↦ gfun f (x + y * I) * fourierU (fun t ↦ t * η t) y) ∧
    HasDerivAt (fun x : ℝ ↦ ∫ y : ℝ, gfun f (x + y * I) * fourierU η y)
      (∫ y : ℝ, gfun f (x + y * I) * fourierU (fun t ↦ t * η t) y) x := by
  have hη' : ContDiff ℝ ∞ fun t : ℝ ↦ (t : ℂ) * η t := ofRealCLM.contDiff.mul hη
  have hc' : HasCompactSupport fun t : ℝ ↦ (t : ℂ) * η t := hc.mul_left
  have hgc := (differentiable_gfun hf).continuous
  have hLc := (differentiable_laplaceU hη.continuous hc).continuous
  have hLc' := (differentiable_laplaceU hη'.continuous hc').continuous
  have hint {ζ : ℝ → ℂ} (hζ : ContDiff ℝ ∞ ζ) (hcζ : HasCompactSupport ζ) :
      Integrable fun y : ℝ ↦ gfun f (x + y * I) * laplaceU ζ (y * I) := by
    simpa only [add_sub_cancel_left] using integrable_gfun_mul_laplaceU S hf h hζ hcζ x x
  simp only [fourierU_eq_laplaceU]
  refine ⟨hint hη hc, hint hη' hc', ?_⟩
  obtain ⟨B, hB⟩ := exists_shift_bound S h hη' hc' x
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := x)
    (s := ball x 1) (bound := fun y ↦ B * ((1 + |y|) ^ 2)⁻¹)
    (F := fun (u y : ℝ) ↦ gfun f (x + y * I) * laplaceU η (y * I - (u - x : ℝ)))
    (F' := fun (u y : ℝ) ↦ gfun f (x + y * I) *
      laplaceU (fun t ↦ t * η t) (y * I - (u - x : ℝ)))
    (ball_mem_nhds x one_pos)
    (Eventually.of_forall fun u ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    (by simpa using hint hη hc)
    (by fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun y u hu ↦ hB (u - x) (by
      rw [← Real.dist_eq]; exact (mem_ball.1 hu).le) y)
    (integrable_one_add_abs.const_mul B)
    (ae_of_all _ fun y u _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ (y * I - (u - x : ℝ) : ℂ)) (-1) u := by
        have := (((hasDerivAt_id u).sub_const x).ofReal_comp).const_sub (y * I : ℂ)
        simpa using this
      have h2 := (hasDerivAt_laplaceU hη.continuous hc (y * I - (u - x : ℝ))).comp u h1
      refine (h2.const_mul (gfun f (x + y * I))).congr_deriv ?_
      ring)).2
  simp only [sub_self, ofReal_zero, sub_zero] at key
  exact key.congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ partial_fourier_shift S hf h hη hc u x)

/-- 1294-1296: `∂_x (e^{-tx} ĝ) = 0`, tested against `η ∈ C_c^∞`. The integrals converge. -/
theorem hasDerivAt_exp_mul_partial_fourier (S : Set ℝ) (hf : Differentiable ℂ f)
    (h : ∀ z, ‖f z‖ * Real.exp (-PsiLim S z / 2) ≤ C * (2 + ‖z‖) ^ A)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (x : ℝ) :
    Integrable (fun y : ℝ ↦
      gfun f (x + y * I) * fourierU (fun t ↦ (Real.exp (-(t * x)) : ℂ) * η t) y) ∧
    HasDerivAt (fun x : ℝ ↦ ∫ y : ℝ,
      gfun f (x + y * I) * fourierU (fun t ↦ (Real.exp (-(t * x)) : ℂ) * η t) y) 0 x := by
  have h0 (x : ℝ) : (fun t : ℝ ↦ (Real.exp (-(t * x)) : ℂ) * η t) =
      fun t : ℝ ↦ exp ((-x : ℝ) * (t : ℂ)) * η t := by
    funext t
    rw [ofReal_exp]
    congr 2
    push_cast; ring
  have hs (x : ℝ) : ContDiff ℝ ∞ fun t : ℝ ↦ exp ((-x : ℝ) * (t : ℂ)) * η t :=
    (contDiff_const.mul ofRealCLM.contDiff).cexp.mul hη
  simp only [fourierU_eq_laplaceU, h0]
  constructor
  · simpa only [add_sub_cancel_left] using
      integrable_gfun_mul_laplaceU S hf h (hs x) hc.mul_left x x
  · refine (hasDerivAt_const x (∫ y : ℝ, gfun f ((0 : ℝ) + y * I) *
      laplaceU η (y * I))).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
    simp only
    rw [partial_fourier_shift S hf h (hs u) hc.mul_left u 0]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [laplaceU_exp_mul]
    congr 2
    push_cast; ring

end AKMW.Fourier

end
