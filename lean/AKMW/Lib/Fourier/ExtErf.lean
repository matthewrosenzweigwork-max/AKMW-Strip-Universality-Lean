module

public import AKMW.Lib.Fourier.ExtFree
public import AKMW.Lib.Fourier.Edge
public import AKMW.Defs.ExtErfcC
public import AKMW.Defs.ExtHwErf
public import AKMW.Defs.ExtKlyLimit

/-!
# Complex error functions (298-302, 535-541)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Fourier

open AKMW.External

/-- `z ↦ ∫_0^1 z e^{-c (sz)²} ds` is a primitive of `e^{-c z²}`. -/
theorem hasDerivAt_segment (c z₀ : ℂ) :
    HasDerivAt (fun z : ℂ ↦ ∫ s : ℝ in (0 : ℝ)..1, z * exp (-c * (s * z) ^ 2))
      (exp (-c * z₀ ^ 2)) z₀ := by
  have hd (z : ℂ) (s : ℝ) : HasDerivAt (fun z : ℂ ↦ z * exp (-c * (s * z) ^ 2))
      (exp (-c * (s * z) ^ 2) * (1 - 2 * c * (s * z) ^ 2)) z := by
    have h1 : HasDerivAt (fun z : ℂ ↦ -c * (s * z) ^ 2) (-c * (2 * (s * z) * s)) z := by
      have := (((hasDerivAt_id z).const_mul (s : ℂ)).pow 2).const_mul (-c)
      simpa using this
    refine ((hasDerivAt_id z).mul h1.cexp).congr_deriv ?_
    simp only [id]
    ring
  have hF : Continuous fun p : ℂ × ℝ ↦ exp (-c * (p.2 * p.1) ^ 2) * (1 - 2 * c * (p.2 * p.1) ^ 2) := by
    fun_prop
  obtain ⟨B, hB⟩ := ((isCompact_closedBall z₀ 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).bddAbove_image
    hF.norm.continuousOn
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (μ := volume) (a := 0) (b := 1) (x₀ := z₀) (s := ball z₀ 1) (bound := fun _ ↦ B)
    (F := fun z (s : ℝ) ↦ z * exp (-c * (s * z) ^ 2))
    (F' := fun z (s : ℝ) ↦ exp (-c * (s * z) ^ 2) * (1 - 2 * c * (s * z) ^ 2))
    (ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).aestronglyMeasurable)
    (ae_of_all _ fun s hs z hz ↦ hB ⟨(z, s), ⟨ball_subset_closedBall hz, by
      rw [uIoc_of_le zero_le_one] at hs
      exact Ioc_subset_Icc_self hs⟩, rfl⟩)
    intervalIntegrable_const (ae_of_all _ fun s _ z _ ↦ hd z s)).2
  refine h.congr_deriv ?_
  have h2 (s : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * exp (-c * (s * z₀) ^ 2))
      (exp (-c * (s * z₀) ^ 2) * (1 - 2 * c * (s * z₀) ^ 2)) s := by
    have h0 := ofRealCLM.hasDerivAt (x := s)
    have h1 : HasDerivAt (fun s : ℝ ↦ -c * ((s : ℂ) * z₀) ^ 2) (-c * (2 * (s * z₀) * z₀)) s := by
      have := ((h0.mul_const z₀).pow 2).const_mul (-c)
      simpa using this
    refine (h0.mul h1.cexp).congr_deriv ?_
    simp only [ofRealCLM_apply, ofReal_one]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ h2 s)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp

/-- Increments of the primitive along a horizontal segment. -/
theorem integral_horizontal (c q : ℂ) (a b : ℝ) :
    ∫ x : ℝ in a..b, exp (-c * (x + q) ^ 2) =
      (∫ s : ℝ in (0 : ℝ)..1, (b + q) * exp (-c * (s * (b + q)) ^ 2)) -
        ∫ s : ℝ in (0 : ℝ)..1, (a + q) * exp (-c * (s * (a + q)) ^ 2) := by
  have h (x : ℝ) := ((hasDerivAt_segment c (x + q)).comp_add_const (x : ℂ) q).comp_ofReal
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ h x)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)

/-! ### `erfc` and the free strip kernel (298-302) -/

theorem erfcC_sub (q : ℂ) (a b : ℝ) : erfcC (a + q) - erfcC (b + q) =
    (2 / Real.sqrt Real.pi : ℝ) * ∫ x : ℝ in a..b, exp (-(x + q) ^ 2) := by
  have h := integral_horizontal 1 q a b
  simp only [neg_mul, one_mul] at h
  rw [h, erfcC, erfcC]
  ring

theorem FT_eq_erfcC (T : ℝ) (s : ℂ) : FT T s =
    (erfcC ((-(Real.sqrt 2 * T) : ℝ) + s / (Real.sqrt 2 : ℝ)) -
      erfcC ((Real.sqrt 2 * T : ℝ) + s / (Real.sqrt 2 : ℝ))) / 2 := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have h2' : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.2 h2.ne'
  have h2s : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt two_pos.le]; norm_num
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h := integral_comp_neg_mul h2.ne' (Real.sqrt 2 * T) fun t ↦ exp (-(s - t) ^ 2 / 2)
  have h3 : ∫ x : ℝ in (-(Real.sqrt 2 * T))..(Real.sqrt 2 * T),
      exp (-(x + s / (Real.sqrt 2 : ℝ)) ^ 2) =
      ∫ x : ℝ in (-(Real.sqrt 2 * T))..(Real.sqrt 2 * T),
        exp (-(s - (-(Real.sqrt 2 * x) : ℝ)) ^ 2 / 2) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    congr 1
    push_cast
    field_simp
    rw [h2s]
    ring
  have h5 : Real.sqrt 2 * (Real.sqrt 2 * T) = 2 * T := by
    rw [← mul_assoc, Real.mul_self_sqrt two_pos.le]
  rw [erfcC_sub, h3, h, h5, FT]
  simp only [gam]
  rw [intervalIntegral.integral_const_mul, Real.sqrt_mul two_pos.le]
  push_cast
  field_simp

theorem kly_kernel {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (∀ (Y : ℝ) (ν η : ℂ), (Real.pi * (a * (a + 2 * Real.sqrt c)) : ℝ) *
        klyLimit a c (-((a + Real.sqrt c) + Real.sqrt c) * Y ^ 2 / 2) Y ν η =
      Kfree (((a + Real.sqrt c) - Real.sqrt c) * Y ^ 2 / (2 * Real.sqrt 2)) ν η) ∧
    ∀ T > 0, ∃ Y > 0, ((a + Real.sqrt c) - Real.sqrt c) * Y ^ 2 / (2 * Real.sqrt 2) = T := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hc' : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  constructor
  · intro Y ν η
    have hD : (Real.pi * (a * (a + 2 * Real.sqrt c)) : ℝ) ≠ 0 := by positivity
    have hT : Real.sqrt 2 * (((a + Real.sqrt c) - Real.sqrt c) * Y ^ 2 / (2 * Real.sqrt 2)) =
        a * Y ^ 2 / 2 := by
      field_simp; ring
    rw [klyLimit, Kfree, FT_eq_erfcC, hT,
      show -((a + Real.sqrt c) + Real.sqrt c) * Y ^ 2 / 2 + Real.sqrt c * Y ^ 2 =
        -(a * Y ^ 2 / 2) by ring,
      show -((a + Real.sqrt c) + Real.sqrt c) * Y ^ 2 / 2 + (a + Real.sqrt c) * Y ^ 2 =
        a * Y ^ 2 / 2 by ring,
      show 2 * Real.pi * (a * (a + 2 * Real.sqrt c)) =
        2 * (Real.pi * (a * (a + 2 * Real.sqrt c))) by ring]
    have hD' := ofReal_ne_zero.2 hD
    generalize Real.pi * (a * (a + 2 * Real.sqrt c)) = D at *
    rw [ofReal_mul]
    push_cast
    field_simp
  · intro T hT
    refine ⟨Real.sqrt (2 * Real.sqrt 2 * T / a), Real.sqrt_pos.2 (by positivity), ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    ring

/-! ### The free half-plane kernel (535-541) -/

theorem norm_gam_sub_le (q : ℂ) (t : ℝ) :
    ‖gam (q - t)‖ ≤ Real.exp (‖q‖ ^ 2) * Real.exp (-(1 / 4) * t ^ 2) := by
  have h0 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
    linarith [Real.two_le_pi]
  have h1 : (-(q - t) ^ 2 / 2 : ℂ).re = -(q.re - t) ^ 2 / 2 + q.im ^ 2 / 2 := by
    rw [show -(q - (t : ℂ)) ^ 2 / 2 = ((-1 / 2 : ℝ) : ℂ) * (q - t) ^ 2 by push_cast; ring,
      re_ofReal_mul, sq, mul_re]
    simp; ring
  have h2 : ‖q‖ ^ 2 = q.re ^ 2 + q.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_apply]; ring
  rw [gam, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_exp, h1,
    ← Real.exp_add]
  refine (mul_le_of_le_one_left (Real.exp_pos _).le h0).trans (Real.exp_le_exp.2 ?_)
  rw [h2]
  nlinarith [sq_nonneg (2 * q.re - t), sq_nonneg q.im]

theorem hasDerivAt_gam (u : ℂ) : HasDerivAt gam (-u * gam u) u := by
  have h1 : HasDerivAt (fun u : ℂ ↦ -u ^ 2 / 2) (-u) u := by
    have := ((hasDerivAt_id u).pow 2).fun_neg.div_const 2
    refine this.congr_deriv ?_
    simp; ring
  refine (h1.cexp.const_mul (Real.sqrt (2 * Real.pi) : ℂ)⁻¹).congr_deriv ?_
  rw [gam]; ring

theorem hasDerivAt_half (q₀ : ℂ) :
    HasDerivAt (fun q : ℂ ↦ ∫ t : ℝ in Iic 0, gam (q - t)) (-gam q₀) q₀ := by
  have hg := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
  have h := TauCeti.hasDerivAt_integral_of_dominated_of_differentiableOn
    (μ := volume.restrict (Iic (0 : ℝ))) (F := fun q (t : ℝ) ↦ gam (q - t))
    (bound := fun t ↦ Real.exp ((‖q₀‖ + 1) ^ 2) * Real.exp (-(1 / 4) * t ^ 2)) isOpen_ball
    (mem_ball_self (x := q₀) one_pos)
    (fun q _ ↦ (by fun_prop : Continuous fun t : ℝ ↦ gam (q - t)).aestronglyMeasurable)
    (ae_of_all _ fun t q hq ↦ (norm_gam_sub_le q t).trans (by
      have h1 : ‖q‖ ≤ ‖q₀‖ + 1 := by
        have := norm_le_norm_add_norm_sub' q q₀
        have h2 := (mem_ball_iff_norm.1 hq).le
        linarith
      gcongr)) (hg.integrableOn.const_mul _)
    (ae_of_all _ fun t ↦ (by fun_prop : Differentiable ℂ fun q ↦ gam (q - t)).differentiableOn)
  refine h.congr_deriv ?_
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ -gam (q₀ - t)) (-(q₀ - t) * gam (q₀ - t)) t := by
    have h1 : HasDerivAt (fun t : ℂ ↦ q₀ - t) (-1) (t : ℂ) := (hasDerivAt_id _).const_sub q₀
    have h2 := ((hasDerivAt_gam (q₀ - t)).comp (t : ℂ) h1).comp_ofReal.fun_neg
    refine h2.congr_deriv ?_
    ring
  have hd' (t : ℝ) : deriv (fun q : ℂ ↦ gam (q - t)) q₀ = -(q₀ - t) * gam (q₀ - t) :=
    ((hasDerivAt_gam (q₀ - t)).comp_sub_const q₀ (t : ℂ)).deriv
  have hi : IntegrableOn (fun t : ℝ ↦ -(q₀ - t) * gam (q₀ - t)) (Iic 0) := by
    have hb : Integrable fun t : ℝ ↦ ‖q₀‖ * (Real.exp (‖q₀‖ ^ 2) * Real.exp (-(1 / 4) * t ^ 2)) +
        Real.exp (‖q₀‖ ^ 2) * ‖t * Real.exp (-(1 / 4) * t ^ 2)‖ :=
      ((hg.const_mul _).const_mul _).add
        ((integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).norm.const_mul _)
    refine hb.integrableOn.mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [norm_mul, norm_neg, norm_mul, Real.norm_of_nonneg (Real.exp_pos (-(1 / 4) * t ^ 2)).le]
    have h1 := norm_sub_le q₀ (t : ℂ)
    rw [norm_real] at h1
    calc _ ≤ (‖q₀‖ + ‖t‖) * (Real.exp (‖q₀‖ ^ 2) * Real.exp (-(1 / 4) * t ^ 2)) :=
          mul_le_mul h1 (norm_gam_sub_le q₀ t) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0) (fun t _ ↦ hd t) hi
    (integrable_gam_sub q₀).neg.integrableOn
  simp only [hd']
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ ↦ hd t) hi ht]
  simp

theorem setIntegral_Ioi_exp : ∫ t : ℝ in Ioi 0, exp (-(t : ℂ) ^ 2 / 2) =
    (Real.sqrt (2 * Real.pi) : ℂ) / 2 := by
  have h3 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h := gtail_zero
  simp only [gtail, rgam] at h
  rw [integral_const_mul] at h
  have h4 : ∫ t : ℝ in Ioi 0, Real.exp (-t ^ 2 / 2) = Real.sqrt (2 * Real.pi) / 2 := by
    field_simp at h ⊢
    linarith
  have h5 (t : ℝ) : exp (-(t : ℂ) ^ 2 / 2) = (Real.exp (-t ^ 2 / 2) : ℂ) := by push_cast; rfl
  simp only [h5]
  rw [integral_complex_ofReal, h4]
  push_cast; rfl

theorem hwErf_eq (q : ℂ) : hwErf q = 1 / 2 - (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
    ∫ s : ℝ in (0 : ℝ)..1, q * exp (-(1 / 2) * (s * q) ^ 2) := by
  have h3 : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have h4 (s : ℝ) : -((s : ℂ) * q) ^ 2 / 2 = -(1 / 2) * (s * q) ^ 2 := by ring
  rw [hwErf, setIntegral_Ioi_exp]
  simp only [h4]
  field_simp

theorem setIntegral_Iic_gam_sub (q : ℂ) : ∫ t : ℝ in Iic 0, gam (q - t) = hwErf q := by
  have h1 (q : ℂ) : HasDerivAt (fun q ↦ (∫ t : ℝ in Iic 0, gam (q - t)) - hwErf q) 0 q := by
    have h2 := ((hasDerivAt_segment (1 / 2) q).const_mul
      (Real.sqrt (2 * Real.pi) : ℂ)⁻¹).const_sub (1 / 2)
    have h3 := (hasDerivAt_half q).sub (h2.congr_of_eventuallyEq (Eventually.of_forall hwErf_eq))
    refine h3.congr_deriv ?_
    rw [gam, show -q ^ 2 / 2 = -(1 / 2) * q ^ 2 by ring]
    ring
  have h2 := is_const_of_deriv_eq_zero (fun q ↦ (h1 q).differentiableAt) (fun q ↦ (h1 q).deriv) q 0
  have h3 : ∫ t : ℝ in Iic 0, gam (0 - t) = 1 / 2 := by
    have h (t : ℝ) : gam (0 - t) = (rgam t : ℂ) := by
      rw [← rgam_neg, ← gam_ofReal]
      push_cast
      rw [zero_sub]
    simp only [h]
    rw [integral_complex_ofReal, setIntegral_Iic_rgam]
    norm_num
  have h4 : hwErf 0 = 1 / 2 := by rw [hwErf_eq]; simp
  simp only [h3, h4, sub_self] at h2
  exact sub_eq_zero.1 h2

theorem hwErf_eq_erfcC (q : ℂ) : hwErf q = erfcC (q / (Real.sqrt 2 : ℝ)) / 2 := by
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 two_pos).ne'
  have h2s : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt two_pos.le]; norm_num
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h (s : ℝ) : -((s : ℂ) * (q / (Real.sqrt 2 : ℝ))) ^ 2 = -(1 / 2) * (s * q) ^ 2 := by
    rw [mul_pow, div_pow, h2s]; ring
  rw [hwErf_eq, erfcC, Real.sqrt_mul two_pos.le]
  simp only [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  push_cast
  field_simp

theorem Kker_halfPlane_hwErf (z w : ℂ) :
    Kker (Iic 0) 1 z w = ginibre z w * hwErf (z + conj w) := by
  rw [Kker_halfPlane, setIntegral_Iic_gam_sub]

end AKMW.Fourier

end
