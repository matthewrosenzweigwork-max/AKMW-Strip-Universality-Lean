module

public import AKMW.Lib.Examples.DeltoidMaps
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integration over the deltoid

Change of variables by `G`, polar coordinates on the disc, and Green's theorem.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate Real

public section

namespace AKMW.Examples

/-- The point of the unit circle of argument `t`. -/
@[expose] noncomputable def circ (t : ℝ) : ℂ := Complex.exp (t * I)

theorem continuous_circ : Continuous circ := by unfold circ; fun_prop

theorem norm_circ (t : ℝ) : ‖circ t‖ = 1 := norm_exp_ofReal_mul_I t

theorem conj_circ (t : ℝ) : conj (circ t) = circ (-t) := by
  rw [circ, circ, ← exp_conj, map_mul, conj_ofReal, conj_I]
  push_cast; ring_nf

theorem hasDerivAt_circ (t : ℝ) : HasDerivAt circ (I * circ t) t := by
  have h := ((hasDerivAt_id (t : ℂ)).mul_const I).cexp.comp_ofReal
  exact h.congr_deriv (by rw [circ, id]; ring)

theorem hasDerivAt_conj_circ (t : ℝ) :
    HasDerivAt (fun s ↦ conj (circ s)) (-(I * conj (circ t))) t := by
  have h := (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_circ t)
  exact h.congr_deriv (by simp)

theorem circ_pi : circ π = -1 := by rw [circ, exp_pi_mul_I]

theorem circ_neg_pi : circ (-π) = -1 := by
  rw [← conj_circ, circ_pi, map_neg, map_one]

/-! ### Polar coordinates on the disc -/

theorem integral_ball_polar {h : ℂ → ℝ} (hh : Continuous h) :
    ∫ a in ball (0 : ℂ) 1, h a = ∫ r in (0 : ℝ)..1, ∫ t in (-π)..π, r * h (r * circ t) := by
  have hF : Continuous fun p : ℝ × ℝ ↦ p.1 * h (p.1 * circ p.2) := by
    have := continuous_circ
    fun_prop
  have h1 := Complex.integral_comp_polarCoord_symm ((ball (0 : ℂ) 1).indicator h)
  rw [integral_indicator measurableSet_ball] at h1
  rw [← h1]
  have h2 : ∀ p ∈ polarCoord.target, p.1 • (ball (0 : ℂ) 1).indicator h (Complex.polarCoord.symm p)
      = (Iio (1 : ℝ) ×ˢ univ).indicator (fun p : ℝ × ℝ ↦ p.1 * h (p.1 * circ p.2)) p := by
    intro p hp
    rw [polarCoord_target] at hp
    have hp1 : 0 < p.1 := hp.1
    have h3 : Complex.polarCoord.symm p = p.1 * circ p.2 := by
      rw [Complex.polarCoord_symm_apply, circ, exp_mul_I, ofReal_cos, ofReal_sin]
    have h4 : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [h3, norm_mul, Complex.norm_real, norm_circ, mul_one, Real.norm_eq_abs, abs_of_pos hp1]
    by_cases h5 : p.1 < 1
    · rw [indicator_of_mem (mem_ball_zero_iff.2 (h4.trans_lt h5)),
        indicator_of_mem (show p ∈ Iio (1 : ℝ) ×ˢ univ from ⟨h5, mem_univ _⟩), h3, smul_eq_mul]
    · rw [indicator_of_notMem (fun h6 ↦ h5 (h4 ▸ mem_ball_zero_iff.1 h6)),
        indicator_of_notMem (fun h6 : p ∈ Iio (1 : ℝ) ×ˢ univ ↦ h5 h6.1), smul_zero]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet h2,
    setIntegral_indicator (measurableSet_Iio.prod MeasurableSet.univ)]
  have h6 : polarCoord.target ∩ Iio (1 : ℝ) ×ˢ univ = Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π := by
    rw [polarCoord_target, prod_inter_prod, Ioi_inter_Iio, inter_univ]
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * h (p.1 * circ p.2))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π) (volume.prod volume) :=
    (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [h6, Measure.volume_eq_prod, setIntegral_prod _ hint,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  simp only
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]

/-! ### Change of variables -/

theorem volume_cuspG_sphere : volume (cuspG '' sphere 0 1) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (fun a _ ↦ (hasStrictFDerivAt_cuspG a).hasFDerivAt.differentiableAt.differentiableWithinAt)
    (Measure.addHaar_sphere volume 0 1)

theorem deltoid_ae_eq : deltoid =ᵐ[volume] cuspG '' ball 0 1 := by
  rw [deltoid_eq_image, ← ball_union_sphere, image_union]
  exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 volume_cuspG_sphere)

theorem setIntegral_deltoid {f : ℂ → ℝ} :
    ∫ w in deltoid, f w = ∫ a in ball (0 : ℂ) 1, (1 - ‖a‖ ^ 2) * f (cuspG a) := by
  rw [setIntegral_congr_set deltoid_ae_eq,
    integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
      (fun a _ ↦ (hasStrictFDerivAt_cuspG a).hasFDerivAt.hasFDerivWithinAt)
      (injOn_cuspG.mono ball_subset_closedBall) f]
  refine setIntegral_congr_fun measurableSet_ball fun a ha ↦ ?_
  have h : ‖a‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 ha) two_ne_zero
  rw [det_cuspDG, abs_of_pos (by linarith), smul_eq_mul]

theorem volume_real_deltoid : volume.real deltoid = π / 2 := by
  have h : volume.real deltoid = ∫ _ in deltoid, (1 : ℝ) := by simp
  have hr : ∀ r : ℝ, ∀ t : ℝ, r * (1 - ‖(r : ℂ) * circ t‖ ^ 2) = r - r ^ 3 := by
    intro r t
    rw [norm_mul, norm_circ, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  have hc : Continuous fun a : ℂ ↦ (1 - ‖a‖ ^ 2) * 1 := by fun_prop
  rw [h, setIntegral_deltoid, integral_ball_polar hc]
  simp only [mul_one, hr, intervalIntegral.integral_const, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
    ((continuous_pow 3).intervalIntegrable _ _), integral_id, integral_pow]
  push_cast
  ring

/-! ### Green's theorem -/

/-- The derivative of the boundary curve `t ↦ G (e^{it})`. -/
@[expose] noncomputable def bdry (t : ℝ) : ℂ := I * (circ t - conj (circ t) ^ 2)

theorem clm_apply_eq (L : ℂ →L[ℝ] ℝ) (h : ℂ) : L h = h.re * L 1 + h.im * L I := by
  have h1 : h = h.re • (1 : ℂ) + h.im • I := by
    rw [real_smul, real_smul, mul_one, re_add_im]
  conv_lhs => rw [h1]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem green_deltoid {M P : ℂ → ℝ} {M' P' : ℂ → ℂ →L[ℝ] ℝ}
    (hM : ∀ w, HasFDerivAt M (M' w) w) (hP : ∀ w, HasFDerivAt P (P' w) w)
    (hM' : Continuous M') (hP' : Continuous P') :
    ∫ w in deltoid, (M' w 1 - P' w I) = ∫ t in (-π)..π,
      (P (cuspG (circ t)) * (bdry t).re + M (cuspG (circ t)) * (bdry t).im) := by
  have hMc : Continuous M := continuous_iff_continuousAt.2 fun w ↦ (hM w).continuousAt
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun w ↦ (hP w).continuousAt
  set e : ℝ → ℂ := circ with he
  have hec : Continuous e := continuous_circ
  set g : ℝ → ℝ → ℂ := fun r t ↦ r * e t + r ^ 2 * conj (e t) ^ 2 / 2 with hg
  set gr : ℝ → ℝ → ℂ := fun r t ↦ e t + r * conj (e t) ^ 2 with hgr
  set gt : ℝ → ℝ → ℂ := fun r t ↦ I * r * e t - I * r ^ 2 * conj (e t) ^ 2 with hgt
  set gm : ℝ → ℝ → ℂ := fun r t ↦ I * e t - 2 * I * r * conj (e t) ^ 2 with hgm
  have hgG : ∀ r t : ℝ, cuspG (r * e t) = g r t := by
    intro r t
    simp only [cuspG, hg, map_mul, conj_ofReal]
    ring
  have hof : ∀ r : ℝ, HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 r := fun r ↦ (hasDerivAt_id r).ofReal_comp
  have dgr : ∀ r t, HasDerivAt (fun r ↦ g r t) (gr r t) r := by
    intro r t
    have h := ((hof r).mul_const (e t)).add
      ((((hof r).pow 2).mul_const (conj (e t) ^ 2)).div_const 2)
    exact h.congr_deriv (by simp only [hgr]; push_cast; ring)
  have dgt : ∀ r t, HasDerivAt (fun t ↦ g r t) (gt r t) t := by
    intro r t
    have h := ((hasDerivAt_circ t).const_mul (r : ℂ)).add
      ((((hasDerivAt_conj_circ t).pow 2).const_mul ((r : ℂ) ^ 2)).div_const 2)
    exact h.congr_deriv (by simp only [hgt, he]; push_cast; ring)
  have dgtr : ∀ r t, HasDerivAt (fun r ↦ gt r t) (gm r t) r := by
    intro r t
    have h := (((hof r).const_mul I).mul_const (e t)).sub
      ((((hof r).pow 2).const_mul I).mul_const (conj (e t) ^ 2))
    exact h.congr_deriv (by simp only [hgm]; push_cast; ring)
  have dgrt : ∀ r t, HasDerivAt (fun t ↦ gr r t) (gm r t) t := by
    intro r t
    have h := (hasDerivAt_circ t).add (((hasDerivAt_conj_circ t).pow 2).const_mul (r : ℂ))
    exact h.congr_deriv (by simp only [hgm, he]; push_cast; ring)
  set A : ℝ → ℝ → ℝ := fun r t ↦ P (g r t) * (gr r t).re + M (g r t) * (gr r t).im with hA
  set B : ℝ → ℝ → ℝ := fun r t ↦ P (g r t) * (gt r t).re + M (g r t) * (gt r t).im with hB
  set Br : ℝ → ℝ → ℝ := fun r t ↦ P' (g r t) (gr r t) * (gt r t).re + P (g r t) * (gm r t).re
    + (M' (g r t) (gr r t) * (gt r t).im + M (g r t) * (gm r t).im) with hBr
  set At : ℝ → ℝ → ℝ := fun r t ↦ P' (g r t) (gt r t) * (gr r t).re + P (g r t) * (gm r t).re
    + (M' (g r t) (gt r t) * (gr r t).im + M (g r t) * (gm r t).im) with hAt
  have hre : ∀ {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}, HasDerivAt f f' x →
      HasDerivAt (fun x ↦ (f x).re) f'.re x := fun h ↦
    reCLM.hasFDerivAt.comp_hasDerivAt _ h
  have him : ∀ {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}, HasDerivAt f f' x →
      HasDerivAt (fun x ↦ (f x).im) f'.im x := fun h ↦
    imCLM.hasFDerivAt.comp_hasDerivAt _ h
  have dB : ∀ r t, HasDerivAt (fun r ↦ B r t) (Br r t) r := fun r t ↦
    (((hP _).comp_hasDerivAt r (dgr r t)).mul (hre (dgtr r t))).add
      (((hM _).comp_hasDerivAt r (dgr r t)).mul (him (dgtr r t)))
  have dA : ∀ r t, HasDerivAt (fun t ↦ A r t) (At r t) t := fun r t ↦
    (((hP _).comp_hasDerivAt t (dgt r t)).mul (hre (dgrt r t))).add
      (((hM _).comp_hasDerivAt t (dgt r t)).mul (him (dgrt r t)))
  have hcg : Continuous fun p : ℝ × ℝ ↦ g p.1 p.2 := by simp only [hg]; fun_prop
  have hcgr : Continuous fun p : ℝ × ℝ ↦ gr p.1 p.2 := by simp only [hgr]; fun_prop
  have hcgt : Continuous fun p : ℝ × ℝ ↦ gt p.1 p.2 := by simp only [hgt]; fun_prop
  have hcgm : Continuous fun p : ℝ × ℝ ↦ gm p.1 p.2 := by simp only [hgm]; fun_prop
  have hcBr : Continuous fun p : ℝ × ℝ ↦ Br p.1 p.2 := by
    simp only [hBr]
    exact (((hP'.comp hcg).clm_apply hcgr).mul (continuous_re.comp hcgt)).add
      ((hPc.comp hcg).mul (continuous_re.comp hcgm)) |>.add
      ((((hM'.comp hcg).clm_apply hcgr).mul (continuous_im.comp hcgt)).add
      ((hMc.comp hcg).mul (continuous_im.comp hcgm)))
  have hcAt : Continuous fun p : ℝ × ℝ ↦ At p.1 p.2 := by
    simp only [hAt]
    exact (((hP'.comp hcg).clm_apply hcgt).mul (continuous_re.comp hcgr)).add
      ((hPc.comp hcg).mul (continuous_re.comp hcgm)) |>.add
      ((((hM'.comp hcg).clm_apply hcgt).mul (continuous_im.comp hcgr)).add
      ((hMc.comp hcg).mul (continuous_im.comp hcgm)))
  have hcurl : ∀ r t : ℝ, Br r t - At r t =
      r * ((1 - ‖(r : ℂ) * e t‖ ^ 2) * (M' (cuspG (r * e t)) 1 - P' (cuspG (r * e t)) I)) := by
    intro r t
    have hJ : (gr r t).re * (gt r t).im - (gr r t).im * (gt r t).re = r * (1 - r ^ 2) := by
      have h1 : conj (gr r t) * gt r t =
          I * r * (1 - r ^ 2) + I * r ^ 2 * (e t ^ 3 - conj (e t) ^ 3) := by
        have h2 : e t * conj (e t) = 1 := by
          rw [mul_conj', he, norm_circ]; simp
        simp only [hgr, hgt, map_add, map_mul, map_pow, conj_ofReal, conj_conj]
        linear_combination (I * r - I * r ^ 3 * (e t * conj (e t) + 1)) * h2
      have h3 := congrArg Complex.im h1
      have h4 : (e t ^ 3 - conj (e t) ^ 3).re = 0 := by
        rw [sub_re, ← map_pow, conj_re, sub_self]
      have h5 : (I * r * (1 - r ^ 2) : ℂ) = ((r * (1 - r ^ 2) : ℝ) : ℂ) * I := by push_cast; ring
      have h6 : (I * r ^ 2 * (e t ^ 3 - conj (e t) ^ 3)).im = 0 := by
        rw [show I * (r : ℂ) ^ 2 * (e t ^ 3 - conj (e t) ^ 3) =
          ((r ^ 2 : ℝ) : ℂ) * (I * (e t ^ 3 - conj (e t) ^ 3)) by push_cast; ring,
          im_ofReal_mul, I_mul_im, h4, mul_zero]
      rw [add_im, h6, add_zero, h5, im_ofReal_mul, I_im, mul_one, mul_im, conj_re, conj_im] at h3
      linear_combination h3
    have hn : ‖(r : ℂ) * e t‖ ^ 2 = r ^ 2 := by
      rw [norm_mul, he, norm_circ, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hgG, hn]
    simp only [hBr, hAt]
    rw [clm_apply_eq (P' (g r t)) (gr r t), clm_apply_eq (P' (g r t)) (gt r t),
      clm_apply_eq (M' (g r t)) (gr r t), clm_apply_eq (M' (g r t)) (gt r t)]
    linear_combination (M' (g r t) 1 - P' (g r t) I) * hJ
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have hiB : ∫ r in (0 : ℝ)..1, ∫ t in (-π)..π, Br r t = ∫ t in (-π)..π, B 1 t := by
    rw [intervalIntegral_intervalIntegral_swap]
    · refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ dB r t)
        ((show Continuous fun r ↦ Br r t from
          hcBr.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
      have h0 : B 0 t = 0 := by simp [hB, hgt]
      rw [h0, sub_zero]
    · exact (show Continuous (Function.uncurry Br) from hcBr).continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc) |>.mono_set
          (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hiA : ∫ r in (0 : ℝ)..1, ∫ t in (-π)..π, At r t = 0 := by
    have h0 : ∀ r : ℝ, ∫ t in (-π)..π, At r t = 0 := by
      intro r
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ dA r t)
        ((show Continuous fun t ↦ At r t from
          hcAt.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
      have h1 : e π = e (-π) := by rw [he, circ_pi, circ_neg_pi]
      have h2 : A r π = A r (-π) := by simp only [hA, hg, hgr, h1]
      rw [h2, sub_self]
    simp only [h0, intervalIntegral.integral_zero]
  have hc : Continuous fun a : ℂ ↦ (1 - ‖a‖ ^ 2) * (M' (cuspG a) 1 - P' (cuspG a) I) := by
    have h1 : Continuous fun a ↦ M' (cuspG a) 1 := (hM'.comp continuous_cuspG).clm_apply
      continuous_const
    have h2 : Continuous fun a ↦ P' (cuspG a) I := (hP'.comp continuous_cuspG).clm_apply
      continuous_const
    exact (continuous_const.sub (continuous_norm.pow 2)).mul (h1.sub h2)
  have hcB : Continuous fun r ↦ ∫ t in (-π)..π, Br r t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := Br) hcBr _ _
  have hcA : Continuous fun r ↦ ∫ t in (-π)..π, At r t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := At) hcAt _ _
  have hsub : ∀ r : ℝ, (∫ t in (-π)..π, r * ((1 - ‖(r : ℂ) * circ t‖ ^ 2) *
      (M' (cuspG (r * circ t)) 1 - P' (cuspG (r * circ t)) I))) =
      (∫ t in (-π)..π, Br r t) - ∫ t in (-π)..π, At r t := by
    intro r
    rw [← intervalIntegral.integral_sub
      ((show Continuous fun t ↦ Br r t from
        hcBr.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((show Continuous fun t ↦ At r t from
        hcAt.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun t _ ↦ (hcurl r t).symm
  have hfin : ∫ w in deltoid, (M' w 1 - P' w I) = ∫ t in (-π)..π, B 1 t := by
    rw [setIntegral_deltoid, integral_ball_polar hc]
    simp only [hsub]
    rw [intervalIntegral.integral_sub (hcB.intervalIntegrable _ _) (hcA.intervalIntegrable _ _),
      hiB, hiA, sub_zero]
  rw [hfin]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have h1 : g 1 t = cuspG (circ t) := by
    rw [← hgG, ofReal_one, one_mul]
  have h2 : gt 1 t = bdry t := by
    simp only [hgt, bdry, he, ofReal_one, mul_one, one_pow]; ring
  simp only [hB, h1, h2, he]

end AKMW.Examples

end
