module

public import AKMW.Lib.Fourier.Spectrum
public import AKMW.Lib.Fourier.Kernel
public import AKMW.Lib.Fourier.ExtFree
public import AKMW.Defs.ExtAmeurBound
public import Mathlib.Analysis.Complex.Isometry

/-!
# The spaces of Ameur (1252-1254)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Fourier

open AKMW.External

variable {S : Set ℝ} {lam : ℝ≥0∞} {b : ℝ → ℂ} {T : ℝ}

/-! ### Rotation -/

theorem lintegral_rotate (g : ℂ → ℝ≥0∞) : ∫⁻ ζ, g ζ ∂area = ∫⁻ z, g (I * z) ∂area := by
  let a : Circle := ⟨I, mem_sphere_zero_iff_norm.2 norm_I⟩
  have h := (rotation a).measurePreserving.lintegral_comp_emb
    (rotation a).toHomeomorph.measurableEmbedding g
  simp only [area, lintegral_smul_measure]
  rw [← h]
  simp only [rotation_apply]
  rfl

theorem infDist_hstrip (T : ℝ) (hT : 0 ≤ T) (z : ℂ) :
    infDist (I * z) (hstrip T) = dI (Icc (-T) T) z.re := by
  have hne : (hstrip T).Nonempty := ⟨0, by simp [hstrip, hT]⟩
  refine le_antisymm ?_ ((le_infDist hne).2 fun ζ hζ ↦ ?_)
  · refine (le_infDist (nonempty_Icc.2 (by linarith))).2 fun p hp ↦ ?_
    have h1 : I * (p + z.im * I) ∈ hstrip T := by
      rw [mem_hstrip_rotate, dI_ofReal_re]
      exact abs_le.2 hp
    refine (infDist_le_dist_of_mem h1).trans (le_of_eq ?_)
    rw [dist_eq_norm, Real.dist_eq]
    have h2 : I * z - I * (p + z.im * I) = I * ((z.re - p : ℝ) : ℂ) := by
      push_cast
      linear_combination -I * re_add_im z
    rw [h2, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
  · refine (dI_le (show ζ.im ∈ Icc (-T) T from hζ) _).trans ?_
    rw [dist_eq_norm]
    have h := abs_im_le_norm (I * z - ζ)
    rwa [sub_im, I_mul_im] at h

theorem ameurBound_iff (hT : 0 ≤ T) (f : ℂ → ℂ) : AmeurBound T f ↔
    ∃ C : ℝ, ∀ z, ‖f (I * z)‖ ^ 2 ≤ C * Real.exp (PsiLim (Icc (-T) T) z) := by
  have key (C : ℝ) (z : ℂ) : C * Real.exp (‖I * z‖ ^ 2) *
      Real.exp (-2 * infDist (I * z) (hstrip T) ^ 2) =
      C * Real.exp (PsiLim (Icc (-T) T) z) := by
    rw [infDist_hstrip T hT, mul_assoc, ← Real.exp_add, PsiLim, norm_mul, norm_I, one_mul]
    congr 2; ring
  refine exists_congr fun C ↦ ⟨fun h z ↦ key C z ▸ h (I * z), fun h ζ ↦ ?_⟩
  have h1 : I * (-I * ζ) = ζ := by linear_combination -ζ * I_sq
  have h2 := h (-I * ζ)
  rw [← key, h1] at h2
  exact h2

theorem lintegral_weight_one (T : ℝ) (f : ℂ → ℂ) :
    ∫⁻ ζ, ‖f ζ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-‖ζ‖ ^ 2)) ∂area =
      ∫⁻ z, ‖f (I * z)‖ₑ ^ 2 * ENNReal.ofReal (mLim (Icc (-T) T) 1 z) ∂area := by
  rw [lintegral_rotate]
  refine lintegral_congr fun z ↦ ?_
  rw [mLim_of_ne_top _ ENNReal.one_ne_top, norm_mul, norm_I, one_mul]
  simp

theorem lintegral_weight_top (T : ℝ) (f : ℂ → ℂ) :
    ∫⁻ ζ in hstrip T, ‖f ζ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-‖ζ‖ ^ 2)) ∂area =
      ∫⁻ z, ‖f (I * z)‖ₑ ^ 2 * ENNReal.ofReal (mLim (Icc (-T) T) ⊤ z) ∂area := by
  have hm : MeasurableSet (hstrip T) := by
    unfold hstrip
    exact (measurableSet_le measurable_const measurable_im).inter
      (measurableSet_le measurable_im measurable_const)
  rw [← lintegral_indicator hm, lintegral_rotate]
  refine lintegral_congr fun z ↦ ?_
  rw [mLim_top]
  by_cases h : |z.re| ≤ T
  · rw [indicator_of_mem ((mem_hstrip_rotate T z).2 h),
      indicator_of_mem (show z ∈ strip (Icc (-T) T) from abs_le.1 h), norm_mul, norm_I, one_mul]
  · rw [indicator_of_notMem fun h' ↦ h ((mem_hstrip_rotate T z).1 h'),
      indicator_of_notMem (show z ∉ strip (Icc (-T) T) from fun h' ↦ h (abs_le.2 h'))]
    simp

/-! ### The sharp pointwise bound -/

/-- `|𝓑 b|² ≤ |2I| (∫ |b|² e^{t²/2}) e^{Ψ}`; this is of use for bounded `I`. -/
theorem enorm_transform_sq_le_exp (S : Set ℝ) (hb : Measurable b) (z : ℂ) :
    ‖transform S b z‖ₑ ^ 2 ≤
      volume (freq S) * gaussSq S b * ENNReal.ofReal (Real.exp (PsiLim S z)) := by
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_apply]; ring
  have hre : (-z ^ 2 / 2 : ℂ).re = (z.im ^ 2 - z.re ^ 2) / 2 := by
    rw [show -z ^ 2 / 2 = ((-1 / 2 : ℝ) : ℂ) * z ^ 2 by push_cast; ring, re_ofReal_mul, sq, mul_re]
    ring
  have h1 : ‖exp (-z ^ 2 / 2) / (Real.sqrt (2 * Real.pi) : ℂ)‖ₑ ≤
      ENNReal.ofReal (Real.exp ((z.im ^ 2 - z.re ^ 2) / 2)) := by
    rw [← ofReal_norm, norm_div, norm_exp, hre]
    refine ENNReal.ofReal_le_ofReal (div_le_self (Real.exp_pos _).le ?_)
    rw [norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.one_le_sqrt]
    linarith [Real.two_le_pi]
  have h2 : ‖∫ t in freq S, exp (t * z) * b t‖ₑ ≤
      ∫⁻ t in freq S, ENNReal.ofReal (Real.exp (t * z.re - t ^ 2 / 4)) *
        (ENNReal.ofReal (Real.exp (t ^ 2 / 4)) * ‖b t‖ₑ) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun t ↦ ?_))
    rw [eNorm_mul, enorm_exp_mul, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, sub_add_cancel]
  have h3 : ∫⁻ t in freq S, ENNReal.ofReal (Real.exp (t * z.re - t ^ 2 / 4)) ^ 2 ≤
      ENNReal.ofReal (Real.exp (2 * z.re ^ 2 - 2 * dI S z.re ^ 2)) * volume (freq S) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' (isOpen_freq S).measurableSet fun t ht ↦ ?_
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h4 := pow_le_pow_left₀ (dI_nonneg S z.re) (dI_le (half_mem ht) z.re) 2
    rw [sq_abs] at h4
    push_cast
    nlinarith
  have h4 : ∫⁻ t in freq S, (ENNReal.ofReal (Real.exp (t ^ 2 / 4)) * ‖b t‖ₑ) ^ 2 =
      gaussSq S b := by
    refine lintegral_congr fun t ↦ ?_
    rw [mul_pow, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul, mul_comm]
    congr 3; push_cast; ring
  calc ‖transform S b z‖ₑ ^ 2 ≤ (ENNReal.ofReal (Real.exp ((z.im ^ 2 - z.re ^ 2) / 2)) *
        ∫⁻ t in freq S, ENNReal.ofReal (Real.exp (t * z.re - t ^ 2 / 4)) *
          (ENNReal.ofReal (Real.exp (t ^ 2 / 4)) * ‖b t‖ₑ)) ^ 2 := by
        rw [transform, eNorm_mul]
        gcongr
    _ ≤ ENNReal.ofReal (Real.exp ((z.im ^ 2 - z.re ^ 2) / 2)) ^ 2 *
        (ENNReal.ofReal (Real.exp (2 * z.re ^ 2 - 2 * dI S z.re ^ 2)) * volume (freq S) *
          gaussSq S b) := by
        rw [mul_pow]
        gcongr
        refine (lintegral_mul_sq_le _ (by fun_prop) (by fun_prop)).trans ?_
        rw [h4]
        gcongr
    _ = _ := by
        have h5 : Real.exp (PsiLim S z) = Real.exp ((z.im ^ 2 - z.re ^ 2) / 2) ^ 2 *
            Real.exp (2 * z.re ^ 2 - 2 * dI S z.re ^ 2) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add, PsiLim, hn]
          congr 1; push_cast; ring
        rw [h5, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Real.exp_pos _).le]
        ring

theorem exists_transform_bound (S : Set ℝ) (hb : Measurable b) (hv : volume (freq S) ≠ ⊤)
    (h : gaussSq S b < ⊤) :
    ∃ C : ℝ, ∀ z, ‖transform S b z‖ ^ 2 ≤ C * Real.exp (PsiLim S z) := by
  have hM := ENNReal.mul_lt_top hv.lt_top h
  refine ⟨(volume (freq S) * gaussSq S b).toReal, fun z ↦ ?_⟩
  have h1 := ENNReal.toReal_mono (ENNReal.mul_lt_top hM ENNReal.ofReal_lt_top).ne
    (enorm_transform_sq_le_exp S hb z)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1
  simpa using h1

/-! ### Paley-Wiener for finite norm -/

theorem transform_const_mul (S : Set ℝ) (c : ℂ) (b : ℝ → ℂ) (z : ℂ) :
    transform S (fun t ↦ c * b t) z = c * transform S b z := by
  rw [transform, transform, mul_left_comm, ← integral_const_mul c]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  ring

theorem bnormSq_const_mul (S : Set ℝ) (lam : ℝ≥0∞) (c : ℂ) (b : ℝ → ℂ) :
    bnormSq S lam (fun t ↦ c * b t) = ‖c‖ₑ ^ 2 * bnormSq S lam b := by
  have h : ∫⁻ t in freq S, ‖c * b t‖ₑ ^ 2 * eJ S lam t =
      ‖c‖ₑ ^ 2 * ∫⁻ t in freq S, ‖b t‖ₑ ^ 2 * eJ S lam t := by
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr fun t ↦ ?_
    rw [eNorm_mul, mul_pow, mul_assoc]
  rw [bnormSq, bnormSq, h, mul_left_comm]

/-- `exists_transform_eq` without the normalization. -/
theorem exists_transform_eq_of_lt_top (hS : IsStripInterval S) (lam : ℝ≥0∞) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {C : ℝ} (hg : ∀ z, ‖f z‖ ^ 2 ≤ C * Real.exp (PsiLim S z))
    (hL : ∫⁻ z, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam z) ∂area < ⊤) :
    ∃ b : ℝ → ℂ, Measurable b ∧ bnormSq S lam b < ⊤ ∧ ∀ z, f z = transform S b z := by
  set W := ∫⁻ z, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam z) ∂area with hW
  have hw0 : 0 ≤ W.toReal := ENNReal.toReal_nonneg
  set c : ℝ := (W.toReal + 1)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hcW : c * W.toReal ≤ 1 := by
    rw [hc, inv_mul_le_iff₀ (by positivity)]; linarith
  have hcc : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc0.ne'
  obtain ⟨b, hb, hb1, hfb⟩ := exists_transform_eq hS lam (f := fun z ↦ (c : ℂ) * f z)
    (C := Real.sqrt C) (A := 0) (hf.const_mul _) (fun z ↦ by
      rw [Real.rpow_zero, mul_one, norm_mul, norm_real, Real.norm_of_nonneg hc0.le]
      have h1 : ‖f z‖ ≤ Real.sqrt C * Real.exp (PsiLim S z / 2) := by
        have h2 : Real.exp (PsiLim S z / 2) = Real.sqrt (Real.exp (PsiLim S z)) :=
          Real.exp_half _
        rw [h2, ← Real.sqrt_mul' _ (Real.exp_pos _).le]
        exact Real.le_sqrt_of_sq_le (hg z)
      have h3 : c * ‖f z‖ ≤ ‖f z‖ := mul_le_of_le_one_left (norm_nonneg _) hc1
      calc _ ≤ Real.sqrt C * Real.exp (PsiLim S z / 2) * Real.exp (-PsiLim S z / 2) :=
            mul_le_mul_of_nonneg_right (h3.trans h1) (Real.exp_pos _).le
        _ = _ := by
          rw [mul_assoc, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, mul_one]) (by
      have h1 : ∫⁻ z, ‖(c : ℂ) * f z‖ₑ ^ 2 * ENNReal.ofReal (mLim S lam z) ∂area =
          ENNReal.ofReal (c ^ 2) * W := by
        rw [hW, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun z ↦ ?_
        rw [eNorm_mul, mul_pow, mul_assoc, ← ofReal_norm (c : ℂ), norm_real,
          Real.norm_of_nonneg hc0.le, ENNReal.ofReal_pow hc0.le]
      rw [h1, ← ENNReal.ofReal_toReal hL.ne, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_one.2 ?_
      nlinarith)
  refine ⟨fun t ↦ (c : ℂ)⁻¹ * b t, hb.const_mul _, ?_, fun z ↦ ?_⟩
  · rw [bnormSq_const_mul]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (by simp [hcc])) (hb1.trans_lt ENNReal.one_lt_top)
  · rw [transform_const_mul, ← congrFun hfb z, inv_mul_cancel_left₀ hcc]

/-! ### Ameur's spaces -/

theorem space_iff (hT : 0 < T) (lam : ℝ≥0∞) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    (∃ b : ℝ → ℂ, Measurable b ∧ bnormSq (Icc (-T) T) lam b < ⊤ ∧
        ∀ z, f (I * z) = transform (Icc (-T) T) b z) ↔
      ∫⁻ z, ‖f (I * z)‖ₑ ^ 2 * ENNReal.ofReal (mLim (Icc (-T) T) lam z) ∂area < ⊤ ∧
        AmeurBound T f := by
  have hS := isStripInterval_Icc (show -T < T by linarith)
  rw [ameurBound_iff hT.le]
  constructor
  · rintro ⟨b, hb, h, hfb⟩
    have hg := gaussSq_lt_top hS h
    simp only [hfb]
    rw [lintegral_transform hS.measurableSet lam hb hg]
    exact ⟨h, exists_transform_bound _ hb (by simp [freq_Icc]) hg⟩
  · rintro ⟨hL, C, hC⟩
    exact exists_transform_eq_of_lt_top hS lam (f := fun z ↦ f (I * z))
      (hf.comp (differentiable_id.const_mul I)) hC hL

theorem ameur_spaces (hT : 0 < T) (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    ((∃ b : ℝ → ℂ, Measurable b ∧ bnormSq (Icc (-T) T) 1 b < ⊤ ∧
        ∀ z, f (I * z) = transform (Icc (-T) T) b z) ↔
      ∫⁻ ζ, ‖f ζ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-‖ζ‖ ^ 2)) ∂area < ⊤ ∧ AmeurBound T f) ∧
    ((∃ b : ℝ → ℂ, Measurable b ∧ bnormSq (Icc (-T) T) ⊤ b < ⊤ ∧
        ∀ z, f (I * z) = transform (Icc (-T) T) b z) ↔
      ∫⁻ ζ in hstrip T, ‖f ζ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-‖ζ‖ ^ 2)) ∂area < ⊤ ∧
        AmeurBound T f) ∧
    ∀ b : ℝ → ℂ, Measurable b → (∀ z, f (I * z) = transform (Icc (-T) T) b z) →
      (bnormSq (Icc (-T) T) 1 b < ⊤ → bnormSq (Icc (-T) T) 1 b =
        ∫⁻ ζ, ‖f ζ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-‖ζ‖ ^ 2)) ∂area) ∧
      (bnormSq (Icc (-T) T) ⊤ b < ⊤ → bnormSq (Icc (-T) T) ⊤ b =
        ∫⁻ ζ in hstrip T, ‖f ζ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-‖ζ‖ ^ 2)) ∂area) := by
  have hS := isStripInterval_Icc (show -T < T by linarith)
  rw [lintegral_weight_one T, lintegral_weight_top T]
  refine ⟨space_iff hT 1 hf, space_iff hT ⊤ hf, fun b hb hfb ↦ ?_⟩
  simp only [hfb]
  exact ⟨fun h ↦ (lintegral_transform hS.measurableSet 1 hb (gaussSq_lt_top hS h)).symm,
    fun h ↦ (lintegral_transform hS.measurableSet ⊤ hb (gaussSq_lt_top hS h)).symm⟩

end AKMW.Fourier

end
