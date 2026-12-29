module

public import AKMW.Lib.Fourier.StripKernel
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The diagonal of the kernels and the total mass (272-282, 806-807)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Fourier

variable {S : Set ℝ} {lam : ℝ≥0∞}

/-- The integrand of the diagonal `K_λ(x, x)`, `x` real. -/
@[expose] noncomputable def diagK (S : Set ℝ) (lam : ℝ≥0∞) (x t : ℝ) : ℝ :=
  (2 * J S lam t)⁻¹ * (Real.exp (2 * t * x - x ^ 2) * mLim S lam x)

theorem Kker_self (S : Set ℝ) (lam : ℝ≥0∞) (x : ℝ) :
    Kker S lam x x = ((∫ t in freq S, diagK S lam x t : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal, Kker, Real.sqrt_mul_self (mLim_nonneg _ _ _), Lker, ← mul_assoc,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  have h : exp (2 * t * x - x ^ 2 : ℂ) = exp (-((x : ℂ) ^ 2 + x ^ 2) / 2) * exp (t * (x + x)) := by
    rw [← exp_add]; congr 1; ring
  simp only [conj_ofReal, diagK]
  push_cast
  rw [h, mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

theorem Kker_self_re (S : Set ℝ) (lam : ℝ≥0∞) (x : ℝ) :
    (Kker S lam x x).re = ∫ t in freq S, diagK S lam x t := by
  rw [Kker_self, ofReal_re]

theorem measurable_mLim_ofReal (hS : MeasurableSet S) (lam : ℝ≥0∞) :
    Measurable fun x : ℝ ↦ mLim S lam (x : ℂ) :=
  (measurable_mLim hS lam).comp measurable_ofReal

theorem integrable_eJ_integrand (hS : MeasurableSet S) {t : ℝ} (ht : eJ S lam t ≠ ⊤) :
    Integrable fun x : ℝ ↦ Real.exp (2 * t * x - x ^ 2) * mLim S lam x := by
  have hm := measurable_mLim_ofReal hS lam
  refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦
    mul_nonneg (Real.exp_pos _).le (mLim_nonneg _ _ _)), ← eJ_eq hS]
  exact ht.lt_top

theorem integral_eJ_integrand (hS : MeasurableSet S) (lam : ℝ≥0∞) (t : ℝ) :
    ∫ x : ℝ, Real.exp (2 * t * x - x ^ 2) * mLim S lam x = J S lam t := by
  have hm := measurable_mLim_ofReal hS lam
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦
    mul_nonneg (Real.exp_pos _).le (mLim_nonneg _ _ _))
    (by fun_prop : Measurable _).aestronglyMeasurable, ← eJ_eq hS, J]

theorem integral_diagK (hS : IsStripInterval S) (lam : ℝ≥0∞) {t : ℝ} (ht : t ∈ freq S) :
    ∫ x : ℝ, diagK S lam x t = 1 / 2 := by
  have := (J_pos hS lam ht).ne'
  simp only [diagK]
  rw [integral_const_mul, integral_eJ_integrand hS.measurableSet]
  field_simp

theorem diagK_nonneg (S : Set ℝ) (lam : ℝ≥0∞) (x t : ℝ) : 0 ≤ diagK S lam x t :=
  mul_nonneg (inv_nonneg.2 (mul_nonneg two_pos.le ENNReal.toReal_nonneg))
    (mul_nonneg (Real.exp_pos _).le (mLim_nonneg _ _ _))

/-- Total mass (806-807), for every strip interval with bounded frequency set. -/
theorem integral_Kker_self (hS : IsStripInterval S) (lam : ℝ≥0∞) (hv : volume (freq S) ≠ ⊤) :
    Integrable (fun x : ℝ ↦ (Kker S lam x x).re) ∧
    ∫ x : ℝ, (Kker S lam x x).re = volume.real (freq S) / 2 := by
  have hE := (isOpen_freq S).measurableSet
  have : IsFiniteMeasure (volume.restrict (freq S)) := ⟨by simpa using hv.lt_top⟩
  have hm := measurable_mLim_ofReal hS.measurableSet lam
  have hJ := measurable_J hS.measurableSet lam
  have hmeas : Measurable (Function.uncurry (diagK S lam)) := by
    unfold diagK Function.uncurry
    exact ((hJ.comp measurable_snd).const_mul 2).inv.mul
      ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ Real.exp (2 * p.2 * p.1 - p.1 ^ 2)).mul
        (hm.comp measurable_fst))
  have hi : Integrable (Function.uncurry (diagK S lam))
      (volume.prod (volume.restrict (freq S))) := by
    refine (integrable_prod_iff' hmeas.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem hE] with t ht
      simp only [Function.uncurry, diagK]
      exact (integrable_eJ_integrand hS.measurableSet
        (eJ_lt_top hS.measurableSet lam ht).ne).const_mul _
    · refine (integrable_const (1 / 2 : ℝ)).congr ?_
      filter_upwards [ae_restrict_mem hE] with t ht
      simp only [Function.uncurry, Real.norm_of_nonneg (diagK_nonneg _ _ _ _)]
      exact (integral_diagK hS lam ht).symm
  simp only [Kker_self_re]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi, setIntegral_congr_fun hE fun t ht ↦ integral_diagK hS lam ht,
    setIntegral_const, smul_eq_mul]
  ring

theorem total_mass {x₀ x₁ : ℝ} (h : x₀ < x₁) (lam : ℝ≥0∞) :
    Integrable (fun x : ℝ ↦ (Kker (Icc x₀ x₁) lam x x).re) ∧
    ∫ x : ℝ, (Kker (Icc x₀ x₁) lam x x).re = x₁ - x₀ := by
  have h1 := integral_Kker_self (isStripInterval_Icc h) lam (by simp [freq_Icc])
  refine ⟨h1.1, h1.2.trans ?_⟩
  rw [freq_Icc, Real.volume_real_Ioo_of_le (by linarith)]
  ring

/-! ### `kernel_mass` -/

variable {T : ℝ}

theorem gam_two_mul_sub (x t : ℝ) : gam (2 * x - t) = (rgam (t - 2 * x) : ℂ) := by
  rw [← rgam_neg, ← gam_ofReal]
  push_cast
  congr 1; ring

theorem integral_gam_two_mul (hT : 0 < T) (t : ℝ) : ∫ x : ℝ, gam (2 * x - t) = 1 / 2 ∧
    ∫ x in Icc (-T) T, gam (2 * x - t) = FT T t / 2 := by
  simp only [gam_two_mul_sub]
  constructor
  · rw [integral_complex_ofReal, integral_rgam_comp]
    norm_num
  · rw [integral_complex_ofReal, setIntegral_comp_two_mul measurableSet_Icc fun u ↦ rgam (t - u),
      image_two_mul_Icc, FT_ofReal, rFT_eq_setIntegral hT, mul_neg]
    push_cast; rfl

theorem gam_sub_ofReal (x t : ℝ) : gam (x - t) = (rgam (x - t) : ℂ) := by
  rw [← gam_ofReal, ofReal_sub]

theorem FTh_ofReal (T u : ℝ) :
    FTh T u = ((∫ t in (-(2 * T))..(2 * T), rgam (u - t) / rFT T t : ℝ) : ℂ) := by
  rw [FTh, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [FT_ofReal, gam_sub_ofReal, ofReal_div]

theorem rFT_lt_FTh (hT : 0 < T) (u : ℝ) :
    rFT T u < ∫ t in (-(2 * T))..(2 * T), rgam (u - t) / rFT T t := by
  have hc1 : Continuous fun t ↦ rgam (u - t) := by fun_prop
  have hc2 : Continuous fun t ↦ rgam (u - t) / rFT T t :=
    hc1.div (continuous_rFT T) fun t ↦ (rFT_pos hT t).ne'
  rw [← sub_pos, rFT, ← intervalIntegral.integral_sub (hc2.intervalIntegrable _ _)
    (hc1.intervalIntegrable _ _)]
  refine intervalIntegral.intervalIntegral_pos_of_pos
    ((hc2.sub hc1).intervalIntegrable _ _) (fun t ↦ ?_) (by linarith)
  exact sub_pos.2 ((lt_div_iff₀ (rFT_pos hT t)).2
    (mul_lt_of_lt_one_right (rgam_pos _) (rFT_lt_one hT t)))

theorem Kfree_lt_Khard (hT : 0 < T) {x : ℝ} (hx : |x| ≤ T) :
    (Kfree T x x).re < (Khard T x x).re := by
  have h := onePoint T (x : ℂ)
  rw [h.1, h.2, indicator_of_mem (show (x : ℂ) ∈ strip (Icc (-T) T) from abs_le.1 hx), ofReal_re,
    FTh_ofReal, FT_ofReal, ofReal_re, ofReal_re]
  exact rFT_lt_FTh hT _

theorem kernel_mass (hT : 0 < T) :
    Integrable (fun x : ℝ ↦ (Kfree T x x).re) ∧ ∫ x : ℝ, (Kfree T x x).re = 2 * T ∧
    IntegrableOn (fun x : ℝ ↦ (Khard T x x).re) (Icc (-T) T) ∧
    ∫ x in Icc (-T) T, (Khard T x x).re = 2 * T := by
  have h1 := total_mass (show -T < T by linarith) 1
  have h2 := total_mass (show -T < T by linarith) ⊤
  rw [Kker_strip_one hT] at h1
  rw [Kker_strip_top hT] at h2
  refine ⟨h1.1, h1.2.trans (by ring), h2.1.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, h2.2]
  · ring
  · intro x hx
    have : ¬ (|(x : ℂ).re| ≤ T ∧ |(x : ℂ).re| ≤ T) := fun h ↦ hx (abs_le.1 (by simpa using h.1))
    rw [Khard, ite_eq_right this, zero_re]

end AKMW.Fourier

end
