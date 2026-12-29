module

public import AKMW.Lib.Fourier.Kernel
public import AKMW.Defs.FT
public import AKMW.Defs.FTh
public import AKMW.Defs.Kfree
public import AKMW.Defs.Khard
public import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy

/-!
# The kernels of the strip `|x| ≤ T` (145-186, 267-282, 552-559)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Fourier

variable {T : ℝ}

/-! ### `F_T` and `F_T^h` -/

/-- `F_T` on the real line, as a real number. -/
@[expose] noncomputable def rFT (T t : ℝ) : ℝ := ∫ s : ℝ in (-(2 * T))..(2 * T), rgam (t - s)

theorem FT_ofReal (T t : ℝ) : FT T t = (rFT T t : ℂ) := by
  rw [FT, rFT, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← gam_ofReal, ofReal_sub]

theorem rFT_pos (hT : 0 < T) (t : ℝ) : 0 < rFT T t :=
  intervalIntegral.intervalIntegral_pos_of_pos
    ((by fun_prop : Continuous fun s ↦ rgam (t - s)).intervalIntegrable _ _)
    (fun s ↦ rgam_pos _) (by linarith)

theorem rFT_eq_setIntegral (hT : 0 < T) (t : ℝ) :
    rFT T t = ∫ s in Icc (-(2 * T)) (2 * T), rgam (t - s) := by
  rw [rFT, intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]

theorem rFT_lt_one (hT : 0 < T) (t : ℝ) : rFT T t < 1 := by
  have hi : Integrable fun s ↦ rgam (t - s) := integrable_rgam.comp_sub_left t
  have h1 : ∫ s, rgam (t - s) = 1 := by
    rw [integral_sub_left_eq_self rgam volume t, integral_rgam]
  have h2 := integral_add_compl (measurableSet_Icc (a := -(2 * T)) (b := 2 * T)) hi
  have h3 : 0 < ∫ s in (Icc (-(2 * T)) (2 * T))ᶜ, rgam (t - s) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun s ↦ (rgam_pos _).le)
      hi.integrableOn]
    have : Function.support (fun s ↦ rgam (t - s)) = univ :=
      Function.support_eq_univ fun s ↦ (rgam_pos _).ne'
    rw [this, univ_inter]
    refine lt_of_lt_of_le ?_ (measure_mono (?_ : Ioi (2 * T) ⊆ _))
    · simp
    · intro s hs hs'
      exact absurd hs'.2 (not_le.2 hs)
  rw [rFT_eq_setIntegral hT]
  linarith

theorem continuous_rFT (T : ℝ) : Continuous (rFT T) := by
  unfold rFT
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _

/-- Entire dependence on `u` of integrals of `γ(u - t)` against a continuous function. -/
theorem differentiable_integral_gam_mul {h : ℝ → ℂ} (hh : Continuous h) (a b : ℝ) :
    Differentiable ℂ fun u ↦ ∫ t : ℝ in a..b, gam (u - t) * h t := by
  have key (a b : ℝ) : Differentiable ℂ fun u ↦ ∫ t in Ioc a b, gam (u - t) * h t := by
    intro u₀
    have hc : Continuous fun p : ℂ × ℝ ↦ ‖gam (p.1 - p.2) * h p.2‖ := by fun_prop
    obtain ⟨B, hB⟩ := ((isCompact_closedBall u₀ 1).prod (isCompact_Icc (a := a) (b := b))).bddAbove_image
      hc.continuousOn
    refine (TauCeti.hasDerivAt_integral_of_dominated_of_differentiableOn
      (F := fun u (t : ℝ) ↦ gam (u - t) * h t) (bound := fun _ ↦ B) isOpen_ball
      (mem_ball_self one_pos) (fun u _ ↦ (by fun_prop : Continuous fun t : ℝ ↦
        gam (u - t) * h t).aestronglyMeasurable) ?_ ?_ (ae_of_all _ fun t ↦ ?_)).differentiableAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht u hu
      exact hB ⟨(u, t), ⟨ball_subset_closedBall hu, Ioc_subset_Icc_self ht⟩, rfl⟩
    · exact integrable_const _
    · exact (by fun_prop : Differentiable ℂ fun u ↦ gam (u - t) * h t).differentiableOn
  simp only [intervalIntegral]
  exact (key a b).sub (key b a)

theorem differentiable_FT (T : ℝ) : Differentiable ℂ (FT T) := by
  have := differentiable_integral_gam_mul (h := fun _ ↦ 1) continuous_const (-(2 * T)) (2 * T)
  simp only [mul_one] at this
  exact this

theorem differentiable_FTh (hT : 0 < T) : Differentiable ℂ (FTh T) := by
  have hc : Continuous fun t : ℝ ↦ ((rFT T t)⁻¹ : ℂ) :=
    (continuous_ofReal.comp (continuous_rFT T)).inv₀ fun t ↦ ofReal_ne_zero.2 (rFT_pos hT t).ne'
  have := differentiable_integral_gam_mul hc (-(2 * T)) (2 * T)
  have h2 : FTh T = fun u ↦ ∫ t : ℝ in (-(2 * T))..(2 * T), gam (u - t) * ((rFT T t)⁻¹ : ℂ) := by
    funext u
    simp only [FTh, FT_ofReal, div_eq_mul_inv]
  rw [h2]
  exact this

/-! ### Identification of the kernels -/

theorem image_two_mul_Icc (a b : ℝ) : (fun u : ℝ ↦ 2 * u) '' Icc a b = Icc (2 * a) (2 * b) :=
  image_mul_left_Icc' (by norm_num) a b

theorem J_top_strip (hT : 0 < T) (t : ℝ) :
    J (Icc (-T) T) ⊤ t = J (Icc (-T) T) 1 t * rFT T t := by
  rw [J_top_eq measurableSet_Icc, image_two_mul_Icc, rFT_eq_setIntegral hT, mul_neg]

theorem setIntegral_freq_strip (hT : 0 < T) (F : ℝ → ℂ) :
    ∫ t in freq (Icc (-T) T), F t = ∫ t in (-(2 * T))..(2 * T), F t := by
  rw [freq_Icc, mul_neg, intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo]

/-- (556-559), `λ = 1`. -/
theorem Kker_strip_one (hT : 0 < T) : Kker (Icc (-T) T) 1 = Kfree T := by
  funext z w
  rw [Kker_one, setIntegral_freq_strip hT, Kfree, FT]

/-- (556-559), `λ = ∞`. -/
theorem Kker_strip_top (hT : 0 < T) : Kker (Icc (-T) T) ⊤ = Khard T := by
  funext z w
  rw [Kker_top, setIntegral_freq_strip hT, Khard]
  have h1 (x : ℝ) : x ∈ Icc (-T) T ↔ |x| ≤ T := by rw [mem_Icc, abs_le]
  simp only [h1]
  split_ifs with h
  · rw [FTh]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [J_top_strip hT, FT_ofReal, div_mul_cancel_left₀ (J_one_pos _ t).ne', ofReal_inv,
      div_eq_mul_inv]
  · rfl

/-- N35. -/
theorem onePoint (T : ℝ) (z : ℂ) :
    Kfree T z z = FT T ((2 * z.re : ℝ) : ℂ) ∧
    Khard T z z = (strip (Icc (-T) T)).indicator (fun z ↦ FTh T ((2 * z.re : ℝ) : ℂ)) z := by
  have h1 : z + conj z = ((2 * z.re : ℝ) : ℂ) := add_conj z
  refine ⟨by rw [Kfree, ginibre_self, one_mul, h1], ?_⟩
  rw [Khard, ginibre_self, one_mul, h1]
  by_cases h : |z.re| ≤ T
  · rw [indicator_of_mem (show z ∈ strip (Icc (-T) T) from abs_le.1 h), ite_eq_left ⟨h, h⟩]
  · rw [indicator_of_notMem (show z ∉ strip (Icc (-T) T) from fun h' ↦ h (abs_le.2 h')),
      ite_eq_right fun h' ↦ h h'.1]

/-! ### Translation in the imaginary direction (267-271) -/

theorem ginibre_translate (z w : ℂ) (h : ℝ) : ginibre (z + I * h) (w + I * h) =
    exp (-(I * h * z.re)) * exp (I * h * w.re) * ginibre z w := by
  have hn (z : ℂ) : ‖z + I * h‖ ^ 2 = ‖z‖ ^ 2 + 2 * h * z.im + h ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp; ring
  rw [ginibre, ginibre, hn, hn, ← exp_add, ← exp_add]
  congr 1
  have hz : z = z.re + z.im * I := (re_add_im z).symm
  have hw : conj w = w.re - w.im * I := by
    apply Complex.ext <;> simp
  simp only [map_add, map_mul, conj_I, conj_ofReal]
  rw [hw]
  push_cast
  generalize z.re = x at *
  generalize z.im = y at *
  rw [hz]
  linear_combination (-(h : ℂ) * w.im - h ^ 2 - h * y) * I_sq

theorem kernel_translate {K : ℂ → ℂ → ℂ} (hK : K = Kfree T ∨ K = Khard T) (h : ℝ) (z w : ℂ) :
    K (z + I * h) (w + I * h) = exp (-(I * h * z.re)) * exp (I * h * w.re) * K z w := by
  have h1 : z + I * h + conj (w + I * h) = z + conj w := by
    simp only [map_add, map_mul, conj_I, conj_ofReal]; ring
  have h2 (z : ℂ) : (z + I * h).re = z.re := by simp
  rcases hK with rfl | rfl
  · rw [Kfree, Kfree, h1, ginibre_translate]; ring
  · rw [Khard, Khard, h1, h2, h2, ginibre_translate]
    split_ifs <;> ring

theorem det_translate {K : ℂ → ℂ → ℂ} (hK : K = Kfree T ∨ K = Khard T) (h : ℝ) {k : ℕ}
    (z : Fin k → ℂ) : (Matrix.of fun i j ↦ K (z i + I * h) (z j + I * h)).det =
      (Matrix.of fun i j ↦ K (z i) (z j)).det := by
  have h1 : (Matrix.of fun i j ↦ K (z i + I * h) (z j + I * h)) =
      Matrix.diagonal (fun i ↦ exp (-(I * h * (z i).re))) * (Matrix.of fun i j ↦ K (z i) (z j)) *
        Matrix.diagonal (fun i ↦ exp (I * h * (z i).re)) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.of_apply, kernel_translate hK]
    ring
  rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_right_comm,
    ← Finset.prod_mul_distrib]
  simp [← exp_add]

end AKMW.Fourier

end
