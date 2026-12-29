module

public import AKMW.Lib.Fourier.StripKernel
public import AKMW.Defs.ExtBsK
public import AKMW.Defs.ExtBsKhard
public import AKMW.Defs.ExtBsR

/-!
# The kernels of Byun–Seo (329-330, 561-567)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Fourier

open AKMW.External

variable {T : ℝ} {lam : ℝ≥0∞}

/-- The distance to a compact interval. -/
theorem dI_Icc {a b : ℝ} (h : a ≤ b) (x : ℝ) :
    dI (Icc a b) x ^ 2 = min (x - a) 0 ^ 2 + max (x - b) 0 ^ 2 := by
  rcases le_total x a with ha | ha
  · have h1 : dI (Icc a b) x = a - x := by
      refine le_antisymm ((dI_le (left_mem_Icc.2 h) x).trans ?_) ?_
      · rw [abs_of_nonpos (by linarith)]; linarith
      · refine (le_infDist (nonempty_Icc.2 h)).2 fun y hy ↦ ?_
        rw [Real.dist_eq, abs_sub_comm]
        exact le_trans (by linarith [hy.1]) (le_abs_self _)
    rw [h1, min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  rcases le_total b x with hb | hb
  · have h1 : dI (Icc a b) x = x - b := by
      refine le_antisymm ((dI_le (right_mem_Icc.2 h) x).trans ?_) ?_
      · rw [abs_of_nonneg (by linarith)]
      · refine (le_infDist (nonempty_Icc.2 h)).2 fun y hy ↦ ?_
        rw [Real.dist_eq]
        exact le_trans (by linarith [hy.2]) (le_abs_self _)
    rw [h1, min_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [dI_of_mem (show x ∈ Icc a b from ⟨ha, hb⟩), min_eq_right (by linarith), max_eq_right (by linarith)]
    ring

theorem bsI_two_mul (hT : 0 < T) (c x : ℝ) :
    bsI (4 * T) c c (2 * x) = 2 * (1 - c) * dI (Icc (-T) T) x ^ 2 := by
  rw [dI_Icc (by linarith), bsI]
  have h1 : min (2 * x + 4 * T / 2) 0 = 2 * min (x - -T) 0 := by
    rw [mul_min_of_nonneg _ _ two_pos.le]; congr 1 <;> ring
  have h2 : max (2 * x - 4 * T / 2) 0 = 2 * max (x - T) 0 := by
    rw [mul_max_of_nonneg _ _ two_pos.le]; congr 1 <;> ring
  rw [h1, h2]; ring

theorem bsPhi_eq (hT : 0 < T) (htop : lam ≠ ⊤) (t : ℝ) :
    bsPhi (4 * T) lam.toReal lam.toReal t =
      2 * Real.exp (-t ^ 2 / 2) * J (Icc (-T) T) lam t := by
  have h := Measure.integral_comp_mul_left (fun u : ℝ ↦
    Real.exp (-(1 / 2) * (u - t) ^ 2 + bsI (4 * T) lam.toReal lam.toReal u)) 2
  rw [bsPhi, J_of_ne_top _ htop, mul_assoc, ← integral_const_mul]
  have h2 : ∫ x : ℝ, Real.exp (-(1 / 2) * (2 * x - t) ^ 2 +
      bsI (4 * T) lam.toReal lam.toReal (2 * x)) =
      ∫ x : ℝ, Real.exp (-t ^ 2 / 2) * Real.exp (2 * t * x - 2 * x ^ 2 +
        2 * (1 - lam.toReal) * dI (Icc (-T) T) x ^ 2) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only
    rw [bsI_two_mul hT, ← Real.exp_add]
    congr 1; ring
  rw [← h2, h, abs_of_pos (by norm_num), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ two_ne_zero,
    one_mul]

theorem Kker_eq_bsK (hT : 0 < T) (htop : lam ≠ ⊤) (z w : ℂ) :
    Kker (Icc (-T) T) lam z w = bsK (4 * T) lam.toReal lam.toReal z w := by
  have h1 : bsI (4 * T) lam.toReal lam.toReal (2 * z.re) / 2 +
      bsI (4 * T) lam.toReal lam.toReal (2 * w.re) / 2 =
      (1 - lam.toReal) * (dI (Icc (-T) T) z.re ^ 2 + dI (Icc (-T) T) w.re ^ 2) := by
    rw [bsI_two_mul hT, bsI_two_mul hT]; ring
  have h2 : bsF (4 * T) lam.toReal lam.toReal (z + conj w) =
      ∫ t in freq (Icc (-T) T), gam (z + conj w - t) *
        ((J (Icc (-T) T) 1 t / J (Icc (-T) T) lam t : ℝ) : ℂ) := by
    rw [setIntegral_freq_strip hT, bsF, show 4 * T / 2 = 2 * T by ring]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [bsPhi_eq hT htop, J_one, ← sqrt_two_pi_half, gam]
    have h3 : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
    have h4 : Real.exp (-t ^ 2 / 2) = (Real.exp (t ^ 2 / 2))⁻¹ := by
      rw [← Real.exp_neg, neg_div]
    have h5 : (Real.exp (t ^ 2 / 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
    rw [h4, show -(1 / 2 : ℂ) * (z + conj w - t) ^ 2 = -(z + conj w - t) ^ 2 / 2 by ring]
    generalize Real.exp (t ^ 2 / 2) = E at *
    generalize exp (-(z + conj w - t) ^ 2 / 2) = G
    push_cast
    by_cases hJ : (J (Icc (-T) T) lam t : ℂ) = 0
    · simp [hJ]
    · field_simp
  rw [Kker_of_ne_top _ htop, bsK, h1, h2]
  ring

theorem hard_interval (T : ℝ) : 4 * T / 4 * (2 * 0 - 1) = -T ∧ 4 * T / 4 * (2 * 1 - 1) = T ∧
    4 * T / 2 * (2 * 0 - 1) = -(2 * T) ∧ 4 * T / 2 * (2 * 1 - 1) = 2 * T ∧
    4 * T / 2 = 2 * T := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem integral_exp_eq_rFT (T t : ℝ) :
    ∫ s : ℝ in (-(2 * T))..(2 * T), Real.exp (-(1 / 2) * (s - t) ^ 2) =
      Real.sqrt (2 * Real.pi) * rFT T t := by
  have h3 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [rFT, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [rgam, mul_inv_cancel_left₀ h3]
  congr 1; ring

theorem Khard_eq_bsKhard (T : ℝ) (z w : ℂ) : Khard T z w = bsKhard (4 * T) 0 1 z w := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hard_interval T
  rw [Khard, bsKhard, h1, h2, h3, h4, h5]
  simp only [mem_Icc, abs_le, FTh]
  split_ifs with h
  · congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [integral_exp_eq_rFT, FT_ofReal, gam, ofReal_mul,
      show -(1 / 2 : ℂ) * (z + conj w - t) ^ 2 = -(z + conj w - t) ^ 2 / 2 by ring]
    rw [div_mul_eq_div_div, inv_mul_eq_div]
  · rfl

theorem Khard_self_eq_bsR (T : ℝ) (z : ℂ) : Khard T z z = (bsR (4 * T) 0 1 z : ℂ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hard_interval T
  rw [Khard_eq_bsKhard, bsKhard, bsR, h1, h2, h3, h4, h5, ginibre_self, one_mul]
  by_cases h : z.re ∈ Icc (-T) T
  · rw [indicator_of_mem h, ite_eq_left ⟨h, h⟩, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [add_conj]
    push_cast
    rfl
  · rw [indicator_of_notMem h, ite_eq_right fun h' ↦ h h'.1, ofReal_zero]

theorem byunSeo (hT : 0 < T) (htop : lam ≠ ⊤) :
    (∀ t : ℝ, bsPhi (4 * T) lam.toReal lam.toReal t =
      2 * Real.exp (-t ^ 2 / 2) * J (Icc (-T) T) lam t) ∧
    (∀ z w : ℂ, Kker (Icc (-T) T) lam z w = bsK (4 * T) lam.toReal lam.toReal z w) ∧
    (∀ z : ℂ, Khard T z z = (bsR (4 * T) 0 1 z : ℂ)) ∧
    ∀ z w : ℂ, Khard T z w = bsKhard (4 * T) 0 1 z w :=
  ⟨bsPhi_eq hT htop, Kker_eq_bsK hT htop, Khard_self_eq_bsR T, Khard_eq_bsKhard T⟩

end AKMW.Fourier

end
