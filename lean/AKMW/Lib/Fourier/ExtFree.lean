module

public import AKMW.Lib.Fourier.StripKernel
public import AKMW.Defs.ExtAmeurF
public import AKMW.Defs.ExtAmeurFh
public import AKMW.Defs.ExtAmeurHsh
public import AKMW.Defs.ExtHstrip
public import AKMW.Defs.ExtBnK
public import AKMW.Defs.ExtAcvK
public import AKMW.Defs.ExtFksG

/-!
# Comparison with the strip kernels in the literature: explicit integrals (296-302, 319, 327-329)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Fourier

open AKMW.External

variable {T : ℝ}

/-! ### Rotation by `π/2` -/

theorem ginibre_rotate (z w : ℂ) : ginibre (I * z) (I * w) = ginibre z w := by
  rw [ginibre, ginibre, norm_mul, norm_mul, norm_I, one_mul, one_mul, map_mul, conj_I]
  congr 3
  linear_combination -(z * conj w) * I_sq

theorem sub_conj_div_I (z w : ℂ) : (I * z - conj (I * w)) / I = z + conj w := by
  rw [map_mul, conj_I]
  field_simp
  ring

theorem I_mul_im (z : ℂ) : (I * z).im = z.re := by simp

theorem ameurF_eq_FT (T : ℝ) : ameurF T = FT T := by
  funext u
  rw [ameurF, FT, ← intervalIntegral.integral_const_mul, neg_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [gam, one_div]
  congr 2; ring

theorem ameurFh_eq_FTh (T : ℝ) : ameurFh T = FTh T := by
  funext u
  rw [ameurFh, FTh, ← intervalIntegral.integral_const_mul, neg_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [gam, one_div, ameurF_eq_FT, mul_div_assoc]
  congr 3; ring

theorem mem_hstrip_rotate (T : ℝ) (z : ℂ) : I * z ∈ hstrip T ↔ |z.re| ≤ T := by
  rw [hstrip, mem_ofPred_eq, I_mul_im, abs_le]

theorem ameur_kernels (T : ℝ) (z w : ℂ) :
    ginibre (I * z) (I * w) * ameurF T ((I * z - conj (I * w)) / I) = Kfree T z w ∧
    ameurHsh T (I * z) (I * w) = Khard T z w := by
  rw [ginibre_rotate, sub_conj_div_I, ameurF_eq_FT]
  refine ⟨rfl, ?_⟩
  rw [ameurHsh, Khard, ginibre_rotate, sub_conj_div_I, ameurFh_eq_FTh]
  simp only [mem_hstrip_rotate]

theorem ameurByun_freeOnePoint (T : ℝ) (z : ℂ) :
    Kfree T z z = ameurF T ((2 * (I * z).im : ℝ) : ℂ) := by
  rw [(onePoint T z).1, ameurF_eq_FT, I_mul_im]

theorem ameurByun_onePoint (z : ℂ) (hz : |z.re| ≠ T) :
    Khard T z z = {ζ : ℂ | |ζ.im| < T}.indicator (fun ζ ↦
      1 / (Real.sqrt (2 * Real.pi) : ℂ) * ∫ t : ℝ in (-2 * T)..(2 * T),
        exp (-(1 / 2) * ((2 * ζ.im - t : ℝ) : ℂ) ^ 2) / ameurF T t) (I * z) := by
  rw [(onePoint T z).2]
  by_cases h : |z.re| < T
  · rw [indicator_of_mem (show z ∈ strip (Icc (-T) T) from abs_le.1 h.le),
      indicator_of_mem (show |(I * z).im| < T by rwa [I_mul_im]), I_mul_im, ← ameurFh_eq_FTh,
      ameurFh]
    push_cast; rfl
  · rw [indicator_of_notMem (show z ∉ strip (Icc (-T) T) from fun h' ↦
      h (lt_of_le_of_ne (abs_le.2 h') hz)),
      indicator_of_notMem (show ¬ |(I * z).im| < T by rwa [I_mul_im])]

theorem byunNoda_kernel (T : ℝ) (z w : ℂ) : bnK T (I * z) (I * w) = Kfree T z w := by
  have h := ginibre_rotate z w
  rw [ginibre] at h
  rw [bnK, h, Kfree, ← ameurF_eq_FT, ameurF, mul_assoc]
  congr 2
  · push_cast; rfl
  · refine intervalIntegral.integral_congr fun t _ ↦ ?_
    congr 1
    rw [map_mul, conj_I]
    linear_combination (1 / 2 : ℂ) * (z + conj w - t) ^ 2 * I_sq

/-! ### Kernels with a phase -/

theorem kfree_exponent (z w : ℂ) :
    I * (z.re * z.im : ℝ) - I * (w.re * w.im : ℝ) +
      (z * conj w - (‖z‖ ^ 2 : ℝ) / 2 - (‖w‖ ^ 2 : ℝ) / 2) - (z + conj w) ^ 2 / 2 =
      ((-z.re ^ 2 - w.re ^ 2 : ℝ) : ℂ) := by
  have hn (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_apply]; ring
  rw [hn, hn]
  have hw : conj w = w.re - w.im * I := by apply Complex.ext <;> simp
  have hz : z = z.re + z.im * I := (re_add_im z).symm
  rw [hw]
  generalize z.re = x at *
  generalize z.im = y at *
  rw [hz]
  push_cast
  linear_combination (-(y : ℂ) ^ 2 / 2 - (w.im : ℂ) ^ 2 / 2) * I_sq

/-- `K_T^f` without its phase. -/
theorem phase_mul_Kfree (T : ℝ) (z w : ℂ) :
    exp (I * (z.re * z.im : ℝ)) * conj (exp (I * (w.re * w.im : ℝ))) * Kfree T z w =
      (Real.exp (-z.re ^ 2 - w.re ^ 2) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
        ∫ t : ℝ in (-(2 * T))..(2 * T), exp (t * (z + conj w) - t ^ 2 / 2)) := by
  rw [Kfree, FT, ← exp_conj, map_mul, conj_I, conj_ofReal, ginibre,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [ofReal_exp, ← kfree_exponent, gam,
    show I * (z.re * z.im : ℝ) - I * (w.re * w.im : ℝ) +
      (z * conj w - (‖z‖ ^ 2 : ℝ) / 2 - (‖w‖ ^ 2 : ℝ) / 2) - (z + conj w) ^ 2 / 2 =
      I * (z.re * z.im : ℝ) + -I * (w.re * w.im : ℝ) +
      (z * conj w - (‖z‖ ^ 2 : ℝ) / 2 - (‖w‖ ^ 2 : ℝ) / 2) + -(z + conj w) ^ 2 / 2 by ring,
    exp_add, exp_add, exp_add,
    show -(z + conj w - (t : ℂ)) ^ 2 / 2 =
      -(z + conj w) ^ 2 / 2 + (t * (z + conj w) - t ^ 2 / 2) by ring, exp_add]
  ring

/-- The substitution `t = -αu`. -/
theorem integral_comp_neg_mul {α : ℝ} (hα : α ≠ 0) (c : ℝ) (F : ℝ → ℂ) :
    ∫ u : ℝ in (-c)..c, F (-(α * u)) = (α : ℂ)⁻¹ * ∫ t : ℝ in (-(α * c))..(α * c), F t := by
  have h := intervalIntegral.integral_comp_mul_left (a := -c) (b := c) F (neg_ne_zero.2 hα)
  simp only [neg_mul, mul_neg, neg_neg] at h
  rw [h, intervalIntegral.integral_symm, inv_neg, neg_smul_neg, real_smul, ofReal_inv]

theorem fks_kernel {α : ℝ} (hα : 0 < α) (ν : ℝ) (z w : ℂ) :
    α * (fksG α ν (α * (z + conj w) / 2) * (Real.exp (-z.re ^ 2 - w.re ^ 2) : ℂ)) =
      exp (I * (z.re * z.im : ℝ)) * conj (exp (I * (w.re * w.im : ℝ))) *
        Kfree (Real.pi * α * ν / 2) z w := by
  have hα' : (α : ℂ) ≠ 0 := ofReal_ne_zero.2 hα.ne'
  have h := integral_comp_neg_mul hα.ne' (Real.pi * ν)
    fun t ↦ (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * exp (t * (z + conj w) - t ^ 2 / 2)
  rw [phase_mul_Kfree, show 2 * (Real.pi * α * ν / 2) = α * (Real.pi * ν) by ring, fksG]
  have h1 : ∫ u : ℝ in (-(Real.pi * ν))..(Real.pi * ν),
      exp (-((α ^ 2 * u ^ 2 / 2 : ℝ) : ℂ) - 2 * u * (α * (z + conj w) / 2)) /
        (Real.sqrt (2 * Real.pi) : ℂ) =
      ∫ u : ℝ in (-(Real.pi * ν))..(Real.pi * ν), (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
        exp ((-(α * u) : ℝ) * (z + conj w) - (-(α * u) : ℝ) ^ 2 / 2) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [div_eq_inv_mul]
    congr 2
    push_cast; ring
  rw [h1, h, intervalIntegral.integral_const_mul]
  field_simp

theorem acv_kernel {α : ℝ} (hα : 0 < α) (z w : ℂ) :
    (Real.pi * α ^ 2 : ℝ) * acvK α (I * α * z) (I * α * w) =
      exp (I * (z.re * z.im : ℝ)) * conj (exp (I * (w.re * w.im : ℝ))) *
        Kfree (Real.pi * α / 2) z w := by
  have hα' : (α : ℂ) ≠ 0 := ofReal_ne_zero.2 hα.ne'
  have h := integral_comp_neg_mul hα.ne' Real.pi
    fun t ↦ exp (t * (z + conj w) - t ^ 2 / 2)
  rw [phase_mul_Kfree, show 2 * (Real.pi * α / 2) = α * Real.pi by ring, acvK]
  have h1 : ∫ u : ℝ in (-Real.pi)..Real.pi, exp (-((α ^ 2 * u ^ 2 / 2 : ℝ) : ℂ) +
      I * u * (I * α * z - conj (I * α * w))) = ∫ u : ℝ in (-Real.pi)..Real.pi,
        exp ((-(α * u) : ℝ) * (z + conj w) - (-(α * u) : ℝ) ^ 2 / 2) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    congr 1
    rw [map_mul, map_mul, conj_I, conj_ofReal]
    push_cast
    linear_combination (u * α * (z + conj w) : ℂ) * I_sq
  have him (z : ℂ) : (I * α * z).im = α * z.re := by
    rw [mul_assoc, I_mul_im, re_ofReal_mul]
  have h2 : -((I * α * z).im ^ 2 + (I * α * w).im ^ 2) / α ^ 2 = -z.re ^ 2 - w.re ^ 2 := by
    rw [him, him]
    field_simp
    ring
  rw [h1, h, h2]
  generalize (∫ t : ℝ in (-(α * Real.pi))..(α * Real.pi), exp (t * (z + conj w) - t ^ 2 / 2)) = X
  generalize Real.exp (-z.re ^ 2 - w.re ^ 2) = E
  have h3 : Real.pi * α ^ 2 * (Real.sqrt 2 / (Real.sqrt Real.pi * α) * E) * (1 / (2 * Real.pi)) *
      α⁻¹ = E * (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [Real.sqrt_mul two_pos.le]
    have h4 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    have h5 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
    have h6 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
    field_simp
    linear_combination E * h4
  have h4 := congrArg (fun x : ℝ ↦ (x : ℂ) * X) h3
  push_cast at h4 ⊢
  linear_combination h4

end AKMW.Fourier

end
