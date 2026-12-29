module

public import AKMW.Lib.Fourier.Hilbert
public import AKMW.Defs.Lker

/-!
# `L_λ` is the reproducing kernel (1278-1286)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Fourier

variable {S : Set ℝ} {lam : ℝ≥0∞} {b : ℝ → ℂ}

/-- `k_w(t) = √(π/2) e^{-w̄²/2 + t w̄} / J_λ(t)` (1283). -/
@[expose] noncomputable def kvec (S : Set ℝ) (lam : ℝ≥0∞) (w : ℂ) (t : ℝ) : ℂ :=
  (Real.sqrt (Real.pi / 2) : ℂ) * exp (-conj w ^ 2 / 2) * exp (t * conj w) / (J S lam t : ℂ)

theorem measurable_kvec (hS : MeasurableSet S) (lam : ℝ≥0∞) (w : ℂ) :
    Measurable (kvec S lam w) := by
  have := measurable_J hS lam
  unfold kvec
  fun_prop

theorem sqrt_two_pi_mul : Real.sqrt (Real.pi / 2) * Real.sqrt (2 * Real.pi) = Real.pi := by
  rw [← Real.sqrt_mul (by positivity), show Real.pi / 2 * (2 * Real.pi) = Real.pi ^ 2 by ring,
    Real.sqrt_sq Real.pi_pos.le]

theorem sqrt_two_pi_eq : Real.sqrt (2 * Real.pi) = 2 * Real.sqrt (Real.pi / 2) := by
  rw [show 2 * Real.pi = 2 ^ 2 * (Real.pi / 2) by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

/-- `L_λ(·, w) = 𝓑 k_w` (1285). -/
theorem Lker_eq_transform (S : Set ℝ) (lam : ℝ≥0∞) (z w : ℂ) :
    Lker S lam z w = transform S (kvec S lam w) z := by
  have h0 : (Real.sqrt (Real.pi / 2) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have h : ∫ t in freq S, exp (t * z) * kvec S lam w t =
      (Real.sqrt (Real.pi / 2) : ℂ) * exp (-conj w ^ 2 / 2) *
        ∫ t in freq S, exp (t * (z + conj w)) / (J S lam t : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [kvec, mul_add, exp_add]
    ring
  rw [Lker, transform, h, sqrt_two_pi_eq, show -(z ^ 2 + conj w ^ 2) / 2 =
    -z ^ 2 / 2 + -conj w ^ 2 / 2 by ring, exp_add]
  generalize (∫ t in freq S, exp (t * (z + conj w)) / (J S lam t : ℂ)) = X
  push_cast
  field_simp

theorem lintegral_exp_mul_sub_lt_top (a : ℝ) :
    ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (2 * t * a - t ^ 2 / 2)) < ⊤ := by
  have : ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (2 * t * a - t ^ 2 / 2)) =
      ENNReal.ofReal (Real.exp (2 * a ^ 2)) * gaussMass := by
    rw [gaussMass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_sub_right_eq_self (fun t ↦ ENNReal.ofReal (Real.exp (2 * a ^ 2)) *
        ENNReal.ofReal (Real.exp (-(1 / 2) * t ^ 2))) (2 * a)]
    refine lintegral_congr fun t ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  rw [this]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top gaussMass_lt_top

theorem inv_J_le {c : ℝ} (hc : 0 < c) {t : ℝ} (h : c * Real.exp (t ^ 2 / 2) ≤ J S lam t) :
    (J S lam t)⁻¹ ≤ c⁻¹ * Real.exp (-(t ^ 2 / 2)) := by
  rw [Real.exp_neg, ← mul_inv]
  exact inv_anti₀ (by positivity) h

theorem bnormSq_kvec_lt_top (hS : IsStripInterval S) (lam : ℝ≥0∞) (w : ℂ) :
    bnormSq S lam (kvec S lam w) < ⊤ := by
  obtain ⟨c, hc, h⟩ := exists_le_J hS
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  set K : ℝ := ‖(Real.sqrt (Real.pi / 2) : ℂ) * exp (-conj w ^ 2 / 2)‖ ^ 2 * c⁻¹ with hK
  have hK0 : 0 ≤ K := by positivity
  refine lt_of_le_of_lt (setLIntegral_mono' (g := fun t : ℝ ↦ ENNReal.ofReal K *
    ENNReal.ofReal (Real.exp (2 * t * w.re - t ^ 2 / 2))) (isOpen_freq S).measurableSet
    fun t ht ↦ ?_) ?_
  · have hJ := J_pos hS lam ht
    rw [← ofReal_J hS lam ht, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [kvec, norm_div, norm_mul, norm_exp, norm_real, Real.norm_of_nonneg hJ.le, div_pow, mul_pow,
      ← Real.exp_natCast_mul]
    have h1 : ((t : ℂ) * conj w).re = t * w.re := by simp
    rw [h1]
    calc _ = ‖(Real.sqrt (Real.pi / 2) : ℂ) * exp (-conj w ^ 2 / 2)‖ ^ 2 *
          Real.exp ((2 : ℕ) * (t * w.re)) * (J S lam t)⁻¹ := by field_simp
      _ ≤ ‖(Real.sqrt (Real.pi / 2) : ℂ) * exp (-conj w ^ 2 / 2)‖ ^ 2 *
          Real.exp ((2 : ℕ) * (t * w.re)) * (c⁻¹ * Real.exp (-(t ^ 2 / 2))) := by
          gcongr
          exact inv_J_le hc (h lam t ht)
      _ = _ := by
          rw [hK, sub_eq_add_neg, Real.exp_add,
            show ((2 : ℕ) * (t * w.re) : ℝ) = 2 * t * w.re by push_cast; ring]
          ring
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((setLIntegral_le_lintegral _ _).trans_lt (lintegral_exp_mul_sub_lt_top _))

/-- `⟨b, k_w⟩ = B b (w)`. -/
theorem integral_mul_conj_kvec (hS : IsStripInterval S) (lam : ℝ≥0∞) (b : ℝ → ℂ) (w : ℂ) :
    (Real.pi : ℂ)⁻¹ * ∫ t in freq S, b t * conj (kvec S lam w t) * (J S lam t : ℂ) =
      transform S b w := by
  have h : ∫ t in freq S, b t * conj (kvec S lam w t) * (J S lam t : ℂ) =
      (Real.sqrt (Real.pi / 2) : ℂ) * exp (-w ^ 2 / 2) * ∫ t in freq S, exp (t * w) * b t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (isOpen_freq S).measurableSet fun t ht ↦ ?_
    have hJ : (J S lam t : ℂ) ≠ 0 := ofReal_ne_zero.2 (J_pos hS lam ht).ne'
    simp only [kvec, map_div₀, map_mul, conj_ofReal, ← exp_conj, map_neg, map_pow, conj_conj,
      map_ofNat]
    field_simp
  have h1 : (Real.pi : ℂ) = Real.sqrt (Real.pi / 2) * Real.sqrt (2 * Real.pi) := by
    rw [← ofReal_mul, sqrt_two_pi_mul]
  have h2 : (Real.sqrt (Real.pi / 2) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have h3 : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  rw [h, transform, h1]
  field_simp

/-- The reproducing property. -/
theorem reproducing (hS : IsStripInterval S) (lam : ℝ≥0∞) (w : ℂ) (hb : Measurable b)
    (h : bnormSq S lam b < ⊤) :
    Integrable (fun z ↦ transform S b z * conj (Lker S lam z w) * (mLim S lam z : ℂ)) area ∧
    transform S b w = ∫ z, transform S b z * conj (Lker S lam z w) * (mLim S lam z : ℂ) ∂area := by
  have := integral_transform_mul_conj hS hb (measurable_kvec hS.measurableSet lam w) h
    (bnormSq_kvec_lt_top hS lam w)
  simp only [Lker_eq_transform]
  exact ⟨this.1, by rw [this.2, integral_mul_conj_kvec hS]⟩

/-- `L_λ` is Hermitian: the conjugate of `L_λ(z, w)` is `L_λ(w, z)`. -/
theorem conj_Lker (S : Set ℝ) (lam : ℝ≥0∞) (z w : ℂ) :
    conj (Lker S lam z w) = Lker S lam w z := by
  have h1 : conj (exp (-(z ^ 2 + conj w ^ 2) / 2) / 2) = exp (-(w ^ 2 + conj z ^ 2) / 2) / 2 := by
    rw [map_div₀, ← exp_conj, map_ofNat]
    congr 2
    simp only [map_div₀, map_neg, map_add, map_pow, conj_conj, map_ofNat]
    ring
  rw [Lker, Lker, map_mul, h1, ← integral_conj]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [map_div₀, ← exp_conj, map_mul, map_add, conj_conj, conj_ofReal, add_comm]

end AKMW.Fourier

end
