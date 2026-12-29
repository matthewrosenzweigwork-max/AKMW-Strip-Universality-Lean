module

public import AKMW.Lib.Fourier.ExtErf
public import AKMW.Lib.Fourier.Tail
public import AKMW.Defs.ExtAksB
public import AKMW.Defs.ExtAksR
public import AKMW.Defs.ExtCwPsi

/-!
# The half-plane kernels for every confinement (535-541, 784-789)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Fourier

open AKMW.External

variable {lam : ℝ≥0∞}

theorem edgePhi_eq : edgePhi = gtail := by
  funext t
  simp only [edgePhi, gtail, rgam]
  rw [integral_const_mul]

theorem gtail_pos (t : ℝ) : 0 < gtail t := by
  rw [gtail, setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun s ↦ (rgam_pos _).le)
    integrable_rgam.integrableOn]
  rw [Function.support_eq_univ fun s ↦ (rgam_pos s).ne', univ_inter]
  simp

theorem gtail_neg (t : ℝ) : gtail (-t) = 1 - gtail t := by
  have h1 := intervalIntegral.integral_Iic_add_Ioi (b := t) integrable_rgam.integrableOn
    integrable_rgam.integrableOn
  have h2 := integral_comp_neg_Iic t rgam
  simp only [rgam_neg] at h2
  rw [integral_rgam] at h1
  rw [gtail, gtail, ← h2]
  linarith

theorem dI_Iic (x : ℝ) : dI (Iic 0) x = max x 0 := by
  rcases le_total x 0 with h | h
  · rw [dI_of_mem (show x ∈ Iic 0 from h), max_eq_right h]
  · have := dI_add (S := Iic 0) isLUB_Iic (mem_Iic.2 le_rfl) h
    rw [zero_add] at this
    rw [this, max_eq_left h]

theorem setIntegral_Ioi_rgam_comp {a : ℝ} (ha : 0 < a) (β : ℝ) :
    ∫ x in Ioi 0, rgam (a * x + β) = a⁻¹ * gtail β := by
  have h := integral_comp_mul_left_Ioi (fun y ↦ rgam (y + β)) 0 ha
  rw [h, mul_zero, smul_eq_mul, gtail]
  congr 1
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self ((Ioi β).indicator rgam) β]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [indicator, mem_Ioi, lt_add_iff_pos_left]

/-- The part of `J_λ` inside the wall. -/
theorem setIntegral_Iic_J (c t : ℝ) :
    IntegrableOn (fun x ↦ Real.exp (2 * t * x - 2 * x ^ 2 + 2 * (1 - c) * dI (Iic 0) x ^ 2)) (Iic 0) ∧
    ∫ x in Iic 0, Real.exp (2 * t * x - 2 * x ^ 2 + 2 * (1 - c) * dI (Iic 0) x ^ 2) =
      J (Iic 0) 1 t * gtail t := by
  have h1 : EqOn (fun x ↦ Real.exp (2 * t * x - 2 * x ^ 2 + 2 * (1 - c) * dI (Iic 0) x ^ 2))
      (fun x ↦ Real.exp (2 * t * x - 2 * x ^ 2)) (Iic 0) := fun x hx ↦ by
    simp only
    rw [dI_of_mem hx]
    congr 1; ring
  refine ⟨IntegrableOn.congr_fun ?_ h1.symm measurableSet_Iic, ?_⟩
  · simp only [exp_eq_rgam]
    have h2 := (integrable_rgam.comp_sub_left t).comp_mul_left' two_ne_zero
    exact (h2.const_mul _).integrableOn
  · rw [setIntegral_congr_fun measurableSet_Iic h1, ← J_top, J_top_halfPlane]

/-- `J_λ / J_1` for the half plane, `0 < λ < ∞` (535-541). -/
theorem J_halfPlane (h0 : lam ≠ 0) (htop : lam ≠ ⊤) (t : ℝ) :
    J (Iic 0) lam t = J (Iic 0) 1 t * aksPhi lam.toReal t := by
  have hc : 0 < lam.toReal := ENNReal.toReal_pos h0 htop
  obtain ⟨hi, hI⟩ := setIntegral_Iic_J lam.toReal t
  rw [J_of_ne_top _ htop]
  generalize lam.toReal = c at *
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hss : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have h3 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have h1 : EqOn (fun x ↦ Real.exp (2 * t * x - 2 * x ^ 2 + 2 * (1 - c) * dI (Iic 0) x ^ 2))
      (fun x ↦ Real.exp (t ^ 2 / (2 * c)) * Real.sqrt (2 * Real.pi) *
        rgam (2 * Real.sqrt c * x + -(t / Real.sqrt c))) (Ioi 0) := fun x hx ↦ by
    simp only
    rw [dI_Iic, max_eq_left (le_of_lt hx), rgam, mul_assoc (Real.exp _), mul_inv_cancel_left₀ h3.ne',
      ← Real.exp_add]
    congr 1
    have : (2 * Real.sqrt c * x + -(t / Real.sqrt c)) ^ 2 = 4 * c * x ^ 2 - 4 * t * x + t ^ 2 / c := by
      have e1 : (t / Real.sqrt c) ^ 2 = t ^ 2 / c := by rw [div_pow, hss]
      have e2 : Real.sqrt c * (t / Real.sqrt c) = t := mul_div_cancel₀ _ hs.ne'
      linear_combination e1 + 4 * x ^ 2 * hss - 4 * x * e2
    rw [neg_div, this]
    field_simp
    ring
  have hi2 : IntegrableOn (fun x ↦ Real.exp (2 * t * x - 2 * x ^ 2 +
      2 * (1 - c) * dI (Iic 0) x ^ 2)) (Ioi 0) := by
    refine IntegrableOn.congr_fun ?_ h1.symm measurableSet_Ioi
    have h2 := (integrable_rgam.comp_add_right (-(t / Real.sqrt c))).comp_mul_left'
      (show 2 * Real.sqrt c ≠ 0 by positivity)
    exact (h2.const_mul _).integrableOn
  rw [← intervalIntegral.integral_Iic_add_Ioi hi hi2, hI, setIntegral_congr_fun measurableSet_Ioi h1,
    integral_const_mul, setIntegral_Ioi_rgam_comp (by positivity), gtail_neg, aksPhi, edgePhi_eq,
    J_one, ← sqrt_two_pi_half]
  have h4 : Real.exp (t ^ 2 / (2 * c)) =
      Real.exp (t ^ 2 / 2) * Real.exp ((1 - c) * t ^ 2 / (2 * c)) := by
    rw [← Real.exp_add]
    congr 1; field_simp; ring
  rw [h4]
  field_simp

theorem gam_mul_ratio (z : ℂ) (t R : ℝ) {A : ℝ} (hA : 0 < A) :
    gam (z - t) * ((A / (A * R) : ℝ) : ℂ) =
      (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (exp (-(z - t) ^ 2 / 2) / (R : ℂ)) := by
  rw [div_mul_cancel_left₀ hA.ne', gam, ofReal_inv]
  ring

/-- (535-541) for every `0 < λ < ∞`. -/
theorem Kker_halfPlane_aksB (h0 : lam ≠ 0) (htop : lam ≠ ⊤) (z w : ℂ) :
    Kker (Iic 0) lam z w = ginibre z w * aksB lam.toReal (z + conj w) *
      (Real.exp ((1 - lam.toReal) * (max z.re 0 ^ 2 + max w.re 0 ^ 2)) : ℂ) := by
  rw [Kker_of_ne_top _ htop, dI_Iic, dI_Iic, freq_Iic, mul_zero, aksB,
    integral_Iic_eq_integral_Iio]
  simp only [J_halfPlane h0 htop, gam_mul_ratio _ _ _ (J_one_pos _ _)]
  rw [integral_const_mul]
  ring

theorem aksB_ofReal (c x : ℝ) : aksB c (x : ℂ) =
    (((Real.sqrt (2 * Real.pi))⁻¹ *
      ∫ t : ℝ in Iic 0, Real.exp (-(x - t) ^ 2 / 2) / aksPhi c t : ℝ) : ℂ) := by
  rw [aksB, ofReal_mul, ← integral_complex_ofReal, ofReal_inv]
  push_cast
  rfl

theorem Kker_halfPlane_aksR (h0 : lam ≠ 0) (htop : lam ≠ ⊤) (z : ℂ) :
    Kker (Iic 0) lam z z = (aksR lam.toReal z : ℂ) := by
  rw [Kker_halfPlane_aksB h0 htop, ginibre_self, one_mul, add_conj, aksB_ofReal, aksR, ← ofReal_mul]
  congr 3; ring

theorem Kker_halfPlane_cwPsi {z w : ℂ} (hz : z.re ≤ 0) (hw : w.re ≤ 0) :
    Kker (Iic 0) ⊤ z w = ginibre z w * cwPsi (z + conj w) := by
  rw [Kker_top, ite_eq_left ⟨hz, hw⟩, freq_Iic, mul_zero, cwPsi, integral_Iic_eq_integral_Iio]
  simp only [J_top_halfPlane, gam_mul_ratio _ _ _ (J_one_pos _ _), edgePhi_eq, one_div]
  rw [integral_const_mul]
  have h (t : ℝ) : (t - (z + conj w)) ^ 2 = (z + conj w - t) ^ 2 := by ring
  simp only [h]

theorem edge_kernels (z w : ℂ) :
    Kker (Iic 0) 1 z w = ginibre z w * hwErf (z + conj w) ∧
    Kker (Iic 0) 1 z w = ginibre z w * (erfcC ((z + conj w) / (Real.sqrt 2 : ℝ)) / 2) ∧
    (z.re ≤ 0 → w.re ≤ 0 → Kker (Iic 0) ⊤ z w = ginibre z w * cwPsi (z + conj w)) ∧
    (∀ lam : ℝ≥0∞, lam ≠ 0 → lam ≠ ⊤ → Kker (Iic 0) lam z z = (aksR lam.toReal z : ℂ)) ∧
    ∀ lam : ℝ≥0∞, lam ≠ 0 → lam ≠ ⊤ → Kker (Iic 0) lam z w =
      ginibre z w * aksB lam.toReal (z + conj w) *
        (Real.exp ((1 - lam.toReal) * (max z.re 0 ^ 2 + max w.re 0 ^ 2)) : ℂ) :=
  ⟨Kker_halfPlane_hwErf z w, by rw [Kker_halfPlane_hwErf, hwErf_eq_erfcC],
    Kker_halfPlane_cwPsi, fun _ h0 h ↦ Kker_halfPlane_aksR h0 h z,
    fun _ h0 h ↦ Kker_halfPlane_aksB h0 h z w⟩

/-! ### `λ = 0` (784-789) -/

theorem J_halfPlane_zero {t : ℝ} (ht : t < 0) : J (Iic 0) 0 t = J (Iic 0) 1 t *
    ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi) * edgePhi t -
      t⁻¹ * Real.exp (-t ^ 2 / 2))) := by
  obtain ⟨hi, hI⟩ := setIntegral_Iic_J (0 : ℝ≥0∞).toReal t
  have h3 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have h1 : EqOn (fun x ↦ Real.exp (2 * t * x - 2 * x ^ 2 +
      2 * (1 - (0 : ℝ≥0∞).toReal) * dI (Iic 0) x ^ 2)) (fun x ↦ Real.exp (2 * t * x)) (Ioi 0) :=
    fun x hx ↦ by
      simp only
      rw [dI_Iic, max_eq_left (le_of_lt hx), ENNReal.toReal_zero]
      congr 1; ring
  have h2t : 2 * t < 0 := by linarith
  rw [J_of_ne_top _ ENNReal.zero_ne_top, ← intervalIntegral.integral_Iic_add_Ioi hi
    ((integrableOn_exp_mul_Ioi h2t 0).congr_fun h1.symm measurableSet_Ioi), hI,
    setIntegral_congr_fun measurableSet_Ioi h1, integral_exp_mul_Ioi h2t, edgePhi_eq,
    J_one, ← sqrt_two_pi_half, mul_zero, Real.exp_zero]
  have h4 : Real.exp (-t ^ 2 / 2) = (Real.exp (t ^ 2 / 2))⁻¹ := by
    rw [← Real.exp_neg, neg_div]
  have h5 := Real.exp_pos (t ^ 2 / 2)
  have h6 := ht.ne
  rw [h4]
  field_simp
  ring

theorem aks_zero (z : ℂ) :
    Kker (Iic 0) 0 z z = (((∫ t : ℝ in Iio 0, Real.exp (-(2 * z.re - t) ^ 2 / 2) /
      (Real.sqrt (2 * Real.pi) * edgePhi t - t⁻¹ * Real.exp (-t ^ 2 / 2))) *
        Real.exp (2 * max z.re 0 ^ 2) : ℝ) : ℂ) := by
  have h3 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [Kker_of_ne_top _ ENNReal.zero_ne_top, ginibre_self, one_mul, dI_Iic, freq_Iic, mul_zero,
    add_conj]
  conv_rhs => rw [ofReal_mul, ← integral_complex_ofReal]
  refine (mul_comm _ _).trans ?_
  congr 1
  · refine setIntegral_congr_fun measurableSet_Iio fun t ht ↦ ?_
    rw [J_halfPlane_zero ht, gam_mul_ratio _ _ _ (J_one_pos _ _)]
    have h4 := ofReal_ne_zero.2 h3
    push_cast
    rw [div_mul_eq_div_div, div_inv_eq_mul, mul_comm (exp _), mul_div_assoc, inv_mul_cancel_left₀ h4]
  · rw [ENNReal.toReal_zero]
    congr 2; ring

theorem sqrt_two_pi_mul_gtail_neg (s : ℝ) :
    Real.sqrt (2 * Real.pi) * gtail (-(Real.sqrt 2 * s)) = Real.sqrt (Real.pi / 2) *
      (1 + 2 / Real.sqrt Real.pi * ∫ r : ℝ in (0 : ℝ)..s, Real.exp (-r ^ 2)) := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have h2s : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := s) rgam h2.ne'
  have h1 : ∫ r in (0 : ℝ)..s, rgam (Real.sqrt 2 * r) =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ r : ℝ in (0 : ℝ)..s, Real.exp (-r ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [rgam, mul_pow, h2s]
    congr 2; ring
  rw [h1, mul_zero, smul_eq_mul] at h
  rw [gtail_neg, gtail_eq, gtail_zero, ← sqrt_two_pi_half]
  have h4 : ∫ u in (0 : ℝ)..Real.sqrt 2 * s, rgam u = Real.sqrt 2 *
      ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ r : ℝ in (0 : ℝ)..s, Real.exp (-r ^ 2)) := by
    rw [h, mul_inv_cancel_left₀ h2.ne']
  rw [h4, Real.sqrt_mul two_pos.le]
  field_simp
  ring

theorem forresterHonner_zero (y : ℝ) :
    Kker (Iic 0) 0 (-y : ℝ) (-y : ℝ) =
      (((if 0 < y then Real.exp (-2 * y ^ 2) else 1) * (2 / Real.sqrt Real.pi) *
        ∫ t : ℝ in Ioi 0, Real.exp (2 * Real.sqrt 2 * t * y - t ^ 2) /
          (1 + 2 / Real.sqrt Real.pi * (∫ s : ℝ in (0 : ℝ)..t, Real.exp (-s ^ 2)) +
            Real.exp (-t ^ 2) / (t * Real.sqrt Real.pi)) : ℝ) : ℂ) := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have h2s : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hpi2 : Real.sqrt (Real.pi / 2) = Real.sqrt Real.pi / Real.sqrt 2 := Real.sqrt_div' _ two_pos.le
  rw [aks_zero, ofReal_re, ofReal_inj]
  set F : ℝ → ℝ := fun t ↦ Real.exp (-(2 * -y - t) ^ 2 / 2) /
    (Real.sqrt (2 * Real.pi) * edgePhi t - t⁻¹ * Real.exp (-t ^ 2 / 2)) with hF
  have h1 := integral_comp_neg_Ioi 0 F
  have h3 := integral_comp_mul_left_Ioi' (fun u ↦ F (-u)) 0 h2
  rw [mul_zero, smul_eq_mul, h1, neg_zero, integral_Iic_eq_integral_Iio] at h3
  rw [← h3, ← integral_const_mul, ← integral_const_mul, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs : 0 < s := hs
  have h5 : (if 0 < y then Real.exp (-2 * y ^ 2) else 1) =
      Real.exp (-2 * y ^ 2) * Real.exp (2 * max (-y) 0 ^ 2) := by
    split_ifs with h
    · rw [max_eq_right (by linarith)]; simp
    · rw [max_eq_left (by linarith), ← Real.exp_add, ← Real.exp_zero]
      congr 1; ring
  have h6 : Real.exp (-(2 * -y - -(Real.sqrt 2 * s)) ^ 2 / 2) =
      Real.exp (-2 * y ^ 2) * Real.exp (2 * Real.sqrt 2 * s * y - s ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    linear_combination (-(s ^ 2) / 2) * h2s
  have h7 : Real.exp (-(-(Real.sqrt 2 * s)) ^ 2 / 2) = Real.exp (-s ^ 2) := by
    congr 1
    linear_combination (-(s ^ 2) / 2) * h2s
  have h8 : Real.sqrt (2 * Real.pi) * edgePhi (-(Real.sqrt 2 * s)) -
      (-(Real.sqrt 2 * s))⁻¹ * Real.exp (-(-(Real.sqrt 2 * s)) ^ 2 / 2) =
      Real.sqrt Real.pi / Real.sqrt 2 *
        (1 + 2 / Real.sqrt Real.pi * (∫ s : ℝ in (0 : ℝ)..s, Real.exp (-s ^ 2)) +
            Real.exp (-s ^ 2) / (s * Real.sqrt Real.pi)) := by
    rw [edgePhi_eq, sqrt_two_pi_mul_gtail_neg, hpi2, h7]
    generalize ∫ s : ℝ in (0 : ℝ)..s, Real.exp (-s ^ 2) = X
    field_simp
    ring
  have hX : 0 ≤ ∫ s : ℝ in (0 : ℝ)..s, Real.exp (-s ^ 2) :=
    intervalIntegral.integral_nonneg hs.le fun _ _ ↦ (Real.exp_pos _).le
  rw [h5, hF]
  simp only
  rw [h8, h6]
  generalize ∫ s : ℝ in (0 : ℝ)..s, Real.exp (-s ^ 2) = X at *
  have hD : 0 < 1 + 2 / Real.sqrt Real.pi * X + Real.exp (-s ^ 2) / (s * Real.sqrt Real.pi) := by
    positivity
  generalize 1 + 2 / Real.sqrt Real.pi * X + Real.exp (-s ^ 2) / (s * Real.sqrt Real.pi) = D at *
  field_simp
  rw [h2s]

end AKMW.Fourier

end
