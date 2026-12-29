module

public import AKMW.Lib.Fourier.TailZero

/-!
# `J_0` near the endpoints of `2I` (497-499, 825-838)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Fourier

variable {S : Set ℝ} {a b : ℝ}

/-! ### The exponent of `J_0` beyond the endpoints (497-499) -/

theorem sup_mem (hS : IsStripInterval S) (hb : IsLUB S b) : b ∈ S :=
  hS.closed.closure_subset (hb.mem_closure (hS.interior.mono interior_subset))

theorem inf_mem (hS : IsStripInterval S) (ha : IsGLB S a) : a ∈ S :=
  hS.closed.closure_subset (ha.mem_closure (hS.interior.mono interior_subset))

theorem dI_sub (ha : IsGLB S a) (haS : a ∈ S) {r : ℝ} (hr : 0 ≤ r) : dI S (a - r) = r := by
  have h := dI_add (isLUB_refl ha) (mem_refl.2 (by rwa [neg_neg])) hr
  rwa [show -a + r = -(a - r) by ring, dI_refl] at h

/-- 497-498: for `b = sup I < ∞` and `t ∈ 2I°`, `t < 2b`, and the exponent in `J_0` equals
`2(t - 2b)x + 2b²` for `x > b`. -/
theorem J_zero_exponent_right (hS : IsStripInterval S) (hb : IsLUB S b) {t : ℝ}
    (ht : t ∈ freq S) : t < 2 * b ∧ ∀ x > b,
      2 * t * x - 2 * x ^ 2 + 2 * (1 - (0 : ℝ≥0∞).toReal) * dI S x ^ 2 =
        2 * (t - 2 * b) * x + 2 * b ^ 2 := by
  refine ⟨freq_subset_Iio hb ht, fun x hx ↦ ?_⟩
  have h := dI_add hb (sup_mem hS hb) (sub_nonneg.2 hx.le)
  rw [add_sub_cancel] at h
  rw [h, ENNReal.toReal_zero]
  ring

/-- 498-499: for `a = inf I > -∞` and `t ∈ 2I°`, `t > 2a`, and the exponent in `J_0` equals
`2(t - 2a)x + 2a²` for `x < a`. -/
theorem J_zero_exponent_left (hS : IsStripInterval S) (ha : IsGLB S a) {t : ℝ}
    (ht : t ∈ freq S) : 2 * a < t ∧ ∀ x < a,
      2 * t * x - 2 * x ^ 2 + 2 * (1 - (0 : ℝ≥0∞).toReal) * dI S x ^ 2 =
        2 * (t - 2 * a) * x + 2 * a ^ 2 := by
  constructor
  · have h := freq_subset_Iio (isLUB_refl ha) (mem_freq_refl.2 (by rwa [neg_neg]) : -t ∈ freq (refl S))
    rw [mem_Iio] at h
    linarith
  · intro x hx
    have h := dI_sub ha (inf_mem hS ha) (sub_nonneg.2 hx.le)
    rw [sub_sub_cancel] at h
    rw [h, ENNReal.toReal_zero]
    ring

/-! ### The function `H_0` (825-838) -/

/-- `H_λ(u) = e^{2b² - 2bu} / J_λ(2b - u)` (814-815). -/
@[expose] noncomputable def ampH (S : Set ℝ) (lam : ℝ≥0∞) (b u : ℝ) : ℝ :=
  Real.exp (2 * b ^ 2 - 2 * b * u) / J S lam (2 * b - u)

/-- `u ∈ (0, L)`, `L = 2(b - inf I) ∈ (0, ∞]`, means `2b - u ∈ 2I°`. -/
theorem sub_mem_freq_iff (hS : IsStripInterval S) (hb : IsLUB S b) (u : ℝ) :
    2 * b - u ∈ freq S ↔ 0 < u ∧ ∃ a ∈ S, u < 2 * (b - a) := by
  constructor
  · intro h
    have h0 := freq_subset_Iio hb h
    rw [mem_Iio] at h0
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 isOpen_interior _ (mem_freq.1 h)
    refine ⟨by linarith, (2 * b - u) / 2 - r / 2, interior_subset (hsub ?_), by linarith⟩
    rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
    linarith
  · rintro ⟨h0, a, ha, hu⟩
    have hsub : Ioo a b ⊆ interior S := interior_maximal
      (Ioo_subset_Icc_self.trans (hS.ordConnected.out ha (sup_mem hS hb))) isOpen_Ioo
    exact mem_freq.2 (hsub ⟨by linarith, by linarith⟩)

/-- 825-830, the two displayed formulas for `H_0(u)^{-1}`, `0 < u < L`. The integral converges. -/
theorem ampH_zero_inv_eq (hS : IsStripInterval S) (hb : IsLUB S b) {u : ℝ}
    (hu : 2 * b - u ∈ freq S) :
    Integrable (fun h : ℝ ↦ Real.exp (-2 * u * h - 2 * h ^ 2 + 2 * dI S (b + h) ^ 2)) ∧
    (ampH S 0 b u)⁻¹ = ∫ h : ℝ, Real.exp (-2 * u * h - 2 * h ^ 2 + 2 * dI S (b + h) ^ 2) ∧
    (ampH S 0 b u)⁻¹ = 1 / (2 * u) +
      ∫ h in Iic (0 : ℝ), Real.exp (-2 * u * h - 2 * h ^ 2 + 2 * dI S (b + h) ^ 2) := by
  have hu0 : 0 < u := ((sub_mem_freq_iff hS hb u).1 hu).1
  have hJi := integrable_J_integrand ENNReal.zero_ne_top (eJ_lt_top hS.measurableSet 0 hu).ne
  have hE : 0 < Real.exp (2 * b ^ 2 - 2 * b * u) := Real.exp_pos _
  have he (h : ℝ) : Real.exp (2 * (2 * b - u) * (b + h) - 2 * (b + h) ^ 2 +
      2 * (1 - (0 : ℝ≥0∞).toReal) * dI S (b + h) ^ 2) = Real.exp (2 * b ^ 2 - 2 * b * u) *
        Real.exp (-2 * u * h - 2 * h ^ 2 + 2 * dI S (b + h) ^ 2) := by
    rw [ENNReal.toReal_zero, ← Real.exp_add]
    congr 1; ring
  have hi : Integrable fun h : ℝ ↦ Real.exp (-2 * u * h - 2 * h ^ 2 + 2 * dI S (b + h) ^ 2) := by
    refine ((hJi.comp_add_left b).const_mul (Real.exp (2 * b ^ 2 - 2 * b * u))⁻¹).congr
      (ae_of_all _ fun h ↦ ?_)
    simp only [he]
    rw [inv_mul_cancel_left₀ hE.ne']
  have h1 : (ampH S 0 b u)⁻¹ =
      ∫ h : ℝ, Real.exp (-2 * u * h - 2 * h ^ 2 + 2 * dI S (b + h) ^ 2) := by
    rw [ampH, inv_div, J_of_ne_top S ENNReal.zero_ne_top, ← integral_add_left_eq_self _ b]
    simp only [he]
    rw [integral_const_mul, mul_div_cancel_left₀ _ hE.ne']
  refine ⟨hi, h1, ?_⟩
  have h2 : ∫ h in Ioi (0 : ℝ), Real.exp (-2 * u * h - 2 * h ^ 2 + 2 * dI S (b + h) ^ 2) =
      1 / (2 * u) := by
    have h3 : EqOn (fun h : ℝ ↦ Real.exp (-2 * u * h - 2 * h ^ 2 + 2 * dI S (b + h) ^ 2))
        (fun h ↦ Real.exp (-(2 * u) * h)) (Ioi 0) := fun h hh ↦ by
      simp only
      rw [dI_add hb (sup_mem hS hb) (le_of_lt hh)]
      congr 1; ring
    rw [setIntegral_congr_fun measurableSet_Ioi h3, integral_exp_mul_Ioi (by linarith), mul_zero,
      Real.exp_zero]
    field_simp
  rw [h1, ← intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn, h2, add_comm]

/-- 830: `H_0(u)^{-1} = 1/(2u) + O_I(1)` as `u ↓ 0`. -/
theorem exists_ampH_zero_inv_sub_le (hS : IsStripInterval S) (hb : IsLUB S b) :
    ∃ u₀ > 0, ∃ C : ℝ, ∀ u, 0 < u → u ≤ u₀ →
      2 * b - u ∈ freq S ∧ |(ampH S 0 b u)⁻¹ - 1 / (2 * u)| ≤ C := by
  obtain ⟨u₀, hu₀, C, h⟩ := exists_remainder_le hS hb (sup_mem hS hb)
  refine ⟨u₀, hu₀, Real.exp (-(2 * b ^ 2) + 2 * |b| * u₀) * C, fun u h0 h1 ↦ ?_⟩
  obtain ⟨hf, R, hR0, hR1, hJ⟩ := h u h0 h1
  refine ⟨hf, ?_⟩
  have h2 : (ampH S 0 b u)⁻¹ - 1 / (2 * u) = Real.exp (-(2 * b ^ 2) + 2 * b * u) * R := by
    have e1 : Real.exp (2 * b ^ 2) * Real.exp (-(2 * b * u)) =
        Real.exp (2 * b ^ 2 - 2 * b * u) := by rw [← Real.exp_add]; congr 1
    have e2 : Real.exp (-(2 * b ^ 2) + 2 * b * u) = (Real.exp (2 * b ^ 2 - 2 * b * u))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hE : Real.exp (2 * b ^ 2 - 2 * b * u) ≠ 0 := (Real.exp_pos _).ne'
    rw [ampH, inv_div, hJ, e1, e2]
    field_simp
    ring
  rw [h2, abs_of_nonneg (by positivity)]
  have h3 : b * u ≤ |b| * u₀ := (mul_le_mul_of_nonneg_right (le_abs_self b) h0.le).trans
    (mul_le_mul_of_nonneg_left h1 (abs_nonneg b))
  refine mul_le_mul (Real.exp_le_exp.2 (by linarith)) hR1 hR0 (Real.exp_pos _).le

/-- 831-832: if `I` has the finite left endpoint `a` and `L = 2(b - a)`, the exponent for `h < -L/2`
is `2(L - u)h + L²/2`. -/
theorem ampH_exponent_left (hS : IsStripInterval S) (ha : IsGLB S a) (b u : ℝ) {h : ℝ}
    (hh : h < -(2 * (b - a)) / 2) :
    -2 * u * h - 2 * h ^ 2 + 2 * dI S (b + h) ^ 2 =
      2 * (2 * (b - a) - u) * h + (2 * (b - a)) ^ 2 / 2 := by
  have h1 := dI_sub ha (inf_mem hS ha) (r := a - (b + h)) (by linarith)
  rw [sub_sub_cancel] at h1
  rw [h1]; ring

/-- 832-833: if `I` is unbounded below, the integrand over `h ≤ 0` is the Gaussian `e^{-2uh - 2h²}`. -/
theorem ampH_exponent_unbounded (hS : IsStripInterval S) (hb : IsLUB S b) (hS' : ¬ BddBelow S)
    (u : ℝ) {h : ℝ} (hh : h ≤ 0) :
    -2 * u * h - 2 * h ^ 2 + 2 * dI S (b + h) ^ 2 = -2 * u * h - 2 * h ^ 2 := by
  obtain ⟨c, hc, hcb⟩ := not_bddBelow_iff.1 hS' (b + h)
  rw [dI_of_mem (hS.ordConnected.out hc (sup_mem hS hb) ⟨hcb.le, by linarith⟩)]
  ring

/-- 834: `H_0(u) ≤ 2u` on `(0, L)`. -/
theorem ampH_zero_le (hS : IsStripInterval S) (hb : IsLUB S b) {u : ℝ}
    (hu : 2 * b - u ∈ freq S) : ampH S 0 b u ≤ 2 * u := by
  have hu0 : 0 < u := ((sub_mem_freq_iff hS hb u).1 hu).1
  have h := J_zero_ge hS hb (sup_mem hS hb) hu0 hu
  rw [← Real.exp_add, ← sub_eq_add_neg, div_le_iff₀ (by positivity)] at h
  rw [ampH, div_le_iff₀ (J_pos hS 0 hu)]
  linarith

/-- 834: `H_0(u) ∼ 2u` as `u ↓ 0`. -/
theorem tendsto_ampH_zero_div (hS : IsStripInterval S) (hb : IsLUB S b) :
    Tendsto (fun u ↦ ampH S 0 b u / (2 * u)) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨u₀, hu₀, C, h⟩ := exists_ampH_zero_inv_sub_le hS hb
  have hid : Tendsto (fun u : ℝ ↦ 2 * u * C) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun u : ℝ ↦ 2 * u * C := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h1 : Tendsto (fun u ↦ 2 * u * (ampH S 0 b u)⁻¹ - 1) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hid
    filter_upwards [Ioo_mem_nhdsGT hu₀] with u hu
    have hu0 := hu.1.ne'
    have h2 : 2 * u * (ampH S 0 b u)⁻¹ - 1 = 2 * u * ((ampH S 0 b u)⁻¹ - 1 / (2 * u)) := by
      field_simp
    rw [h2, Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos two_pos hu.1)]
    exact mul_le_mul_of_nonneg_left (h u hu.1 hu.2.le).2 (mul_pos two_pos hu.1).le
  have h3 := ((h1.add_const 1).inv₀ (by norm_num))
  simp only [sub_add_cancel, zero_add, inv_one] at h3
  refine h3.congr fun u ↦ ?_
  rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]

end AKMW.Fourier

end
