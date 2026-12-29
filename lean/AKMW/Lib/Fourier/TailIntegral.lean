module

public import AKMW.Lib.Fourier.Endpoint
public import AKMW.Lib.Fourier.Printed

/-!
# The integrals in the proof of the tail asymptotics (809-847)

`b = sup I < ∞`, `L = 2(b - inf I) ∈ (0,∞]`, `q_λ(x) = K_λ(x,x)` and `H_λ = ampH S λ b`.
The interval `0 < u < L` is written `{u | 2b - u ∈ 2I°}` and the interval `0 < v < 2rL` is written
`{v | 2b - v/(2r) ∈ 2I°}`; the theorems `setOf_sub_mem_freq...` and `setOf_sub_div_mem_freq...`
identify them for finite and for infinite `L`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Fourier

variable {S : Set ℝ} {lam : ℝ≥0∞} {a b : ℝ}

/-! ### The intervals of integration -/

/-- 810: for finite `inf I = a` the range of `u` is `(0,L)`, `L = 2(b - a)`. -/
theorem setOf_sub_mem_freq_of_isGLB (hS : IsStripInterval S) (hb : IsLUB S b) (ha : IsGLB S a) :
    {u : ℝ | 2 * b - u ∈ freq S} = Ioo 0 (2 * (b - a)) := by
  ext u
  rw [mem_ofPred_eq, sub_mem_freq_iff hS hb, mem_Ioo]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨a, inf_mem hS ha, h⟩⟩
  rintro ⟨x, hx, h⟩
  have := ha.1 hx
  linarith

/-- 810: for `inf I = -∞` the range of `u` is `(0,∞)`. -/
theorem setOf_sub_mem_freq_of_not_bddBelow (hS : IsStripInterval S) (hb : IsLUB S b)
    (ha : ¬BddBelow S) : {u : ℝ | 2 * b - u ∈ freq S} = Ioi 0 := by
  ext u
  rw [mem_ofPred_eq, sub_mem_freq_iff hS hb, mem_Ioi]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  obtain ⟨x, hx, hxu⟩ := not_bddBelow_iff.1 ha (b - u / 2)
  exact ⟨x, hx, by linarith⟩

/-- 822: for finite `inf I = a` the range of `v = 2ru` is `(0,2rL)`, `L = 2(b - a)`. -/
theorem setOf_sub_div_mem_freq_of_isGLB (hS : IsStripInterval S) (hb : IsLUB S b)
    (ha : IsGLB S a) {r : ℝ} (hr : 0 < r) :
    {v : ℝ | 2 * b - v / (2 * r) ∈ freq S} = Ioo 0 (2 * r * (2 * (b - a))) := by
  have h2 : 0 < 2 * r := by positivity
  ext v
  have h := Set.ext_iff.1 (setOf_sub_mem_freq_of_isGLB hS hb ha) (v / (2 * r))
  rw [mem_ofPred_eq, mem_Ioo] at h
  rw [mem_ofPred_eq, h, mem_Ioo, div_pos_iff_of_pos_right h2, div_lt_iff₀' h2]

/-- 822: for `inf I = -∞` the range of `v = 2ru` is `(0,∞)`. -/
theorem setOf_sub_div_mem_freq_of_not_bddBelow (hS : IsStripInterval S) (hb : IsLUB S b)
    (ha : ¬BddBelow S) {r : ℝ} (hr : 0 < r) :
    {v : ℝ | 2 * b - v / (2 * r) ∈ freq S} = Ioi 0 := by
  have h2 : 0 < 2 * r := by positivity
  ext v
  have h := Set.ext_iff.1 (setOf_sub_mem_freq_of_not_bddBelow hS hb ha) (v / (2 * r))
  rw [mem_ofPred_eq, mem_Ioi] at h
  rw [mem_ofPred_eq, h, mem_Ioi, div_pos_iff_of_pos_right h2]

/-! ### The integral over `(0,L)` -/

theorem measurableSet_sub_mem_freq (S : Set ℝ) (b : ℝ) :
    MeasurableSet {u : ℝ | 2 * b - u ∈ freq S} :=
  ((isOpen_freq S).preimage (by fun_prop : Continuous fun u : ℝ ↦ 2 * b - u)).measurableSet

theorem measurableSet_sub_div_mem_freq (S : Set ℝ) (b r : ℝ) :
    MeasurableSet {v : ℝ | 2 * b - v / (2 * r) ∈ freq S} :=
  ((isOpen_freq S).preimage
    (by fun_prop : Continuous fun v : ℝ ↦ 2 * b - v / (2 * r))).measurableSet

/-- The integrand of 813 is integrable over `(0,L)`, for every `r ≥ 0`. -/
theorem integrableOn_exp_mul_ampH (hS : IsStripInterval S) (hb : IsLUB S b) (lam : ℝ≥0∞) {r : ℝ}
    (hr : 0 ≤ r) :
    IntegrableOn (fun u ↦ Real.exp (-(2 * r * u)) * ampH S lam b u)
      {u : ℝ | 2 * b - u ∈ freq S} := by
  obtain ⟨C, hC, h⟩ := exists_amplitude_le hS
  have hJ := measurable_J hS.measurableSet lam
  have hm : Measurable fun u ↦ Real.exp (-(2 * r * u)) * ampH S lam b u := by
    unfold ampH
    fun_prop
  refine Integrable.mono' (g := fun u ↦ C * Real.exp (-(1 / 2) * u ^ 2))
    ((integrable_exp_neg_mul_sq (by norm_num)).const_mul C).integrableOn
    hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' (measurableSet_sub_mem_freq S b)).2 (ae_of_all _ fun u hu ↦ ?_)
  have h0 : 0 < u := ((sub_mem_freq_iff hS hb u).1 hu).1
  have h1 : 0 ≤ ampH S lam b u := div_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  have h2 : ampH S lam b u ≤ C * Real.exp (-u ^ 2 / 2) := h lam b u hu
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le h1),
    show -(1 / 2) * u ^ 2 = -u ^ 2 / 2 by ring]
  refine (mul_le_of_le_one_left h1 (Real.exp_le_one_iff.2 ?_)).trans h2
  have := mul_nonneg hr h0.le
  linarith

/-- 812-815: `q_λ(b+r) = (e^{-2λr²}/2) ∫_0^L e^{-2ru} H_λ(u) du` for `λ < ∞` and `r ≥ 0`. -/
theorem Kker_right_eq_ampH (hS : IsStripInterval S) (hb : IsLUB S b) (h : lam ≠ ⊤) {r : ℝ}
    (hr : 0 ≤ r) :
    (Kker S lam (b + r : ℝ) (b + r : ℝ)).re = Real.exp (-2 * lam.toReal * r ^ 2) / 2 *
      ∫ u in {u : ℝ | 2 * b - u ∈ freq S}, Real.exp (-(2 * r * u)) * ampH S lam b u := by
  have h1 : ∫ u in Ioi 0, Real.exp (-(2 * r * u)) * amp S lam b u =
      ∫ u in {u : ℝ | 2 * b - u ∈ freq S}, Real.exp (-(2 * r * u)) * amp S lam b u := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun u hu ↦ ((sub_mem_freq_iff hS hb u).1 hu).1) fun u hu ↦ ?_
    have h0 : 2 * b - u ∉ freq S := hu.2
    rw [amp, indicator_of_notMem h0, mul_zero]
  have h2 : ∫ u in {u : ℝ | 2 * b - u ∈ freq S}, Real.exp (-(2 * r * u)) * ampH S lam b u =
      Real.exp (2 * b ^ 2) *
        ∫ u in {u : ℝ | 2 * b - u ∈ freq S}, Real.exp (-(2 * r * u)) * amp S lam b u := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_sub_mem_freq S b) fun u hu ↦ ?_
    rw [amp_of_mem hu, ampH, sub_eq_add_neg (2 * b ^ 2), Real.exp_add]
    ring
  rw [Kker_right_eq hb (sup_mem hS hb) h hr, h1, h2]
  ring

/-! ### The integrals over `(0,2rL)` -/

/-- The change of variables `v = 2ru`. -/
theorem integral_exp_mul_ampH_div (S : Set ℝ) (lam : ℝ≥0∞) (b : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ v in {v : ℝ | 2 * b - v / (2 * r) ∈ freq S}, Real.exp (-v) * ampH S lam b (v / (2 * r)) =
      2 * r * ∫ u in {u : ℝ | 2 * b - u ∈ freq S}, Real.exp (-(2 * r * u)) * ampH S lam b u := by
  have h2 : 0 < 2 * r := by positivity
  have h := Measure.integral_comp_div ({u : ℝ | 2 * b - u ∈ freq S}.indicator
    fun u ↦ Real.exp (-(2 * r * u)) * ampH S lam b u) (2 * r)
  rw [integral_indicator (measurableSet_sub_mem_freq S b), abs_of_pos h2, smul_eq_mul] at h
  rw [← h, ← integral_indicator (measurableSet_sub_div_mem_freq S b r)]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  simp only [indicator, mem_ofPred_eq, mul_div_cancel₀ v h2.ne']

/-- The integral of 822 converges. -/
theorem integrableOn_exp_mul_ampH_div (hS : IsStripInterval S) (hb : IsLUB S b) (lam : ℝ≥0∞)
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun v ↦ Real.exp (-v) * ampH S lam b (v / (2 * r)))
      {v : ℝ | 2 * b - v / (2 * r) ∈ freq S} := by
  have h2 : 0 < 2 * r := by positivity
  have h := ((integrable_indicator_iff (measurableSet_sub_mem_freq S b)).2
    (integrableOn_exp_mul_ampH hS hb lam hr.le)).comp_div h2.ne'
  refine (integrable_indicator_iff (measurableSet_sub_div_mem_freq S b r)).1 (h.congr ?_)
  refine ae_of_all _ fun v ↦ ?_
  simp only [indicator, mem_ofPred_eq, mul_div_cancel₀ v h2.ne']

/-- 820-822: `4r e^{2λr²} q_λ(b+r) = ∫_0^{2rL} e^{-v} H_λ(v/(2r)) dv`, and the integral converges.
Printed for `0 < λ < ∞`; it holds for `λ = 0` too. -/
theorem four_mul_Kker_right_eq (hS : IsStripInterval S) (hb : IsLUB S b) (h : lam ≠ ⊤) {r : ℝ}
    (hr : 0 < r) :
    IntegrableOn (fun v ↦ Real.exp (-v) * ampH S lam b (v / (2 * r)))
      {v : ℝ | 2 * b - v / (2 * r) ∈ freq S} ∧
    4 * r * Real.exp (2 * lam.toReal * r ^ 2) * (Kker S lam (b + r : ℝ) (b + r : ℝ)).re =
      ∫ v in {v : ℝ | 2 * b - v / (2 * r) ∈ freq S},
        Real.exp (-v) * ampH S lam b (v / (2 * r)) := by
  refine ⟨integrableOn_exp_mul_ampH_div hS hb lam hr, ?_⟩
  rw [Kker_right_eq_ampH hS hb h hr.le, integral_exp_mul_ampH_div S lam b hr,
    show -2 * lam.toReal * r ^ 2 = -(2 * lam.toReal * r ^ 2) by ring, Real.exp_neg]
  have := (Real.exp_pos (2 * lam.toReal * r ^ 2)).ne'
  field_simp
  ring

/-- 837-838: `4r² q_0(b+r) = ∫_0^{2rL} e^{-v} r H_0(v/(2r)) dv`, and the integral converges. -/
theorem four_mul_sq_Kker_zero_right_eq (hS : IsStripInterval S) (hb : IsLUB S b) {r : ℝ}
    (hr : 0 < r) :
    IntegrableOn (fun v ↦ Real.exp (-v) * (r * ampH S 0 b (v / (2 * r))))
      {v : ℝ | 2 * b - v / (2 * r) ∈ freq S} ∧
    4 * r ^ 2 * (Kker S 0 (b + r : ℝ) (b + r : ℝ)).re =
      ∫ v in {v : ℝ | 2 * b - v / (2 * r) ∈ freq S},
        Real.exp (-v) * (r * ampH S 0 b (v / (2 * r))) := by
  obtain ⟨h1, h2⟩ := four_mul_Kker_right_eq hS hb ENNReal.zero_ne_top hr
  simp only [mul_left_comm _ r]
  refine ⟨h1.const_mul r, ?_⟩
  rw [integral_const_mul, ← h2, ENNReal.toReal_zero, mul_zero, zero_mul, Real.exp_zero]
  ring

/-! ### The limits of these integrals -/

theorem ampH_at_zero (S : Set ℝ) (lam : ℝ≥0∞) (b : ℝ) :
    ampH S lam b 0 = Real.exp (2 * b ^ 2) / J S lam (2 * b) := by
  rw [ampH, mul_zero, sub_zero, sub_zero]

/-- 817-818: for `0 < λ < ∞`, `H_λ(u) → H_λ(0) = e^{2b²}/J_λ(2b)` as `u ↓ 0`, and
`0 < J_λ(2b) < ∞`. -/
theorem tendsto_ampH_nhdsGT_zero (hS : IsStripInterval S) (hb : IsLUB S b) (h0 : lam ≠ 0)
    (htop : lam ≠ ⊤) : J S lam (2 * b) ≠ 0 ∧ eJ S lam (2 * b) ≠ ⊤ ∧
      Tendsto (ampH S lam b) (𝓝[>] 0) (𝓝 (ampH S lam b 0)) := by
  obtain ⟨hJ, hJt, -⟩ := tail_right_pos hS hb h0 htop
  refine ⟨hJ, hJt, ?_⟩
  obtain ⟨u₀, hu₀, hf⟩ := exists_sub_mem_freq hS hb (sup_mem hS hb)
  have h1 := tendsto_J_sub htop hu₀ hJt (eJ_lt_top hS.measurableSet lam (hf u₀ hu₀ le_rfl)).ne
  have h2 : Tendsto (fun u : ℝ ↦ Real.exp (2 * b ^ 2 - 2 * b * u)) (𝓝[>] 0)
      (𝓝 (Real.exp (2 * b ^ 2 - 2 * b * 0))) :=
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (2 * b ^ 2 - 2 * b * u)).tendsto
      0).mono_left nhdsWithin_le_nhds
  rw [show ampH S lam b 0 = Real.exp (2 * b ^ 2 - 2 * b * 0) / J S lam (2 * b) by
    rw [ampH, sub_zero (2 * b)]]
  exact h2.div h1 hJ

/-- 821-823: `∫_0^{2rL} e^{-v} H_λ(v/(2r)) dv → H_λ(0)` as `r → ∞`, for `0 < λ < ∞`. -/
theorem tendsto_integral_exp_mul_ampH_div (hS : IsStripInterval S) (hb : IsLUB S b)
    (h0 : lam ≠ 0) (htop : lam ≠ ⊤) :
    Tendsto (fun r : ℝ ↦ ∫ v in {v : ℝ | 2 * b - v / (2 * r) ∈ freq S},
      Real.exp (-v) * ampH S lam b (v / (2 * r))) atTop (𝓝 (ampH S lam b 0)) := by
  obtain ⟨hJ, -, h⟩ := tail_right_pos hS hb h0 htop
  have h1 := h.mul_const (ampH S lam b 0)
  rw [one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [← (four_mul_Kker_right_eq hS hb htop hr).2, ampH_at_zero,
    show -2 * lam.toReal * r ^ 2 = -(2 * lam.toReal * r ^ 2) by ring, Real.exp_neg]
  have h2 := (Real.exp_pos (2 * lam.toReal * r ^ 2)).ne'
  have h3 := (Real.exp_pos (2 * b ^ 2)).ne'
  generalize J S lam (2 * b) = j at hJ ⊢
  field_simp

/-- 838: `∫_0^∞ v e^{-v} dv = 1`. -/
theorem integral_mul_exp_neg : ∫ v in Ioi (0 : ℝ), v * Real.exp (-v) = 1 := by
  have h := integral_comp_mul_left_Ioi (fun v : ℝ ↦ v * Real.exp (-v)) 0 two_pos
  have h1 := integral_pow_mul_exp 1
  simp only [pow_one] at h1
  simp only [mul_assoc, mul_zero, smul_eq_mul] at h
  rw [integral_const_mul, h1] at h
  norm_num at h
  linarith

/-- 837-838: `∫_0^{2rL} e^{-v} r H_0(v/(2r)) dv → ∫_0^∞ v e^{-v} dv` as `r → ∞`. -/
theorem tendsto_integral_exp_mul_ampH_zero_div (hS : IsStripInterval S) (hb : IsLUB S b) :
    Tendsto (fun r : ℝ ↦ ∫ v in {v : ℝ | 2 * b - v / (2 * r) ∈ freq S},
      Real.exp (-v) * (r * ampH S 0 b (v / (2 * r)))) atTop
      (𝓝 (∫ v in Ioi (0 : ℝ), v * Real.exp (-v))) := by
  rw [integral_mul_exp_neg]
  refine (tail_right_zero hS hb).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  exact (four_mul_sq_Kker_zero_right_eq hS hb hr).2

/-! ### The total mass -/

/-- 841-845: for `I = [x₀,x₁]` and every `0 ≤ λ ≤ ∞`,
`∫ q_λ = ½ ∫_{2I°} J_λ(t)⁻¹ (∫ e^{2tx-x²} m_λ(x) dx) dt = |I|`; all the integrals converge. -/
theorem integral_Kker_self_eq_integral_freq {x₀ x₁ : ℝ} (h : x₀ < x₁) (lam : ℝ≥0∞) :
    Integrable (fun x : ℝ ↦ (Kker (Icc x₀ x₁) lam x x).re) ∧
    (∀ t ∈ freq (Icc x₀ x₁),
      Integrable fun x : ℝ ↦ Real.exp (2 * t * x - x ^ 2) * mLim (Icc x₀ x₁) lam x) ∧
    IntegrableOn (fun t ↦ 1 / J (Icc x₀ x₁) lam t *
      ∫ x : ℝ, Real.exp (2 * t * x - x ^ 2) * mLim (Icc x₀ x₁) lam x) (freq (Icc x₀ x₁)) ∧
    ∫ x : ℝ, (Kker (Icc x₀ x₁) lam x x).re =
      1 / 2 * ∫ t in freq (Icc x₀ x₁), 1 / J (Icc x₀ x₁) lam t *
        ∫ x : ℝ, Real.exp (2 * t * x - x ^ 2) * mLim (Icc x₀ x₁) lam x ∧
    1 / 2 * ∫ t in freq (Icc x₀ x₁), 1 / J (Icc x₀ x₁) lam t *
        ∫ x : ℝ, Real.exp (2 * t * x - x ^ 2) * mLim (Icc x₀ x₁) lam x = x₁ - x₀ := by
  have hS := isStripInterval_Icc h
  have hE := (isOpen_freq (Icc x₀ x₁)).measurableSet
  have hv : volume (freq (Icc x₀ x₁)) ≠ ⊤ := by simp [freq_Icc]
  have h1 : EqOn (fun t ↦ 1 / J (Icc x₀ x₁) lam t *
      ∫ x : ℝ, Real.exp (2 * t * x - x ^ 2) * mLim (Icc x₀ x₁) lam x) (fun _ ↦ 1)
      (freq (Icc x₀ x₁)) := fun t ht ↦ by
    simp only
    rw [integral_eJ_integrand hS.measurableSet, one_div_mul_cancel (J_pos hS lam ht).ne']
  have h2 : 1 / 2 * ∫ t in freq (Icc x₀ x₁), 1 / J (Icc x₀ x₁) lam t *
      ∫ x : ℝ, Real.exp (2 * t * x - x ^ 2) * mLim (Icc x₀ x₁) lam x = x₁ - x₀ := by
    rw [setIntegral_congr_fun hE h1, setIntegral_const, smul_eq_mul, mul_one, freq_Icc,
      Real.volume_real_Ioo_of_le (by linarith)]
    ring
  obtain ⟨h3, h4⟩ := total_mass h lam
  exact ⟨h3, fun t ht ↦ integrable_eJ_integrand hS.measurableSet
    (eJ_lt_top hS.measurableSet lam ht).ne,
    (integrableOn_const hv).congr_fun h1.symm hE, h4.trans h2.symm, h2⟩

end AKMW.Fourier

end
