module

public import AKMW.Lib.Fourier.Tail

/-!
# The one-point function beyond an endpoint: `λ = 0` and the left endpoint (802-805)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Fourier

variable {S : Set ℝ} {lam : ℝ≥0∞} {b : ℝ}

/-! ### `λ = 0` -/

theorem setIntegral_Ioi_J_zero (hb : IsLUB S b) (hbS : b ∈ S) {u : ℝ} (hu : 0 < u) :
    ∫ x in Ioi b, Real.exp (2 * (2 * b - u) * x - 2 * x ^ 2 +
      2 * (1 - (0 : ℝ≥0∞).toReal) * dI S x ^ 2) =
      Real.exp (2 * b ^ 2) * Real.exp (-(2 * b * u)) / (2 * u) := by
  have h1 : ∫ x in Ioi b, Real.exp (2 * (2 * b - u) * x - 2 * x ^ 2 +
      2 * (1 - (0 : ℝ≥0∞).toReal) * dI S x ^ 2) =
      ∫ x in Ioi b, Real.exp (2 * b ^ 2) * Real.exp (-(2 * u) * x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx : b < x := hx
    have h2 := dI_add hb hbS (sub_nonneg.2 hx.le)
    rw [add_sub_cancel] at h2
    rw [h2, ENNReal.toReal_zero, ← Real.exp_add]
    congr 1; ring
  rw [h1, integral_const_mul, integral_exp_mul_Ioi (by linarith)]
  rw [show -(2 * u) * b = -(2 * b * u) by ring]
  field_simp

theorem exists_remainder_le (hS : IsStripInterval S) (hb : IsLUB S b) (hbS : b ∈ S) :
    ∃ u₀ > 0, ∃ C : ℝ, ∀ u, 0 < u → u ≤ u₀ → 2 * b - u ∈ freq S ∧ ∃ R : ℝ, 0 ≤ R ∧ R ≤ C ∧
      J S 0 (2 * b - u) = R + Real.exp (2 * b ^ 2) * Real.exp (-(2 * b * u)) / (2 * u) := by
  obtain ⟨u₀, hu₀, hf⟩ := exists_sub_mem_freq hS hb hbS
  have hi (u : ℝ) (h0 : 0 < u) (h1 : u ≤ u₀) := integrable_J_integrand ENNReal.zero_ne_top
    (eJ_lt_top hS.measurableSet 0 (hf u h0 h1)).ne
  refine ⟨u₀, hu₀, ∫ x in Iic b, Real.exp (2 * u₀ * |b|) *
    Real.exp (2 * (2 * b - u₀) * x - 2 * x ^ 2 + 2 * (1 - (0 : ℝ≥0∞).toReal) * dI S x ^ 2),
    fun u h0 h1 ↦ ⟨hf u h0 h1, _, setIntegral_nonneg measurableSet_Iic
      fun x _ ↦ (Real.exp_pos _).le, setIntegral_mono_on (hi u h0 h1).integrableOn
      ((hi u₀ hu₀ le_rfl).integrableOn.const_mul _) measurableSet_Iic fun x hx ↦ ?_, ?_⟩⟩
  · have hx : x ≤ |b| := le_trans hx (le_abs_self b)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 h1), mul_nonneg h0.le (abs_nonneg b)]
  · rw [J_of_ne_top S ENNReal.zero_ne_top, ← setIntegral_Ioi_J_zero hb hbS h0]
    exact (intervalIntegral.integral_Iic_add_Ioi (hi u h0 h1).integrableOn
      (hi u h0 h1).integrableOn).symm

theorem J_zero_ge (hS : IsStripInterval S) (hb : IsLUB S b) (hbS : b ∈ S) {u : ℝ} (h0 : 0 < u)
    (hf : 2 * b - u ∈ freq S) :
    Real.exp (2 * b ^ 2) * Real.exp (-(2 * b * u)) / (2 * u) ≤ J S 0 (2 * b - u) := by
  rw [J_of_ne_top S ENNReal.zero_ne_top, ← setIntegral_Ioi_J_zero hb hbS h0]
  exact setIntegral_le_integral (integrable_J_integrand ENNReal.zero_ne_top
    (eJ_lt_top hS.measurableSet 0 hf).ne) (ae_of_all _ fun x ↦ (Real.exp_pos _).le)

theorem tail_right_zero (hS : IsStripInterval S) (hb : IsLUB S b) :
    Tendsto (fun r : ℝ ↦ 4 * r ^ 2 * (Kker S 0 (b + r : ℝ) (b + r : ℝ)).re) atTop (𝓝 1) := by
  have hbS : b ∈ S := hS.closed.closure_subset
    (hb.mem_closure (hS.interior.mono interior_subset))
  have hE := Real.exp_pos (2 * b ^ 2)
  set k : ℝ → ℝ := fun u ↦ Real.exp (2 * b ^ 2) * amp S 0 b u / u with hk
  have hm : Measurable k := ((measurable_amp hS.measurableSet 0 b).const_mul _).div measurable_id
  have hbd : ∀ u > 0, |k u| ≤ 2 := by
    intro u hu
    rw [hk]
    simp only
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hE.le (amp_nonneg _ _ _ _)) hu.le), div_le_iff₀ hu]
    by_cases hf : 2 * b - u ∈ freq S
    · have h1 := J_zero_ge hS hb hbS hu hf
      rw [amp_of_mem hf, ← mul_div_assoc, div_le_iff₀ (J_pos hS 0 hf)]
      rw [div_le_iff₀ (by positivity)] at h1
      linarith
    · rw [amp, indicator_of_notMem hf]
      linarith
  have hlim : Tendsto k (𝓝[>] 0) (𝓝 2) := by
    obtain ⟨u₀, hu₀, C, hC⟩ := exists_remainder_le hS hb hbS
    set A : ℝ → ℝ := fun u ↦ Real.exp (2 * b ^ 2) * Real.exp (-(2 * b * u)) with hA
    have hA0 (u : ℝ) : 0 < A u := by positivity
    have hAc : Tendsto A (𝓝[>] 0) (𝓝 (Real.exp (2 * b ^ 2))) := by
      have hc : Continuous A := by fun_prop
      simpa [hA] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hR : Tendsto (fun u ↦ u * J S 0 (2 * b - u) - A u / 2) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun u : ℝ ↦ u * C) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous fun u : ℝ ↦ u * C := by fun_prop
        simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      refine squeeze_zero' ?_ ?_ hid
      · filter_upwards [Ioo_mem_nhdsGT hu₀] with u hu
        obtain ⟨-, R, hR0, -, hJ⟩ := hC u hu.1 hu.2.le
        have hu0 := hu.1.ne'
        have : u * J S 0 (2 * b - u) - A u / 2 = u * R := by
          rw [hJ, hA]; field_simp; ring
        rw [this]
        exact mul_nonneg hu.1.le hR0
      · filter_upwards [Ioo_mem_nhdsGT hu₀] with u hu
        obtain ⟨-, R, -, hR1, hJ⟩ := hC u hu.1 hu.2.le
        have hu0 := hu.1.ne'
        have : u * J S 0 (2 * b - u) - A u / 2 = u * R := by
          rw [hJ, hA]; field_simp; ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hR1 hu.1.le
    have hD : Tendsto (fun u ↦ u * J S 0 (2 * b - u)) (𝓝[>] 0) (𝓝 (Real.exp (2 * b ^ 2) / 2)) := by
      have := hR.add (hAc.div_const 2)
      simpa using this
    have h2 := hAc.div hD (by positivity)
    rw [show Real.exp (2 * b ^ 2) / (Real.exp (2 * b ^ 2) / 2) = 2 by field_simp] at h2
    refine h2.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hu₀] with u hu
    rw [hk, hA]
    simp only [Pi.div_apply]
    rw [amp_of_mem (hC u hu.1 hu.2.le).1, ← mul_div_assoc, div_div, mul_comm u]
  have h := (tendsto_laplace 1 hm hbd hlim).const_mul 2
  have h1 : 2 * ((1 / 2) ^ (1 + 1) * (Nat.factorial 1 : ℝ) * 2) = 1 := by norm_num
  rw [h1] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [Kker_right_eq hb hbS ENNReal.zero_ne_top hr.le]
  have h3 : ∫ u in Ioi 0, u ^ 1 * Real.exp (-(2 * r * u)) * k u =
      Real.exp (2 * b ^ 2) * ∫ u in Ioi 0, Real.exp (-(2 * r * u)) * amp S 0 b u := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu : u ≠ 0 := (show 0 < u from hu).ne'
    rw [hk]
    field_simp
  rw [h3]
  simp only [ENNReal.toReal_zero, mul_zero, zero_mul, Real.exp_zero]
  ring

/-! ### Reflection -/

/-- The reflected set. -/
@[expose] def refl (S : Set ℝ) : Set ℝ := (fun x ↦ -x) '' S

theorem mem_refl {x : ℝ} : x ∈ refl S ↔ -x ∈ S :=
  ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h ↦ ⟨-x, h, neg_neg x⟩⟩

theorem interior_refl : interior (refl S) = refl (interior S) :=
  ((Homeomorph.neg ℝ).image_interior S).symm

theorem isStripInterval_refl (hS : IsStripInterval S) : IsStripInterval (refl S) where
  closed := (Homeomorph.neg ℝ).isClosedMap _ hS.closed
  ordConnected := ⟨fun x hx y hy z hz ↦ mem_refl.2 (hS.ordConnected.out (mem_refl.1 hy)
    (mem_refl.1 hx) ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩)⟩
  interior := by
    rw [interior_refl]
    exact hS.interior.image _

theorem mem_freq_refl {t : ℝ} : t ∈ freq (refl S) ↔ -t ∈ freq S := by
  rw [mem_freq, interior_refl, mem_refl, mem_freq, neg_div]

theorem dI_refl (S : Set ℝ) (x : ℝ) : dI (refl S) (-x) = dI S x :=
  infDist_image (Φ := fun x : ℝ ↦ -x) (Isometry.of_dist_eq fun x y ↦ dist_neg_neg x y)

theorem eJ_refl (S : Set ℝ) (h : lam ≠ ⊤) (t : ℝ) : eJ (refl S) lam (-t) = eJ S lam t := by
  simp only [eJ, h, ite_false]
  rw [← lintegral_neg_eq_self]
  simp only [dI_refl]
  refine lintegral_congr fun x ↦ ?_
  congr 3; ring

theorem J_refl (S : Set ℝ) (h : lam ≠ ⊤) (t : ℝ) : J (refl S) lam (-t) = J S lam t := by
  rw [J, J, eJ_refl S h]

theorem Kker_refl (S : Set ℝ) (h : lam ≠ ⊤) (x : ℝ) :
    (Kker (refl S) lam (-x : ℝ) (-x : ℝ)).re = (Kker S lam x x).re := by
  rw [Kker_self_re, Kker_self_re, ← integral_indicator (isOpen_freq _).measurableSet,
    ← integral_indicator (isOpen_freq _).measurableSet, ← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  have h1 : -t ∈ freq (refl S) ↔ t ∈ freq S := by rw [mem_freq_refl, neg_neg]
  have h2 : diagK (refl S) lam (-x) (-t) = diagK S lam x t := by
    rw [diagK, diagK, J_refl S h, mLim_ofReal_of_ne_top _ h, mLim_ofReal_of_ne_top _ h, dI_refl]
    congr 3 <;> ring
  by_cases ht : t ∈ freq S
  · simp only
    rw [indicator_of_mem ht, indicator_of_mem (h1.2 ht), h2]
  · simp only
    rw [indicator_of_notMem ht, indicator_of_notMem fun h ↦ ht (h1.1 h)]

theorem isLUB_refl (hb : IsGLB S b) : IsLUB (refl S) (-b) :=
  ⟨fun x hx ↦ le_neg.1 (hb.1 (mem_refl.1 hx)), fun y hy ↦ neg_le.1 (hb.2 fun x hx ↦
    neg_le.1 (hy (mem_refl.2 (by rwa [neg_neg]))))⟩

theorem tail_left_pos (hS : IsStripInterval S) (hb : IsGLB S b) (h0 : lam ≠ 0) (htop : lam ≠ ⊤) :
    J S lam (2 * b) ≠ 0 ∧ eJ S lam (2 * b) ≠ ⊤ ∧
    Tendsto (fun r : ℝ ↦ (Kker S lam (b - r : ℝ) (b - r : ℝ)).re /
      (Real.exp (2 * b ^ 2) / (4 * J S lam (2 * b)) *
        (Real.exp (-2 * lam.toReal * r ^ 2) / r))) atTop (𝓝 1) := by
  have h := tail_right_pos (isStripInterval_refl hS) (isLUB_refl hb) h0 htop
  have h1 (r : ℝ) : -b + r = -(b - r) := by ring
  simp only [mul_neg, neg_sq, J_refl S htop, eJ_refl S htop, h1, Kker_refl S htop] at h
  simpa only [neg_mul] using h

theorem tail_left_zero (hS : IsStripInterval S) (hb : IsGLB S b) :
    Tendsto (fun r : ℝ ↦ 4 * r ^ 2 * (Kker S 0 (b - r : ℝ) (b - r : ℝ)).re) atTop (𝓝 1) := by
  have h := tail_right_zero (isStripInterval_refl hS) (isLUB_refl hb)
  have h1 (r : ℝ) : -b + r = -(b - r) := by ring
  simpa only [h1, Kker_refl S ENNReal.zero_ne_top] using h

end AKMW.Fourier

end
