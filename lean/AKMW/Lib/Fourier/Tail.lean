module

public import AKMW.Lib.Fourier.Mass
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The one-point function beyond an endpoint: Laplace asymptotics (794-805)

With `b = sup S`, `t = 2b - u`, the diagonal of the kernel at `b + r` is a Laplace integral in `u`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Fourier

variable {S : Set ℝ} {lam : ℝ≥0∞} {b : ℝ}

/-! ### A Laplace limit -/

theorem integral_pow_mul_exp (n : ℕ) :
    ∫ v in Ioi (0 : ℝ), v ^ n * Real.exp (-(2 * v)) = (1 / 2) ^ (n + 1) * n.factorial := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := n + 1) (r := 2) (by positivity) two_pos
  rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right] at h
  simp only [Real.rpow_natCast] at h
  rw [h]
  norm_cast

theorem integrableOn_pow_mul_exp (n : ℕ) :
    IntegrableOn (fun v : ℝ ↦ v ^ n * Real.exp (-(2 * v))) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_pow_mul_exp]
  positivity

/-- `r^{n+1} ∫_0^∞ u^n e^{-2ru} k(u) du → L n! / 2^{n+1}` for bounded `k` with `k(0+) = L`. -/
theorem tendsto_laplace (n : ℕ) {k : ℝ → ℝ} (hk : Measurable k) {M L : ℝ}
    (hM : ∀ u > 0, |k u| ≤ M) (hL : Tendsto k (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r : ℝ ↦ r ^ (n + 1) * ∫ u in Ioi 0, u ^ n * Real.exp (-(2 * r * u)) * k u) atTop
      (𝓝 ((1 / 2) ^ (n + 1) * n.factorial * L)) := by
  have key : Tendsto (fun r : ℝ ↦ ∫ v in Ioi 0, v ^ n * Real.exp (-(2 * v)) * k (r⁻¹ * v)) atTop
      (𝓝 (∫ v in Ioi 0, v ^ n * Real.exp (-(2 * v)) * L)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun v ↦ v ^ n * Real.exp (-(2 * v)) * M) ?_ ?_ ((integrableOn_pow_mul_exp n).mul_const _) ?_
    · exact Eventually.of_forall fun r ↦ (by fun_prop : Measurable _).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv : 0 < v := hv
      rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      gcongr
      exact hM _ (by positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      refine (hL.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)).const_mul _
      · simpa using tendsto_inv_atTop_zero.mul_const v
      · filter_upwards [eventually_gt_atTop 0] with r hr
        exact mul_pos (inv_pos.2 hr) hv
  rw [integral_mul_const, integral_pow_mul_exp] at key
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have h := integral_comp_mul_left_Ioi'
    (fun u ↦ u ^ n * Real.exp (-(2 * r * u)) * k u) 0 (inv_pos.2 hr)
  rw [mul_zero, smul_eq_mul] at h
  rw [← h, ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  have hr' := hr.ne'
  simp only
  rw [show 2 * r * (r⁻¹ * v) = 2 * v by field_simp, mul_pow, inv_pow, pow_succ]
  field_simp

/-! ### Geometry near the endpoint -/

theorem dI_add (hb : IsLUB S b) (hbS : b ∈ S) {r : ℝ} (hr : 0 ≤ r) : dI S (b + r) = r := by
  refine le_antisymm ((dI_le hbS _).trans (by simp [abs_of_nonneg hr])) ?_
  refine (le_infDist ⟨b, hbS⟩).2 fun y hy ↦ ?_
  have := hb.1 hy
  rw [Real.dist_eq]
  exact le_trans (by linarith) (le_abs_self _)

theorem freq_subset_Iio (hb : IsLUB S b) : freq S ⊆ Iio (2 * b) := fun t ht ↦ by
  have h1 : t / 2 ∈ interior (Iic b) := interior_mono (fun _ h ↦ hb.1 h) (mem_freq.1 ht)
  rw [interior_Iic, mem_Iio] at h1
  rw [mem_Iio]; linarith

theorem exists_sub_mem_freq (hS : IsStripInterval S) (hb : IsLUB S b) (hbS : b ∈ S) :
    ∃ u₀ > 0, ∀ u, 0 < u → u ≤ u₀ → 2 * b - u ∈ freq S := by
  obtain ⟨m, hm⟩ := hS.interior
  have hmb : m < b := by
    have : m ∈ interior (Iic b) := interior_mono (fun _ h ↦ hb.1 h) hm
    rwa [interior_Iic] at this
  have hsub : Ioo m b ⊆ interior S := interior_maximal
    (Ioo_subset_Icc_self.trans (hS.ordConnected.out (interior_subset hm) hbS)) isOpen_Ioo
  refine ⟨b - m, by linarith, fun u h0 h1 ↦ mem_freq.2 (hsub ⟨?_, ?_⟩)⟩ <;> linarith

/-! ### The diagonal as a Laplace integral -/

/-- The amplitude `e^{-2bu} / J_λ(2b - u)`. -/
@[expose] noncomputable def amp (S : Set ℝ) (lam : ℝ≥0∞) (b u : ℝ) : ℝ :=
  (freq S).indicator (fun t ↦ Real.exp (-(2 * b * u)) / J S lam t) (2 * b - u)

theorem measurable_amp (hS : MeasurableSet S) (lam : ℝ≥0∞) (b : ℝ) : Measurable (amp S lam b) := by
  have h1 : amp S lam b = ((fun u ↦ 2 * b - u) ⁻¹' freq S).indicator
      fun u ↦ Real.exp (-(2 * b * u)) / J S lam (2 * b - u) := by
    funext u
    rfl
  rw [h1]
  have hJ := measurable_J hS lam
  exact Measurable.indicator (by fun_prop)
    ((by fun_prop : Measurable fun u : ℝ ↦ 2 * b - u) (isOpen_freq S).measurableSet)

theorem amp_of_mem {u : ℝ} (h : 2 * b - u ∈ freq S) :
    amp S lam b u = Real.exp (-(2 * b * u)) / J S lam (2 * b - u) := indicator_of_mem h _

theorem amp_nonneg (S : Set ℝ) (lam : ℝ≥0∞) (b u : ℝ) : 0 ≤ amp S lam b u :=
  indicator_nonneg (fun _ _ ↦ div_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg) _

theorem exists_amp_le (hS : IsStripInterval S) (lam : ℝ≥0∞) (b : ℝ) :
    ∃ M : ℝ, ∀ u, amp S lam b u ≤ M := by
  obtain ⟨c, hc, h⟩ := exists_le_J hS
  refine ⟨c⁻¹, fun u ↦ ?_⟩
  by_cases hu : 2 * b - u ∈ freq S
  · rw [amp_of_mem hu, div_le_iff₀ (J_pos hS lam hu)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h lam _ hu) (inv_pos.2 hc).le)
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    refine Real.exp_le_exp.2 ?_
    nlinarith [sq_nonneg (2 * b), sq_nonneg u]
  · rw [amp, indicator_of_notMem hu]
    exact (inv_pos.2 hc).le

theorem Kker_right_eq (hb : IsLUB S b) (hbS : b ∈ S) (h : lam ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) :
    (Kker S lam (b + r : ℝ) (b + r : ℝ)).re =
      Real.exp (2 * b ^ 2) / 2 * Real.exp (-2 * lam.toReal * r ^ 2) *
        ∫ u in Ioi 0, Real.exp (-(2 * r * u)) * amp S lam b u := by
  rw [Kker_self_re, ← integral_indicator (isOpen_freq S).measurableSet,
    ← integral_sub_left_eq_self _ volume (2 * b), ← integral_const_mul,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only
  by_cases hu : 2 * b - u ∈ freq S
  · have hu0 : u ∈ Ioi 0 := by
      have := freq_subset_Iio hb hu
      rw [mem_Iio] at this
      rw [mem_Ioi]; linarith
    rw [indicator_of_mem hu, indicator_of_mem hu0, amp_of_mem hu, diagK,
      mLim_ofReal_of_ne_top S h, dI_add hb hbS hr, ← Real.exp_add, mul_inv]
    have : Real.exp (2 * (2 * b - u) * (b + r) - (b + r) ^ 2 +
        (-(b + r) ^ 2 + 2 * (1 - lam.toReal) * r ^ 2)) =
        Real.exp (2 * b ^ 2) * Real.exp (-2 * lam.toReal * r ^ 2) *
          (Real.exp (-(2 * r * u)) * Real.exp (-(2 * b * u))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [this]
    ring
  · have h0 : amp S lam b u = 0 := indicator_of_notMem hu _
    rw [indicator_of_notMem hu]
    simp only [indicator, h0, mul_zero, ite_self]

/-! ### `0 < λ < ∞` -/

theorem integrable_J_integrand (h : lam ≠ ⊤) {t : ℝ} (ht : eJ S lam t ≠ ⊤) :
    Integrable fun x : ℝ ↦ Real.exp (2 * t * x - 2 * x ^ 2 + 2 * (1 - lam.toReal) * dI S x ^ 2) := by
  have := continuous_dI S
  refine ⟨(by fun_prop : Continuous _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ (Real.exp_pos _).le)]
  simpa only [eJ, h, ite_false] using ht.lt_top

theorem tendsto_J_sub (h : lam ≠ ⊤) {u₀ : ℝ} (hu₀ : 0 < u₀) (h1 : eJ S lam (2 * b) ≠ ⊤)
    (h2 : eJ S lam (2 * b - u₀) ≠ ⊤) :
    Tendsto (fun u ↦ J S lam (2 * b - u)) (𝓝[>] 0) (𝓝 (J S lam (2 * b))) := by
  have := continuous_dI S
  simp only [J_of_ne_top S h]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    ((integrable_J_integrand h h1).add (integrable_J_integrand h h2)) ?_
  · exact Eventually.of_forall fun u ↦ (by fun_prop : Continuous _).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT hu₀] with u hu
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
    rcases le_total 0 x with hx | hx
    · refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      nlinarith [mul_nonneg hu.1.le hx]
    · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 ?_)
      nlinarith [mul_nonneg (sub_nonneg.2 hu.2.le) (neg_nonneg.2 hx)]
  · refine ae_of_all _ fun x ↦ ?_
    have hc : Continuous fun u : ℝ ↦
        Real.exp (2 * (2 * b - u) * x - 2 * x ^ 2 + 2 * (1 - lam.toReal) * dI S x ^ 2) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem tail_right_pos (hS : IsStripInterval S) (hb : IsLUB S b) (h0 : lam ≠ 0) (htop : lam ≠ ⊤) :
    J S lam (2 * b) ≠ 0 ∧ eJ S lam (2 * b) ≠ ⊤ ∧
    Tendsto (fun r : ℝ ↦ (Kker S lam (b + r : ℝ) (b + r : ℝ)).re /
      (Real.exp (2 * b ^ 2) / (4 * J S lam (2 * b)) *
        (Real.exp (-2 * lam.toReal * r ^ 2) / r))) atTop (𝓝 1) := by
  have hbS : b ∈ S := hS.closed.closure_subset
    (hb.mem_closure (hS.interior.mono interior_subset))
  have hJt : eJ S lam (2 * b) ≠ ⊤ := (eJ_lt_top_of_mem hS.measurableSet h0 hbS).ne
  have hJ : J S lam (2 * b) ≠ 0 :=
    (ENNReal.toReal_pos (eJ_pos_of_mem hS lam hbS).ne' hJt).ne'
  refine ⟨hJ, hJt, ?_⟩
  obtain ⟨u₀, hu₀, hf⟩ := exists_sub_mem_freq hS hb hbS
  obtain ⟨M, hM⟩ := exists_amp_le hS lam b
  have hlim : Tendsto (amp S lam b) (𝓝[>] 0) (𝓝 (J S lam (2 * b))⁻¹) := by
    have h1 := tendsto_J_sub htop hu₀ hJt
      (eJ_lt_top hS.measurableSet lam (hf u₀ hu₀ le_rfl)).ne
    have hc : Continuous fun u : ℝ ↦ Real.exp (-(2 * b * u)) := by fun_prop
    have h2 := ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).div h1 hJ
    rw [mul_zero, neg_zero, Real.exp_zero, one_div] at h2
    refine h2.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hu₀] with u hu
    exact (amp_of_mem (hf u hu.1 hu.2.le)).symm
  have h := (tendsto_laplace 0 (measurable_amp hS.measurableSet lam b)
    (fun u _ ↦ by rw [abs_of_nonneg (amp_nonneg _ _ _ _)]; exact hM u) hlim).const_mul
      (2 * J S lam (2 * b))
  have h1 : 2 * J S lam (2 * b) * ((1 / 2) ^ (0 + 1) * (Nat.factorial 0 : ℝ) *
      (J S lam (2 * b))⁻¹) = 1 := by
    simp; field_simp
  rw [h1] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [Kker_right_eq hb hbS htop hr.le]
  simp only [pow_zero, one_mul, zero_add, pow_one]
  have e1 := (Real.exp_pos (2 * b ^ 2)).ne'
  have e2 := (Real.exp_pos (-2 * lam.toReal * r ^ 2)).ne'
  field_simp
  ring

end AKMW.Fourier

end
