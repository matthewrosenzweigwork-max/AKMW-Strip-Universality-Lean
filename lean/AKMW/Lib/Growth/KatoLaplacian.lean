module

public import AKMW.Lib.Growth.Kato
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# `Δ₀ v ≥ -ρ` for the truncation (paper 1152-1167)

The test functions are `ψ_ε = φ v / (v + ε)` with `φ ≥ 0` smooth, and `ε → 0`.
-/

open MeasureTheory Filter Topology Set Metric Complex TopologicalSpace
open scoped ENNReal NNReal ContDiff Gradient Distributions RealInnerProductSpace

public section

namespace AKMW.Growth.Truncated

variable {O : Set ℂ} {w v ρ φ : ℂ → ℝ} {K : ℝ≥0} {ε : ℝ}

theorem abs_ratio_sub_le (hε : 0 < ε) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a / (a + ε) - b / (b + ε)| ≤ ε⁻¹ * |a - b| := by
  have h1 : a / (a + ε) - b / (b + ε) = ε / ((a + ε) * (b + ε)) * (a - b) := by
    field_simp; ring
  rw [h1, abs_mul, abs_of_nonneg (by positivity)]
  gcongr
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hε]
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hε.le, mul_nonneg hb hε.le]

theorem ratio_nonneg (h : Truncated O w v ρ K) (hε : 0 < ε) (z : ℂ) : 0 ≤ v z / (v z + ε) :=
  div_nonneg (h.v_nonneg z) (by linarith [h.v_nonneg z])

theorem ratio_le_one (h : Truncated O w v ρ K) (hε : 0 < ε) (z : ℂ) : v z / (v z + ε) ≤ 1 :=
  div_le_one_of_le₀ (by linarith) (by linarith [h.v_nonneg z])

/-- The test function `ψ_ε` is Lipschitz. -/
theorem lipschitz_test (h : Truncated O w v ρ K) (hε : 0 < ε) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    ∃ L : ℝ≥0, LipschitzWith L fun z ↦ φ z * (v z / (v z + ε)) := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hφ (by simp)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hφ.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨L + M.toNNReal * (ε⁻¹.toNNReal * K), LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have h1 := hL.dist_le_mul x y
  have h2 := h.lip.dist_le_mul x y
  rw [Real.dist_eq] at h1 h2 ⊢
  have h3 := abs_ratio_sub_le hε (h.v_nonneg x) (h.v_nonneg y)
  have h4 : φ x * (v x / (v x + ε)) - φ y * (v y / (v y + ε)) =
      (φ x - φ y) * (v x / (v x + ε)) + φ y * (v x / (v x + ε) - v y / (v y + ε)) := by ring
  rw [h4]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (h.ratio_nonneg hε x)]
  have h5 : |φ x - φ y| * (v x / (v x + ε)) ≤ L * dist x y :=
    (mul_le_of_le_one_right (abs_nonneg _) (h.ratio_le_one hε x)).trans h1
  have h6 : |φ y| * |v x / (v x + ε) - v y / (v y + ε)| ≤ M * (ε⁻¹ * (K * dist x y)) := by
    have : |φ y| ≤ M := hM y
    have h7 : (0 : ℝ) ≤ ε⁻¹ := (inv_pos.2 hε).le
    gcongr
    exact h3.trans (by gcongr)
  calc _ ≤ L * dist x y + M * (ε⁻¹ * (K * dist x y)) := add_le_add h5 h6
    _ = _ := by
      rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ hM0,
        Real.coe_toNNReal _ (inv_pos.2 hε).le]
      ring

/-- The pointwise inequality behind (1152-1155): the term with `|∇v|²` has a sign. -/
theorem le_fderiv_test (h : Truncated O w v ρ K) (hε : 0 < ε) (hφ : ContDiff ℝ ∞ φ)
    (h0 : ∀ z, 0 ≤ φ z) {z : ℂ} (hzO : z ∈ O) (hd : DifferentiableAt ℝ v z) :
    v z / (v z + ε) * fderiv ℝ φ z (∇ v z) ≤
      fderiv ℝ (fun z ↦ φ z * (v z / (v z + ε))) z (∇ w z) := by
  have hv := h.v_nonneg z
  have hne : v z + ε ≠ 0 := by positivity
  have h1 : HasFDerivAt (fun z ↦ v z / (v z + ε)) ((ε / (v z + ε) ^ 2) • fderiv ℝ v z) z := by
    have h2 : HasDerivAt (fun t : ℝ ↦ t / (t + ε)) (ε / (v z + ε) ^ 2) (v z) := by
      have h3 := HasDerivAt.fun_div (hasDerivAt_id' (v z)) ((hasDerivAt_id' (v z)).add_const ε) hne
      convert h3 using 1
      ring
    exact h2.comp_hasFDerivAt z hd.hasFDerivAt
  have h2 : fderiv ℝ (fun z ↦ φ z * (v z / (v z + ε))) z = _ :=
    ((hφ.differentiable (by simp) z).hasFDerivAt.mul h1).fderiv
  rw [h2]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, h.fderiv_v_gradient_w hzO]
  have h3 : v z / (v z + ε) * fderiv ℝ φ z (∇ w z) = v z / (v z + ε) * fderiv ℝ φ z (∇ v z) := by
    rcases hv.eq_or_lt with h4 | h4
    · rw [← h4]; simp
    · rw [gradient, gradient, h.fderiv_eq hzO h4]
  rw [h3]
  have h5 : 0 ≤ φ z * (ε / (v z + ε) ^ 2 * ‖fderiv ℝ v z‖ ^ 2) :=
    mul_nonneg (h0 z) (by positivity)
  linarith

theorem integrable_fderiv_apply (_h : Truncated O w v ρ K) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : Integrable fun z ↦ ‖fderiv ℝ φ z‖ * K :=
  (((hφ.continuous_fderiv (by simp)).norm.integrable_of_hasCompactSupport
    (hc.fderiv (𝕜 := ℝ)).norm).mul_const _)

theorem measurable_gradient (f : ℂ → ℝ) : Measurable (∇ f) :=
  (InnerProductSpace.toDual ℝ ℂ).symm.continuous.measurable.comp (measurable_fderiv ℝ f)

theorem measurable_pairing (hφ : ContDiff ℝ ∞ φ) (v : ℂ → ℝ) :
    Measurable fun z ↦ fderiv ℝ φ z (∇ v z) := by
  have h1 : Continuous fun p : (ℂ →L[ℝ] ℝ) × ℂ ↦ p.1 p.2 := by fun_prop
  exact h1.measurable.comp ((hφ.continuous_fderiv (by simp)).measurable.prodMk
    (measurable_gradient v))

/-- `∫ ∇v · ∇φ ≤ ∫ ρ φ` for nonnegative test functions. -/
theorem integral_fderiv_gradient_le (h : Truncated O w v ρ K) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (h0 : ∀ z, 0 ≤ φ z) :
    ∫ z, fderiv ℝ φ z (∇ v z) ≤ ∫ z, ρ z * φ z := by
  have hgle : ∀ z, |fderiv ℝ φ z (∇ v z)| ≤ ‖fderiv ℝ φ z‖ * K := fun z ↦
    ((fderiv ℝ φ z).le_opNorm _).trans (by gcongr; rw [norm_gradient]; exact h.norm_fderiv_le z)
  have hdom := h.integrable_fderiv_apply hφ hc
  -- the inequality for fixed `ε`
  have key : ∀ ε : ℝ, 0 < ε →
      ∫ z, v z / (v z + ε) * fderiv ℝ φ z (∇ v z) ≤ ∫ z, ρ z * φ z := by
    intro ε hε
    obtain ⟨L, hL⟩ := h.lipschitz_test hε hφ hc
    have hsub : tsupport (fun z ↦ φ z * (v z / (v z + ε))) ⊆ tsupport v := by
      refine closure_mono fun z hz hz' ↦ hz ?_
      simp only [hz', zero_div, mul_zero]
    have hcψ : HasCompactSupport fun z ↦ φ z * (v z / (v z + ε)) :=
      h.compact.of_isClosed_subset (isClosed_tsupport _) hsub
    have hψ0 : ∀ z, 0 ≤ φ z * (v z / (v z + ε)) := fun z ↦
      mul_nonneg (h0 z) (h.ratio_nonneg hε z)
    have h1 := h.test hL hcψ (hsub.trans h.supp) hψ0
    have h2 : ∫ z in O, ρ z * (φ z * (v z / (v z + ε))) ≤ ∫ z, ρ z * φ z := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hz (h.supp (hsub h')), mul_zero]]
      refine integral_mono_ae (h.integrable_rho_mul hL.continuous hcψ)
        (h.integrable_rho_mul hφ.continuous hc) ?_
      filter_upwards [h.nonneg] with z hz
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (h0 z) (h.ratio_le_one hε z)) hz
    have h3 : ∫ z, v z / (v z + ε) * fderiv ℝ φ z (∇ v z) =
        ∫ z in O, v z / (v z + ε) * fderiv ℝ φ z (∇ v z) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hz (h.supp h')]; simp).symm
    rw [h3]
    refine le_trans ?_ (h1.trans h2)
    have hm : Measurable fun z ↦ v z / (v z + ε) :=
      h.lip.continuous.measurable.div (h.lip.continuous.measurable.add_const ε)
    refine setIntegral_mono_ae_restrict ?_ ?_ ?_
    · refine (hdom.mono' (hm.mul (measurable_pairing hφ v)).aestronglyMeasurable
        (.of_forall fun z ↦ ?_)).integrableOn
      change ‖v z / (v z + ε) * fderiv ℝ φ z (∇ v z)‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.ratio_nonneg hε z)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (h.ratio_le_one hε z)).trans (hgle z)
    · -- integrability of the tested flux
      have hF : LocallyIntegrableOn (∇ w) O volume :=
        h.continuousOn_gradient.locallyIntegrableOn h.isOpen.measurableSet
      have hS : IsCompact (tsupport v) := h.compact
      have hFi : IntegrableOn (fun z ↦ (L : ℝ) * ‖∇ w z‖) (tsupport v) volume :=
        ((hF.integrableOn_compact_subset h.supp hS).norm).const_mul _
      have hi : IntegrableOn (fun z ↦ fderiv ℝ (fun z ↦ φ z * (v z / (v z + ε))) z (∇ w z))
          (tsupport v) volume := by
        refine hFi.mono' ?_ (.of_forall fun z ↦ ?_)
        · have h4 : Continuous fun p : (ℂ →L[ℝ] ℝ) × ℂ ↦ p.1 p.2 := by fun_prop
          exact (h4.measurable.comp ((measurable_fderiv ℝ _).prodMk
            (measurable_gradient w))).aestronglyMeasurable
        · refine ((fderiv ℝ _ z).le_opNorm _).trans ?_
          gcongr
          exact norm_fderiv_le_of_lipschitz ℝ hL
      refine ((integrableOn_iff_integrable_of_support_subset fun z hz ↦ ?_).1 hi).integrableOn
      by_contra hcon
      refine hz ?_
      simp only
      rw [fderiv_of_notMem_tsupport ℝ fun h' ↦ hcon (hsub h')]
      simp
    · filter_upwards [ae_restrict_of_ae h.lip.ae_differentiableAt,
        ae_restrict_mem h.isOpen.measurableSet] with z hz hzO
      exact h.le_fderiv_test hε hφ h0 hzO hz
  -- the limit `ε → 0`
  have hlim : Tendsto (fun n : ℕ ↦ ∫ z, v z / (v z + 1 / ((n : ℝ) + 1)) * fderiv ℝ φ z (∇ v z))
      atTop (𝓝 (∫ z, fderiv ℝ φ z (∇ v z))) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖fderiv ℝ φ z‖ * K)
      (fun n ↦ ?_) hdom (fun n ↦ .of_forall fun z ↦ ?_) (.of_forall fun z ↦ ?_)
    · exact ((h.lip.continuous.measurable.div (h.lip.continuous.measurable.add_const _)).mul
        (measurable_pairing hφ v)).aestronglyMeasurable
    · have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.ratio_nonneg hε z)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (h.ratio_le_one hε z)).trans (hgle z)
    · rcases (h.v_nonneg z).eq_or_lt with h1 | h1
      · have : ∇ v z = 0 := by rw [gradient, h.fderiv_eq_zero h1.symm, map_zero]
        simp [this]
      · have h2 : Tendsto (fun n : ℕ ↦ v z / (v z + 1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
          have h3 : Tendsto (fun n : ℕ ↦ v z / (v z + 1 / ((n : ℝ) + 1))) atTop
              (𝓝 (v z / (v z + 0))) :=
            tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
              (by rw [add_zero]; exact h1.ne')
          rwa [add_zero, div_self h1.ne'] at h3
        simpa using h2.mul_const (fderiv ℝ φ z (∇ v z))
  exact le_of_tendsto' hlim fun n ↦ key _ (by positivity)

/-- `Δ₀ v ≥ -ρ` in distributions on the plane (1152-1167), for Lebesgue measure. -/
theorem laplacian_ge (h : Truncated O w v ρ K) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (h0 : ∀ z, 0 ≤ φ z) :
    ∫ z, -ρ z * φ z ≤ ∫ z, v z * (Laplacian.laplacian φ : ℂ → ℝ) z := by
  have hw : TauCeti.HasWeakFDerivOn volume ⊤ v (fderiv ℝ v) :=
    h.lip.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv
  have h1 : ∫ z, (Laplacian.laplacian φ : ℂ → ℝ) z • v z = -∫ z, fderiv ℝ v z (∇ φ z) :=
    hw.integral_laplacian_smul_eq_neg_integral_apply_gradient
      (⟨φ, hφ, hc, subset_univ _⟩ : 𝓓((⊤ : Opens ℂ), ℝ))
  simp only [smul_eq_mul, mul_comm _ (v _)] at h1
  have h2 := h.integral_fderiv_gradient_le hφ hc h0
  simp only [fderiv_apply_gradient_comm φ v] at h2
  rw [h1]
  simp only [neg_mul, integral_neg]
  linarith

end AKMW.Growth.Truncated

end
