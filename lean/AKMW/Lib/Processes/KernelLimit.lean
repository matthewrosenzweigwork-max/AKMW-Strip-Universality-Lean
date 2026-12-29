module

public import AKMW.Lib.Processes.WeightedKernel
public import AKMW.Lib.Processes.WindowLimit

/-!
# Limits of weighted kernels

If the holomorphic factors converge locally uniformly and the weights converge in `L¹_loc` with
local bounds, then the determinants converge in `L¹` on bounded windows with bounds `C^k`
(paper 1634-1649).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

public section

namespace AKMW.Processes

open TauCeti

/-- Weights `m j → M` in `L¹_loc`, locally bounded, and positive semidefinite factors `L j → Λ`
locally uniformly. -/
structure KernelLimit (m : ℕ → ℂ → ℝ) (L : ℕ → ℂ → ℂ → ℂ) (M : ℂ → ℝ) (Λ : ℂ → ℂ → ℂ) : Prop where
  measurable_weight : ∀ᶠ j in atTop, Measurable (m j)
  weight_nonneg : ∀ᶠ j in atTop, ∀ z, 0 ≤ m j z
  measurable_limit : Measurable M
  limit_nonneg : ∀ z, 0 ≤ M z
  continuous_factor : ∀ᶠ j in atTop, Continuous fun x : ℂ × ℂ ↦ L j x.1 x.2
  isPSD : ∀ᶠ j in atTop, IsPSD (L j)
  tendsto_factor :
    TendstoLocallyUniformly (fun j (x : ℂ × ℂ) ↦ L j x.1 x.2) (fun x ↦ Λ x.1 x.2) atTop
  tendsto_weight (C : Set ℂ) (hC : IsCompact C) :
    Tendsto (fun j ↦ ∫⁻ z in C, ‖m j z - M z‖ₑ ∂area) atTop (𝓝 0)
  bound_weight (C : Set ℂ) (hC : IsCompact C) :
    ∃ B : ℝ, ∀ᶠ j in atTop, ∀ᵐ z ∂area.restrict C, m j z ≤ B

/-- An `L¹` limit of functions bounded by `B` is bounded by `B` almost everywhere. -/
theorem ae_le_of_tendsto_lintegral {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ} (hg : Measurable g) {B : ℝ}
    (hf : ∀ᶠ j in atTop, ∀ᵐ x ∂ν, f j x ≤ B)
    (h : Tendsto (fun j ↦ ∫⁻ x, ‖f j x - g x‖ₑ ∂ν) atTop (𝓝 0)) : ∀ᵐ x ∂ν, g x ≤ B := by
  have h1 : ∫⁻ x, ENNReal.ofReal (g x - B) ∂ν ≤ 0 := by
    refine ge_of_tendsto h ?_
    filter_upwards [hf] with j hj
    refine lintegral_mono_ae ?_
    filter_upwards [hj] with x hx
    rw [Real.eNorm_eq_ofReal_abs, abs_sub_comm]
    exact ENNReal.ofReal_le_ofReal ((by linarith : g x - B ≤ g x - f j x).trans (le_abs_self _))
  have h2 := (lintegral_eq_zero_iff (hg.sub_const B).ennreal_ofReal).1 (nonpos_iff_eq_zero.1 h1)
  filter_upwards [h2] with x hx
  have h3 : g x - B ≤ 0 := ENNReal.ofReal_eq_zero.1 hx
  linarith

/-- An almost everywhere property holds for all coordinates almost everywhere. -/
theorem ae_pi_forall {ν : Measure ℂ} [SigmaFinite ν] {p : ℂ → Prop} (h : ∀ᵐ z ∂ν, p z) (k : ℕ) :
    ∀ᵐ z ∂Measure.pi (fun _ : Fin k ↦ ν), ∀ i, p (z i) :=
  eventually_all.2 fun i ↦
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin k ↦ ν) (i := i)).eventually h

/-- Integral of a function of one coordinate against a power of a finite measure. -/
theorem lintegral_pi_eval {ν : Measure ℂ} [IsFiniteMeasure ν] {k : ℕ} (i : Fin k)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z : Fin k → ℂ, f (z i) ∂Measure.pi (fun _ ↦ ν) = ν univ ^ (k - 1) * ∫⁻ x, f x ∂ν := by
  classical
  have h1 : ∫⁻ z : Fin k → ℂ, f (z i) ∂Measure.pi (fun _ ↦ ν) =
      ∫⁻ x, f x ∂(Measure.pi fun _ : Fin k ↦ ν).map (Function.eval i) :=
    (lintegral_map hf (measurable_pi_apply i)).symm
  rw [h1, Measure.pi_map_eval, lintegral_smul_measure, smul_eq_mul, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

/-- Products of `L¹` convergent, uniformly bounded weights converge in `L¹`. -/
theorem tendsto_lintegral_prod_sub {ν : Measure ℂ} [IsFiniteMeasure ν] {m : ℕ → ℂ → ℝ} {M : ℂ → ℝ}
    (hm : ∀ᶠ j in atTop, Measurable (m j)) (hM : Measurable M) {B : ℝ} (hB : 1 ≤ B)
    (hm0 : ∀ᶠ j in atTop, ∀ᵐ z ∂ν, 0 ≤ m j z ∧ m j z ≤ B) (hM0 : ∀ᵐ z ∂ν, 0 ≤ M z ∧ M z ≤ B)
    (h : Tendsto (fun j ↦ ∫⁻ z, ‖m j z - M z‖ₑ ∂ν) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun j ↦ ∫⁻ z : Fin k → ℂ, ‖∏ i, m j (z i) - ∏ i, M (z i)‖ₑ ∂Measure.pi fun _ ↦ ν)
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun j ↦ ENNReal.ofReal (B ^ k) * ((k : ℝ≥0∞) *
      (ν univ ^ (k - 1) * ∫⁻ z, ‖m j z - M z‖ₑ ∂ν))) atTop (𝓝 0) := by
    have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (B ^ k) * ((k : ℝ≥0∞) *
      ν univ ^ (k - 1))) h (.inr (by finiteness))
    rw [mul_zero] at h2
    refine h2.congr fun j ↦ ?_
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hm, hm0] with j hj hj0
  have hd : Measurable fun z ↦ ‖m j z - M z‖ₑ := (hj.sub hM).eNorm
  have h3 : ∀ᵐ z ∂(Measure.pi fun _ : Fin k ↦ ν), ∀ i, (0 ≤ m j (z i) ∧ m j (z i) ≤ B) ∧
      (0 ≤ M (z i) ∧ M (z i) ≤ B) :=
    ae_pi_forall (hj0.and hM0) k
  calc ∫⁻ z : Fin k → ℂ, ‖∏ i, m j (z i) - ∏ i, M (z i)‖ₑ ∂Measure.pi (fun _ ↦ ν)
      ≤ ∫⁻ z : Fin k → ℂ, ENNReal.ofReal (B ^ k) * ∑ i, ‖m j (z i) - M (z i)‖ₑ
          ∂Measure.pi (fun _ ↦ ν) := by
        refine lintegral_mono_ae ?_
        filter_upwards [h3] with z hz
        have h4 := abs_prod_sub_prod_le Finset.univ hB (fun i ↦ (hz i).1) fun i ↦ (hz i).2
        rw [Finset.card_univ, Fintype.card_fin] at h4
        simp only [Real.eNorm_eq_ofReal_abs]
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal h4
    _ = _ := by
        have hdi (i : Fin k) : Measurable fun z : Fin k → ℂ ↦ ‖m j (z i) - M (z i)‖ₑ :=
          hd.comp (measurable_pi_apply i)
        rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ ↦ hdi i),
          lintegral_finsetSum _ fun i _ ↦ hdi i]
        congr 1
        rw [Finset.sum_congr rfl fun i _ ↦ lintegral_pi_eval i hd, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

variable {m : ℕ → ℂ → ℝ} {L : ℕ → ℂ → ℂ → ℂ} {M : ℂ → ℝ} {Λ : ℂ → ℂ → ℂ}

theorem KernelLimit.continuous_limit (h : KernelLimit m L M Λ) :
    Continuous fun x : ℂ × ℂ ↦ Λ x.1 x.2 :=
  h.tendsto_factor.continuous h.continuous_factor.frequently

theorem KernelLimit.isPSD_limit (h : KernelLimit m L M Λ) : IsPSD Λ :=
  isPSD_of_tendsto h.isPSD fun z v ↦
    (tendstoLocallyUniformlyOn_univ.2 h.tendsto_factor).tendsto_at (mem_univ (z, v))

theorem measurable_detK_weightedKernel {m : ℂ → ℝ} {L : ℂ → ℂ → ℂ} (hm : Measurable m)
    (hm0 : ∀ z, 0 ≤ m z) (hL : Continuous fun x : ℂ × ℂ ↦ L x.1 x.2) (k : ℕ) :
    Measurable (detK (weightedKernel m L) k) := by
  have h1 : detK (weightedKernel m L) k = fun z ↦ (∏ i, m (z i)) * detK L k z :=
    funext fun z ↦ detK_weightedKernel hm0 L z
  rw [h1]
  exact (Finset.measurable_fun_prod _ fun i _ ↦ hm.comp (measurable_pi_apply i)).mul
    (continuous_detK hL k).measurable

/-- Convergence of the determinants in `L¹` on bounded windows, with bounds `C^k`. -/
theorem KernelLimit.densityLimit (h : KernelLimit m L M Λ) {P : ℕ → Measure (PointMeasure ℂ)}
    (hP : ∀ᶠ j in atTop, HasDensities (P j) fun k ↦ detK (weightedKernel (m j) (L j)) k) :
    DensityLimit P (fun j k ↦ detK (weightedKernel (m j) (L j)) k)
      fun k ↦ detK (weightedKernel M Λ) k := by
  have hΛ := h.continuous_limit
  -- uniform data on a bounded window
  have key (E : Set ℂ) (hEb : Bornology.IsBounded E) : ∃ B : ℝ, 1 ≤ B ∧
      (∀ᶠ j in atTop, ∀ᵐ z ∂area.restrict E, 0 ≤ m j z ∧ m j z ≤ B) ∧
      (∀ᵐ z ∂area.restrict E, 0 ≤ M z ∧ M z ≤ B) ∧
      Tendsto (fun j ↦ ∫⁻ z in E, ‖m j z - M z‖ₑ ∂area) atTop (𝓝 0) := by
    have hC : IsCompact (closure E) := hEb.isCompact_closure
    obtain ⟨B, hB⟩ := h.bound_weight _ hC
    have h1 := ae_le_of_tendsto_lintegral h.measurable_limit hB (h.tendsto_weight _ hC)
    refine ⟨max B 1, le_max_right _ _, ?_, ?_, ?_⟩
    · filter_upwards [hB, h.weight_nonneg] with j hj hj0
      filter_upwards [ae_restrict_of_ae_restrict_of_subset subset_closure hj] with z hz
      exact ⟨hj0 z, hz.trans (le_max_left _ _)⟩
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset subset_closure h1] with z hz
      exact ⟨h.limit_nonneg z, hz.trans (le_max_left _ _)⟩
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.tendsto_weight _ hC)
        (fun _ ↦ zero_le) fun j ↦ lintegral_mono_set subset_closure
  refine ⟨hP, fun k ↦ measurable_detK_weightedKernel h.measurable_limit h.limit_nonneg hΛ k,
    fun E hE hEb ↦ ?_, fun k E hE hEb ↦ ?_⟩
  · obtain ⟨B, hB1, hmB, hMB, -⟩ := key E hEb
    have hB0 : 0 ≤ B := zero_le_one.trans hB1
    -- bound for the diagonal of the factors
    have hC : IsCompact (closure E) := hEb.isCompact_closure
    have hCC : IsCompact ((fun z : ℂ ↦ (z, z)) '' closure E) :=
      hC.image (continuous_id.prodMk continuous_id)
    obtain ⟨A, hA⟩ := hCC.exists_bound_of_continuousOn hΛ.continuousOn
    have hA' : ∀ᶠ j in atTop, ∀ z ∈ E, (L j z z).re ≤ |A| + 1 := by
      have h1 := Metric.tendstoUniformlyOn_iff.1
        (tendstoLocallyUniformly_iff_forall_isCompact.1 h.tendsto_factor _ hCC) 1 one_pos
      filter_upwards [h1] with j hj z hz
      have h2 := hj (z, z) (mem_image_of_mem _ (subset_closure hz))
      have h3 := hA (z, z) (mem_image_of_mem _ (subset_closure hz))
      rw [dist_comm, dist_eq_norm] at h2
      calc (L j z z).re ≤ ‖L j z z‖ := Complex.re_le_norm _
        _ = ‖Λ z z + (L j z z - Λ z z)‖ := by rw [add_sub_cancel]
        _ ≤ ‖Λ z z‖ + ‖L j z z - Λ z z‖ := norm_add_le _ _
        _ ≤ |A| + 1 := add_le_add (h3.trans (le_abs_self A)) h2.le
    have hA'' : ∀ z ∈ E, (Λ z z).re ≤ |A| + 1 := fun z hz ↦ by
      have h3 := hA (z, z) (mem_image_of_mem _ (subset_closure hz))
      linarith [Complex.re_le_norm (Λ z z), le_abs_self A]
    -- Hadamard's inequality almost everywhere on the window
    have hbd {μ : ℂ → ℝ} {K : ℂ → ℂ → ℂ} (hK : IsPSD K) (hμ : ∀ z, 0 ≤ μ z)
        (h1 : ∀ᵐ z ∂area.restrict E, 0 ≤ μ z ∧ μ z ≤ B) (h2 : ∀ z ∈ E, (K z z).re ≤ |A| + 1)
        (k : ℕ) : ∀ᵐ z ∂(Measure.pi fun _ : Fin k ↦ area).restrict (univ.pi fun _ ↦ E),
          |detK (weightedKernel μ K) k z| ≤ (B * (|A| + 1)) ^ k := by
      rw [Measure.restrict_pi_pi]
      have h3 : ∀ᵐ z ∂(Measure.pi fun _ : Fin k ↦ area.restrict E), ∀ i,
          (0 ≤ μ (z i) ∧ μ (z i) ≤ B) ∧ z i ∈ E :=
        ae_pi_forall (h1.and (ae_restrict_mem hE)) k
      filter_upwards [h3] with z hz
      refine (hK.weightedKernel hμ).abs_detK_le z fun i ↦ ?_
      rw [re_weightedKernel_self hμ]
      exact mul_le_mul (hz i).1.2 (h2 _ (hz i).2) (hK.re_self_nonneg _) hB0
    refine ⟨B * (|A| + 1), by positivity, ?_, hbd h.isPSD_limit h.limit_nonneg hMB hA''⟩
    filter_upwards [h.isPSD, h.weight_nonneg, hmB, hA'] with j h1 h2 h3 h4
    exact hbd h1 h2 h3 h4
  · obtain ⟨B, hB1, hmB, hMB, hmM⟩ := key E hEb
    have hfin : IsFiniteMeasure (area.restrict E) := isFiniteMeasure_restrict.2 (area_lt_top hEb).ne
    rw [Measure.restrict_pi_pi]
    set π := Measure.pi fun _ : Fin k ↦ area.restrict E with hπ
    have hC : IsCompact (univ.pi fun _ : Fin k ↦ closure E) :=
      isCompact_univ_pi fun _ ↦ hEb.isCompact_closure
    have hmem : ∀ᵐ z ∂π, z ∈ univ.pi fun _ : Fin k ↦ closure E := by
      have : ∀ᵐ z ∂π, ∀ i, z i ∈ closure E :=
        ae_pi_forall ((ae_restrict_mem hE).mono fun z hz ↦ subset_closure hz) k
      filter_upwards [this] with z hz i _ using hz i
    have hdc := continuous_detK hΛ k
    obtain ⟨A, hA⟩ := hC.exists_bound_of_continuousOn hdc.continuousOn
    have hd := tendstoLocallyUniformly_iff_forall_isCompact.1
      (tendstoLocallyUniformly_detK h.tendsto_factor hΛ k) _ hC
    -- the determinants of the factors converge in `L¹` of the window
    have h1 : Tendsto (fun j ↦ ∫⁻ z, ‖detK (L j) k z - detK Λ k z‖ₑ ∂π) atTop (𝓝 0) := by
      have h2 : Tendsto (fun j ↦ ∫⁻ z, ‖detK (L j) k z - detK Λ k z‖ₑ ∂π) atTop
          (𝓝 (∫⁻ _, 0 ∂π)) := by
        refine tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ 1) ?_ ?_ ?_ ?_
        · filter_upwards [h.continuous_factor] with j hj
          exact ((continuous_detK hj k).sub hdc).measurable.eNorm
        · filter_upwards [Metric.tendstoUniformlyOn_iff.1 hd 1 one_pos] with j hj
          filter_upwards [hmem] with z hz
          have h3 := hj z hz
          rw [dist_comm, Real.dist_eq] at h3
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal h3.le
        · rw [lintegral_one]; exact measure_ne_top _ _
        · filter_upwards [hmem] with z hz
          have h3 := ((hd.tendsto_at hz).sub_const (detK Λ k z)).eNorm
          simpa using h3
      simpa using h2
    have h2 := tendsto_lintegral_prod_sub h.measurable_weight h.measurable_limit hB1 hmB hMB hmM k
    have h3 : Tendsto (fun j ↦ ENNReal.ofReal (B ^ k) *
        ∫⁻ z, ‖detK (L j) k z - detK Λ k z‖ₑ ∂π + ENNReal.ofReal |A| *
        ∫⁻ z, ‖∏ i, m j (z i) - ∏ i, M (z i)‖ₑ ∂π) atTop (𝓝 0) := by
      have h4 := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (B ^ k)) h1
        (.inr ENNReal.ofReal_ne_top)).add (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal |A|) h2
          (.inr ENNReal.ofReal_ne_top))
      simpa using h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [h.measurable_weight, h.weight_nonneg, hmB, h.continuous_factor]
      with j hj1 hj2 hj3 hj4
    have h5 : Measurable fun z ↦ ‖detK (L j) k z - detK Λ k z‖ₑ :=
      ((continuous_detK hj4 k).sub hdc).measurable.eNorm
    rw [← lintegral_const_mul _ h5, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left (h5.const_mul _)]
    refine lintegral_mono_ae ?_
    have h6 : ∀ᵐ z ∂π, ∀ i, 0 ≤ m j (z i) ∧ m j (z i) ≤ B :=
      ae_pi_forall hj3 k
    filter_upwards [hmem, h6] with z hz hz6
    rw [detK_weightedKernel hj2, detK_weightedKernel h.limit_nonneg]
    set p := ∏ i, m j (z i)
    set q := ∏ i, M (z i)
    have h7 : |p| ≤ B ^ k := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ (hz6 i).1)]
      refine (Finset.prod_le_prod₀ (fun i _ ↦ (hz6 i).1) fun i _ ↦ (hz6 i).2).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h8 : |detK Λ k z| ≤ |A| := (hA z hz).trans (le_abs_self A)
    have h9 : p * detK (L j) k z - q * detK Λ k z =
        p * (detK (L j) k z - detK Λ k z) + (p - q) * detK Λ k z := by ring
    simp only [Real.eNorm_eq_ofReal_abs]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (abs_nonneg A),
      ← ENNReal.ofReal_add (by positivity) (by positivity), h9]
    refine ENNReal.ofReal_le_ofReal ((abs_add_le _ _).trans ?_)
    rw [abs_mul, abs_mul, mul_comm |p - q|]
    exact add_le_add (mul_le_mul_of_nonneg_right h7 (abs_nonneg _))
      (mul_le_mul_of_nonneg_right h8 (abs_nonneg _))

end AKMW.Processes

end
