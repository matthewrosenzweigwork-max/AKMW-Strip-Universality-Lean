module

public import AKMW.Lib.Dbar.SubharmonicRep
public import AKMW.Lib.Dbar.PrintedAdjoint
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Convolution with a radial approximate identity (1414-1419)

"In the general case, we convolve `Φ` with a smooth nonnegative radial approximate identity of compact
support at scales decreasing to zero. By monotonicity of the circular averages, the resulting `Φ_j`
decrease pointwise to `Φ`. For `j` large they satisfy the same lower bound on `Δ₀Φ_j` in a smaller
neighborhood of `supp h`." The density here is any smooth radial one, not the one of `moll`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ContDiff Convolution

public section

namespace AKMW.Dbar

open AKMW.Limit

variable {Φ ρ : ℂ → ℝ} {z : ℂ} {ε ε₁ ε₂ r c : ℝ} {U K : Set ℂ}

/-- A smooth nonnegative radial density of compact support. -/
structure IsDensity (ρ : ℂ → ℝ) : Prop extends IsRadial ρ where
  smooth : ContDiff ℝ ∞ ρ
  integral_eq_one : ∫ t, ρ t = 1

/-- Such densities exist, with support in the closed unit disc. -/
theorem exists_isDensity : ∃ ρ : ℂ → ℝ, IsDensity ρ ∧ ∀ t, 1 ≤ ‖t‖ → ρ t = 0 := by
  set f : ℂ → ℝ := fun t ↦ Real.smoothTransition (1 - ‖t‖ ^ 2) with hf
  have hfs : ContDiff ℝ ∞ f :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hf0 : ∀ t, 0 ≤ f t := fun t ↦ Real.smoothTransition.nonneg _
  have hft : ∀ t : ℂ, 1 ≤ ‖t‖ → f t = 0 := fun t ht ↦
    Real.smoothTransition.zero_of_nonpos (by nlinarith)
  have hfc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 1) fun t ht ↦ by
      rw [mem_closedBall_zero_iff]
      by_contra hcon
      exact ht (hft t (not_le.1 hcon).le)
  have hI : 0 < ∫ t, f t := by
    refine (hfs.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hfc hf0 (x := 0) ?_)
    simp [hf]
  refine ⟨fun t ↦ (∫ t, f t)⁻¹ * f t, ⟨⟨continuous_const.mul hfs.continuous,
    fun t ↦ mul_nonneg (inv_nonneg.2 hI.le) (hf0 t), hfc.mul_left, fun s t h ↦ ?_⟩,
    contDiff_const.mul hfs, ?_⟩, fun t ht ↦ by simp only [hft t ht, mul_zero]⟩
  · simp only [hf, h]
  · rw [integral_const_mul, inv_mul_cancel₀ hI.ne']

/-- `ε⁻² ρ(w / ε)`. -/
@[expose] noncomputable def scaled (ρ : ℂ → ℝ) (ε : ℝ) (w : ℂ) : ℝ := (ε ^ 2)⁻¹ * ρ ((ε : ℂ)⁻¹ * w)

theorem IsDensity.contDiff_scaled (H : IsDensity ρ) (ε : ℝ) : ContDiff ℝ ∞ (scaled ρ ε) :=
  contDiff_const.mul (H.smooth.comp (contDiff_const.mul contDiff_id))

theorem IsRadial.scaled_nonneg (H : IsRadial ρ) (ε : ℝ) (w : ℂ) : 0 ≤ scaled ρ ε w :=
  mul_nonneg (by positivity) (H.nonneg _)

theorem chart_zero_eq (ε : ℝ) (t : ℂ) : chart 0 ε 0 t = ε * t := by
  simp only [chart, ofReal_zero, zero_mul, exp_zero, mul_one, zero_add]

/-- The convolution with `ε⁻² ρ(· / ε)` in the coordinate of `ρ`. -/
theorem integral_scaled_mul (ρ : ℂ → ℝ) (hε : ε ≠ 0) (f : ℂ → ℝ) :
    ∫ w, scaled ρ ε w * f w = ∫ t, ρ t * f (ε * t) := by
  rw [← integral_chart (a := 0) (s := ε) (θ := 0) hε, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [chart_zero_eq, scaled]
  rw [inv_mul_cancel_left₀ (ofReal_ne_zero.2 hε)]
  field_simp

theorem conv_scaled (ρ Φ : ℂ → ℝ) (hε : ε ≠ 0) (z : ℂ) :
    (scaled ρ ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ) z = radMean ρ Φ z ε := by
  rw [convolution_def]
  exact integral_scaled_mul ρ hε fun w ↦ Φ (z - w)

theorem IsDensity.integral_scaled (H : IsDensity ρ) (hε : ε ≠ 0) : ∫ w, scaled ρ ε w = 1 := by
  have := integral_scaled_mul ρ hε fun _ ↦ 1
  simpa [H.integral_eq_one] using this

theorem scaled_eq_zero {M : ℝ} (hM : ∀ t, M ≤ ‖t‖ → ρ t = 0) (hε : 0 < ε) {w : ℂ}
    (hw : ε * M ≤ ‖w‖) : scaled ρ ε w = 0 := by
  rw [scaled, hM, mul_zero]
  rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hε.le, ← div_eq_inv_mul,
    le_div_iff₀ hε]
  linarith

theorem tsupport_scaled {M : ℝ} (hM : ∀ t, M ≤ ‖t‖ → ρ t = 0) (hε : 0 < ε) :
    tsupport (scaled ρ ε) ⊆ closedBall 0 (ε * M) := by
  refine closure_minimal (fun w hw ↦ ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra hcon
  exact hw (scaled_eq_zero hM hε (not_le.1 hcon).le)

theorem IsRadial.hasCompactSupport_scaled (H : IsRadial ρ) (hε : 0 < ε) :
    HasCompactSupport (scaled ρ ε) := by
  obtain ⟨M, -, hM⟩ := H.exists_radius
  exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (tsupport_scaled hM hε)

/-- `Φ_ε = Φ * ρ_ε` is smooth. -/
theorem IsDensity.contDiff_radMean (H : IsDensity ρ) (h : LocBdd Φ) (hε : 0 < ε) :
    ContDiff ℝ ∞ fun z ↦ radMean ρ Φ z ε := by
  have h1 := (H.toIsRadial.hasCompactSupport_scaled hε).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) (H.contDiff_scaled ε) h.locallyIntegrable
  rwa [show (scaled ρ ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ) = fun z ↦ radMean ρ Φ z ε from
    funext fun z ↦ conv_scaled ρ Φ hε.ne' z] at h1

/-- The lower bound on `Δ₀Φ` passes to `Δ₀Φ_ε` at points whose distance to the complement exceeds the
radius of the support (1417-1419). -/
theorem IsDensity.le_laplacian_radMean (H : IsDensity ρ) (h : LocBdd Φ)
    (hU : LaplacianGE Φ (fun _ ↦ c) U) {M : ℝ} (hM : ∀ t, M ≤ ‖t‖ → ρ t = 0) (hε : 0 < ε)
    (hz : closedBall z (ε * M) ⊆ U) :
    c ≤ (Laplacian.laplacian (fun z ↦ radMean ρ Φ z ε) : ℂ → ℝ) z := by
  set η : ℂ → ℝ := scaled ρ ε with hη
  have hηs : ContDiff ℝ ∞ η := H.contDiff_scaled ε
  have hηc : HasCompactSupport η := H.toIsRadial.hasCompactSupport_scaled hε
  set ψ : ℂ → ℝ := fun y ↦ η (z - y) with hψ
  have hψs : ContDiff ℝ ∞ ψ := hηs.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hηc.comp_homeomorph (Homeomorph.subLeft z)
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y ↦ H.toIsRadial.scaled_nonneg ε _
  have hψt : tsupport ψ ⊆ U := by
    refine (closure_minimal (fun y hy ↦ ?_) isClosed_closedBall).trans hz
    have h1 := tsupport_scaled hM hε (subset_tsupport _ (show z - y ∈ Function.support η from hy))
    rw [mem_closedBall_zero_iff] at h1
    rw [mem_closedBall, dist_comm, dist_eq_norm]; exact h1
  have h1 : (Laplacian.laplacian (fun z ↦ radMean ρ Φ z ε) : ℂ → ℝ) z =
      ∫ y, Φ y * (Laplacian.laplacian ψ : ℂ → ℝ) y := by
    rw [← show (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ) = fun z ↦ radMean ρ Φ z ε from
      funext fun z ↦ conv_scaled ρ Φ hε.ne' z, ← convolution_flip,
      HasCompactSupport.laplacian_convolution_right _ hηc h.locallyIntegrable
        (hηs.of_le (by simp)), convolution_def]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have h2 := congrFun (TauCeti.laplacian_comp_sub_left η z) y
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [mul_comm]
    exact congrArg (Φ y * ·) h2.symm
  have h2 := hU ψ hψs hψc hψt hψ0
  rw [integral_area_real, integral_area_real, integral_const_mul,
    mul_le_mul_iff_of_pos_left (by positivity)] at h2
  have h3 : ∫ y, ψ y = 1 :=
    (integral_sub_left_eq_self η volume z).trans (H.integral_scaled hε.ne')
  rw [h1]; simpa [h3] using h2

/-- A subharmonic function has `Δ₀Φ ≥ 0` in distributions. -/
theorem _root_.AKMW.IsSubharmonic.laplacianGE_zero (hs : IsSubharmonic Φ) :
    LaplacianGE Φ (fun _ ↦ 0) univ := by
  intro φ hφ hc _ h0
  have h := hs.locBdd
  have hL : Continuous (Laplacian.laplacian φ : ℂ → ℝ) :=
    continuous_laplacian_real (hφ.of_le (by simp))
  have hLc : HasCompactSupport (Laplacian.laplacian φ : ℂ → ℝ) := hc.laplacian
  obtain ⟨C, hC⟩ := h.bdd _ (hLc.isCompact.cthickening (r := 1))
  have h1 : Tendsto (fun j ↦ ∫ z, moll Φ j z * (Laplacian.laplacian φ : ℂ → ℝ) z) atTop
      (𝓝 (∫ z, Φ z * (Laplacian.laplacian φ : ℂ → ℝ) z)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ C * ‖(Laplacian.laplacian φ : ℂ → ℝ) z‖)
      (fun j ↦ ((contDiff_moll h j).continuous.mul hL).aestronglyMeasurable)
      ((hL.integrable_of_hasCompactSupport hLc).norm.const_mul C) (fun j ↦ .of_forall fun z ↦ ?_)
      ((ae_tendsto_moll h).mono fun z hz ↦ hz.mul_const _)
    rw [norm_mul, Real.norm_eq_abs]
    by_cases hz : z ∈ tsupport (Laplacian.laplacian φ : ℂ → ℝ)
    · exact mul_le_mul_of_nonneg_right
        (abs_moll_le fun w hw ↦ hC w (closedBall_subset_cthickening hz 1 hw)) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have h2 : ∀ j, 0 ≤ ∫ z, moll Φ j z * (Laplacian.laplacian φ : ℂ → ℝ) z := fun j ↦ by
    have h3 := laplacianGE_of_forall_le (U := univ) ((contDiff_moll h j).of_le (by simp))
      (a := 0) (fun z _ ↦ hs.laplacian_moll_nonneg j z) φ hφ hc (subset_univ _) h0
    rw [integral_area_real, integral_area_real, mul_le_mul_iff_of_pos_left (by positivity)] at h3
    simpa using h3
  rw [integral_area_real, integral_area_real, mul_le_mul_iff_of_pos_left (by positivity)]
  simpa using ge_of_tendsto' h1 h2

/-- `Φ_ε` is nondecreasing in `ε > 0` (1415-1417). -/
theorem _root_.AKMW.IsSubharmonic.radMean_le (hs : IsSubharmonic Φ) (H : IsRadial ρ) (z : ℂ)
    (h1 : 0 < ε₁) (h12 : ε₁ ≤ ε₂) : radMean ρ Φ z ε₁ ≤ radMean ρ Φ z ε₂ :=
  hs.locBdd.radMean_mono H hs.laplacian_moll_nonneg z h1 h12

/-- `Φ ≤ Φ_ε` everywhere. -/
theorem _root_.AKMW.IsSubharmonic.le_radMean (hs : IsSubharmonic Φ) (H : IsDensity ρ) (hε : 0 < ε)
    (z : ℂ) : Φ z ≤ radMean ρ Φ z ε := by
  have h := hs.locBdd
  have hc : Continuous fun z ↦ radMean ρ Φ z ε := (H.contDiff_radMean h hε).continuous
  -- almost everywhere, from the smooth functions
  have hae : ∀ᵐ w : ℂ, Φ w ≤ radMean ρ Φ w ε := by
    filter_upwards [ae_tendsto_moll h] with w hw
    refine le_of_tendsto_of_tendsto' hw (h.tendsto_radMean_moll H.toIsRadial w hε.ne') fun j ↦ ?_
    have h1 := H.toIsRadial.radMean_mono_smooth ((contDiff_moll h j).of_le (by simp))
      (hs.laplacian_moll_nonneg j) w self_mem_Ici (mem_Ici.2 hε.le) hε.le
    have h2 : radMean ρ (moll Φ j) w 0 = moll Φ j w := by
      simp only [radMean, ofReal_zero, zero_mul, sub_zero]
      rw [integral_mul_const, H.integral_eq_one, one_mul]
    rwa [h2] at h1
  -- everywhere, from the averages
  refine ge_of_tendsto (tendsto_average_of_continuous hc z) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  refine (hs.submean z r hr).trans ?_
  rw [(setAverage_area_ball _ z hr).1, (setAverage_area_ball _ z hr).1]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_ae (h.integrableOn_ball z r)
    ((LocBdd.of_continuous hc).integrableOn_ball z r) hae) (by positivity)

/-- `Φ_ε(z) → Φ(z)` as `ε ↓ 0`, for every `z`. -/
theorem _root_.AKMW.IsSubharmonic.tendsto_radMean (hs : IsSubharmonic Φ) (H : IsDensity ρ) (z : ℂ) :
    Tendsto (fun ε ↦ radMean ρ Φ z ε) (𝓝[>] 0) (𝓝 (Φ z)) := by
  refine tendsto_order.2 ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε hε using hy.trans_le (hs.le_radMean H hε z)
  · obtain ⟨M, hM0, hM⟩ := H.toIsRadial.exists_radius
    obtain ⟨y', h1, h2⟩ := exists_between hy
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hs.usc z y' h1)
    filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hM0)] with ε hε
    refine lt_of_le_of_lt ?_ h2
    have h3 : ∀ t, ρ t * Φ (z - ε * t) ≤ ρ t * y' := fun t ↦ by
      by_cases ht : M ≤ ‖t‖
      · rw [hM t ht, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left (hball _ ?_).le (H.nonneg t)
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, norm_real,
          Real.norm_of_nonneg hε.1.le]
        calc ε * ‖t‖ ≤ ε * M := mul_le_mul_of_nonneg_left (not_le.1 ht).le hε.1.le
          _ < δ := (lt_div_iff₀ hM0).1 hε.2
    calc radMean ρ Φ z ε ≤ ∫ t, ρ t * y' := integral_mono (hs.locBdd.integrable_radMean
          H.toIsRadial z ε) ((H.cont.integrable_of_hasCompactSupport H.compact).mul_const _) h3
      _ = y' := by rw [integral_mul_const, H.integral_eq_one, one_mul]

/-- (1414-1419): the convolutions `Φ_j` of a subharmonic `Φ` with a smooth nonnegative radial
approximate identity at scales `ε_j ↓ 0` are smooth with `Δ₀Φ_j ≥ 0`, decrease pointwise to `Φ`, and
if `Δ₀Φ ≥ c` in the open neighborhood `U` of the compact set `K`, then `Δ₀Φ_j ≥ c` in a fixed smaller
open neighborhood `V` of `K` for all large `j`. -/
theorem radial_approximation (hs : IsSubharmonic Φ) (H : IsDensity ρ) {ε : ℕ → ℝ}
    (hε : ∀ j, 0 < ε j) (hanti : Antitone ε) (hlim : Tendsto ε atTop (𝓝 0)) (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (hlap : LaplacianGE Φ (fun _ ↦ c) U) :
    (∀ j, ContDiff ℝ ∞ fun z ↦ radMean ρ Φ z (ε j)) ∧
    (∀ j z, 0 ≤ (Laplacian.laplacian (fun z ↦ radMean ρ Φ z (ε j)) : ℂ → ℝ) z) ∧
    (∀ z, Antitone fun j ↦ radMean ρ Φ z (ε j)) ∧ (∀ j z, Φ z ≤ radMean ρ Φ z (ε j)) ∧
    (∀ z, Tendsto (fun j ↦ radMean ρ Φ z (ε j)) atTop (𝓝 (Φ z))) ∧
    ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ ∀ᶠ j in atTop, ∀ z ∈ V,
      c ≤ (Laplacian.laplacian (fun z ↦ radMean ρ Φ z (ε j)) : ℂ → ℝ) z := by
  have h := hs.locBdd
  obtain ⟨M, hM0, hM⟩ := H.toIsRadial.exists_radius
  have hlim' : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall hε⟩
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨fun j ↦ H.contDiff_radMean h (hε j), fun j z ↦
    H.le_laplacian_radMean h hs.laplacianGE_zero hM (hε j) (subset_univ _),
    fun z i j hij ↦ hs.radMean_le H.toIsRadial z (hε j) (hanti hij),
    fun j z ↦ hs.le_radMean H (hε j) z, fun z ↦ (hs.tendsto_radMean H z).comp hlim',
    thickening (δ / 2) K, isOpen_thickening, self_subset_thickening (by positivity) K,
    (thickening_subset_cthickening _ _).trans ((cthickening_mono (by linarith) K).trans hδU), ?_⟩
  filter_upwards [hlim.eventually_lt_const (by positivity : 0 < δ / 2 / M)] with j hj z hz
  refine H.le_laplacian_radMean h hlap hM (hε j) (Subset.trans (fun w hw ↦ ?_) hδU)
  obtain ⟨x, hx, hxz⟩ := mem_thickening_iff.1 hz
  have h1 : ε j * M < δ / 2 := (lt_div_iff₀ hM0).1 hj
  refine mem_cthickening_of_dist_le w x δ K hx ?_
  linarith [dist_triangle w z x, mem_closedBall.1 hw]

end AKMW.Dbar

end
