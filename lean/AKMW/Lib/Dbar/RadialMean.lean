module

public import AKMW.Lib.Dbar.Dual
public import AKMW.Lib.Limit.Chart
public import AKMW.Lib.Limit.WeakLap
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial means increase with the radius (1415-1416)

For a continuous nonnegative radial `ρ` of compact support and `Δ₀Φ ≥ 0`, the mean
`∫ ρ(t) Φ(z - ε t) dt` is nondecreasing in `ε > 0`. This is the monotonicity of the circular averages
in integrated form. For smooth `Φ`, `ρ(t) t = ∇W(t)` with `W ≤ 0` of compact support, so the
derivative in `ε` is `-ε ∫ W(t) ΔΦ(z - ε t) dt ≥ 0`; the general case is a limit.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ContDiff InnerProductSpace

public section

namespace AKMW.Dbar

/-- A continuous nonnegative radial function of compact support. -/
structure IsRadial (ρ : ℂ → ℝ) : Prop where
  cont : Continuous ρ
  nonneg : ∀ t, 0 ≤ ρ t
  compact : HasCompactSupport ρ
  radial : ∀ s t : ℂ, ‖s‖ = ‖t‖ → ρ s = ρ t

/-- The mean `∫ ρ(t) Φ(z - ε t) dt`. -/
@[expose] noncomputable def radMean (ρ : ℂ → ℝ) (Φ : ℂ → ℝ) (z : ℂ) (ε : ℝ) : ℝ :=
  ∫ t, ρ t * Φ (z - ε * t)

variable {ρ Φ u : ℂ → ℝ} {z : ℂ} {ε ε₁ ε₂ : ℝ}

theorem IsRadial.exists_radius (H : IsRadial ρ) : ∃ M : ℝ, 0 < M ∧ ∀ t, M ≤ ‖t‖ → ρ t = 0 := by
  obtain ⟨M, hM⟩ := H.compact.isCompact.isBounded.exists_norm_le
  refine ⟨|M| + 1, by positivity, fun t ht ↦ image_eq_zero_of_notMem_tsupport fun h ↦ ?_⟩
  linarith [hM t h, le_abs_self M]

/-- `ρ(t) t = ∇W(t)` with `W ≤ 0`, `W ∈ C¹` of compact support. -/
theorem IsRadial.exists_potential (H : IsRadial ρ) : ∃ W : ℂ → ℝ, ContDiff ℝ 1 W ∧
    HasCompactSupport W ∧ (∀ t, W t ≤ 0) ∧ ∀ t v, fderiv ℝ W t v = ρ t * ⟪t, v⟫_ℝ := by
  obtain ⟨M, hM, hρ⟩ := H.exists_radius
  set g : ℝ → ℝ := fun s ↦ ρ (Real.sqrt s : ℂ) with hg
  have hgc : Continuous g := H.cont.comp (continuous_ofReal.comp Real.continuous_sqrt)
  have hgn : ∀ t : ℂ, g (‖t‖ ^ 2) = ρ t := fun t ↦ by
    refine H.radial _ _ ?_
    rw [Real.sqrt_sq (norm_nonneg t), norm_real, norm_norm]
  have hg0 : ∀ s, M ^ 2 ≤ s → g s = 0 := fun s hs ↦ by
    refine hρ _ ?_
    rw [norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg s)]
    exact Real.le_sqrt_of_sq_le hs
  set F : ℝ → ℝ := fun s ↦ ∫ x in (0 : ℝ)..s, g x with hF
  have hFd : ∀ s, HasDerivAt F (g s) s := fun s ↦ (hgc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hFc : ContDiff ℝ 1 F := contDiff_one_iff_deriv.2
    ⟨fun s ↦ (hFd s).differentiableAt, by rwa [show deriv F = g from funext fun s ↦ (hFd s).deriv]⟩
  have hFm : Monotone F := monotone_of_deriv_nonneg (fun s ↦ (hFd s).differentiableAt)
    fun s ↦ by rw [(hFd s).deriv]; exact H.nonneg _
  have hFe : ∀ s, M ^ 2 ≤ s → F s = F (M ^ 2) := fun s hs ↦ by
    have h1 : F s - F (M ^ 2) = ∫ x in (M ^ 2)..s, g x :=
      intervalIntegral.integral_interval_sub_left (hgc.intervalIntegrable _ _)
        (hgc.intervalIntegrable _ _)
    have h2 : ∫ x in (M ^ 2)..s, g x = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun x hx ↦ ?_).trans (by simp)
      rw [uIcc_of_le hs] at hx
      exact hg0 x hx.1
    linarith
  have hd : ∀ t : ℂ, HasFDerivAt (fun t : ℂ ↦ (F (‖t‖ ^ 2) - F (M ^ 2)) / 2)
      ((2 : ℝ)⁻¹ • (g (‖t‖ ^ 2) • (2 • innerSL ℝ t))) t := fun t ↦ by
    have h1 := (hFd (‖t‖ ^ 2)).comp_hasFDerivAt t (hasStrictFDerivAt_norm_sq t).hasFDerivAt
    have h2 := (h1.sub_const (F (M ^ 2))).const_mul (2 : ℝ)⁻¹
    refine h2.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    simp only [Function.comp_apply]; ring
  refine ⟨fun t ↦ (F (‖t‖ ^ 2) - F (M ^ 2)) / 2,
    ((hFc.comp (contDiff_norm_sq ℝ)).sub contDiff_const).div_const 2, ?_, fun t ↦ ?_, fun t v ↦ ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) M) ?_
    intro t ht
    rw [mem_closedBall_zero_iff]
    by_contra hcon
    refine ht ?_
    have : M ^ 2 ≤ ‖t‖ ^ 2 := by gcongr; exact (not_le.1 hcon).le
    simp only [hFe _ this, sub_self, zero_div]
  · have : F (‖t‖ ^ 2) ≤ F (M ^ 2) := by
      rcases le_total (‖t‖ ^ 2) (M ^ 2) with h | h
      · exact hFm h
      · exact (hFe _ h).le
    linarith
  · rw [(hd t).fderiv, hgn]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
    push_cast; ring

/-- For `C²` functions with `Δu ≥ 0`, the radial mean is nondecreasing on `[0, ∞)`. -/
theorem IsRadial.radMean_mono_smooth (H : IsRadial ρ) (hu : ContDiff ℝ 2 u)
    (h0 : ∀ z, 0 ≤ (Laplacian.laplacian u : ℂ → ℝ) z) (z : ℂ) :
    MonotoneOn (radMean ρ u z) (Ici 0) := by
  obtain ⟨W, hW, hWc, hW0, hWd⟩ := H.exists_potential
  have hud : Differentiable ℝ u := hu.differentiable two_ne_zero
  have huc : Continuous (fderiv ℝ u) := hu.continuous_fderiv two_ne_zero
  -- the derivative in `ε`
  have hmap : ∀ (t : ℂ) (ε : ℝ), HasDerivAt (fun ε : ℝ ↦ z - ε * t) (-t) ε := fun t ε ↦ by
    have h1 : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ)) 1 ε := ofRealCLM.hasDerivAt
    simpa using (h1.mul_const t).const_sub z
  have hder : ∀ ε : ℝ, HasDerivAt (radMean ρ u z)
      (∫ t, ρ t * fderiv ℝ u (z - ε * t) (-t)) ε := fun ε₀ ↦ by
    obtain ⟨C, hC⟩ := ((isCompact_closedBall ε₀ 1).prod H.compact.isCompact).exists_bound_of_continuousOn
      (f := fun x : ℝ × ℂ ↦ fderiv ℝ u (z - x.1 * x.2) (-x.2))
      ((huc.comp (by fun_prop)).clm_apply (by fun_prop)).continuousOn
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun (ε : ℝ) t ↦ ρ t * u (z - ε * t))
      (F' := fun (ε : ℝ) t ↦ ρ t * fderiv ℝ u (z - ε * t) (-t)) (bound := fun t ↦ ρ t * C)
      (closedBall_mem_nhds ε₀ one_pos) (.of_forall fun ε ↦ ?_) ?_ ?_ (.of_forall fun t ε hε ↦ ?_)
      ((H.cont.integrable_of_hasCompactSupport H.compact).mul_const C)
      (.of_forall fun t ε _ ↦ ?_)).2
    · exact (H.cont.mul (hu.continuous.comp (by fun_prop))).aestronglyMeasurable
    · exact (H.cont.mul (hu.continuous.comp (by fun_prop))).integrable_of_hasCompactSupport
        H.compact.mul_right
    · exact (H.cont.mul ((huc.comp (by fun_prop)).clm_apply (by fun_prop))).aestronglyMeasurable
    · rw [norm_mul, Real.norm_of_nonneg (H.nonneg t)]
      by_cases ht : t ∈ tsupport ρ
      · exact mul_le_mul_of_nonneg_left (hC (ε, t) ⟨hε, ht⟩) (H.nonneg t)
      · simp [image_eq_zero_of_notMem_tsupport ht]
    · exact ((hud _).hasFDerivAt.comp_hasDerivAt ε (hmap t ε)).const_mul (ρ t)
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun ε _ ↦ (hder ε).continuousAt.continuousWithinAt)
    (fun ε _ ↦ (hder ε).differentiableAt.differentiableWithinAt) fun ε hε ↦ ?_
  rw [interior_Ici, mem_Ioi] at hε
  rw [(hder ε).deriv]
  -- integration by parts
  set v : ℂ → ℝ := fun t ↦ u (z - ε * t) with hv
  have hvc : ContDiff ℝ 2 v := hu.comp (by fun_prop)
  have hvL : ∀ t, (Laplacian.laplacian v : ℂ → ℝ) t =
      ε ^ 2 * (Laplacian.laplacian u : ℂ → ℝ) (z - ε * t) := fun t ↦ by
    have h1 := Limit.laplacian_comp_chart (a := z) (s := -ε) (θ := 0) u t
    have h2 : ∀ t, chart z (-ε) 0 t = z - ε * t := fun t ↦ by
      simp only [chart, ofReal_neg, ofReal_zero, zero_mul, exp_zero, mul_one]; ring
    simp only [h2, neg_sq] at h1
    exact h1
  have h2 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
    (fun x _ ↦ hvc.contDiffAt) hW hWc
  have h3 : ∀ t, ⟪gradient v t, gradient W t⟫_ℝ = ε * (ρ t * fderiv ℝ u (z - ε * t) (-t)) := fun t ↦ by
    have h4 : fderiv ℝ v t = (fderiv ℝ u (z - ε * t)).comp (-(ε : ℝ) • ContinuousLinearMap.id ℝ ℂ) := by
      have h5 : HasFDerivAt (fun t : ℂ ↦ z - ε * t) (-(ε : ℝ) • ContinuousLinearMap.id ℝ ℂ) t := by
        have h6 := ((hasFDerivAt_id (𝕜 := ℝ) t).const_smul ε).const_sub z
        have h7 : (-(ε : ℝ) • ContinuousLinearMap.id ℝ ℂ) = -(ε • ContinuousLinearMap.id ℝ ℂ) :=
          ContinuousLinearMap.ext fun w ↦ by simp
        rw [h7]
        exact h6.congr_of_eventuallyEq (.of_forall fun t ↦ by simp [real_smul])
      exact ((hud _).hasFDerivAt.comp t h5).fderiv
    have h5 : gradient W t = ρ t • t := by
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [inner_gradient_left, hWd, real_inner_smul_left]
    rw [inner_gradient_left, h5, h4]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul,
      map_neg, smul_eq_mul]
    ring
  simp only [h3, hvL] at h2
  rw [integral_const_mul] at h2
  have h4 : ∫ t, W t * (ε ^ 2 * (Laplacian.laplacian u : ℂ → ℝ) (z - ε * t)) ≤ 0 :=
    integral_nonpos fun t ↦ mul_nonpos_of_nonpos_of_nonneg (hW0 t)
      (mul_nonneg (sq_nonneg ε) (h0 _))
  exact nonneg_of_mul_nonneg_right (by linarith) hε

theorem LocBdd.exists_bound_radMean (h : LocBdd Φ) (H : IsRadial ρ) (z : ℂ) (ε : ℝ) :
    ∃ C, ∀ t ∈ tsupport ρ, ∀ w ∈ closedBall (z - ε * t) 1, |Φ w| ≤ C := by
  have hK : IsCompact ((fun t : ℂ ↦ z - ε * t) '' tsupport ρ) :=
    H.compact.isCompact.image (by fun_prop)
  obtain ⟨C, hC⟩ := h.bdd _ (hK.cthickening (r := 1))
  refine ⟨C, fun t ht w hw ↦ hC w ?_⟩
  exact closedBall_subset_cthickening (mem_image_of_mem _ ht) 1 hw

theorem LocBdd.integrable_radMean (h : LocBdd Φ) (H : IsRadial ρ) (z : ℂ) (ε : ℝ) :
    Integrable fun t ↦ ρ t * Φ (z - ε * t) := by
  obtain ⟨C, hC⟩ := h.exists_bound_radMean H z ε
  refine ((H.cont.integrable_of_hasCompactSupport H.compact).mul_const C).mono'
    (H.cont.measurable.mul (h.meas.comp (by fun_prop))).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (H.nonneg t), Real.norm_eq_abs]
  by_cases ht : t ∈ tsupport ρ
  · exact mul_le_mul_of_nonneg_left (hC t ht _ (mem_closedBall_self zero_le_one)) (H.nonneg t)
  · simp [image_eq_zero_of_notMem_tsupport ht]

/-- The radial means of the mollified functions converge. -/
theorem LocBdd.tendsto_radMean_moll (h : LocBdd Φ) (H : IsRadial ρ) (z : ℂ) (hε : ε ≠ 0) :
    Tendsto (fun j ↦ radMean ρ (moll Φ j) z ε) atTop (𝓝 (radMean ρ Φ z ε)) := by
  obtain ⟨C, hC⟩ := h.exists_bound_radMean H z ε
  have hq : Measure.QuasiMeasurePreserving (fun t : ℂ ↦ z - ε * t) volume volume := by
    refine ⟨by fun_prop, ?_⟩
    have h1 := Limit.map_chart_area z (s := -ε) (neg_ne_zero.2 hε) 0
    have h2 : chart z (-ε) 0 = fun t ↦ z - ε * t := funext fun t ↦ by
      simp only [chart, ofReal_neg, ofReal_zero, zero_mul, exp_zero, mul_one]; ring
    rw [h2] at h1
    refine Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_
    have h3 : area A = 0 := by rw [area, Measure.smul_apply, hA0, smul_zero]
    have h4 : area ((fun t : ℂ ↦ z - ε * t) ⁻¹' A) = 0 := by
      rw [← Measure.map_apply (by fun_prop) hA, h1, Measure.smul_apply, h3, smul_zero]
    rw [Measure.map_apply (by fun_prop) hA]
    rw [area, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h4
    exact h4.resolve_left (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h9 : ∀ᵐ t : ℂ, Tendsto (fun j ↦ moll Φ j (z - ε * t)) atTop (𝓝 (Φ (z - ε * t))) :=
    Measure.QuasiMeasurePreserving.ae hq (ae_tendsto_moll h)
  refine tendsto_integral_of_dominated_convergence (fun t ↦ ρ t * C) (fun j ↦ ?_)
    ((H.cont.integrable_of_hasCompactSupport H.compact).mul_const C) (fun j ↦ .of_forall fun t ↦ ?_)
    (h9.mono fun t ht ↦ ht.const_mul _)
  · exact (H.cont.mul ((contDiff_moll h j).continuous.comp (by fun_prop))).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (H.nonneg t), Real.norm_eq_abs]
    by_cases ht : t ∈ tsupport ρ
    · exact mul_le_mul_of_nonneg_left (abs_moll_le (hC t ht)) (H.nonneg t)
    · simp [image_eq_zero_of_notMem_tsupport ht]

/-- Radial means of a function with `Δ₀Φ ≥ 0` are nondecreasing in the radius (1415-1416). -/
theorem LocBdd.radMean_mono (h : LocBdd Φ) (H : IsRadial ρ)
    (h0 : ∀ j z, 0 ≤ (Laplacian.laplacian (moll Φ j) : ℂ → ℝ) z) (z : ℂ) (h1 : 0 < ε₁)
    (h12 : ε₁ ≤ ε₂) : radMean ρ Φ z ε₁ ≤ radMean ρ Φ z ε₂ :=
  le_of_tendsto_of_tendsto' (h.tendsto_radMean_moll H z h1.ne')
    (h.tendsto_radMean_moll H z (h1.trans_le h12).ne') fun j ↦
      H.radMean_mono_smooth ((contDiff_moll h j).of_le (by simp)) (h0 j) z h1.le
        (h1.le.trans h12) h12

end AKMW.Dbar

end
