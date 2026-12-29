module

public import TauCeti.Analysis.Complex.Wirtinger.Beurling.Lp
public import TauCeti.Analysis.Complex.Pompeiu.Pointwise
public import TauCeti.Analysis.Convolution.CompactSupport
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gain
public import TauCeti.Analysis.Sobolev.WeakDeriv.Convolution.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
public import TauCeti.Data.ENNReal.Holder

/-!
# `L^q` bounds for the logarithmic potential of a bounded source (1029-1034)

For bounded measurable `g` supported in a disc, `u = G ⋆ g` with `G = -(2π)⁻¹ log ‖·‖` has weak
gradient `Λ (T g)`, `T` the Cauchy transform, and weak Hessian `Λ ∘ D(T g)`. All three are bounded
in `L^q` by `g`, for `1 < q < ∞`: this is Young's inequality and the `L^q` bound of the Beurling
transform.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal

public section

namespace AKMW.Limit

/-- The logarithmic potential `G ⋆ g`. -/
@[expose] noncomputable def newton (g : ℂ → ℝ) : ℂ → ℝ :=
  convolution TauCeti.planarNewtonianKernel g (ContinuousLinearMap.lsmul ℝ ℝ) volume

/-- The real linear map `c ↦ (v ↦ -Re (c v) / 2)`. -/
@[expose] noncomputable def gradMap : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (-(2 : ℝ)⁻¹) • (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM).comp (ContinuousLinearMap.mul ℝ ℂ)

theorem gradMap_apply (c v : ℂ) : gradMap c v = -(2 : ℝ)⁻¹ * (c * v).re := by
  simp [gradMap]

/-- A bounded measurable source supported in the disc of radius `r`. -/
structure Source (r : ℝ) (g : ℂ → ℝ) : Prop where
  meas : Measurable g
  bdd : ∃ M, ∀ z, |g z| ≤ M
  supp : ∀ z ∉ ball (0 : ℂ) r, g z = 0

variable {r : ℝ} {g : ℂ → ℝ}

theorem Source.hasCompactSupport (H : Source r g) : HasCompactSupport g :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) r) fun z hz ↦ by
    by_contra h
    exact hz (H.supp z fun h' ↦ h (ball_subset_closedBall h'))

theorem Source.memLp (H : Source r g) (q : ℝ≥0∞) : MemLp g q volume := by
  obtain ⟨M, hM⟩ := H.bdd
  exact H.hasCompactSupport.memLp_of_bound H.meas.aestronglyMeasurable M
    (Eventually.of_forall hM)

theorem Source.memLpC (H : Source r g) (q : ℝ≥0∞) : MemLp (fun z ↦ (g z : ℂ)) q volume :=
  (H.memLp q).ofReal

theorem Source.supportC (H : Source r g) : Function.support (fun z ↦ (g z : ℂ)) ⊆ closedBall 0 r :=
  fun z hz ↦ by
    by_contra h
    exact hz (by simp [H.supp z fun h' ↦ h (ball_subset_closedBall h')])

theorem fderiv_kernel_eq (z : ℂ) :
    fderiv ℝ TauCeti.planarNewtonianKernel z = gradMap ((Real.pi : ℂ)⁻¹ * z⁻¹) := by
  ext v
  rw [TauCeti.fderiv_planarNewtonianKernel_apply, gradMap_apply, Complex.inner, ← normSq_eq_norm_sq,
    mul_assoc (Real.pi : ℂ)⁻¹, ← ofReal_inv, re_ofReal_mul, Complex.inv_def, mul_inv]
  simp only [mul_re, conj_re, conj_im, ofReal_re, ofReal_im, mul_im]
  ring

/-- The gradient of the potential is a Cauchy transform. -/
theorem Source.grad_eq (H : Source r g) :
    convolution (fderiv ℝ TauCeti.planarNewtonianKernel) g
        (ContinuousLinearMap.lsmul ℝ ℝ).flip volume =
      fun x ↦ gradMap (TauCeti.cauchyTransform (fun z ↦ (g z : ℂ)) x) := by
  funext x
  have hi : Integrable (fun t ↦ (x - t)⁻¹ • (g t : ℂ)) volume :=
    TauCeti.integrable_sub_inv_smul_of_memLp (p := ∞) (q := 1) (by norm_num) (H.memLpC ∞)
      H.supportC x
  rw [convolution_eq_swap, TauCeti.cauchyTransform_apply, ← integral_smul]
  refine Eq.trans ?_ (gradMap.integral_comp_comm
    (φ := fun t ↦ (Real.pi : ℂ)⁻¹ • (x - t)⁻¹ • (g t : ℂ)) (hi.smul (Real.pi : ℂ)⁻¹))
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, fderiv_kernel_eq]
  rw [← map_smul]
  congr 1
  simp only [real_smul, smul_eq_mul]; ring

theorem Source.hasWeakFDerivOn (H : Source r g) (Ω : TopologicalSpace.Opens ℂ) :
    TauCeti.HasWeakFDerivOn volume Ω (newton g)
      fun x ↦ gradMap (TauCeti.cauchyTransform (fun z ↦ (g z : ℂ)) x) := by
  rw [← H.grad_eq]
  exact TauCeti.hasWeakFDerivOn_convolution_of_forall_integral_fderiv_mul_sub
    TauCeti.locallyIntegrable_planarNewtonianKernel
    TauCeti.locallyIntegrable_fderiv_planarNewtonianKernel
    (fun φ hφ hφc v t ↦ by
      simpa only [mul_comm] using
        TauCeti.integral_planarNewtonianKernel_sub_mul_fderiv_eq_neg_fderiv_mul
          (hφ.of_le (by simp)) hφc v t)
    (memLp_one_iff_integrable.1 (H.memLp 1)) H.hasCompactSupport Ω

/-- `-Δ (G ⋆ g) = g`. -/
theorem Source.integral_laplacian (H : Source r g) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, (Laplacian.laplacian φ : ℂ → ℝ) x * newton g x = -∫ x, φ x * g x :=
  TauCeti.integral_laplacian_mul_planarNewtonianKernel_convolution
    (memLp_one_iff_integrable.1 (H.memLp 1)) H.hasCompactSupport hφ hφc

theorem Source.eLpNorm_restrict (H : Source r g) (q : ℝ≥0∞) :
    eLpNorm g q volume = eLpNorm g q (volume.restrict (ball 0 r)) :=
  (eLpNorm_restrict_eq_of_support_subset H.meas.aestronglyMeasurable fun z hz ↦ by
    by_contra h; exact hz (H.supp z h)).symm

theorem Source.eLpNormC (H : Source r g) (q : ℝ≥0∞) (μ : Measure ℂ) :
    eLpNorm (fun z ↦ (g z : ℂ)) q μ = eLpNorm g q μ :=
  eLpNorm_congr_norm_ae (Complex.measurable_ofReal.comp H.meas).aestronglyMeasurable
    H.meas.aestronglyMeasurable (Eventually.of_forall fun _ ↦ Complex.norm_real _)

/-- A bounded linear map acts on `L^q`. -/
theorem eLpNorm_clm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → E} {h : ℂ → F} {μ : Measure ℂ} {K : ℝ≥0}
    (hh : AEStronglyMeasurable h μ) (hle : ∀ x, ‖h x‖ ≤ K * ‖f x‖) (q : ℝ≥0∞) :
    eLpNorm h q μ ≤ K * eLpNorm f q μ :=
  eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hh (Eventually.of_forall fun x ↦ hle x) q

/-- The `L^q` bounds for the potential, its weak gradient and its weak Hessian. -/
theorem exists_newton_bound (hr : 0 < r) {q : ℝ≥0∞} (hq : 1 < q) (hq' : q ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ g : ℂ → ℝ, Source r g → ∃ W : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ,
      (∀ Ω, TauCeti.HasWeakFDerivOn volume Ω
        (fun x ↦ gradMap (TauCeti.cauchyTransform (fun z ↦ (g z : ℂ)) x)) W) ∧
      eLpNorm (newton g) q (volume.restrict (ball 0 r)) ≤
        C * eLpNorm g q (volume.restrict (ball 0 r)) ∧
      eLpNorm (fun x ↦ gradMap (TauCeti.cauchyTransform (fun z ↦ (g z : ℂ)) x)) q
        (volume.restrict (ball 0 r)) ≤ C * eLpNorm g q (volume.restrict (ball 0 r)) ∧
      eLpNorm W q (volume.restrict (ball 0 r)) ≤
        C * eLpNorm g q (volume.restrict (ball 0 r)) := by
  have : Fact (1 ≤ q) := ⟨hq.le⟩
  obtain ⟨C₁, hC₁, h1⟩ := MeasureTheory.LocallyIntegrable.exists_eLpNorm_convolution_restrict_ball_le
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (μ := volume)
    TauCeti.locallyIntegrable_planarNewtonianKernel r r hq.le
  lift C₁ to ℝ≥0 using hC₁
  let r' : ℝ≥0 := ⟨r, hr.le⟩
  let K₂ : ℝ≥0 := ‖gradMap‖₊ * (2 * (r' + r'))
  let K₃ : ℝ≥0 := ‖gradMap‖₊ * (‖TauCeti.beurlingLp (F := ℂ) q hq hq'‖₊ + 1)
  refine ⟨C₁ + K₂ + K₃, fun g H ↦ ?_⟩
  set gC : ℂ → ℂ := fun z ↦ (g z : ℂ) with hgC
  have hsupp : Function.support gC ⊆ closedBall 0 (r' : ℝ) := H.supportC
  set V : ℂ → ℂ →L[ℝ] ℂ := fun w ↦ TauCeti.wirtingerPartsCLM
    (TauCeti.beurlingLp q hq hq' ((H.memLpC q).toLp gC) w) (gC w) with hV
  have hVw : ∀ Ω, TauCeti.HasWeakFDerivOn volume Ω (TauCeti.cauchyTransform gC) V := fun Ω ↦
    TauCeti.hasWeakFDerivOn_cauchyTransform_of_memLp hq hq' (H.memLpC q) H.supportC Ω
  have hWw : ∀ Ω, TauCeti.HasWeakFDerivOn volume Ω
      (fun x ↦ gradMap (TauCeti.cauchyTransform gC x)) fun x ↦ gradMap.comp (V x) := fun Ω ↦
    (hVw Ω).clm_comp gradMap
  let B : TopologicalSpace.Opens ℂ := ⟨ball 0 r, isOpen_ball⟩
  have hm : ∀ K : ℝ≥0, K ≤ C₁ + K₂ + K₃ → ∀ x : ℝ≥0∞, (K : ℝ≥0∞) * x ≤
      ((C₁ + K₂ + K₃ : ℝ≥0) : ℝ≥0∞) * x := fun K hK x ↦ by gcongr
  refine ⟨fun x ↦ gradMap.comp (V x), hWw, ?_, ?_, ?_⟩
  · exact (h1 H.meas.aestronglyMeasurable H.supp).trans
      (hm C₁ (le_add_right (le_add_right le_rfl)) _)
  · refine le_trans ?_ (hm K₂ (le_add_right (le_add_left le_rfl)) _)
    have h2 := TauCeti.eLpNorm_cauchyTransform_le (c := 0) (r := r') (R := r') hq.le
      (H.memLpC q).aestronglyMeasurable.restrict hsupp
    calc _ ≤ ‖gradMap‖₊ * eLpNorm (TauCeti.cauchyTransform gC) q (volume.restrict (ball 0 r)) :=
          eLpNorm_clm_le (hWw B).locallyIntegrableOn.aestronglyMeasurable
            (fun x ↦ gradMap.le_opNorm _) q
      _ ≤ ‖gradMap‖₊ * ((2 * (r' + r') : ℝ≥0) * eLpNorm gC q volume) := by
          gcongr
          refine (eLpNorm_mono_measure _ (Measure.restrict_mono ball_subset_closedBall le_rfl)).trans
            (h2.trans ?_)
          exact mul_le_mul' le_rfl (eLpNorm_restrict_le gC q volume _)
      _ = _ := by
          rw [hgC, H.eLpNormC, H.eLpNorm_restrict, ← mul_assoc, ← ENNReal.coe_mul]
  · refine le_trans ?_ (hm K₃ (le_add_left le_rfl) _)
    have h3 := TauCeti.eLpNorm_wirtingerPartsCLM_beurlingLp_le hq hq' (H.memLpC q)
    calc _ ≤ ‖gradMap‖₊ * eLpNorm V q (volume.restrict (ball 0 r)) :=
          eLpNorm_clm_le (hWw B).locallyIntegrableOn_deriv.aestronglyMeasurable
            (fun x ↦ gradMap.opNorm_comp_le (V x)) q
      _ ≤ ‖gradMap‖₊ * (((‖TauCeti.beurlingLp (F := ℂ) q hq hq'‖₊ : ℝ≥0∞) + 1) *
          eLpNorm gC q volume) := by
          gcongr
          exact (eLpNorm_restrict_le V q volume (ball 0 r)).trans h3
      _ = _ := by
          rw [hgC, H.eLpNormC, H.eLpNorm_restrict, ← mul_assoc]
          simp only [K₃, ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one]

end AKMW.Limit

end
