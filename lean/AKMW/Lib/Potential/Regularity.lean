module

public import AKMW.Lib.Potential.DensityFunction
public import AKMW.Lib.Potential.Laplace
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Sobolev
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gain
public import TauCeti.Analysis.Sobolev.Wkp.Classical
public import TauCeti.Analysis.Sobolev.Wkp.Laplacian
public import TauCeti.Analysis.Sobolev.Wkp.InteriorMorrey
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# `W^{2,p}` and `C^{1,α}` regularity of `hatQ` (paper 930-935)

Where the minimizer has bounded density `f`, `hatQ` is locally in `W^{2,p}` for every
`1 < p < ∞`, with `Δ₀ hatQ = 4π f`, and in `C^{1,α}` for every `α < 1`.
-/

open MeasureTheory Filter Topology Set Metric Complex TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal ContDiff Distributions Convolution

public section

namespace AKMW.Potential

open TauCeti

variable {Q : ℂ → EReal} {σ : Measure ℂ}

/-- `hatQ` is locally in `W^{2,p}` where the minimizer has bounded density, and the trace of its
weak Hessian is `4π f`. -/
theorem IsMinimizer.exists_wkp (h : IsMinimizer Q σ) {V W : Opens ℂ} {f : ℂ → ℝ}
    (hVb : Bornology.IsBounded (V : Set ℂ)) (hWV : closure (W : Set ℂ) ⊆ V)
    (hfm : Measurable f) {C : ℝ} (hf0 : ∀ z, 0 ≤ f z) (hfC : ∀ z, f z ≤ C)
    (hfV : ∀ z ∉ (V : Set ℂ), f z = 0)
    (hf : σ.restrict V = volume.withDensity fun z ↦ ENNReal.ofReal (f z))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p ≠ ⊤) :
    ∃ u : Wkp volume W p 2, (Wkp.value 2 u : ℂ → ℝ) =ᵐ[volume.restrict W] realHat Q σ ∧
      (fun x ↦ LinearMap.trace ℝ ℂ (Wkp.iteratedGradient 1 u x)) =ᵐ[volume.restrict W]
        fun x ↦ 4 * Real.pi * f x := by
  have hWb : Bornology.IsBounded (W : Set ℂ) := hVb.subset (subset_closure.trans hWV)
  have hWc : IsCompact (closure (W : Set ℂ)) := hWb.isCompact_closure
  have hfc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact hVb.isCompact_closure fun z hz ↦ by
      by_contra hcon
      exact hz (hfV z fun hzV ↦ hcon (subset_closure hzV))
  have hfb : ∀ z, ‖f z‖ ≤ C := fun z ↦ by rw [Real.norm_of_nonneg (hf0 z)]; exact hfC z
  have hfL : MemLp f p := by
    have h1 : MemLp f ⊤ := memLp_top_of_bound hfm.aestronglyMeasurable C (.of_forall hfb)
    exact h1.mono_exponent_of_measure_support_ne_top (s := tsupport f)
      (fun z hz ↦ image_eq_zero_of_notMem_tsupport hz) hfc.isCompact.measure_lt_top.ne le_top
  have hfi : Integrable f := by
    have h1 : MemLp f ⊤ := memLp_top_of_bound hfm.aestronglyMeasurable C (.of_forall hfb)
    exact memLp_one_iff_integrable.1 (h1.mono_exponent_of_measure_support_ne_top (s := tsupport f)
      (fun z hz ↦ image_eq_zero_of_notMem_tsupport hz) hfc.isCompact.measure_lt_top.ne le_top)
  set N : ℂ → ℝ := planarNewtonianKernel ⋆ f with hN
  obtain ⟨w, hw, -⟩ := exists_wkp_two_value_ae_eq_planarNewtonianKernel_convolution hp hp' hfL hfc
    hVb
  have hNi : LocallyIntegrableOn N V volume :=
    (Wkp.locallyIntegrableOn_value 2 w).congr hw
  -- `hatQ + 4π N` is weakly harmonic on `V`
  have hharm : WeaklyHarmonicOn volume V (realHat Q σ - (-(4 * Real.pi)) • N) := by
    refine weaklyHarmonicOn_sub_of_integral_laplacian_smul_eq
      (h.locallyIntegrable.locallyIntegrableOn _) (hNi.smul _) fun φ ↦ ?_
    have hφ : ContDiff ℝ ∞ (φ : ℂ → ℝ) := φ.contDiff
    have hφc : HasCompactSupport (φ : ℂ → ℝ) := φ.hasCompactSupport
    have h1 := h.integral_mul_laplacian hφ hφc
    have h2 := integral_laplacian_mul_planarNewtonianKernel_convolution hfi hfc
      (hφ.of_le (by simp)) hφc
    have h3 : ∫ z, φ z ∂σ = ∫ z, φ z * f z :=
      integral_eq_density hfm hf0 hf fun z hz ↦
        image_eq_zero_of_notMem_tsupport fun hzt ↦ hz (φ.tsupport_subset hzt)
    calc ∫ x, (Laplacian.laplacian (φ : ℂ → ℝ) : ℂ → ℝ) x • realHat Q σ x
        = ∫ x, realHat Q σ x * (Laplacian.laplacian (φ : ℂ → ℝ) : ℂ → ℝ) x := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          simp only [smul_eq_mul, mul_comm]
      _ = -(4 * Real.pi) * ∫ x, (Laplacian.laplacian (φ : ℂ → ℝ) : ℂ → ℝ) x * N x := by
          rw [h1, h3, h2]; ring
      _ = ∫ x, (Laplacian.laplacian (φ : ℂ → ℝ) : ℂ → ℝ) x • ((-(4 * Real.pi)) • N) x := by
          rw [← integral_const_mul]
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
  obtain ⟨v, hv, hve⟩ := hharm.exists_harmonicOnNhd_ae_eq
  have hWV' : (W : Set ℂ) ⊆ V := subset_closure.trans hWV
  obtain ⟨u₁, hu₁⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (p := p)
    (Omega := W) 2 V.isOpen hv.contDiffOn hWc subset_closure hWV
  obtain ⟨u₂, hu₂, -⟩ := exists_wkp_two_value_ae_eq_planarNewtonianKernel_convolution hp hp' hfL
    hfc hWb
  have hval : (Wkp.value 2 (u₁ + (-(4 * Real.pi)) • u₂) : ℂ → ℝ) =ᵐ[volume.restrict W]
      realHat Q σ := by
    filter_upwards [Wkp.value_add_ae 2 u₁ ((-(4 * Real.pi)) • u₂),
      Wkp.value_smul_ae 2 (-(4 * Real.pi)) u₂, hu₁, hu₂,
      ae_restrict_of_ae_restrict_of_subset hWV' hve] with x h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, ← h5, Pi.sub_apply, Pi.smul_apply]
    exact sub_add_cancel _ _
  refine ⟨_, hval, ?_⟩
  rw [← Wkp.forall_integral_laplacian_smul_value_eq_iff _
    ((hfi.const_mul (4 * Real.pi)).locallyIntegrable.locallyIntegrableOn _)]
  intro φ
  have hφ : ContDiff ℝ ∞ (φ : ℂ → ℝ) := φ.contDiff
  have hφc : HasCompactSupport (φ : ℂ → ℝ) := φ.hasCompactSupport
  have h0 : ∀ z ∉ (W : Set ℂ), (Laplacian.laplacian (φ : ℂ → ℝ) : ℂ → ℝ) z = 0 := fun z hz ↦ by
    refine image_eq_zero_of_notMem_tsupport fun hzt ↦ hz (φ.tsupport_subset ?_)
    exact tsupport_laplacian_subset _ hzt
  have h3 : ∫ z, φ z ∂σ = ∫ z, φ z * f z :=
    integral_eq_density hfm hf0 hf fun z hz ↦
      image_eq_zero_of_notMem_tsupport fun hzt ↦ hz (hWV' (φ.tsupport_subset hzt))
  calc _ = ∫ x in (W : Set ℂ), (Laplacian.laplacian (φ : ℂ → ℝ) : ℂ → ℝ) x •
        Wkp.value 2 (u₁ + (-(4 * Real.pi)) • u₂) x := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
        rw [h0 x hx, zero_smul]
    _ = ∫ x in (W : Set ℂ), realHat Q σ x * (Laplacian.laplacian (φ : ℂ → ℝ) : ℂ → ℝ) x := by
        refine integral_congr_ae (hval.mono fun x hx ↦ ?_)
        simp only [smul_eq_mul]
        rw [hx, mul_comm]
    _ = ∫ x, realHat Q σ x * (Laplacian.laplacian (φ : ℂ → ℝ) : ℂ → ℝ) x := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
        rw [h0 x hx, mul_zero]
    _ = ∫ x, φ x • (4 * Real.pi * f x) := by
        rw [h.integral_mul_laplacian hφ hφc, h3, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [smul_eq_mul]
        ring

/-- `hatQ` is `C¹`, with locally `α`-Hölder derivative for every `α < 1`, where the minimizer has
bounded density (931-935). -/
theorem IsMinimizer.holder (h : IsMinimizer Q σ) {V : Set ℂ} (hVo : IsOpen V)
    (hVb : Bornology.IsBounded V) {C : ℝ≥0} (hC : σ.restrict V ≤ C • volume)
    {W : Set ℂ} (hWo : IsOpen W) (hWV : closure W ⊆ V) :
    ContDiffOn ℝ 1 (realHat Q σ) W ∧ ∀ α : ℝ, 0 < α → α < 1 → ∀ K ⊆ W, IsCompact K →
      ∃ c, ∀ z ∈ K, ∀ w ∈ K,
        ‖fderiv ℝ (realHat Q σ) z - fderiv ℝ (realHat Q σ) w‖ ≤ c * ‖z - w‖ ^ α := by
  have := h.prob
  obtain ⟨f, hfm, hf0, hfC, hfV, hf⟩ := exists_density hVo.measurableSet hC
  have key : ∀ p : ℝ≥0∞, 2 < p → p ≠ ⊤ → ContDiffOn ℝ 1 (realHat Q σ) W ∧
      ∀ K ⊆ W, IsCompact K → ∃ c : ℝ≥0,
        HolderOnWith c ((1 : ℝ≥0∞) - 2 / p).toNNReal (fderiv ℝ (realHat Q σ)) K := by
    intro p hp hp'
    have hp1 : 1 < p := (by norm_num : (1 : ℝ≥0∞) < 2).trans hp
    have : Fact (1 ≤ p) := ⟨hp1.le⟩
    obtain ⟨u, hu, -⟩ := h.exists_wkp (V := ⟨V, hVo⟩) (W := ⟨W, hWo⟩) hVb hWV hfm hf0 hfC hfV hf
      hp1 hp'
    have hfin : (Module.finrank ℝ ℂ : ℝ≥0∞) = 2 := by rw [Complex.finrank_real_complex]; norm_num
    have hd : (Module.finrank ℝ ℂ : ℝ≥0∞) < p := by rwa [hfin]
    set g := TauCeti.MeasureTheory.preciseRepresentative volume (Wkp.value 2 u : ℂ → ℝ) with hg
    have hg1 : ContDiffOn ℝ 1 g W := by exact_mod_cast Wkp.contDiffOn_preciseRepresentative hd 1 u
    have hgae : g =ᵐ[volume.restrict W] realHat Q σ :=
      (Wkp.ae_eq_preciseRepresentative 2 u).symm.trans hu
    have heq : EqOn g (realHat Q σ) W := Measure.eqOn_open_of_ae_eq hgae hWo hg1.continuousOn
      ((h.continuousOn_realHat hVo hC).mono (subset_closure.trans hWV))
    refine ⟨hg1.congr heq.symm, fun K hKW hK ↦ ?_⟩
    obtain ⟨c, hc⟩ := Wkp.exists_holderOnWith_fderiv_preciseRepresentative_of_isCompact hd u hK hKW
    rw [hfin] at hc
    refine ⟨c, fun x hx y hy ↦ ?_⟩
    have h1 : ∀ z ∈ W, fderiv ℝ (realHat Q σ) z = fderiv ℝ g z := fun z hz ↦
      (Filter.EventuallyEq.fderiv_eq (heq.eventuallyEq_of_mem (hWo.mem_nhds hz))).symm
    rw [h1 x (hKW hx), h1 y (hKW hy)]
    exact hc x hx y hy
  refine ⟨(key 3 (by norm_num) (by norm_num)).1, fun α h0 h1 K hKW hK ↦ ?_⟩
  have h2 : (0 : ℝ) < 1 - α := by linarith
  have h3 : (2 : ℝ) < 2 / (1 - α) := by rw [lt_div_iff₀ h2]; linarith
  obtain ⟨c, hc⟩ := (key (ENNReal.ofReal (2 / (1 - α)))
    (by rw [← ENNReal.ofReal_ofNat 2]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 h3)
    ENNReal.ofReal_ne_top).2 K hKW hK
  have h4 : (((1 : ℝ≥0∞) - 2 / ENNReal.ofReal (2 / (1 - α))).toNNReal : ℝ) = α := by
    have h5 : (2 : ℝ≥0∞) / ENNReal.ofReal (2 / (1 - α)) = ENNReal.ofReal (1 - α) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1
      field_simp
    rw [h5, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h2.le, sub_sub_cancel]
    exact Real.coe_toNNReal α h0.le
  refine ⟨c, fun z hz w hw ↦ ?_⟩
  have h6 := hc.dist_le hz hw
  rwa [h4, dist_eq_norm, dist_eq_norm] at h6

end AKMW.Potential

end
