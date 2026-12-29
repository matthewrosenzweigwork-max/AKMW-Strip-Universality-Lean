module

public import AKMW.Lib.Limit.Rescaled
public import AKMW.Lib.Limit.StripLaplacian
public import AKMW.Defs.PsiN

/-!
# The distributional Laplacian of `Ψ_N` (985-987)

`∫ Ψ_N Δφ = ∫ (4/c) 1_{D_N} (ΔQ ∘ ζ_N) φ` for test functions supported in the preimage of `U`.
-/

open MeasureTheory Filter Topology Set Metric Complex InnerProductSpace
open scoped ENNReal

public section

namespace AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D U : Set ℂ} {c s θ : ℝ} {N : ℕ} {a : ℂ} {φ : ℂ → ℝ}

theorem integral_area (f : ℂ → ℝ) : ∫ z, f z ∂area = Real.pi⁻¹ * ∫ z, f z := by
  rw [area, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem setIntegral_area (f : ℂ → ℝ) (E : Set ℂ) :
    ∫ z in E, f z ∂area = Real.pi⁻¹ * ∫ z in E, f z := by
  rw [area, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul]

theorem integral_chart (hs : s ≠ 0) (f : ℂ → ℝ) :
    s ^ 2 * ∫ z, f (chart a s θ z) = ∫ Z, f Z := by
  have h := integral_map_equiv (μ := volume) (chartHomeo a hs θ).toMeasurableEquiv f
  have h' : ⇑(chartHomeo a hs θ).toMeasurableEquiv = chart a s θ := rfl
  rw [h', map_chart_volume a hs, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul] at h
  rw [← h, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem laplacian_comp_chart (ψ : ℂ → ℝ) (z : ℂ) :
    (Laplacian.laplacian (fun z ↦ ψ (chart a s θ z)) : ℂ → ℝ) z =
      s ^ 2 * (Laplacian.laplacian ψ : ℂ → ℝ) (chart a s θ z) := by
  have h1 : (fun z ↦ ψ (chart a s θ z)) =
      (fun y ↦ (fun w ↦ ψ (w + a)) (s • y)) ∘ rotation (Circle.exp θ) := by
    ext z
    simp only [Function.comp_apply, chart, rotation_apply, Circle.coe_exp, real_smul]
    congr 1; ring
  have h2 := congrFun (TauCeti.laplacian_comp_smul_right s (fun w ↦ ψ (w + a)))
    (rotation (Circle.exp θ) z)
  have h3 := congrFun (TauCeti.laplacian_comp_add_right ψ a) (s • rotation (Circle.exp θ) z)
  rw [h1, TauCeti.laplacian_comp_linearIsometryEquiv_right, Function.comp_apply]
  refine h2.trans ?_
  refine (congrArg (fun t : ℝ ↦ s ^ 2 • t) h3).trans ?_
  simp only [smul_eq_mul, rotation_apply, Circle.coe_exp, real_smul, chart]
  congr 2; ring

theorem differentiable_HN : Differentiable ℂ (HN Q N a s θ) := by
  unfold HN; fun_prop

theorem harmonicOnNhd_two_re_HN : HarmonicOnNhd (fun z ↦ 2 * (HN Q N a s θ z).re) univ := by
  have : (fun z ↦ 2 * (HN Q N a s θ z).re) = fun z ↦ (2 * HN Q N a s θ z).re := by
    ext z; simp
  rw [this]
  exact harmonicOnNhd_re (differentiable_HN.const_mul 2)

theorem continuousOn_PsiN (H : Near Q σ D c U) :
    ContinuousOn (PsiN Q σ N a s θ) (chart a s θ ⁻¹' U) := by
  unfold PsiN
  refine ContinuousOn.sub (continuousOn_const.mul
    (H.cont.comp (continuous_chart a s θ).continuousOn fun z hz ↦ hz)) ?_
  exact (continuous_const.mul (continuous_re.comp differentiable_HN.continuous)).continuousOn

theorem integrable_mul_laplacian {u : ℂ → ℝ} {V : Set ℂ} (hu : ContinuousOn u V)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hV : tsupport φ ⊆ V) :
    Integrable fun z ↦ u z * (Laplacian.laplacian φ : ℂ → ℝ) z := by
  have h := ((hu.mono hV).mul hφ.continuous_laplacian.continuousOn).integrableOn_compact
    (μ := volume) hc
  refine (integrableOn_iff_integrable_of_support_subset fun z hz ↦ ?_).1 h
  by_contra hcon
  exact hz (by simp [laplacian_eq_zero_of_notMem hcon])

/-- (985-987). -/
theorem integral_PsiN_laplacian (H : Near Q σ D c U) (hN : 0 < N)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hU : ∀ z ∈ tsupport φ, chart a (scale c N) θ z ∈ U) :
    ∫ z, PsiN Q σ N a (scale c N) θ z * (Laplacian.laplacian φ : ℂ → ℝ) z =
      ∫ z, lapPsiN Q D c N a θ z * φ z := by
  have hs := scale_pos H.c_pos hN
  have hmul := mul_scale_sq H.c_pos hN
  set s := scale c N with hsd
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le two_le_smooth
  set e := chartHomeo a hs.ne' θ with he
  set ψ : ℂ → ℝ := φ ∘ e.symm with hψ
  have hψφ : ∀ z, ψ (chart a s θ z) = φ z := fun z ↦ congrArg φ (e.symm_apply_apply z)
  have hψd : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    refine hφ.comp ?_
    change ContDiff ℝ (⊤ : ℕ∞) fun Z ↦ ((s : ℂ) * exp (θ * I))⁻¹ * (Z - a)
    fun_prop
  have hψc : HasCompactSupport ψ := hc.comp_homeomorph e.symm
  have hψU : tsupport ψ ⊆ U := by
    intro Z hZ
    rw [hψ, tsupport_comp_eq_preimage] at hZ
    have := hU _ hZ
    rwa [show chart a s θ (e.symm Z) = Z from e.apply_symm_apply Z] at this
  have hL := H.laplacian ψ hψd hψc hψU
  rw [integral_area, setIntegral_area] at hL
  have hL' := mul_left_cancel₀ (by positivity : (Real.pi⁻¹ : ℝ) ≠ 0) hL
  have hΔ : ∀ z, (Laplacian.laplacian φ : ℂ → ℝ) z =
      s ^ 2 * (Laplacian.laplacian ψ : ℂ → ℝ) (chart a s θ z) := fun z ↦ by
    rw [← laplacian_comp_chart, funext hψφ]
  have hVs : tsupport φ ⊆ chart a s θ ⁻¹' U := hU
  have i1 : Integrable fun z ↦ (hatQ Q σ (chart a s θ z)).toReal *
      (Laplacian.laplacian φ : ℂ → ℝ) z :=
    integrable_mul_laplacian (H.cont.comp (continuous_chart a s θ).continuousOn fun z hz ↦ hz)
      hφ2 hc hVs
  have i2 : Integrable fun z ↦ 2 * (HN Q N a s θ z).re * (Laplacian.laplacian φ : ℂ → ℝ) z :=
    integrable_mul_laplacian (V := univ) (continuous_const.mul
      (continuous_re.comp differentiable_HN.continuous)).continuousOn hφ2 hc (subset_univ _)
  have e1 : ∫ z, (hatQ Q σ (chart a s θ z)).toReal * (Laplacian.laplacian φ : ℂ → ℝ) z =
      ∫ Z, (hatQ Q σ Z).toReal * (Laplacian.laplacian ψ : ℂ → ℝ) Z := by
    rw [← integral_chart (a := a) (θ := θ) hs.ne'
      (fun Z ↦ (hatQ Q σ Z).toReal * (Laplacian.laplacian ψ : ℂ → ℝ) Z), ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp only [hΔ]; ring)
  have e2 : ∫ Z in D, 4 * fieldLap Q Z * ψ Z =
      s ^ 2 * ∫ z, D.indicator (fun Z ↦ 4 * fieldLap Q Z * ψ Z) (chart a s θ z) := by
    rw [integral_chart hs.ne', integral_indicator H.measD]
  have e3 : ∀ z, PsiN Q σ N a s θ z * (Laplacian.laplacian φ : ℂ → ℝ) z =
      N * ((hatQ Q σ (chart a s θ z)).toReal * (Laplacian.laplacian φ : ℂ → ℝ) z) -
        2 * (HN Q N a s θ z).re * (Laplacian.laplacian φ : ℂ → ℝ) z := fun z ↦ by
    rw [PsiN]; ring
  simp_rw [e3]
  rw [integral_sub (i1.const_mul _) i2, integral_const_mul,
    integral_harmonic_laplacian harmonicOnNhd_two_re_HN hφ hc, sub_zero, e1, hL', e2,
    ← mul_assoc, hmul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [lapPsiN, ← hsd]
  by_cases hz : chart a s θ z ∈ D
  · have h2 : z ∈ rescaledSet D a s θ := hz
    rw [indicator_of_mem hz, indicator_of_mem h2, hψφ]; ring
  · have h2 : z ∉ rescaledSet D a s θ := hz
    rw [indicator_of_notMem hz, indicator_of_notMem h2]; ring

end AKMW.Limit

end
