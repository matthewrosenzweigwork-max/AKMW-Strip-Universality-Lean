module

public import AKMW.Lib.Growth.VNBasic
public import AKMW.Lib.Growth.Kato
public import AKMW.Lib.Limit.Support
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# The Laplacian of the potential off the removed set (paper 1148-1163)

`ρ_N` is the density of `Δ₀ Ψ_N / 2` where the truncated logarithm is retained, `0 ≤ ρ_N ≤ C 1_{D_N}`,
and `Δ₀ w_N = -ρ_N` for `w_N = log (C₀⁻¹ s |P ∘ ζ_N|) - (N/2) hatQ ∘ ζ_N` off the zeros of `P ∘ ζ_N`.
-/

open MeasureTheory Filter Topology Set Metric Complex InnerProductSpace
open scoped ENNReal NNReal ContDiff

public section

namespace AKMW.Growth

open AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D E G U : Set ℂ} {M c C₀ θ : ℝ} {N : ℕ} {a : ℂ}
  {P : Polynomial ℂ} {φ : ℂ → ℝ}

theorem rhoN_of_mem {z : ℂ} (hD : chart a (scale c N) θ z ∈ D \ E) :
    rhoN Q D E c N a θ z = 2 / c * fieldLap Q (chart a (scale c N) θ z) := by
  have h1 : z ∈ (rescaledSet E a (scale c N) θ)ᶜ := hD.2
  have h2 : z ∈ rescaledSet D a (scale c N) θ := hD.1
  rw [rhoN, indicator_of_mem h1, lapPsiN, indicator_of_mem h2]
  ring

theorem rhoN_of_notMem {z : ℂ} (hD : chart a (scale c N) θ z ∉ D \ E) :
    rhoN Q D E c N a θ z = 0 := by
  by_cases h1 : z ∈ (rescaledSet E a (scale c N) θ)ᶜ
  · have h2 : z ∉ rescaledSet D a (scale c N) θ := fun h ↦ hD ⟨h, h1⟩
    rw [rhoN, indicator_of_mem h1, lapPsiN, indicator_of_notMem h2, zero_div]
  · rw [rhoN, indicator_of_notMem h1]

/-- An almost everywhere statement in microscopic coordinates. -/
theorem ae_chart {p : ℂ → Prop} (h : ∀ᵐ Z ∂area, p Z) (a : ℂ) {s : ℝ} (hs : s ≠ 0) (θ : ℝ) :
    ∀ᵐ z ∂area, p (chart a s θ z) :=
  area_preimage_chart a hs θ (E := {Z | ¬p Z}) h

/-- (1156): `0 ≤ ρ_N ≤ (2M/c) 1_{D_N}`. -/
theorem rhoN_bounds (H : Region Q σ D E U M) (hc : 0 < c) (hN : 0 < N) :
    ∀ᵐ z ∂area, 0 ≤ rhoN Q D E c N a θ z ∧
      rhoN Q D E c N a θ z ≤ (rescaledSet D a (scale c N) θ).indicator (fun _ ↦ 2 * M / c) z := by
  filter_upwards [ae_chart H.bounds a (scale_pos hc hN).ne' θ] with z hz
  by_cases hD : chart a (scale c N) θ z ∈ D \ E
  · obtain ⟨h1, h2⟩ := hz hD
    have h3 : z ∈ rescaledSet D a (scale c N) θ := hD.1
    rw [rhoN_of_mem hD, indicator_of_mem h3]
    refine ⟨by positivity, ?_⟩
    calc 2 / c * fieldLap Q (chart a (scale c N) θ z) ≤ 2 / c * M := by gcongr
      _ = 2 * M / c := by ring
  · rw [rhoN_of_notMem hD]
    by_cases h3 : z ∈ rescaledSet D a (scale c N) θ
    · rw [indicator_of_mem h3]
      exact ⟨le_rfl, by have := H.M_nonneg; positivity⟩
    · rw [indicator_of_notMem h3]; exact ⟨le_rfl, le_rfl⟩

theorem measurableSet_rescaledSet (hD : MeasurableSet D) (a : ℂ) (s θ : ℝ) :
    MeasurableSet (rescaledSet D a s θ) := (continuous_chart a s θ).measurable hD

theorem locallyIntegrable_rhoN (H : Region Q σ D E U M) (hc : 0 < c) (hN : 0 < N) :
    LocallyIntegrable (rhoN Q D E c N a θ) volume := by
  set S : Set ℂ := chart a (scale c N) θ ⁻¹' (D \ E) with hS
  have hSm : MeasurableSet S :=
    (continuous_chart a (scale c N) θ).measurable (H.measD.diff H.isClosed.measurableSet)
  have h1 : ContinuousOn (fun z ↦ 2 / c * fieldLap Q (chart a (scale c N) θ z)) S :=
    continuousOn_const.mul ((Potential.IsC2On.continuousOn_fieldLap H.c2).comp
      (continuous_chart a _ θ).continuousOn fun z hz ↦ H.cover hz)
  have h2 : rhoN Q D E c N a θ =
      S.indicator fun z ↦ 2 / c * fieldLap Q (chart a (scale c N) θ z) := by
    funext z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz, rhoN_of_mem hz]
    · rw [indicator_of_notMem hz, rhoN_of_notMem hz]
  have h3 : AEStronglyMeasurable (rhoN Q D E c N a θ) volume := by
    rw [h2]; exact (aestronglyMeasurable_indicator_iff hSm).2 (h1.aestronglyMeasurable hSm)
  refine (locallyIntegrable_const (2 * M / c)).mono h3 ?_
  filter_upwards [Potential.ae_area_iff.1 (rhoN_bounds (a := a) (θ := θ) H hc hN)] with z hz
  have h4 : 0 ≤ 2 * M / c := by have := H.M_nonneg; positivity
  rw [Real.norm_of_nonneg hz.1, Real.norm_of_nonneg h4]
  exact hz.2.trans (indicator_le_self' (fun _ _ ↦ h4) z)

/-- `N ∫ (hatQ ∘ ζ_N) Δ₀φ = ∫ 2 ρ_N φ` for test functions off the preimage of `E`. -/
theorem integral_hatQ_chart (H : Region Q σ D E U M) (hc : 0 < c) (hN : 0 < N)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hU : ∀ z ∈ tsupport φ, chart a (scale c N) θ z ∉ E) :
    N * ∫ z, (hatQ Q σ (chart a (scale c N) θ z)).toReal * (Laplacian.laplacian φ : ℂ → ℝ) z =
      ∫ z, 2 * rhoN Q D E c N a θ z * φ z := by
  have hs := scale_pos hc hN
  have hmul := mul_scale_sq hc hN
  have hρ : ∀ z, chart a (scale c N) θ z ∉ E → 2 * rhoN Q D E c N a θ z * φ z =
      c⁻¹ * D.indicator (fun Z ↦ 4 * fieldLap Q Z) (chart a (scale c N) θ z) * φ z := by
    intro z hz
    by_cases hD : chart a (scale c N) θ z ∈ D
    · rw [rhoN_of_mem ⟨hD, hz⟩, indicator_of_mem hD]; ring
    · rw [rhoN_of_notMem fun h ↦ hD h.1, indicator_of_notMem hD]; ring
  set s := scale c N with hsd
  set e := chartHomeo a hs.ne' θ with he
  set ψ : ℂ → ℝ := φ ∘ e.symm with hψ
  have hψφ : ∀ z, ψ (chart a s θ z) = φ z := fun z ↦ congrArg φ (e.symm_apply_apply z)
  have hψd : ContDiff ℝ ∞ ψ := by
    refine hφ.comp ?_
    change ContDiff ℝ ∞ fun Z ↦ ((s : ℂ) * exp (θ * I))⁻¹ * (Z - a)
    fun_prop
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph e.symm
  have hψU : tsupport ψ ⊆ Eᶜ := by
    intro Z hZ
    rw [hψ, tsupport_comp_eq_preimage] at hZ
    have := hU _ hZ
    rwa [show chart a s θ (e.symm Z) = Z from e.apply_symm_apply Z] at this
  have hL := H.laplacian ψ hψd hψc hψU
  rw [Limit.integral_area, setIntegral_area] at hL
  have hL' := mul_left_cancel₀ (by positivity : (Real.pi⁻¹ : ℝ) ≠ 0) hL
  have hΔ : ∀ z, (Laplacian.laplacian φ : ℂ → ℝ) z =
      s ^ 2 * (Laplacian.laplacian ψ : ℂ → ℝ) (chart a s θ z) := fun z ↦ by
    rw [← laplacian_comp_chart, funext hψφ]
  have e1 : ∫ z, (hatQ Q σ (chart a s θ z)).toReal * (Laplacian.laplacian φ : ℂ → ℝ) z =
      ∫ Z, (hatQ Q σ Z).toReal * (Laplacian.laplacian ψ : ℂ → ℝ) Z := by
    rw [← integral_chart (a := a) (θ := θ) hs.ne'
      (fun Z ↦ (hatQ Q σ Z).toReal * (Laplacian.laplacian ψ : ℂ → ℝ) Z), ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z ↦ by simp only [hΔ]; ring)
  have e2 : ∫ Z in D, 4 * fieldLap Q Z * ψ Z =
      s ^ 2 * ∫ z, D.indicator (fun Z ↦ 4 * fieldLap Q Z * ψ Z) (chart a s θ z) := by
    rw [integral_chart hs.ne', integral_indicator H.measD]
  rw [e1, hL', e2, ← mul_assoc, hmul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only
  by_cases hz : z ∈ tsupport φ
  · rw [hρ z (hU z hz)]
    by_cases hD : chart a s θ z ∈ D
    · rw [indicator_of_mem hD, indicator_of_mem hD, hψφ]; ring
    · rw [indicator_of_notMem hD, indicator_of_notMem hD]; ring
  · have h0 := image_eq_zero_of_notMem_tsupport hz
    by_cases hD : chart a s θ z ∈ D
    · rw [indicator_of_mem hD, hψφ, h0]; ring
    · rw [indicator_of_notMem hD, h0]; ring

theorem integrable_hatQ_chart (H : Region Q σ D E U M) {s : ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hU : ∀ z ∈ tsupport φ, chart a s θ z ∉ E) :
    Integrable fun z ↦ (hatQ Q σ (chart a s θ z)).toReal * (Laplacian.laplacian φ : ℂ → ℝ) z :=
  integrable_mul_laplacian (V := chart a s θ ⁻¹' Eᶜ)
    (H.smooth.continuousOn.comp (continuous_chart a s θ).continuousOn fun _ hz ↦ hz)
    (hφ.of_le (by simp)) hφc hU

/-- (1148-1150): `ρ_N` is the density of `Δ₀ Ψ_N / 2` off the preimage of `E`. -/
theorem integral_PsiN_laplacian_off (H : Region Q σ D E U M) (hc : 0 < c) (hN : 0 < N)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hU : ∀ z ∈ tsupport φ, chart a (scale c N) θ z ∉ E) :
    ∫ z, PsiN Q σ N a (scale c N) θ z * (Laplacian.laplacian φ : ℂ → ℝ) z =
      ∫ z, 2 * rhoN Q D E c N a θ z * φ z := by
  have i1 := integrable_hatQ_chart H hφ hφc hU
  have i2 : Integrable fun z ↦ 2 * (HN Q N a (scale c N) θ z).re *
      (Laplacian.laplacian φ : ℂ → ℝ) z :=
    integrable_mul_laplacian (V := univ) (continuous_const.mul
      (continuous_re.comp differentiable_HN.continuous)).continuousOn (hφ.of_le (by simp)) hφc
      (subset_univ _)
  have e3 : ∀ z, PsiN Q σ N a (scale c N) θ z * (Laplacian.laplacian φ : ℂ → ℝ) z =
      N * ((hatQ Q σ (chart a (scale c N) θ z)).toReal * (Laplacian.laplacian φ : ℂ → ℝ) z) -
        2 * (HN Q N a (scale c N) θ z).re * (Laplacian.laplacian φ : ℂ → ℝ) z := fun z ↦ by
    rw [PsiN]; ring
  simp_rw [e3]
  rw [integral_sub (i1.const_mul _) i2, integral_const_mul,
    integral_harmonic_laplacian harmonicOnNhd_two_re_HN hφ hφc, sub_zero,
    integral_hatQ_chart H hc hN hφ hφc hU]

/-- `log (C₀⁻¹ s |P ∘ ζ_N|)` is harmonic off the zeros of `P ∘ ζ_N`. -/
theorem integral_log_laplacian (hE : IsClosed E) {s : ℝ} (hs : 0 < s) (hC₀ : 0 < C₀)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hU : tsupport φ ⊆ good E a s θ P) :
    ∫ z, Real.log (C₀⁻¹ * s * ‖P.eval (chart a s θ z)‖) *
      (Laplacian.laplacian φ : ℂ → ℝ) z = 0 := by
  set O : TopologicalSpace.Opens ℂ := ⟨good E a s θ P, isOpen_good hE⟩ with hO
  have h1 : HarmonicOnNhd (fun z ↦ Real.log (C₀⁻¹ * s * ‖P.eval (chart a s θ z)‖)) (O : Set ℂ) := by
    intro z hz
    have h2 : Differentiable ℂ fun w ↦ ((C₀⁻¹ * s : ℝ) : ℂ) * P.eval (chart a s θ w) := by
      refine (P.differentiable.comp ?_).const_mul _
      unfold chart; fun_prop
    have h3 : (fun w ↦ Real.log (C₀⁻¹ * s * ‖P.eval (chart a s θ w)‖)) =
        fun w ↦ Real.log ‖((C₀⁻¹ * s : ℝ) : ℂ) * P.eval (chart a s θ w)‖ := by
      funext w
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h3]
    refine AnalyticAt.harmonicAt_log_norm (h2.analyticAt z) (mul_ne_zero ?_ hz.2)
    exact ofReal_ne_zero.2 (by positivity)
  have h2 := (h1.weaklyHarmonicOn (μ := volume)).integral_laplacian_smul_eq_zero
    ⟨φ, hφ, hφc, hU⟩
  rw [← h2]
  exact integral_congr_ae (.of_forall fun z ↦ by simp [mul_comm])

/-- `Δ₀ w_N = -ρ_N` off the zeros. -/
theorem integral_wN_laplacian (H : Region Q σ D E U M) (hc : 0 < c) (hN : 0 < N) (hC₀ : 0 < C₀)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hU : tsupport φ ⊆ good E a (scale c N) θ P) :
    ∫ z, wN Q σ C₀ N a (scale c N) θ P z * (Laplacian.laplacian φ : ℂ → ℝ) z =
      -∫ z, rhoN Q D E c N a θ z * φ z := by
  have hs := scale_pos hc hN
  have hUE : ∀ z ∈ tsupport φ, chart a (scale c N) θ z ∉ E := fun z hz ↦ (hU hz).1
  have i1 := integrable_hatQ_chart H hφ hφc hUE
  have h1 := integral_hatQ_chart H hc hN hφ hφc hUE
  have i3 : Integrable fun z ↦ wN Q σ C₀ N a (scale c N) θ P z *
      (Laplacian.laplacian φ : ℂ → ℝ) z :=
    integrable_mul_laplacian (contDiffOn_wN H hC₀ hs).continuousOn (hφ.of_le (by simp)) hφc hU
  have e3 : ∀ z, wN Q σ C₀ N a (scale c N) θ P z * (Laplacian.laplacian φ : ℂ → ℝ) z =
      Real.log (C₀⁻¹ * scale c N * ‖P.eval (chart a (scale c N) θ z)‖) *
        (Laplacian.laplacian φ : ℂ → ℝ) z -
      N / 2 * ((hatQ Q σ (chart a (scale c N) θ z)).toReal *
        (Laplacian.laplacian φ : ℂ → ℝ) z) := fun z ↦ by rw [wN]; ring
  have i2 : Integrable fun z ↦ Real.log (C₀⁻¹ * scale c N * ‖P.eval (chart a (scale c N) θ z)‖) *
      (Laplacian.laplacian φ : ℂ → ℝ) z := by
    refine (i3.add (i1.const_mul (N / 2))).congr (.of_forall fun z ↦ ?_)
    simp only [Pi.add_apply, e3]; ring
  simp_rw [e3]
  rw [integral_sub i2 (i1.const_mul _), integral_const_mul,
    integral_log_laplacian H.isClosed hs hC₀ hφ hφc hU, zero_sub, div_mul_eq_mul_div, h1]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  ring

/-- The assumptions of the truncation argument hold for `v_N`. -/
theorem exists_truncated (H : Region Q σ D E U M) (hc : 0 < c) (hN : 0 < N) (hC₀ : 0 < C₀)
    (hG : Cut Q σ E G C₀ N (scale c N) P) (hP : P.degree < N) (a : ℂ) (θ : ℝ) :
    ∃ K : ℝ≥0, Truncated (good E a (scale c N) θ P) (wN Q σ C₀ N a (scale c N) θ P)
      (vN Q σ E C₀ N a (scale c N) θ P) (rhoN Q D E c N a θ) K := by
  have hs := scale_pos hc hN
  have hsupp := hasCompactSupport_vN (a := a) (θ := θ) H hC₀ hs hP
  obtain ⟨K, hK⟩ :=
    (locallyLipschitz_vN (a := a) (θ := θ) H hG hC₀ hs).exists_lipschitzWith_of_hasCompactSupport
      hsupp
  exact ⟨K, isOpen_good H.isClosed, contDiffOn_wN H hC₀ hs, fun z hz ↦ vN_eq_max hC₀ hs hz, hK,
    hsupp, tsupport_vN_subset H hG hC₀ hs, locallyIntegrable_rhoN H hc hN,
    (Potential.ae_area_iff.1 (rhoN_bounds H hc hN)).mono fun z hz ↦ hz.1,
    fun φ hφ hφc hU ↦ integral_wN_laplacian H hc hN hC₀ hφ hφc hU⟩

end AKMW.Growth

end
