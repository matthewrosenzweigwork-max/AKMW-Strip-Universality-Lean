module

public import AKMW.Lib.Limit.Near
public import AKMW.Lib.Limit.SubPotential
public import AKMW.Defs.LapPsiN
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# The rescaled equilibrium measure (992-1011)

`resc σ N a s θ` is the pushforward of `2 N σ` by `ζ_N⁻¹`. Near the origin its density is
`Δ₀ Ψ_N / 2`; its tail `∫_{|w| ≥ R} |w|⁻³` is small uniformly in `N`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal symmDiff

public section

namespace AKMW.Limit

/-- `ζ⁻¹`. -/
@[expose] noncomputable def chartInv (a : ℂ) (s θ : ℝ) (Z : ℂ) : ℂ :=
  (s * exp (θ * I))⁻¹ * (Z - a)

/-- The pushforward of `2 N σ` by `ζ_N⁻¹`. -/
@[expose] noncomputable def resc (σ : Measure ℂ) (N : ℕ) (a : ℂ) (s θ : ℝ) : Measure ℂ :=
  ENNReal.ofReal (2 * N) • σ.map (chartInv a s θ)

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D U : Set ℂ} {c s ρ θ : ℝ} {N : ℕ} {a : ℂ}

theorem measurable_chartInv : Measurable (chartInv a s θ) := by unfold chartInv; fun_prop

theorem chartInv_chart (hs : s ≠ 0) (z : ℂ) : chartInv a s θ (chart a s θ z) = z :=
  (chartHomeo a hs θ).symm_apply_apply z

theorem chart_chartInv (hs : s ≠ 0) (Z : ℂ) : chart a s θ (chartInv a s θ Z) = Z :=
  (chartHomeo a hs θ).apply_symm_apply Z

theorem resc_apply {E : Set ℂ} (hE : MeasurableSet E) :
    resc σ N a s θ E = ENNReal.ofReal (2 * N) * σ (chartInv a s θ ⁻¹' E) := by
  rw [resc, Measure.smul_apply, Measure.map_apply measurable_chartInv hE, smul_eq_mul]

theorem measurable_fieldLap : Measurable (fieldLap Q) := by
  have h : Measurable (fderiv ℝ (fderiv ℝ fun z ↦ (Q z).toReal)) := measurable_fderiv ℝ _
  have : fieldLap Q = fun w ↦ (fderiv ℝ (fderiv ℝ fun z ↦ (Q z).toReal) w 1 1 +
      fderiv ℝ (fderiv ℝ fun z ↦ (Q z).toReal) w I I) / 4 := funext fieldLap_eq
  rw [this]
  exact (((h.apply_continuousLinearMap 1).apply_continuousLinearMap 1).add
    ((h.apply_continuousLinearMap I).apply_continuousLinearMap I)).div_const 4

theorem measurable_lapPsiN (hD : MeasurableSet D) : Measurable (lapPsiN Q D c N a θ) := by
  unfold lapPsiN
  refine Measurable.indicator ?_ ((continuous_chart _ _ _).measurable hD)
  exact (measurable_fieldLap.comp (continuous_chart _ _ _).measurable).const_mul _

theorem lapPsiN_nonneg (H : Near Q σ D c U) {z : ℂ} (hz : chart a (scale c N) θ z ∈ U) :
    0 ≤ lapPsiN Q D c N a θ z := by
  unfold lapPsiN
  by_cases h : z ∈ rescaledSet D a (scale c N) θ
  · rw [indicator_of_mem h]
    exact mul_nonneg (div_nonneg (by norm_num) H.c_pos.le) (H.pos _ hz).le
  · rw [indicator_of_notMem h]

theorem lapPsiN_le (H : Near Q σ D c U) {z : ℂ} (hz : chart a (scale c N) θ z ∈ U) :
    lapPsiN Q D c N a θ z ≤ 8 := by
  have hc := H.c_pos
  unfold lapPsiN
  by_cases h : z ∈ rescaledSet D a (scale c N) θ
  swap
  · rw [indicator_of_notMem h]; norm_num
  rw [indicator_of_mem h]
  calc 4 / c * fieldLap Q (chart a (scale c N) θ z) ≤ 4 / c * (2 * c) := by
        gcongr; exact H.le _ hz
    _ = 8 := by field_simp; norm_num

/-- The density of the rescaled measure on a disc which `ζ_N` maps into `U`. -/
theorem resc_density (H : Near Q σ D c U) (hN : 0 < N)
    (hρ : ∀ z ∈ ball (0 : ℂ) ρ, chart a (scale c N) θ z ∈ U) :
    HasDensityOn (resc σ N a (scale c N) θ) (fun z ↦ lapPsiN Q D c N a θ z / 2) 4 ρ where
  meas := (measurable_lapPsiN H.measD).div_const 2
  nonneg w hw := div_nonneg (lapPsiN_nonneg H (hρ w hw)) (by norm_num)
  le w hw := by linarith [lapPsiN_le H (hρ w hw)]
  eq := by
    have hs := scale_pos H.c_pos hN
    set s := scale c N with hsd
    ext E hE
    have hEb : MeasurableSet (E ∩ ball (0 : ℂ) ρ) := hE.inter measurableSet_ball
    set A := chartInv a s θ ⁻¹' (E ∩ ball 0 ρ) with hA
    have hAm : MeasurableSet A := measurable_chartInv hEb
    have hAU : A ⊆ U := fun Z hZ ↦ by
      have := hρ _ hZ.2
      rwa [chart_chartInv hs.ne'] at this
    have hAD : A ∩ (D ∩ U) = A ∩ D := by
      ext Z; exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, hAU h.1⟩⟩
    have e1 : σ A = ∫⁻ Z in A ∩ D, ENNReal.ofReal (fieldLap Q Z) ∂area := by
      have : σ A = σ.restrict U A := by
        rw [Measure.restrict_apply hAm, inter_eq_left.2 hAU]
      rw [this, H.density, withDensity_apply _ hAm, Measure.restrict_restrict hAm, hAD]
    have hmem : ∀ z, chart a s θ z ∈ A ↔ z ∈ E ∩ ball 0 ρ := fun z ↦ by
      rw [hA, mem_preimage, chartInv_chart hs.ne']
    rw [Measure.restrict_apply hE, resc_apply hEb, ← hA, e1, withDensity_apply _ hE,
      Measure.restrict_restrict hE, ← lintegral_indicator (hAm.inter H.measD),
      ← lintegral_chart a hs.ne' θ, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hEb]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ E ∩ ball 0 ρ
    · rw [indicator_of_mem hz]
      by_cases hD : chart a s θ z ∈ D
      · have h1 : chart a s θ z ∈ A ∩ D := ⟨(hmem z).2 hz, hD⟩
        have h2 : z ∈ rescaledSet D a s θ := hD
        rw [indicator_of_mem h1, ← ENNReal.ofReal_mul (by positivity), lapPsiN, ← hsd,
          indicator_of_mem h2]
        congr 1
        have := mul_scale_sq H.c_pos hN
        rw [← hsd] at this
        calc 2 * (N : ℝ) * s ^ 2 * fieldLap Q (chart a s θ z) =
              2 * (N * s ^ 2) * fieldLap Q (chart a s θ z) := by ring
          _ = _ := by rw [this]; ring
      · have h1 : chart a s θ z ∉ A ∩ D := fun h ↦ hD h.2
        have h2 : z ∉ rescaledSet D a s θ := hD
        rw [indicator_of_notMem h1, lapPsiN, ← hsd, indicator_of_notMem h2]
        simp
    · have h1 : chart a s θ z ∉ A ∩ D := fun h ↦ hz ((hmem z).1 h.1)
      rw [indicator_of_notMem h1, indicator_of_notMem hz, mul_zero]

theorem resc_univ_le [IsProbabilityMeasure σ] :
    resc σ N a s θ univ ≤ ENNReal.ofReal (2 * N) := by
  rw [resc_apply MeasurableSet.univ, preimage_univ, measure_univ, mul_one]

/-- The tail bound (1006-1011), with constants uniform in `N`. -/
theorem tail_resc_le (H : Near Q σ D c U) (hN : 0 < N) {η : ℝ} (hη : 0 < η)
    (hU : ball a η ⊆ U) (R : ℝ) :
    tail (resc σ N a (scale c N) θ) R ≤
      ENNReal.ofReal 4 * tail area R + ENNReal.ofReal (2 * scale c N / (c * η ^ 3)) := by
  have := H.prob
  have hs := scale_pos H.c_pos hN
  set s := scale c N with hsd
  have hρ : ∀ z ∈ ball (0 : ℂ) (η / s), chart a s θ z ∈ U := fun z hz ↦ by
    refine hU ?_
    rw [mem_ball_zero_iff, lt_div_iff₀ hs] at hz
    rw [mem_ball, dist_eq_norm, norm_chart_sub_center a hs.le]; linarith
  have HD := resc_density (θ := θ) H hN hρ
  set μ := resc σ N a s θ
  set f : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal ((‖w‖ ^ 3)⁻¹)
  have hf : Measurable f := by fun_prop
  have hsplit : tail μ R ≤ ∫⁻ w in (ball 0 R)ᶜ ∩ ball 0 (η / s), f w ∂μ +
      ∫⁻ w in (ball 0 (η / s))ᶜ, f w ∂μ := by
    refine le_trans (lintegral_mono_set (fun w hw ↦ ?_)) (lintegral_union_le _ _ _)
    by_cases h : w ∈ ball (0 : ℂ) (η / s)
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr h
  refine hsplit.trans (add_le_add ?_ ?_)
  · have e : μ.restrict ((ball 0 R)ᶜ ∩ ball 0 (η / s)) =
        (μ.restrict (ball 0 (η / s))).restrict (ball 0 R)ᶜ := by
      rw [Measure.restrict_restrict measurableSet_ball.compl]
    rw [e, HD.eq, restrict_withDensity measurableSet_ball.compl,
      lintegral_withDensity_eq_lintegral_mul _ HD.meas.ennreal_ofReal hf,
      Measure.restrict_restrict measurableSet_ball.compl, tail,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ∫⁻ w in (ball 0 R)ᶜ ∩ ball 0 (η / s), ENNReal.ofReal 4 * f w ∂area := by
          refine setLIntegral_mono' (measurableSet_ball.compl.inter measurableSet_ball) fun w hw ↦ ?_
          simp only [Pi.mul_apply]
          gcongr
          exact HD.le w hw.2
      _ ≤ _ := lintegral_mono_set inter_subset_left
  · calc _ ≤ ∫⁻ _ in (ball (0 : ℂ) (η / s))ᶜ, ENNReal.ofReal (((η / s) ^ 3)⁻¹) ∂μ := by
          refine setLIntegral_mono' measurableSet_ball.compl fun w hw ↦ ENNReal.ofReal_le_ofReal ?_
          have : η / s ≤ ‖w‖ := by simpa using hw
          gcongr
      _ ≤ ENNReal.ofReal (((η / s) ^ 3)⁻¹) * ENNReal.ofReal (2 * N) := by
          rw [setLIntegral_const]
          gcongr
          exact (measure_mono (subset_univ _)).trans resc_univ_le
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h1 := mul_scale_sq H.c_pos hN
          rw [← hsd] at h1
          have h2 := H.c_pos.ne'
          have h3 : (N : ℝ) = c⁻¹ / s ^ 2 := by rw [← h1]; field_simp
          rw [h3]; field_simp

end AKMW.Limit

end
