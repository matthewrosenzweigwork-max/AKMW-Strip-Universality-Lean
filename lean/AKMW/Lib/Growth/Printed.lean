module

public import AKMW.Lib.Growth.PointBound

/-!
# Printed intermediate claims (paper 1177-1216)

* `rhoN_le_pushforward` (1177-1179): `ρ_N dA` is dominated by the pushforward of `2 N σ` by
  `ζ_N⁻¹`. The proof of the energy estimate uses `potential_eq` instead.
* `average_bounds_along` (1184-1216): for `v_N` itself, the bound on the mean oscillation, the bound
  for one average, the logarithmic growth of the averages and the submean inequality, with constants
  independent of `j`, of the polynomial, of the center and of the radius.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal symmDiff ContDiff

public section

namespace AKMW.Growth

open AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D E U : Set ℂ} {M c θ : ℝ} {N : ℕ} {a p : ℂ}

/-- (1177-1179): `ρ_N dA ≤ (ζ_N⁻¹)_* (2 N σ)`, if `dσ = 1_D ΔQ dA` on `U`. -/
theorem rhoN_le_pushforward (H : Region Q σ D E U M) (hc : 0 < c) (hN : 0 < N)
    (hd : σ.restrict U = (area.restrict (D ∩ U)).withDensity
      (fun z ↦ ENNReal.ofReal (fieldLap Q z))) (a : ℂ) (θ : ℝ) :
    area.withDensity (fun z ↦ ENNReal.ofReal (rhoN Q D E c N a θ z)) ≤
      ((2 * N : ℕ) : ℝ≥0∞) • σ.map (chartHomeo a (scale_pos hc hN).ne' θ).symm := by
  have hs := scale_pos hc hN
  have hmul := mul_scale_sq hc hN
  set e := chartHomeo a hs.ne' θ with he
  refine Measure.le_iff.2 fun T hT ↦ ?_
  have hDE : MeasurableSet (D \ E) := H.measD.diff H.isClosed.measurableSet
  have hT' : MeasurableSet (e.symm ⁻¹' T) := e.symm.continuous.measurable hT
  have hmem : ∀ z, chart a (scale c N) θ z ∈ e.symm ⁻¹' T ↔ z ∈ T := fun z ↦ by
    rw [mem_preimage, show e.symm (chart a (scale c N) θ z) = z from e.symm_apply_apply z]
  rw [withDensity_apply _ hT, smul_apply,
    Measure.map_apply e.symm.continuous.measurable hT, smul_eq_mul]
  have h1 : ∫⁻ z in T, ENNReal.ofReal (rhoN Q D E c N a θ z) ∂area =
      ((2 * N : ℕ) : ℝ≥0∞) *
        ∫⁻ Z in e.symm ⁻¹' T ∩ (D \ E), ENNReal.ofReal (fieldLap Q Z) ∂area := by
    rw [← lintegral_indicator hT, ← lintegral_indicator (hT'.inter hDE),
      ← lintegral_chart a hs.ne' θ ((e.symm ⁻¹' T ∩ (D \ E)).indicator
        fun Z ↦ ENNReal.ofReal (fieldLap Q Z)), ← mul_assoc, ← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_congr fun z ↦ ?_
    have hiff : chart a (scale c N) θ z ∈ e.symm ⁻¹' T ∩ (D \ E) ↔
        z ∈ T ∧ chart a (scale c N) θ z ∈ D \ E := and_congr_left fun _ ↦ hmem z
    by_cases hz : z ∈ T
    · by_cases hD : chart a (scale c N) θ z ∈ D \ E
      · rw [indicator_of_mem hz, indicator_of_mem (hiff.2 ⟨hz, hD⟩), rhoN_of_mem hD,
          ← ENNReal.ofReal_natCast, mul_assoc]
        have h3 : 2 / c * fieldLap Q (chart a (scale c N) θ z) =
            ((2 * N : ℕ) : ℝ) * (scale c N ^ 2 * fieldLap Q (chart a (scale c N) θ z)) := by
          rw [div_eq_mul_inv, ← hmul]; push_cast; ring
        rw [h3, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      · rw [indicator_of_mem hz, indicator_of_notMem (mt hiff.1 fun h ↦ hD h.2), rhoN_of_notMem hD,
          ENNReal.ofReal_zero, mul_zero]
    · rw [indicator_of_notMem hz, indicator_of_notMem (mt hiff.1 fun h ↦ hz h.1), mul_zero]
  rw [h1]
  gcongr
  have h2 : e.symm ⁻¹' T ∩ (D \ E) ⊆ e.symm ⁻¹' T ∩ (D ∩ U) := fun Z hZ ↦
    ⟨hZ.1, hZ.2.1, H.cover hZ.2⟩
  calc ∫⁻ Z in e.symm ⁻¹' T ∩ (D \ E), ENNReal.ofReal (fieldLap Q Z) ∂area
      ≤ ∫⁻ Z in e.symm ⁻¹' T ∩ (D ∩ U), ENNReal.ofReal (fieldLap Q Z) ∂area := lintegral_mono_set h2
    _ = σ.restrict U (e.symm ⁻¹' T) := by
        rw [hd, withDensity_apply _ hT', Measure.restrict_restrict hT']
    _ ≤ σ (e.symm ⁻¹' T) := Measure.restrict_le_self _

/-- (1177-1179) in both settings. -/
theorem rhoN_le_pushforward_of_setting (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (H : Region Q σ D E U M) (hc : 0 < c) (hN : 0 < N) (a : ℂ) (θ : ℝ) :
    area.withDensity (fun z ↦ ENNReal.ofReal (rhoN Q D E c N a θ z)) ≤
      ((2 * N : ℕ) : ℝ≥0∞) • σ.map (chartHomeo a (scale_pos hc hN).ne' θ).symm := by
  refine rhoN_le_pushforward H hc hN ?_ a θ
  rcases hset with h | h
  · exact (h.density_on H.c2).2.1
  · exact h.restrict_eq H.c2.1

/-- (1184-1216) for `v_N`, along particle numbers `n j → ∞`. The four bounds are the bound on the
mean oscillation (1184-1190), the bound for one average (1191-1199), the logarithmic growth of the
averages (1201-1213) and the submean inequality (1214-1216). -/
theorem average_bounds_along (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S)) :
    ∃ (E : Set ℂ) (C₀ δ C : ℝ) (z₀ : ℂ), Eᶜ ∈ 𝓝 p ∧ 1 ≤ C₀ ∧ 0 < δ ∧ 0 < C ∧
      closedBall z₀ δ ⊆ strip S ∧
      ∀ᶠ j : ℕ in atTop, ∀ P : Polynomial ℂ, P.degree < n j →
        ∫⁻ Z in D, ‖P.eval Z‖ₑ ^ 2 * expWeight Q (n j) Z ∂area ≤ 1 →
        let v := vN Q σ E C₀ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) P
        (∀ (x : ℂ) (r : ℝ), ⨍ y in ball x r, |v y - ⨍ z in ball x r, v z| ≤ C) ∧
        ⨍ y in ball z₀ δ, v y ≤ C ∧
        (∀ z, ⨍ y in ball z δ, v y ≤ C * (1 + Real.log (2 + ‖z‖))) ∧
        ∀ z, v z ≤ (⨍ y in ball z δ, v y) + C * δ ^ 2 := by
  set c := fieldLap Q p with hcdef
  obtain ⟨E, U, M, C₀, C, H, hEp, hC₀, hC, hest⟩ := exists_estimate hset hp hc
  obtain ⟨V, hpV, hVc, -, -, -, hVeq, -⟩ := densityNear_of_setting hset hp hc
  obtain ⟨z₀, δ, hδ, hB⟩ := exists_closedBall_subset_strip hS
  have hBs : ball z₀ δ ⊆ strip S := ball_subset_closedBall.trans hB
  have hpi := Real.pi_pos
  obtain ⟨C', hC', hk⟩ := exists_scales hδ z₀
  set A := 2 * Real.pi / volume.real (ball z₀ δ) + 16 * √(Real.pi * C) with hA
  have hA0 : 0 ≤ A := by positivity
  set T := 8 * √(Real.pi * C) + A + C' * (32 * √(Real.pi * C)) + C with hT
  have hsq : 0 ≤ √(Real.pi * C) := Real.sqrt_nonneg _
  have hC2 : 0 ≤ C' * (32 * √(Real.pi * C)) := by positivity
  have hT1 : 8 * √(Real.pi * C) ≤ T := by rw [hT]; linarith
  have hT2 : A + C' * (32 * √(Real.pi * C)) ≤ T := by rw [hT]; linarith
  have hT3 : A ≤ T := by linarith
  have hT4 : C ≤ T := by rw [hT]; linarith
  refine ⟨E, C₀, δ, T, z₀, hEp, hC₀, hδ, hC.trans_le hT4, hB, ?_⟩
  have hVD : ∀ᵐ Z ∂area, Z ∈ D ∩ V → hatQ Q σ Z = Q Z :=
    (ae_restrict_iff' (H.measD.inter hVc.1.measurableSet)).1 hVeq
  filter_upwards [hn.eventually hest, hn.eventually_gt_atTop 0,
    eventually_half_area (fun j ↦ measurableSet_rescaledSet H.measD _ _ _) harea hδ hBs,
    eventually_chart_mem hc hn ha θ (hVc.1.mem_nhds hpV) (‖z₀‖ + δ)]
    with j hD hN hhalf hchV P hP hP1
  have hs := scale_pos hc hN
  have h1 := hD (a j) (θ j) P hP hP1
  intro v
  obtain ⟨L, hL⟩ := h1.lipschitz.exists_lipschitzWith_of_hasCompactSupport h1.compact
  have henergy := lintegral_energy_le h1 hP1
  set W := ball z₀ δ ∩ rescaledSet D (a j) (scale c (n j)) (θ j) with hW
  have hWm : MeasurableSet W :=
    measurableSet_ball.inter (measurableSet_rescaledSet H.measD _ _ _)
  have hpart : ∫ z in W, v z ≤ Real.pi := by
    have h2 : ∫⁻ z in W, ENNReal.ofReal (v z) ∂area ≤ 1 := by
      refine (lintegral_vN_part_le H hc hN hC₀ inter_subset_right hWm ?_).trans hP1
      filter_upwards [ae_chart hVD (a j) hs.ne' (θ j)] with z h3 hzW
      refine h3 ⟨hzW.2, hchV z ?_⟩
      have h4 := mem_ball_iff_norm.1 hzW.1
      have h5 := norm_le_norm_add_norm_sub' z z₀
      linarith
    have h3 : ∫ z in W, v z ∂area ≤ 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun z ↦ vN_nonneg z)
        hL.continuous.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
    rwa [setIntegral_area, inv_mul_le_iff₀ hpi, mul_one] at h3
  have havg : ⨍ y in ball z₀ δ, v y ≤ A :=
    average_le_of_part hL h1.compact henergy hδ inter_subset_left hhalf hpi.le hpart
  refine ⟨fun x r ↦ (oscillation_le hL h1.compact henergy x r).trans hT1, havg.trans hT3,
    fun z ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨k, hk1, hk2⟩ := hk z
    have hlz : 0 ≤ Real.log (2 + ‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
    calc ⨍ y in ball z δ, v y ≤ A + (2 * k + 2) * (32 * √(Real.pi * C)) :=
          (average_le_of_dyadic hL h1.compact henergy hδ hk1).trans (by gcongr)
      _ ≤ A * (1 + Real.log (2 + ‖z‖)) +
          C' * (1 + Real.log (2 + ‖z‖)) * (32 * √(Real.pi * C)) := by
          gcongr
          exact le_mul_of_one_le_right hA0 (by linarith)
      _ = (A + C' * (32 * √(Real.pi * C))) * (1 + Real.log (2 + ‖z‖)) := by ring
      _ ≤ _ := by gcongr
  · have h2 := submean_le (M := C) hL (ρ := rhoN Q D E c (n j) (a j) (θ j))
      (fun φ hφ hφc h0 ↦ by
        have h2 := h1.laplacian φ hφ hφc (subset_univ _) h0
        rw [Limit.integral_area, Limit.integral_area] at h2
        exact le_of_mul_le_mul_left h2 (by positivity))
      (locallyIntegrable_rhoN H hc hN)
      (by
        filter_upwards [Potential.ae_area_iff.1 h1.le] with w hw
        exact hw.trans (indicator_le_self' (fun _ _ ↦ hC.le) w)) hδ z
    refine h2.trans (add_le_add le_rfl ?_)
    have h3 : C * δ ^ 2 ≤ T * δ ^ 2 := by gcongr
    have h4 : 0 ≤ C * δ ^ 2 := by positivity
    linarith

end AKMW.Growth

end
