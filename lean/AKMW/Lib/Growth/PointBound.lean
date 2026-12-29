module

public import AKMW.Lib.Growth.OneAverage
public import AKMW.Lib.Growth.Submean
public import AKMW.Lib.Growth.Free
public import AKMW.Lib.Limit.PullIso
public import AKMW.Lib.Limit.LimitPotential
public import AKMW.Defs.ConvergesInArea
public import AKMW.Defs.IsStripInterval

/-!
# The pointwise estimate (1093-1097) along particle numbers `n j → ∞` (paper 1184-1218)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal symmDiff ContDiff

public section

namespace AKMW.Growth

open AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- Both settings: one removed set `E`, away from `p`, and one constant for which the Dirichlet
estimate holds for all large `N`. -/
theorem exists_estimate (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (hp : p ∈ frontier D)
    {c : ℝ} (hc : 0 < c) :
    ∃ (E U : Set ℂ) (M C₀ C : ℝ), Region Q σ D E U M ∧ Eᶜ ∈ 𝓝 p ∧ 1 ≤ C₀ ∧ 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∀ (a : ℂ) (θ : ℝ) (P : Polynomial ℂ), P.degree < N →
        ∫⁻ Z in D, ‖P.eval Z‖ₑ ^ 2 * expWeight Q N Z ∂area ≤ 1 →
        DirichletEstimate Q σ D E c C₀ C N a θ P := by
  rcases hset with h | h
  · obtain ⟨U, hC, d₀, hd₀, hd⟩ := exists_amp_le_one h hp hc
    obtain ⟨d₁, hd₁, hd'⟩ := dirichlet_free h hp hc
    set d := min d₀ d₁ / 2 with hdd
    have hd0 : 0 < d := by positivity
    have hm : 0 < min d₀ d₁ := by positivity
    obtain ⟨M, -, H⟩ := h.region hC (d := d) fun Z _ hZ ↦
      (hd d hd0 (by linarith [min_le_left d₀ d₁])).1 Z (by linarith)
    obtain ⟨C₁, hC₁, h1⟩ := hd' d hd0 (by linarith [min_le_right d₀ d₁])
    obtain ⟨C, hC0, h2⟩ := h1 C₁ le_rfl
    refine ⟨deep D d, U, M, C₁, C, H, H.isClosed.isOpen_compl.mem_nhds fun hpE ↦ ?_, hC₁, hC0,
      h2.mono fun N h3 a θ P hP hP1 ↦ (h3 a θ P hP hP1).2⟩
    have h4 : 3 * d / 2 ≤ infDist p (frontier D) := hpE.2
    rw [infDist_zero_of_mem hp] at h4
    linarith
  · obtain ⟨U, M, hM, H⟩ := h.region
    refine ⟨∅, U, M, 1, 2 * M / c + 1, H, by simp, le_rfl, by positivity, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with N hN a θ P hP _
    exact dirichletEstimate (G := ∅) H hc hN le_rfl
      ⟨isOpen_empty, subset_rfl, fun Z hZ ↦ hZ.1.elim⟩ hP a θ

/-- (1168-1176): the energy bound, for Lebesgue measure. -/
theorem lintegral_energy_le {E : Set ℂ} {c C₀ C : ℝ} {N : ℕ} {a : ℂ} {θ : ℝ} {P : Polynomial ℂ}
    (h : DirichletEstimate Q σ D E c C₀ C N a θ P)
    (hP : ∫⁻ Z in D, ‖P.eval Z‖ₑ ^ 2 * expWeight Q N Z ∂area ≤ 1) :
    ∫⁻ z, ‖fderiv ℝ (vN Q σ E C₀ N a (scale c N) θ P) z‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.pi * C) := by
  have h1 : ∫⁻ z, ‖fderiv ℝ (vN Q σ E C₀ N a (scale c N) θ P) z‖ₑ ^ 2 ∂area ≤ ENNReal.ofReal C :=
    (h.energy.trans h.bound).trans (by
      calc _ ≤ ENNReal.ofReal C * 1 := by gcongr
        _ = _ := mul_one _)
  rw [lintegral_area] at h1
  have h2 : ENNReal.ofReal Real.pi * ENNReal.ofReal Real.pi⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul Real.pi_pos.le, mul_inv_cancel₀ Real.pi_pos.ne', ENNReal.ofReal_one]
  calc _ = ENNReal.ofReal Real.pi * (ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ z, ‖fderiv ℝ (vN Q σ E C₀ N a (scale c N) θ P) z‖ₑ ^ 2) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ ENNReal.ofReal Real.pi * ENNReal.ofReal C := mul_le_mul' le_rfl h1
    _ = _ := (ENNReal.ofReal_mul Real.pi_pos.le).symm

/-- (1198): `|E_N| → |B|`; here `|B| ≤ 2 |B ∩ D_N|` for large `j`. -/
theorem eventually_half_area {S : Set ℝ} {W : ℕ → Set ℂ} (hW : ∀ j, MeasurableSet (W j))
    (harea : ConvergesInArea W (strip S)) {z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hB : ball z₀ δ ⊆ strip S) :
    ∀ᶠ j in atTop, volume.real (ball z₀ δ) ≤ 2 * volume.real (ball z₀ δ ∩ W j) := by
  have hsub : ball z₀ δ ⊆ ball 0 (‖z₀‖ + δ) := ball_subset_ball' (by simp [add_comm])
  have hpos : 0 < area (ball z₀ δ) := area_pos_of_isOpen isOpen_ball ⟨z₀, mem_ball_self hδ⟩
  have hfin : ∀ s ⊆ ball z₀ δ, area s ≠ ⊤ := fun s hs ↦
    ((measure_mono (hs.trans ball_subset_closedBall)).trans_lt
      (isCompact_closedBall z₀ δ).measure_lt_top).ne
  have h1 := (harea (‖z₀‖ + δ)).eventually (gt_mem_nhds (ENNReal.half_pos hpos.ne'))
  filter_upwards [h1] with j hj
  have h2 : ball z₀ δ \ W j ⊆ (W j ∆ strip S) ∩ ball 0 (‖z₀‖ + δ) := fun z hz ↦
    ⟨.inr ⟨hB hz.1, hz.2⟩, hsub hz.1⟩
  have h3 : area.real (ball z₀ δ \ W j) ≤ area.real (ball z₀ δ) / 2 := by
    have h4 := ENNReal.toReal_mono (ENNReal.div_ne_top (hfin _ subset_rfl) two_ne_zero)
      ((measure_mono h2).trans hj.le)
    rwa [ENNReal.toReal_div, ENNReal.toReal_ofNat] at h4
  have h5 : area.real (ball z₀ δ) = area.real (ball z₀ δ ∩ W j) + area.real (ball z₀ δ \ W j) :=
    (measureReal_inter_add_sdiff (hW j) (hfin _ subset_rfl)).symm
  have h6 : ∀ s : Set ℂ, area.real s = Real.pi⁻¹ * volume.real s := fun s ↦ by
    rw [area, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by positivity)]
  have h7 : area.real (ball z₀ δ) ≤ 2 * area.real (ball z₀ δ ∩ W j) := by linarith
  rw [h6, h6, mul_left_comm] at h7
  exact le_of_mul_le_mul_left h7 (by positivity)

/-- The first part of `prop:compact` (1090-1097), along particle numbers `n j → ∞`: the constants
do not depend on the compact set, on `j` or on the polynomial. -/
theorem polynomial_bound_along (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) {S : Set ℝ} (hS : IsStripInterval S)
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S)) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
      ∀ K : Set ℂ, IsCompact K → ∀ᶠ j : ℕ in atTop, ∀ P : Polynomial ℂ, P.degree < n j →
        ∫⁻ Z in D, ‖P.eval Z‖ₑ ^ 2 * expWeight Q (n j) Z ∂area ≤ 1 → ∀ z ∈ K,
          ‖pull Q (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) P z‖ *
            Real.exp (-PsiN Q σ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) z / 2) ≤
              C * (2 + ‖z‖) ^ A := by
  set c := fieldLap Q p with hcdef
  obtain ⟨E, U, M, C₀, C, H, hEp, hC₀, hC, hest⟩ := exists_estimate hset hp hc
  obtain ⟨V, hpV, hVc, -, -, -, hVeq, -⟩ := densityNear_of_setting hset hp hc
  obtain ⟨z₀, δ, hδ, hB⟩ := exists_closedBall_subset_strip hS
  have hBs : ball z₀ δ ⊆ strip S := ball_subset_closedBall.trans hB
  have hC0 : 0 < C₀ := by linarith
  have hpi := Real.pi_pos
  obtain ⟨C', hC', hlog⟩ := exists_log_bound hδ z₀ (Real.pi * C) C
    (2 * Real.pi / volume.real (ball z₀ δ) + 16 * √(Real.pi * C))
  refine ⟨C₀ * Real.exp C', by positivity, C', hC', fun K hK ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hVD : ∀ᵐ Z ∂area, Z ∈ D ∩ V → hatQ Q σ Z = Q Z :=
    (ae_restrict_iff' (H.measD.inter hVc.1.measurableSet)).1 hVeq
  filter_upwards [hn.eventually hest, hn.eventually_gt_atTop 0,
    eventually_half_area (fun j ↦ measurableSet_rescaledSet H.measD _ _ _) harea hδ hBs,
    eventually_chart_mem hc hn ha θ (hVc.1.mem_nhds hpV) (‖z₀‖ + δ),
    eventually_chart_mem hc hn ha θ hEp R] with j hD hN hhalf hchV hchE P hP hP1 z hz
  have hs := scale_pos hc hN
  have h1 := hD (a j) (θ j) P hP hP1
  set v := vN Q σ E C₀ (n j) (a j) (scale c (n j)) (θ j) P with hv
  obtain ⟨L, hL⟩ := h1.lipschitz.exists_lipschitzWith_of_hasCompactSupport h1.compact
  have henergy := lintegral_energy_le h1 hP1
  -- one average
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
  have havg := average_le_of_part hL h1.compact henergy hδ inter_subset_left hhalf hpi.le hpart
  -- the pointwise bound for `v_N`
  have hbound := hlog v (rhoN Q D E c (n j) (a j) (θ j)) L hL h1.compact
    (fun φ hφ hφc h0 ↦ by
      have h2 := h1.laplacian φ hφ hφc (subset_univ _) h0
      rw [Limit.integral_area, Limit.integral_area] at h2
      exact le_of_mul_le_mul_left h2 (by positivity))
    (locallyIntegrable_rhoN H hc hN)
    (by
      filter_upwards [Potential.ae_area_iff.1 h1.le] with w hw
      refine hw.trans ?_
      exact indicator_le_self' (fun _ _ ↦ hC.le) w)
    henergy havg z
  -- exponentiate
  have hzE : chart (a j) (scale c (n j)) (θ j) z ∉ E := hchE z (hR z hz)
  have hamp0 := amp_nonneg (Q := Q) (σ := σ) (N := n j) (P := P) hC0 hs
    (chart (a j) (scale c (n j)) (θ j) z)
  have h2 : amp Q σ C₀ (n j) (scale c (n j)) P (chart (a j) (scale c (n j)) (θ j) z) ≤
      Real.exp (v z) := by
    rw [hv, vN_of_notMem hzE]
    rcases hamp0.eq_or_lt with h3 | h3
    · rw [← h3]; exact (Real.exp_pos _).le
    · calc _ = Real.exp (Real.log _) := (Real.exp_log h3).symm
        _ ≤ _ := Real.exp_le_exp.2 (by rw [Real.posLog_apply]; exact le_max_right _ _)
  have h2z : 0 < 2 + ‖z‖ := by positivity
  rw [(pull_isometry (σ := σ) (fun _ ↦ 0) (n j) (a j) hs (θ j) P).2 z]
  calc _ = C₀ * amp Q σ C₀ (n j) (scale c (n j)) P (chart (a j) (scale c (n j)) (θ j) z) := by
        rw [amp]; field_simp
    _ ≤ C₀ * Real.exp (C' * (1 + Real.log (2 + ‖z‖))) := by
        gcongr
        exact h2.trans (Real.exp_le_exp.2 hbound)
    _ = C₀ * Real.exp C' * (2 + ‖z‖) ^ C' := by
        rw [Real.rpow_def_of_pos h2z, mul_assoc, ← Real.exp_add]
        congr 2; ring

end AKMW.Growth

end
