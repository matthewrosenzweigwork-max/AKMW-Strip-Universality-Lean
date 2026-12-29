module

public import AKMW.Lib.Growth.VNLaplacian
public import AKMW.Lib.Growth.KatoLaplacian
public import AKMW.Defs.DirichletEstimate
public import AKMW.Lib.Limit.MNFormula

/-!
# The Dirichlet estimate (paper 1148-1181)

The domination `∫ v_N ρ_N dA ≤ C ∫_D |P|² e^{-N Q} dA` uses `log⁺ u ≤ u²` and the equality of the
potentials where `ρ_N > 0`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal ContDiff

public section

namespace AKMW.Growth

open AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D E G U : Set ℂ} {M c C₀ θ : ℝ} {N : ℕ} {a : ℂ}
  {P : Polynomial ℂ}

/-- `log⁺ u ≤ u²` (1177). -/
theorem posLog_le_sq {u : ℝ} (hu : 0 ≤ u) : Real.posLog u ≤ u ^ 2 := by
  rcases le_or_gt u 1 with h | h
  · rw [(Real.posLog_eq_zero_iff u).2 (by rwa [abs_of_nonneg hu])]; positivity
  · have h1 := Real.posLog_le_abs u
    rw [abs_of_nonneg hu] at h1
    nlinarith

/-- (1177-1181): `hatQ ∘ ζ_N = Q ∘ ζ_N` almost everywhere where `ρ_N > 0`. -/
theorem potential_eq (H : Region Q σ D E U M) (hc : 0 < c) (hN : 0 < N) :
    ∀ᵐ z ∂area, 0 < rhoN Q D E c N a θ z →
      hatQ Q σ (chart a (scale c N) θ z) = Q (chart a (scale c N) θ z) := by
  filter_upwards [ae_chart H.eq a (scale_pos hc hN).ne' θ] with z hz hpos
  by_cases hD : chart a (scale c N) θ z ∈ D \ E
  · refine hz hD ?_
    rw [rhoN_of_mem hD] at hpos
    exact (pos_iff_pos_of_mul_pos hpos).1 (by positivity)
  · rw [rhoN_of_notMem hD] at hpos; exact absurd hpos (lt_irrefl 0)

/-- `u² = C₀⁻² s² |P|² e^{-N hatQ}`. -/
theorem ofReal_amp_sq_le (H : Region Q σ D E U M) (hC₀ : 1 ≤ C₀) {s : ℝ} (Z : ℂ) :
    ENNReal.ofReal (amp Q σ C₀ N s P Z ^ 2) ≤
      ENNReal.ofReal (s ^ 2) * ‖P.eval Z‖ₑ ^ 2 * expWeight (hatQ Q σ) N Z := by
  have h1 : expWeight (hatQ Q σ) N Z =
      ENNReal.ofReal (Real.exp (-(N * (hatQ Q σ Z).toReal))) := by
    have := exp_mul_expWeight (N := N) (h := 0) (H.real Z)
    simpa using this
  rw [h1, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : amp Q σ C₀ N s P Z ^ 2 =
      (C₀⁻¹) ^ 2 * (s ^ 2 * ‖P.eval Z‖ ^ 2 * Real.exp (-(N * (hatQ Q σ Z).toReal))) := by
    rw [amp, mul_pow, mul_pow, mul_pow, ← Real.exp_natCast_mul]
    have : ((2 : ℕ) : ℝ) * (-(N * (hatQ Q σ Z).toReal) / 2) = -(N * (hatQ Q σ Z).toReal) := by
      push_cast; ring
    rw [this]; ring
  rw [h2]
  refine mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) ?_)
  exact inv_le_one_of_one_le₀ hC₀

/-- (1171-1176), first integral: domination in microscopic coordinates. -/
theorem lintegral_vN_rhoN_le (H : Region Q σ D E U M) (hc : 0 < c) (hN : 0 < N) (hC₀ : 1 ≤ C₀) :
    ∫⁻ z, ENNReal.ofReal (vN Q σ E C₀ N a (scale c N) θ P z * rhoN Q D E c N a θ z) ∂area ≤
      ENNReal.ofReal (2 * M / c) * ∫⁻ z in rescaledSet D a (scale c N) θ,
        ENNReal.ofReal (scale c N ^ 2) * ‖P.eval (chart a (scale c N) θ z)‖ₑ ^ 2 *
          expWeight Q N (chart a (scale c N) θ z) ∂area := by
  have hs := scale_pos hc hN
  have hC0 : 0 < C₀ := by linarith
  have hM : 0 ≤ 2 * M / c := by have := H.M_nonneg; positivity
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator (measurableSet_rescaledSet H.measD _ _ _)]
  refine lintegral_mono_ae ?_
  filter_upwards [rhoN_bounds (a := a) (θ := θ) H hc hN, potential_eq (a := a) (θ := θ) H hc hN]
    with z h1 h2
  rcases h1.1.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, ENNReal.ofReal_zero]; exact bot_le
  · have hD : z ∈ rescaledSet D a (scale c N) θ := by
      by_contra hcon
      have h3 := h1.2
      rw [indicator_of_notMem hcon] at h3
      linarith
    have h3 := h1.2
    rw [indicator_of_mem hD] at h3
    rw [indicator_of_mem hD]
    have h4 : vN Q σ E C₀ N a (scale c N) θ P z ≤
        amp Q σ C₀ N (scale c N) P (chart a (scale c N) θ z) ^ 2 := by
      by_cases hz : chart a (scale c N) θ z ∈ E
      · rw [vN_of_mem hz]; positivity
      · rw [vN_of_notMem hz]; exact posLog_le_sq (amp_nonneg hC0 hs _)
    have h5 := ofReal_amp_sq_le (N := N) (P := P) H hC₀ (s := scale c N) (chart a (scale c N) θ z)
    have h6 : expWeight (hatQ Q σ) N (chart a (scale c N) θ z) =
        expWeight Q N (chart a (scale c N) θ z) := by
      rw [expWeight, expWeight, h2 h0]
    rw [h6] at h5
    rw [mul_comm (vN Q σ E C₀ N a (scale c N) θ P z), ENNReal.ofReal_mul h0.le]
    gcongr
    exact (ENNReal.ofReal_le_ofReal h4).trans h5

/-- The change of variables `Z = ζ_N(z)` on the droplet (1174). -/
theorem setLIntegral_chart (hD : MeasurableSet D) (hc : 0 < c) (hN : 0 < N) (a : ℂ) (θ : ℝ)
    (P : Polynomial ℂ) :
    ∫⁻ z in rescaledSet D a (scale c N) θ, ENNReal.ofReal (scale c N ^ 2) *
        ‖P.eval (chart a (scale c N) θ z)‖ₑ ^ 2 * expWeight Q N (chart a (scale c N) θ z) ∂area =
      ∫⁻ Z in D, ‖P.eval Z‖ₑ ^ 2 * expWeight Q N Z ∂area := by
  rw [← lintegral_indicator hD, ← lintegral_chart a (scale_pos hc hN).ne' θ,
    ← lintegral_indicator (measurableSet_rescaledSet hD _ _ _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ rescaledSet D a (scale c N) θ
  · have h2 : chart a (scale c N) θ z ∈ D := hz
    rw [indicator_of_mem hz, indicator_of_mem h2, mul_assoc]
  · have h2 : chart a (scale c N) θ z ∉ D := hz
    rw [indicator_of_notMem hz, indicator_of_notMem h2, mul_zero]

theorem lintegral_area (f : ℂ → ℝ≥0∞) :
    ∫⁻ z, f z ∂area = ENNReal.ofReal Real.pi⁻¹ * ∫⁻ z, f z := by
  rw [area, lintegral_smul_measure, smul_eq_mul]

/-- (1144-1181): all assertions, once the collar estimate is known. -/
theorem dirichletEstimate (H : Region Q σ D E U M) (hc : 0 < c) (hN : 0 < N) (hC₀ : 1 ≤ C₀)
    (hG : Cut Q σ E G C₀ N (scale c N) P) (hP : P.degree < N) (a : ℂ) (θ : ℝ) :
    DirichletEstimate Q σ D E c C₀ (2 * M / c + 1) N a θ P := by
  have hs := scale_pos hc hN
  have hC0 : 0 < C₀ := by linarith
  have hM : 0 ≤ 2 * M / c := by have := H.M_nonneg; positivity
  have hpi : (0 : ℝ) < Real.pi⁻¹ := by positivity
  obtain ⟨K, hT⟩ := exists_truncated H hc hN hC0 hG hP a θ
  have hb : ∫⁻ z, ENNReal.ofReal (vN Q σ E C₀ N a (scale c N) θ P z * rhoN Q D E c N a θ z) ∂area ≤
      ENNReal.ofReal (2 * M / c + 1) * ∫⁻ z in rescaledSet D a (scale c N) θ,
        ENNReal.ofReal (scale c N ^ 2) * ‖P.eval (chart a (scale c N) θ z)‖ₑ ^ 2 *
          expWeight Q N (chart a (scale c N) θ z) ∂area := by
    refine (lintegral_vN_rhoN_le H hc hN hC₀).trans ?_
    gcongr
    linarith
  refine ⟨hT.lip.locallyLipschitz, hT.compact, fun φ hφ hφc hU ↦ ?_,
    (rhoN_bounds H hc hN).mono fun z hz ↦ hz.1, ?_, fun φ hφ hφc _ h0 ↦ ?_, ?_,
    potential_eq H hc hN, hb, ?_⟩
  · rw [Limit.integral_area, Limit.integral_area,
      integral_PsiN_laplacian_off H hc hN hφ hφc fun z hz ↦ hU hz]
  · filter_upwards [rhoN_bounds (a := a) (θ := θ) H hc hN] with z hz
    refine hz.2.trans (indicator_le_indicator (by linarith))
  · rw [Limit.integral_area, Limit.integral_area]
    exact mul_le_mul_of_nonneg_left (hT.laplacian_ge hφ hφc h0) hpi.le
  · rw [lintegral_area, lintegral_area]
    exact mul_le_mul' le_rfl hT.lintegral_energy
  · rwa [setLIntegral_chart H.measD hc hN] at hb

/-- S2 for a local droplet (1112-1176): `C₀ = 1`, and nothing is removed. -/
theorem dirichlet_local {p : ℂ} (h : LocalDroplet Q σ D) (hc : 0 < fieldLap Q p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (a : ℂ) (θ : ℝ) (P : Polynomial ℂ), P.degree < N →
      DirichletEstimate Q σ D ∅ (fieldLap Q p) 1 C N a θ P := by
  obtain ⟨U, M, hM, H⟩ := h.region
  refine ⟨2 * M / fieldLap Q p + 1, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with N hN a θ P hP
  exact dirichletEstimate (G := ∅) H hc hN le_rfl
    ⟨isOpen_empty, subset_rfl, fun Z hZ ↦ hZ.1.elim⟩ hP a θ

end AKMW.Growth

end
