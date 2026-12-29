module

public import AKMW.Lib.Growth.Averages
public import AKMW.Lib.Growth.Estimate

/-!
# One bounded average (paper 1191-1199)

If `v` has bounded integral over a part `E` of a disc `B` with `|B| ≤ 2 |E|`, the bound on the mean
oscillation gives a bound for the average of `v` over `B`. For `v_N` the integral over `B ∩ D_N` is
at most the integral of `|P|² e^{-N Q}` over `D`, because `log⁺ u ≤ u²`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal

public section

namespace AKMW.Growth

open AKMW.Limit

/-- (1194-1199): the average over `B` from the integral over a part of `B` of comparable area. -/
theorem average_le_of_part {v : ℂ → ℝ} {K : ℝ≥0} {E I : ℝ} (hv : LipschitzWith K v)
    (hc : HasCompactSupport v)
    (hE : ∫⁻ z, ‖fderiv ℝ v z‖ₑ ^ 2 ≤ ENNReal.ofReal E) {z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) {S : Set ℂ}
    (hSB : S ⊆ ball z₀ δ) (hvol : volume.real (ball z₀ δ) ≤ 2 * volume.real S) (hI0 : 0 ≤ I) (hI : ∫ z in S, v z ≤ I) :
    ⨍ z in ball z₀ δ, v z ≤ 2 * I / volume.real (ball z₀ δ) + 16 * √E := by
  have hB : 0 < volume.real (ball z₀ δ) :=
    ENNReal.toReal_pos (measure_ball_pos volume z₀ hδ).ne' measure_ball_lt_top.ne
  have hS0 : 0 < volume.real S := by linarith
  set m := ⨍ z in ball z₀ δ, v z with hm
  have hcont : Continuous fun z ↦ v z - m := hv.continuous.sub continuous_const
  have hi : IntegrableOn (fun z ↦ v z - m) (ball z₀ δ) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall z₀ δ)).mono_set
      ball_subset_closedBall
  have hiv : IntegrableOn v S :=
    ((hv.continuous.continuousOn.integrableOn_compact (isCompact_closedBall z₀ δ)).mono_set
      ball_subset_closedBall).mono_set hSB
  have hSt : volume S ≠ ⊤ := (measure_mono hSB |>.trans_lt measure_ball_lt_top).ne
  have h1 : volume.real S * m = ∫ z in S, (v z - (v z - m)) := by
    simp only [sub_sub_cancel]
    rw [setIntegral_const, smul_eq_mul]
  have h2 : ∫ z in S, (v z - (v z - m)) = (∫ z in S, v z) - ∫ z in S, (v z - m) :=
    integral_sub hiv (hi.mono_set hSB)
  have h3 : -∫ z in S, (v z - m) ≤ ∫ z in ball z₀ δ, |v z - m| := by
    calc -∫ z in S, (v z - m) ≤ |∫ z in S, (v z - m)| := neg_le_abs _
      _ ≤ ∫ z in S, |v z - m| := abs_integral_le_integral_abs
      _ ≤ _ := setIntegral_mono_set hi.abs (.of_forall fun z ↦ abs_nonneg _)
          (.of_forall fun _ h ↦ hSB h)
  have h4 := oscillation_le hv hc hE z₀ δ
  rw [← hm, setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hB] at h4
  have h5 : volume.real S * m ≤ I + volume.real (ball z₀ δ) * (8 * √E) := by
    rw [h1, h2]; linarith
  rcases le_or_gt m 0 with h6 | h6
  · exact h6.trans (by positivity)
  · have h7 : volume.real (ball z₀ δ) * m ≤ 2 * (I + volume.real (ball z₀ δ) * (8 * √E)) := by
      calc volume.real (ball z₀ δ) * m ≤ 2 * volume.real S * m := by gcongr
        _ = 2 * (volume.real S * m) := by ring
        _ ≤ _ := by gcongr
    have h8 : m ≤ 2 * (I + volume.real (ball z₀ δ) * (8 * √E)) / volume.real (ball z₀ δ) := by
      rw [le_div_iff₀ hB]; linarith
    refine h8.trans (le_of_eq ?_)
    field_simp
    ring

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D E U S : Set ℂ} {M c C₀ θ : ℝ} {N : ℕ} {a : ℂ}
  {P : Polynomial ℂ}

/-- (1193-1194): `∫_{E_N} v_N dA ≤ ∫_D |P|² e^{-N Q} dA` if the potentials agree on `ζ_N(E_N)`. -/
theorem lintegral_vN_part_le (H : Region Q σ D E U M)
    (hc : 0 < c) (hN : 0 < N) (hC₀ : 1 ≤ C₀)
    (hS : S ⊆ rescaledSet D a (scale c N) θ) (hSm : MeasurableSet S)
    (heq : ∀ᵐ z ∂area, z ∈ S → hatQ Q σ (chart a (scale c N) θ z) = Q (chart a (scale c N) θ z)) :
    ∫⁻ z in S, ENNReal.ofReal (vN Q σ E C₀ N a (scale c N) θ P z) ∂area ≤
      ∫⁻ Z in D, ‖P.eval Z‖ₑ ^ 2 * expWeight Q N Z ∂area := by
  have hs := scale_pos hc hN
  have hC0 : 0 < C₀ := by linarith
  rw [← setLIntegral_chart (Q := Q) H.measD hc hN a θ P]
  refine le_trans ?_ (lintegral_mono_set hS)
  refine lintegral_mono_ae ?_
  filter_upwards [(ae_restrict_iff' hSm).2 heq] with z hz
  have h4 : vN Q σ E C₀ N a (scale c N) θ P z ≤
      amp Q σ C₀ N (scale c N) P (chart a (scale c N) θ z) ^ 2 := by
    by_cases hzE : chart a (scale c N) θ z ∈ E
    · rw [vN_of_mem hzE]; positivity
    · rw [vN_of_notMem hzE]; exact posLog_le_sq (amp_nonneg hC0 hs _)
  refine (ENNReal.ofReal_le_ofReal h4).trans ?_
  have h5 := ofReal_amp_sq_le (N := N) (P := P) H hC₀ (s := scale c N)
    (chart a (scale c N) θ z)
  have h6 : expWeight (hatQ Q σ) N (chart a (scale c N) θ z) =
      expWeight Q N (chart a (scale c N) θ z) := by
    rw [expWeight, expWeight, hz]
  rwa [h6] at h5

end AKMW.Growth

end
