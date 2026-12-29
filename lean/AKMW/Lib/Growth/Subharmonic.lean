module

public import AKMW.Lib.Growth.LogSubmean
public import AKMW.Lib.Growth.Free
public import AKMW.Defs.IsSubharmonic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-!
# `v_N + (N/2) hatQ ∘ ζ_N` is a maximum and is subharmonic (paper 1158-1165)

"Wherever (eq:v) is used" is the complement of the preimage of the removed set `E`: the whole plane
for a local droplet, and the complement of the preimage of `{Z ∈ D : dist(Z, ∂D) ≥ 3d/2}` in the
unrestricted problem.

* `vN_add_eq_max`: the displayed identity, in `[-∞, ∞]`, so that `log 0 = -∞` at the zeros of
  `P ∘ ζ_N`. `vN_add_eq_max_real` and `vN_add_eq_of_zero` are the two cases for real numbers.
* `vN_add_subharmonic`: the function is continuous on the region, and at most its average over every
  disc whose closure lies in the region.
* `vN_add_subharmonic_local`, `vN_add_subharmonic_free`: the two settings.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Growth

open AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D E U : Set ℂ} {M c C₀ s θ : ℝ} {N : ℕ} {a p z : ℂ}
  {P : Polynomial ℂ}

/-- (1160-1163) off the zeros of `P ∘ ζ_N`. -/
theorem vN_add_eq_max_real (hC₀ : 0 < C₀) (hs : 0 < s) (hz : chart a s θ z ∉ E)
    (hP : P.eval (chart a s θ z) ≠ 0) :
    vN Q σ E C₀ N a s θ P z + N / 2 * (hatQ Q σ (chart a s θ z)).toReal =
      max (N / 2 * (hatQ Q σ (chart a s θ z)).toReal)
        (Real.log (C₀⁻¹ * s * ‖P.eval (chart a s θ z)‖)) := by
  rw [vN_eq_max hC₀ hs ⟨hz, hP⟩, wN, ← max_add_add_right, sub_add_cancel, zero_add, max_comm]

/-- (1160-1163) at the zeros of `P ∘ ζ_N`, where the second function is `-∞`. -/
theorem vN_add_eq_of_zero (hP : P.eval (chart a s θ z) = 0) :
    vN Q σ E C₀ N a s θ P z + N / 2 * (hatQ Q σ (chart a s θ z)).toReal =
      N / 2 * (hatQ Q σ (chart a s θ z)).toReal := by
  have h1 : vN Q σ E C₀ N a s θ P z = 0 := by
    by_cases hz : chart a s θ z ∈ E
    · exact vN_of_mem hz
    · rw [vN_of_notMem hz, amp, hP]; simp
  rw [h1, zero_add]

/-- (1160-1163): the displayed identity where (eq:v) is used, with `log 0 = -∞`. -/
theorem vN_add_eq_max (hC₀ : 0 < C₀) (hs : 0 < s) (hz : chart a s θ z ∉ E) :
    ((vN Q σ E C₀ N a s θ P z + N / 2 * (hatQ Q σ (chart a s θ z)).toReal : ℝ) : EReal) =
      max ((N / 2 * (hatQ Q σ (chart a s θ z)).toReal : ℝ) : EReal)
        (ENNReal.log (ENNReal.ofReal (C₀⁻¹ * s * ‖P.eval (chart a s θ z)‖))) := by
  by_cases hP : P.eval (chart a s θ z) = 0
  · rw [vN_add_eq_of_zero hP, hP, norm_zero, mul_zero, ENNReal.ofReal_zero, ENNReal.log_zero,
      max_bot_right]
  · have h1 : 0 < C₀⁻¹ * s * ‖P.eval (chart a s θ z)‖ := by
      have := norm_pos_iff.2 hP
      positivity
    rw [vN_add_eq_max_real hC₀ hs hz hP, ENNReal.log_ofReal_of_pos h1]
    exact EReal.coe_strictMono.monotone.map_max

theorem continuousOn_vN_add (H : Region Q σ D E U M) :
    ContinuousOn (fun z ↦ vN Q σ E C₀ N a s θ P z + N / 2 * (hatQ Q σ (chart a s θ z)).toReal)
      (rescaledSet E a s θ)ᶜ := by
  have hmaps : MapsTo (chart a s θ) (rescaledSet E a s θ)ᶜ Eᶜ := fun z hz ↦ hz
  have h1 : ContinuousOn (fun z ↦ Real.posLog (amp Q σ C₀ N s P (chart a s θ z)))
      (rescaledSet E a s θ)ᶜ :=
    Real.continuous_posLog.comp_continuousOn
      ((continuousOn_amp H).comp (continuous_chart a s θ).continuousOn hmaps)
  refine ContinuousOn.add (h1.congr fun z hz ↦ vN_of_notMem hz) (continuousOn_const.mul ?_)
  exact H.smooth.continuousOn.comp (continuous_chart a s θ).continuousOn hmaps

/-- Averages for `area` and for Lebesgue measure agree. -/
theorem setAverage_area (f : ℂ → ℝ) (B : Set ℂ) : ⨍ w in B, f w ∂area = ⨍ w in B, f w := by
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
  have h6 : area.real B = Real.pi⁻¹ * volume.real B := by
    rw [area, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by positivity)]
  rw [setAverage_eq, setAverage_eq, setIntegral_area, h6, smul_eq_mul, smul_eq_mul, mul_inv,
    inv_inv]
  field_simp

/-- (1158-1165): the function is subharmonic where (eq:v) is used: it is continuous, and at most
its average over every disc whose closure lies in the region. -/
theorem vN_add_subharmonic (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (H : Region Q σ D E U M) (hC₀ : 0 < C₀) (hs : 0 < s) (N : ℕ) (a : ℂ) (θ : ℝ)
    (P : Polynomial ℂ) :
    ContinuousOn (fun z ↦ vN Q σ E C₀ N a s θ P z + N / 2 * (hatQ Q σ (chart a s θ z)).toReal)
      (rescaledSet E a s θ)ᶜ ∧
    ∀ (z : ℂ) (r : ℝ), 0 < r → closedBall z r ⊆ (rescaledSet E a s θ)ᶜ →
      vN Q σ E C₀ N a s θ P z + N / 2 * (hatQ Q σ (chart a s θ z)).toReal ≤
        ⨍ w in ball z r, (vN Q σ E C₀ N a s θ P w +
          N / 2 * (hatQ Q σ (chart a s θ w)).toReal) ∂area := by
  have hcont := continuousOn_vN_add (N := N) (a := a) (s := s) (θ := θ) (P := P) (C₀ := C₀) H
  refine ⟨hcont, fun z r hr hsub ↦ ?_⟩
  set F : ℂ → ℝ := fun z ↦ vN Q σ E C₀ N a s θ P z + N / 2 * (hatQ Q σ (chart a s θ z)).toReal
    with hF
  have hB : 0 < volume.real (ball z r) := by rw [volume_real_ball _ hr]; positivity
  have hFi : IntegrableOn F (ball z r) :=
    ((hcont.mono hsub).integrableOn_compact (isCompact_closedBall z r)).mono_set
      ball_subset_closedBall
  have hzE : chart a s θ z ∉ E := hsub (mem_closedBall_self hr.le)
  suffices h : volume.real (ball z r) * F z ≤ ∫ w in ball z r, F w by
    rw [setAverage_area, setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hB]
    exact h
  rcases (vN_nonneg (Q := Q) (σ := σ) (E := E) (C₀ := C₀) (N := N) (a := a) (s := s) (θ := θ)
    (P := P) z).eq_or_lt with h0 | h0
  · -- `v_N(z) = 0`: compare with `(N/2) hatQ ∘ ζ_N`
    have h1 : F z = N / 2 * (hatQ Q σ (chart a s θ z)).toReal := by
      simp only [hF]; rw [← h0, zero_add]
    have hhi : IntegrableOn (fun w ↦ N / 2 * (hatQ Q σ (chart a s θ w)).toReal) (ball z r) := by
      refine IntegrableOn.mono_set (ContinuousOn.integrableOn_compact (isCompact_closedBall z r) ?_)
        ball_subset_closedBall
      exact continuousOn_const.mul (H.smooth.continuousOn.comp
        (continuous_chart a s θ).continuousOn fun w hw ↦ hsub hw)
    calc volume.real (ball z r) * F z
        = N / 2 * (volume.real (ball z r) * (hatQ Q σ (chart a s θ z)).toReal) := by rw [h1]; ring
      _ ≤ N / 2 * ∫ w in ball z r, (hatQ Q σ (chart a s θ w)).toReal := by
          gcongr
          exact hatQ_chart_submean hset hs hr
      _ = ∫ w in ball z r, N / 2 * (hatQ Q σ (chart a s θ w)).toReal :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ w in ball z r, F w := integral_mono hhi hFi fun w ↦ by
          simp only [hF]
          linarith [vN_nonneg (Q := Q) (σ := σ) (E := E) (C₀ := C₀) (N := N) (a := a) (s := s)
            (θ := θ) (P := P) w]
  · -- `v_N(z) > 0`: compare with the logarithm
    have hPz : P.eval (chart a s θ z) ≠ 0 := fun h ↦ by
      have h1 := vN_add_eq_of_zero (Q := Q) (σ := σ) (E := E) (C₀ := C₀) (N := N) h
      linarith
    have h1 := vN_add_eq_max_real (Q := Q) (σ := σ) (N := N) hC₀ hs hzE hPz
    have h2 : F z = Real.log (C₀⁻¹ * s * ‖P.eval (chart a s θ z)‖) := by
      rcases max_choice (N / 2 * (hatQ Q σ (chart a s θ z)).toReal)
        (Real.log (C₀⁻¹ * s * ‖P.eval (chart a s θ z)‖)) with h3 | h3
      · rw [h3] at h1; linarith
      · exact h1.trans h3
    obtain ⟨h3, h4⟩ := log_eval_submean (a := a) (θ := θ) (k := C₀⁻¹ * s) hs (by positivity) hr hPz
    have hP0 : P ≠ 0 := fun h ↦ hPz (by rw [h, Polynomial.eval_zero])
    rw [h2]
    refine h4.trans (setIntegral_mono_ae_restrict h3 hFi ?_)
    filter_upwards [ae_restrict_of_ae (ae_eval_chart_ne_zero (a := a) (θ := θ) hs hP0),
      ae_restrict_mem measurableSet_ball] with w hw hwB
    have hwE : chart a s θ w ∉ E := hsub (ball_subset_closedBall hwB)
    simp only [hF]
    rw [vN_add_eq_max_real hC₀ hs hwE hw]
    exact le_max_right _ _

/-- (1158-1165) for a local droplet: nothing is removed and the function is subharmonic on `ℂ`. -/
theorem vN_add_subharmonic_local (h : LocalDroplet Q σ D) (hc : 0 < c) (hN : 0 < N)
    (hC₀ : 0 < C₀) (a : ℂ) (θ : ℝ) (P : Polynomial ℂ) :
    IsSubharmonic fun z ↦ vN Q σ ∅ C₀ N a (scale c N) θ P z +
      N / 2 * (hatQ Q σ (chart a (scale c N) θ z)).toReal := by
  obtain ⟨U, M, -, H⟩ := h.region
  have hempty : (rescaledSet ∅ a (scale c N) θ)ᶜ = univ := by
    rw [compl_univ_iff.2]; exact eq_empty_of_forall_notMem fun z hz ↦ hz
  obtain ⟨h1, h2⟩ := vN_add_subharmonic (.inr h) H hC₀ (scale_pos hc hN) N a θ P
  rw [hempty] at h1 h2
  have h3 := continuousOn_univ.1 h1
  refine ⟨h3.upperSemicontinuous, fun K hK ↦ ?_, fun z r hr ↦ h2 z r hr (subset_univ _)⟩
  exact hK.exists_bound_of_continuousOn h3.continuousOn

/-- (1158-1165) in the unrestricted problem: for small `d` the function is subharmonic off the
preimage of the deep part of `D`. -/
theorem vN_add_subharmonic_free (h : FreeSetting Q σ D) (hp : p ∈ frontier D) (hc : 0 < c) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d : ℝ, 0 < d → d < d₀ → ∀ (N : ℕ), 0 < N → ∀ C₀ : ℝ, 0 < C₀ →
      ∀ (a : ℂ) (θ : ℝ) (P : Polynomial ℂ),
        ContinuousOn (fun z ↦ vN Q σ (deep D d) C₀ N a (scale c N) θ P z +
            N / 2 * (hatQ Q σ (chart a (scale c N) θ z)).toReal)
          (rescaledSet (deep D d) a (scale c N) θ)ᶜ ∧
        ∀ (z : ℂ) (r : ℝ), 0 < r → closedBall z r ⊆ (rescaledSet (deep D d) a (scale c N) θ)ᶜ →
          vN Q σ (deep D d) C₀ N a (scale c N) θ P z +
              N / 2 * (hatQ Q σ (chart a (scale c N) θ z)).toReal ≤
            ⨍ w in ball z r, (vN Q σ (deep D d) C₀ N a (scale c N) θ P w +
              N / 2 * (hatQ Q σ (chart a (scale c N) θ w)).toReal) ∂area := by
  obtain ⟨U, hC, d₀, hd₀, hd⟩ := exists_collar_width h hp
  refine ⟨d₀, hd₀, fun d hd0 hdd N hN C₀ hC₀ a θ P ↦ ?_⟩
  obtain ⟨K, -, hKU, hK⟩ := hd d hdd hd0
  obtain ⟨M, -, H⟩ := h.region hC (d := d) fun Z _ hZ ↦ hKU (hK Z (by linarith))
  exact vN_add_subharmonic (.inl h) H hC₀ (scale_pos hc hN) N a θ P

end AKMW.Growth

end
