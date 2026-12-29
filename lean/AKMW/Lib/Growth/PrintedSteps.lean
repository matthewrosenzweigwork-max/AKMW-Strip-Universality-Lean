module

public import AKMW.Lib.Growth.Printed
public import AKMW.Lib.Growth.Subharmonic

/-!
# Printed intermediate steps (paper 1123-1134 and 1191-1204)

* `collar_chain`, `collar_chain_free` (1129-1134): the submean inequality with the linear part of
  `Q` in the exponent, the comparison with `e^{-N Q}` by Taylor's formula, and the final bound.
  `collar_le` has only the two ends.
* `measure_mul_average_le` (1195-1197) and `abs_average_sub_average_le` (1201-1204): the
  inequalities for averages, for an integrable function.
* `average_steps_along` (1191-1204): these inequalities for `v_N`, with the bounds.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal symmDiff ContDiff

public section

namespace AKMW.Growth

open AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D U : Set ℂ} {B c s : ℝ} {N : ℕ} {p Z : ℂ}
  {P : Polynomial ℂ}

/-- (1129-1134): the three inequalities on one disc, with the constant `e^{B/c}`, where `B` bounds
the second derivative of `Q` on the disc. -/
theorem collar_chain (hC : IsC2On Q U) (hs : 0 < s) (hNs : N * s ^ 2 = c⁻¹)
    (hDb : ball Z s ⊆ D) (hUb : ball Z s ⊆ U)
    (hB : ∀ w ∈ ball Z s, ‖fderiv ℝ (fderiv ℝ fun z ↦ (Q z).toReal) w‖ ≤ B)
    (hP : ∫⁻ W in D, ‖P.eval W‖ₑ ^ 2 * expWeight Q N W ∂area ≤ 1) :
    s ^ 2 * ‖P.eval Z‖ ^ 2 * Real.exp (-(N * (Q Z).toReal)) ≤
        ∫ W in ball Z s, ‖P.eval W‖ ^ 2 *
          Real.exp (-(N * ((Q Z).toReal + 2 * (dz (fieldC Q) Z * (W - Z)).re))) ∂area ∧
      ∫ W in ball Z s, ‖P.eval W‖ ^ 2 *
          Real.exp (-(N * ((Q Z).toReal + 2 * (dz (fieldC Q) Z * (W - Z)).re))) ∂area ≤
        Real.exp (B / c) *
          ∫ W in ball Z s, ‖P.eval W‖ ^ 2 * Real.exp (-(N * (Q W).toReal)) ∂area ∧
      Real.exp (B / c) *
          ∫ W in ball Z s, ‖P.eval W‖ ^ 2 * Real.exp (-(N * (Q W).toReal)) ∂area ≤
        Real.exp (B / c) := by
  have hpi := Real.pi_pos
  have hZU : Z ∈ U := hUb (mem_ball_self hs)
  set q : ℂ → ℝ := fun z ↦ (Q z).toReal with hq
  have hB0 : 0 ≤ B := (ContinuousLinearMap.opNorm_nonneg _).trans (hB Z (mem_ball_self hs))
  set l : ℂ := dz (fieldC Q) Z with hl
  have hlin : ∀ k, fderiv ℝ q Z k = 2 * (l * k).re := fun k ↦ by
    rw [linear_eq_re (fderiv ℝ q Z) k, hl, dz_fieldC hC hZU]
  set g : ℂ → ℂ := fun W ↦ P.eval W * exp (-(N * ((q Z : ℂ) / 2 + l * (W - Z)))) with hg
  have hgd : Differentiable ℂ g := P.differentiable.mul (by fun_prop)
  have hgn : ∀ W, ‖g W‖ ^ 2 =
      ‖P.eval W‖ ^ 2 * Real.exp (-(N * (q Z + 2 * (l * (W - Z)).re))) := by
    intro W
    rw [hg]
    simp only
    rw [norm_mul, mul_pow, Complex.norm_exp, ← Real.exp_natCast_mul]
    congr 2
    have h1 : (-(N * ((q Z : ℂ) / 2 + l * (W - Z)))).re =
        -(N * (q Z / 2 + (l * (W - Z)).re)) := by
      rw [neg_re, ← ofReal_natCast, re_ofReal_mul, add_re]
      congr 3
      rw [show (q Z : ℂ) / 2 = ((q Z / 2 : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
    rw [h1]; push_cast; ring
  have hgn' : ∀ W, ‖P.eval W‖ ^ 2 *
      Real.exp (-(N * ((Q Z).toReal + 2 * (l * (W - Z)).re))) = ‖g W‖ ^ 2 := fun W ↦ (hgn W).symm
  have hgi : IntegrableOn (fun W ↦ ‖g W‖ ^ 2) (ball Z s) area :=
    ((hgd.continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall Z s)).mono_set ball_subset_closedBall
  set f : ℂ → ℝ := fun W ↦ ‖P.eval W‖ ^ 2 * Real.exp (-(N * q W)) with hf
  have hf0 : ∀ W, 0 ≤ f W := fun W ↦ by positivity
  have hfl : ∫⁻ W in ball Z s, ENNReal.ofReal (f W) ∂area ≤ 1 := by
    refine le_trans (le_of_eq ?_) ((lintegral_mono_set hDb).trans hP)
    refine setLIntegral_congr_fun measurableSet_ball fun W hW ↦ ?_
    have hQ : Q W = (q W : EReal) :=
      (EReal.coe_toReal (hC.2.1 W (hUb hW)).1 (hC.2.1 W (hUb hW)).2).symm
    have h1 : expWeight Q N W = ENNReal.ofReal (Real.exp (-(N * q W))) := by
      have := exp_mul_expWeight (N := N) (h := 0) hQ
      simpa using this
    rw [h1, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
  have hfm : AEStronglyMeasurable f (area.restrict (ball Z s)) := by
    have h1 : ContinuousOn q (ball Z s) := hC.2.2.continuousOn.mono hUb
    have h2 : ContinuousOn f (ball Z s) :=
      ((Polynomial.continuous P).norm.pow 2).continuousOn.mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul h1).neg)
    exact h2.aestronglyMeasurable measurableSet_ball
  have hfi : IntegrableOn f (ball Z s) area := by
    refine ⟨hfm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hf0)]
    exact hfl.trans_lt ENNReal.one_lt_top
  refine ⟨?_, ?_, ?_⟩
  · have h1 := TauCeti.mul_norm_sq_le_setIntegral_ball (μ := volume) (x := Z) (r := s)
      hgd.differentiableOn hgd.continuous.continuousOn
    rw [volume_real_ball Z hs, hgn Z, sub_self, mul_zero, zero_re, mul_zero, add_zero] at h1
    simp only [hgn']
    rw [setIntegral_area, le_inv_mul_iff₀ hpi]
    refine le_trans (le_of_eq ?_) h1
    ring
  · simp only [hgn']
    rw [← integral_const_mul]
    refine setIntegral_mono_on hgi (hfi.const_mul _) measurableSet_ball fun W hW ↦ ?_
    rw [hgn, ← hlin]
    have h2 := abs_taylor_one_le (q := q) (fun w hw ↦ IsC2On.contDiffAt hC (hUb hw)) hB hW
    have h3 : N * (B * ‖W - Z‖ ^ 2) ≤ B / c := by
      have h4 : ‖W - Z‖ ^ 2 ≤ s ^ 2 := by
        have : ‖W - Z‖ < s := by rwa [← dist_eq_norm]
        gcongr
      calc N * (B * ‖W - Z‖ ^ 2) ≤ N * (B * s ^ 2) := by gcongr
        _ = B * (N * s ^ 2) := by ring
        _ = B / c := by rw [hNs]; rfl
    have h5 : -(N * (q Z + fderiv ℝ q Z (W - Z))) ≤ B / c + -(N * q W) := by
      have h6 := mul_le_mul_of_nonneg_left (abs_le.1 h2).2 (Nat.cast_nonneg (α := ℝ) N)
      linarith
    calc ‖P.eval W‖ ^ 2 * Real.exp (-(N * (q Z + fderiv ℝ q Z (W - Z))))
        ≤ ‖P.eval W‖ ^ 2 * Real.exp (B / c + -(N * q W)) := by gcongr
      _ = _ := by rw [Real.exp_add]; ring
  · refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hf0) hfm]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])

/-- (1123-1134) as printed, in the unrestricted problem: for small `d` there is one constant `C`,
independent of `N`, of the polynomial and of `Z`, for all `Z ∈ D` with `d ≤ dist(Z, ∂D) ≤ 2d`. -/
theorem collar_chain_free (h : FreeSetting Q σ D) (hp : p ∈ frontier D) (hc : 0 < c) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d : ℝ, 0 < d → d < d₀ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ P : Polynomial ℂ, ∫⁻ W in D, ‖P.eval W‖ₑ ^ 2 * expWeight Q N W ∂area ≤ 1 →
      ∀ Z ∈ D, d ≤ infDist Z (frontier D) → infDist Z (frontier D) ≤ 2 * d →
        scale c N ^ 2 * ‖P.eval Z‖ ^ 2 * Real.exp (-(N * (Q Z).toReal)) ≤
            ∫ W in ball Z (scale c N), ‖P.eval W‖ ^ 2 *
              Real.exp (-(N * ((Q Z).toReal + 2 * (dz (fieldC Q) Z * (W - Z)).re))) ∂area ∧
          ∫ W in ball Z (scale c N), ‖P.eval W‖ ^ 2 *
              Real.exp (-(N * ((Q Z).toReal + 2 * (dz (fieldC Q) Z * (W - Z)).re))) ∂area ≤
            C * ∫ W in ball Z (scale c N),
              ‖P.eval W‖ ^ 2 * Real.exp (-(N * (Q W).toReal)) ∂area ∧
          C * ∫ W in ball Z (scale c N),
              ‖P.eval W‖ ^ 2 * Real.exp (-(N * (Q W).toReal)) ∂area ≤ C := by
  obtain ⟨U, hC, d₀, hd₀, hd⟩ := exists_collar_width h hp
  refine ⟨d₀, hd₀, fun d hd0 hdd ↦ ?_⟩
  obtain ⟨K, hK, hKU, hKd⟩ := hd d hdd hd0
  have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ fun z ↦ (Q z).toReal)) U :=
    (hC.2.2.fderiv_of_isOpen hC.1 (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hC.1
      (by norm_num)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (E := ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (f := fderiv ℝ (fderiv ℝ fun z ↦ (Q z).toReal)) (hD2.mono hKU)
  refine ⟨Real.exp (B / c), Real.exp_pos _, ?_⟩
  filter_upwards [eventually_gt_atTop 0, (tendsto_scale hc).eventually (gt_mem_nhds hd0)]
    with N hN hsd P hP Z hZ hZ1 hZ2
  have hball : ball Z (scale c N) ⊆ K := fun W hW ↦ hKd W (by
    have h1 := infDist_le_infDist_add_dist (s := frontier D) (x := W) (y := Z)
    rw [mem_ball] at hW
    linarith)
  exact collar_chain hC (scale_pos hc hN) (mul_scale_sq hc hN)
    (ball_subset_of_infDist hZ (hsd.le.trans hZ1)) (hball.trans hKU)
    (fun w hw ↦ hB w (hball hw)) hP

/-- (1195-1197), first inequality: `|S| (v)_B ≤ ∫_S v + ∫_B |v - (v)_B|` for `S ⊆ B`. -/
theorem measure_mul_average_le {μ : Measure ℂ} {v : ℂ → ℝ} {S T : Set ℂ}
    (hv : IntegrableOn v T μ) (hST : S ⊆ T) (hT : μ T ≠ ⊤) :
    μ.real S * ⨍ z in T, v z ∂μ ≤
      (∫ z in S, v z ∂μ) + ∫ z in T, |v z - ⨍ w in T, v w ∂μ| ∂μ := by
  set m := ⨍ z in T, v z ∂μ with hm
  have hi : IntegrableOn (fun z ↦ v z - m) T μ := hv.sub (integrableOn_const hT)
  have h1 : μ.real S * m = ∫ z in S, (v z - (v z - m)) ∂μ := by
    simp only [sub_sub_cancel]
    rw [setIntegral_const, smul_eq_mul]
  have h2 : ∫ z in S, (v z - (v z - m)) ∂μ = (∫ z in S, v z ∂μ) - ∫ z in S, (v z - m) ∂μ :=
    integral_sub (hv.mono_set hST) (hi.mono_set hST)
  have h3 : -∫ z in S, (v z - m) ∂μ ≤ ∫ z in T, |v z - m| ∂μ := by
    calc -∫ z in S, (v z - m) ∂μ ≤ |∫ z in S, (v z - m) ∂μ| := neg_le_abs _
      _ ≤ ∫ z in S, |v z - m| ∂μ := abs_integral_le_integral_abs
      _ ≤ _ := setIntegral_mono_set hi.abs (.of_forall fun z ↦ abs_nonneg _)
          (.of_forall fun _ h ↦ hST h)
  rw [h1, h2]
  linarith

/-- (1201-1204), first inequality: if `B' ⊆ B''` and `|B''| ≤ 4 |B'|`, then
`|(v)_{B'} - (v)_{B''}| ≤ (4 / |B''|) ∫_{B''} |v - (v)_{B''}|`. -/
theorem abs_average_sub_average_le {μ : Measure ℂ} {v : ℂ → ℝ} {S T : Set ℂ}
    (hv : IntegrableOn v T μ) (hST : S ⊆ T) (hT : μ T ≠ ⊤) (hvol : μ.real T ≤ 4 * μ.real S) :
    |(⨍ z in S, v z ∂μ) - ⨍ z in T, v z ∂μ| ≤
      4 / μ.real T * ∫ z in T, |v z - ⨍ w in T, v w ∂μ| ∂μ := by
  have hS : μ S ≠ ⊤ := ((measure_mono hST).trans_lt hT.lt_top).ne
  rcases (measureReal_nonneg (μ := μ) (s := T)).eq_or_lt with h0 | h0
  · have h1 : μ.real S = 0 :=
      le_antisymm ((measureReal_mono hST hT).trans h0.symm.le) measureReal_nonneg
    simp [setAverage_eq, ← h0, h1]
  · have hS0 : 0 < μ.real S := by linarith
    set m := ⨍ z in T, v z ∂μ with hm
    have hi : IntegrableOn (fun z ↦ v z - m) T μ := hv.sub (integrableOn_const hT)
    have h1 : (⨍ z in S, v z ∂μ) - m = (μ.real S)⁻¹ * ∫ z in S, (v z - m) ∂μ := by
      rw [setAverage_eq, integral_sub (hv.mono_set hST) (integrableOn_const hS),
        setIntegral_const, smul_eq_mul, smul_eq_mul]
      field_simp
    have h2 : |∫ z in S, (v z - m) ∂μ| ≤ ∫ z in T, |v z - m| ∂μ :=
      abs_integral_le_integral_abs.trans
        (setIntegral_mono_set hi.abs (.of_forall fun z ↦ abs_nonneg _)
          (.of_forall fun _ h ↦ hST h))
    have h3 : (μ.real S)⁻¹ ≤ 4 / μ.real T := by
      rw [inv_eq_one_div, div_le_div_iff₀ hS0 h0]; linarith
    rw [h1, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul h3 h2 (abs_nonneg _) (by positivity)

/-- (1198): `|E_N| → |B|` for `E_N = B ∩ W_N`, if `W_N → S_I` in area and `B ⊆ S_I`. -/
theorem tendsto_area_inter {S : Set ℝ} {W : ℕ → Set ℂ} (hW : ∀ j, MeasurableSet (W j))
    (harea : ConvergesInArea W (strip S)) {z₀ : ℂ} {δ : ℝ} (hB : ball z₀ δ ⊆ strip S) :
    Tendsto (fun j ↦ area.real (ball z₀ δ ∩ W j)) atTop (𝓝 (area.real (ball z₀ δ))) := by
  have hfin : ∀ (x : ℂ) (r : ℝ), area (ball x r) ≠ ⊤ := fun x r ↦
    ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall x r).measure_lt_top).ne
  have hsub : ball z₀ δ ⊆ ball 0 (‖z₀‖ + δ) := ball_subset_ball' (by simp [add_comm])
  have h1 : Tendsto (fun j ↦ area.real ((W j ∆ strip S) ∩ ball 0 (‖z₀‖ + δ))) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (harea (‖z₀‖ + δ))
    rwa [ENNReal.toReal_zero] at this
  have hdiff : ∀ j, ball z₀ δ \ W j ⊆ (W j ∆ strip S) ∩ ball 0 (‖z₀‖ + δ) := fun j z hz ↦
    ⟨.inr ⟨hB hz.1, hz.2⟩, hsub hz.1⟩
  have h2 : Tendsto (fun j ↦ area.real (ball z₀ δ \ W j)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ measureReal_nonneg) (fun j ↦ measureReal_mono (hdiff j)
      ((measure_mono inter_subset_right).trans_lt (hfin _ _).lt_top).ne) h1
  have h3 : ∀ j, area.real (ball z₀ δ ∩ W j) =
      area.real (ball z₀ δ) - area.real (ball z₀ δ \ W j) := fun j ↦ by
    rw [← measureReal_inter_add_sdiff (hW j) (hfin z₀ δ), add_sub_cancel_right]
  simp only [h3]
  simpa using tendsto_const_nhds.sub h2

/-- (1191-1204) for `v_N`, along particle numbers `n j → ∞`, in both settings. With constants `C`
independent of the discs and `C_B` depending on `B = B_δ(z₀)`, and `E_N = B ∩ D_N`:
`|E_N| → |B| > 0`; `∫_{E_N} v_N dA ≤ C`;
`|E_N| (v_N)_B ≤ ∫_{E_N} v_N dA + ∫_B |v_N - (v_N)_B| dA ≤ C_B`; `(v_N)_B ≤ C_B`; and
`|(v_N)_{B'} - (v_N)_{B''}| ≤ (4 / |B''|) ∫_{B''} |v_N - (v_N)_{B''}| dA ≤ C` for all discs
`B' ⊆ B''` with `|B''| ≤ 4 |B'|`. Such discs `B` exist by `exists_closedBall_subset_strip`. -/
theorem average_steps_along (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) {S : Set ℝ}
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S)) :
    ∃ (E : Set ℂ) (C₀ C : ℝ), Eᶜ ∈ 𝓝 p ∧ 1 ≤ C₀ ∧ 0 < C ∧
      (∀ᶠ j : ℕ in atTop, ∀ P : Polynomial ℂ, P.degree < n j →
        ∫⁻ Z in D, ‖P.eval Z‖ₑ ^ 2 * expWeight Q (n j) Z ∂area ≤ 1 →
        let v := vN Q σ E C₀ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) P
        ∀ (x y : ℂ) (r t : ℝ), ball x r ⊆ ball y t →
          area.real (ball y t) ≤ 4 * area.real (ball x r) →
          |(⨍ z in ball x r, v z ∂area) - ⨍ z in ball y t, v z ∂area| ≤
              4 / area.real (ball y t) *
                ∫ z in ball y t, |v z - ⨍ w in ball y t, v w ∂area| ∂area ∧
            4 / area.real (ball y t) *
                ∫ z in ball y t, |v z - ⨍ w in ball y t, v w ∂area| ∂area ≤ C) ∧
      ∀ (z₀ : ℂ) (δ : ℝ), 0 < δ → closedBall z₀ δ ⊆ strip S →
        let EN := fun j ↦ ball z₀ δ ∩ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)
        0 < area.real (ball z₀ δ) ∧
        Tendsto (fun j ↦ area.real (EN j)) atTop (𝓝 (area.real (ball z₀ δ))) ∧
        ∃ CB : ℝ, 0 < CB ∧ ∀ᶠ j : ℕ in atTop, ∀ P : Polynomial ℂ, P.degree < n j →
          ∫⁻ Z in D, ‖P.eval Z‖ₑ ^ 2 * expWeight Q (n j) Z ∂area ≤ 1 →
          let v := vN Q σ E C₀ (n j) (a j) (scale (fieldLap Q p) (n j)) (θ j) P
          ∫ z in EN j, v z ∂area ≤ C ∧
          area.real (EN j) * ⨍ z in ball z₀ δ, v z ∂area ≤
            (∫ z in EN j, v z ∂area) +
              ∫ z in ball z₀ δ, |v z - ⨍ w in ball z₀ δ, v w ∂area| ∂area ∧
          (∫ z in EN j, v z ∂area) +
              ∫ z in ball z₀ δ, |v z - ⨍ w in ball z₀ δ, v w ∂area| ∂area ≤ CB ∧
          ⨍ z in ball z₀ δ, v z ∂area ≤ CB := by
  set c := fieldLap Q p with hcdef
  obtain ⟨E, U, M, C₀, C, H, hEp, hC₀, hC, hest⟩ := exists_estimate hset hp hc
  obtain ⟨V, hpV, hVc, -, -, -, hVeq, -⟩ := densityNear_of_setting hset hp hc
  have hVD : ∀ᵐ Z ∂area, Z ∈ D ∩ V → hatQ Q σ Z = Q Z :=
    (ae_restrict_iff' (H.measD.inter hVc.1.measurableSet)).1 hVeq
  have hfin : ∀ (x : ℂ) (r : ℝ), area (ball x r) ≠ ⊤ := fun x r ↦
    ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall x r).measure_lt_top).ne
  set T := 8 * √(Real.pi * C) with hT
  have hT0 : 0 ≤ T := by positivity
  have hint : ∀ {v : ℂ → ℝ}, Continuous v → ∀ (x : ℂ) (r : ℝ), IntegrableOn v (ball x r) area :=
    fun hv x r ↦ (hv.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall
  refine ⟨E, C₀, 1 + 4 * T, hEp, hC₀, by positivity, ?_, ?_⟩
  · filter_upwards [hn.eventually hest] with j hD P hP hP1
    have h1 := hD (a j) (θ j) P hP hP1
    intro v x y r t hsub hvol
    obtain ⟨L, hL⟩ := h1.lipschitz.exists_lipschitzWith_of_hasCompactSupport h1.compact
    refine ⟨abs_average_sub_average_le (hint hL.continuous y t) hsub (hfin y t) hvol, ?_⟩
    have h2 := oscillation_le hL h1.compact (lintegral_energy_le h1 hP1) y t
    rw [← setAverage_area v, ← setAverage_area, setAverage_eq, smul_eq_mul] at h2
    rw [div_eq_mul_inv, mul_assoc]
    linarith
  · intro z₀ δ hδ hB EN
    have hBs : ball z₀ δ ⊆ strip S := ball_subset_closedBall.trans hB
    have hpos : 0 < area.real (ball z₀ δ) :=
      ENNReal.toReal_pos (area_pos_of_isOpen isOpen_ball ⟨z₀, mem_ball_self hδ⟩).ne' (hfin _ _)
    have hlim : Tendsto (fun j ↦ area.real (EN j)) atTop (𝓝 (area.real (ball z₀ δ))) :=
      tendsto_area_inter (fun j ↦ measurableSet_rescaledSet H.measD _ _ _) harea hBs
    set A := 1 + area.real (ball z₀ δ) * T with hA
    have hA0 : 0 < A := by positivity
    refine ⟨hpos, hlim, A + 2 * A / area.real (ball z₀ δ), by positivity, ?_⟩
    filter_upwards [hn.eventually hest, hn.eventually_gt_atTop 0,
      hlim.eventually (lt_mem_nhds (half_lt_self hpos)),
      eventually_chart_mem hc hn ha θ (hVc.1.mem_nhds hpV) (‖z₀‖ + δ)]
      with j hD hN hhalf hchV P hP hP1
    have hs := scale_pos hc hN
    have h1 := hD (a j) (θ j) P hP hP1
    intro v
    obtain ⟨L, hL⟩ := h1.lipschitz.exists_lipschitzWith_of_hasCompactSupport h1.compact
    have hWm : MeasurableSet (EN j) :=
      measurableSet_ball.inter (measurableSet_rescaledSet H.measD _ _ _)
    have hpart : ∫ z in EN j, v z ∂area ≤ 1 := by
      have h2 : ∫⁻ z in EN j, ENNReal.ofReal (v z) ∂area ≤ 1 := by
        refine (lintegral_vN_part_le H hc hN hC₀ inter_subset_right hWm ?_).trans hP1
        filter_upwards [ae_chart hVD (a j) hs.ne' (θ j)] with z h3 hzW
        refine h3 ⟨hzW.2, hchV z ?_⟩
        have h4 := mem_ball_iff_norm.1 hzW.1
        have h5 := norm_le_norm_add_norm_sub' z z₀
        linarith
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun z ↦ vN_nonneg z)
        hL.continuous.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
    have hosc : ∫ z in ball z₀ δ, |v z - ⨍ w in ball z₀ δ, v w ∂area| ∂area ≤
        area.real (ball z₀ δ) * T := by
      have h2 := oscillation_le hL h1.compact (lintegral_energy_le h1 hP1) z₀ δ
      rwa [← setAverage_area v, ← setAverage_area, setAverage_eq, smul_eq_mul,
        inv_mul_le_iff₀ hpos] at h2
    have hchain := measure_mul_average_le (S := EN j) (hint hL.continuous z₀ δ)
      inter_subset_left (hfin z₀ δ)
    have hq0 : 0 ≤ 2 * A / area.real (ball z₀ δ) := by positivity
    refine ⟨by linarith, hchain, by linarith, ?_⟩
    rcases le_or_gt (⨍ z in ball z₀ δ, v z ∂area) 0 with h6 | h6
    · linarith
    · have h7 : (⨍ z in ball z₀ δ, v z ∂area) ≤ 2 * A / area.real (ball z₀ δ) := by
        rw [le_div_iff₀ hpos]
        have h8 := mul_le_mul_of_nonneg_right hhalf.le h6.le
        linarith
      linarith

end AKMW.Growth

end
