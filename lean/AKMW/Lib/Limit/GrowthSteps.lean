module

public import AKMW.Lib.Growth.PointBound
public import AKMW.Defs.IsSubharmonic

/-!
# Three steps in the proof of `prop:compact` (1187-1190, 1198, 1214)

The Poincaré inequality with the gradient on the disc itself, the convergence `|E_N| → |B|`, and
the subharmonicity of `w ↦ v_N(w) + C |w - z|²`.
-/

open MeasureTheory Filter Topology Set Metric Complex TopologicalSpace Module
open scoped ENNReal NNReal symmDiff ContDiff

public section

namespace AKMW.Limit

open AKMW.Growth

variable {v ρ : ℂ → ℝ} {K : ℝ≥0}

/-- (1187-1189), the first inequality: the mean oscillation on a disc is at most `8 ‖∇v‖_{L²}`,
the norm being taken over the same disc. The constant does not depend on the disc. -/
theorem oscillation_le_local (hv : LipschitzWith K v) (x : ℂ) (r : ℝ) :
    ENNReal.ofReal (⨍ y in ball x r, |v y - ⨍ z in ball x r, v z|) ≤
      8 * eLpNorm (fderiv ℝ v) 2 (volume.restrict (ball x r)) := by
  let Ω : Opens ℂ := ⟨ball x r, isOpen_ball⟩
  have hfin : IsFiniteMeasure ((volume : Measure ℂ).restrict (ball x r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hw : TauCeti.HasWeakFDerivOn volume Ω v (fderiv ℝ v) :=
    hv.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv
  have h2 : (2 : ℝ≥0∞) = (finrank ℝ ℂ : ℝ≥0∞) := by rw [Complex.finrank_real_complex]; norm_num
  have hm : AEStronglyMeasurable (fderiv ℝ v) (volume.restrict (ball x r)) :=
    (measurable_fderiv ℝ v).aestronglyMeasurable
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    hv.continuous.continuousOn
  have hvL : MemLp v 2 (volume.restrict (Ω : Set ℂ)) :=
    MemLp.of_bound hv.continuous.aestronglyMeasurable M
      (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ hM z (ball_subset_closedBall hz))
  have hdL : MemLp (fderiv ℝ v) 2 (volume.restrict (Ω : Set ℂ)) :=
    MemLp.of_bound hm (K : ℝ) (.of_forall fun z ↦ norm_fderiv_le_of_lipschitz ℝ hv)
  obtain ⟨u, hu, hgu⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hvL hdL hw
  replace hu : (TauCeti.W1p.value u : ℂ → ℝ) =ᵐ[volume.restrict (ball x r)] v := hu
  replace hgu : (TauCeti.W1p.gradient u : ℂ → ℂ) =ᵐ[volume.restrict (ball x r)]
      fun x ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ v x) := hgu
  have h1 := TauCeti.W1p.setLAverage_enorm_value_sub_setAverage_ball_le h2 (x := x) (r := r)
    (show ball x r ⊆ (Ω : Set ℂ) from subset_rfl) u
  have e1 : ⨍ z in ball x r, TauCeti.W1p.value u z = ⨍ z in ball x r, v z := by
    rw [setAverage_eq, setAverage_eq, integral_congr_ae hu]
  rw [e1] at h1
  have e2 : ⨍⁻ y in ball x r, ‖TauCeti.W1p.value u y - ⨍ z in ball x r, v z‖ₑ =
      ⨍⁻ y in ball x r, ‖v y - ⨍ z in ball x r, v z‖ₑ := by
    rw [setLAverage_eq, setLAverage_eq]
    congr 1
    refine lintegral_congr_ae (hu.mono fun y hy ↦ ?_)
    simp only [hy]
  rw [e2] at h1
  have h3 : eLpNorm (TauCeti.W1p.gradient u) 2 (volume.restrict (ball x r)) =
      eLpNorm (fderiv ℝ v) 2 (volume.restrict (ball x r)) := by
    rw [eLpNorm_congr_ae hgu]
    refine eLpNorm_congr_norm_ae ?_ hm
      (Eventually.of_forall fun z ↦ LinearIsometryEquiv.norm_map _ _)
    exact (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp_aestronglyMeasurable hm
  have h4 : (volume (ball (0 : ℂ) 1)) ^ (-(finrank ℝ ℂ : ℝ)⁻¹) ≤ 1 := by
    refine ENNReal.rpow_le_one_of_one_le_of_neg ?_ (by simp)
    rw [Complex.volume_ball]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.one_le_coe_iff]
    exact_mod_cast (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ Real.pi)
  have h5 : ⨍⁻ y in ball x r, ‖v y - ⨍ z in ball x r, v z‖ₑ ≤
      8 * eLpNorm (fderiv ℝ v) 2 (volume.restrict (ball x r)) := by
    refine h1.trans ?_
    rw [h3]
    rw [Complex.finrank_real_complex] at h4 ⊢
    calc _ ≤ (2 : ℝ≥0∞) ^ (2 + 1) * 1 * eLpNorm (fderiv ℝ v) 2 (volume.restrict (ball x r)) := by
          gcongr
      _ = _ := by rw [mul_one]; norm_num
  have h6 : ⨍ y in ball x r, |v y - ⨍ z in ball x r, v z| =
      (⨍⁻ y in ball x r, ‖v y - ⨍ z in ball x r, v z‖ₑ).toReal := by
    have hm : AEStronglyMeasurable (fun y ↦ v y - ⨍ z in ball x r, v z)
        (volume.restrict (ball x r)) :=
      (hv.continuous.sub continuous_const).aestronglyMeasurable
    simp only [← Real.norm_eq_abs]
    rw [setAverage_eq, setLAverage_eq, integral_norm_eq_lintegral_eNorm hm, ENNReal.toReal_div,
      measureReal_def, smul_eq_mul, inv_mul_eq_div]
  rw [h6]
  exact ENNReal.ofReal_toReal_le.trans h5

/-- (1198): `|E_N| → |B|` for `E_N = B ∩ D_N`, for Lebesgue measure and for `area`. -/
theorem tendsto_area_inter {S : Set ℝ} {W : ℕ → Set ℂ}
    (harea : ConvergesInArea W (strip S)) {z₀ : ℂ} {δ : ℝ} (hB : ball z₀ δ ⊆ strip S) :
    Tendsto (fun j ↦ volume (ball z₀ δ ∩ W j)) atTop (𝓝 (volume (ball z₀ δ))) ∧
      Tendsto (fun j ↦ area (ball z₀ δ ∩ W j)) atTop (𝓝 (area (ball z₀ δ))) := by
  have hsub : ball z₀ δ ⊆ ball 0 (‖z₀‖ + δ) := ball_subset_ball' (by simp [add_comm])
  have h1 : Tendsto (fun j ↦ area (ball z₀ δ \ W j)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (harea (‖z₀‖ + δ))
      (fun _ ↦ bot_le) fun j ↦ measure_mono fun z hz ↦ ⟨.inr ⟨hB hz.1, hz.2⟩, hsub hz.1⟩
  have h2 : Tendsto (fun j ↦ area (ball z₀ δ ∩ W j)) atTop (𝓝 (area (ball z₀ δ))) := by
    have h3 : Tendsto (fun j ↦ area (ball z₀ δ) - area (ball z₀ δ \ W j)) atTop
        (𝓝 (area (ball z₀ δ) - 0)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds h1 (.inr ENNReal.zero_ne_top)
    rw [tsub_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds (fun j ↦ ?_)
      fun j ↦ measure_mono inter_subset_left
    exact tsub_le_iff_right.2 (measure_le_inter_add_sdiff area _ _)
  refine ⟨?_, h2⟩
  have e : ∀ s : Set ℂ, volume s = ENNReal.ofReal Real.pi * area s := fun s ↦ by
    rw [area, _root_.smul_apply, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul Real.pi_pos.le,
      mul_inv_cancel₀ Real.pi_pos.ne', ENNReal.ofReal_one, one_mul]
  simp_rw [e]
  exact ENNReal.Tendsto.const_mul h2 (.inr ENNReal.ofReal_ne_top)

theorem setAverage_area (f : ℂ → ℝ) (E : Set ℂ) : ⨍ z in E, f z ∂area = ⨍ z in E, f z := by
  have h1 : area.real E = Real.pi⁻¹ * volume.real E := by
    rw [area, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by positivity)]
  rw [setAverage_eq, setAverage_eq, setIntegral_area, h1, smul_eq_mul, smul_eq_mul, mul_inv,
    inv_inv]
  have := Real.pi_pos.ne'
  field_simp

/-- The average of `|w - z|²` over the disc of radius `r` about `x` is at least
`|x - z|² + r² / 2`. -/
theorem sq_add_le_average (z x : ℂ) {r : ℝ} (hr : 0 < r) :
    ‖x - z‖ ^ 2 + r ^ 2 / 2 ≤ ⨍ w in ball x r, ‖w - z‖ ^ 2 := by
  have hV : 0 < volume.real (ball x r) :=
    ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  have hs : ContDiff ℝ 2 fun w : ℂ ↦ ‖w - z‖ ^ 2 := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hlap : ∀ w, (Laplacian.laplacian (fun w : ℂ ↦ ‖w - z‖ ^ 2) : ℂ → ℝ) w = 4 := fun w ↦ by
    rw [TauCeti.laplacian_norm_sub_sq, Complex.finrank_real_complex]; norm_num
  have h1 := TauCeti.mul_le_setIntegral_ball_add_of_neg_le_laplacian (μ := volume) (x₀ := x)
    (R := r) (K := -4) hs.contDiffOn hs.continuous.continuousOn fun w _ ↦ by rw [hlap]; norm_num
  rw [Complex.finrank_real_complex] at h1
  rw [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hV]
  push_cast at h1
  linarith

/-- (1214): if `Δ₀ v ≥ -ρ` with `ρ ≤ M`, then `w ↦ v(w) + C |w - z|²` is subharmonic for
`C ≥ M / 4` and every `z`. -/
theorem isSubharmonic_add_sq {M C : ℝ} (hv : LipschitzWith K v) (hw : WeakLapGE v ρ)
    (hρ : LocallyIntegrable ρ volume) (hM : ∀ᵐ z, ρ z ≤ M) (hC0 : 0 ≤ C) (hC : M / 4 ≤ C)
    (z : ℂ) : IsSubharmonic fun w ↦ v w + C * ‖w - z‖ ^ 2 := by
  have hc : Continuous fun w ↦ v w + C * ‖w - z‖ ^ 2 := by
    have := hv.continuous
    fun_prop
  refine ⟨hc.upperSemicontinuous, fun K' hK' ↦ hK'.exists_bound_of_continuousOn hc.continuousOn,
    fun x r hr ↦ ?_⟩
  have hV : 0 < volume.real (ball x r) :=
    ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  have hi : ∀ {g : ℂ → ℝ}, Continuous g → IntegrableOn g (ball x r) := fun hg ↦
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall
  have hq : Continuous fun w : ℂ ↦ ‖w - z‖ ^ 2 := by fun_prop
  have h1 := submean_le hv hw hρ hM hr x
  have h2 := mul_le_mul_of_nonneg_left (sq_add_le_average z x hr) hC0
  have h3 : M * r ^ 2 / 8 ≤ C * (r ^ 2 / 2) := by
    have := mul_le_mul_of_nonneg_right hC (sq_nonneg r)
    linarith
  have h4 : ⨍ w in ball x r, (v w + C * ‖w - z‖ ^ 2) =
      (⨍ w in ball x r, v w) + C * ⨍ w in ball x r, ‖w - z‖ ^ 2 := by
    rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_add (hi hv.continuous)
      ((hi hq).const_mul C), integral_const_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [setAverage_area, h4]
  linarith

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- (1187-1190) and (1214) for `v_N`, in both settings and for all large `N`, all centers `a`,
angles `θ` and polynomials: the constant `C` does not depend on `N`, `a`, `θ`, `P` or the disc. -/
theorem exists_vN_steps (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (hp : p ∈ frontier D)
    {c : ℝ} (hc : 0 < c) :
    ∃ (E : Set ℂ) (C₀ C : ℝ), Eᶜ ∈ 𝓝 p ∧ 1 ≤ C₀ ∧ 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∀ (a : ℂ) (θ : ℝ) (P : Polynomial ℂ), P.degree < N →
        ∫⁻ Z in D, ‖P.eval Z‖ₑ ^ 2 * expWeight Q N Z ∂area ≤ 1 →
        let v := vN Q σ E C₀ N a (scale c N) θ P
        (∀ (x : ℂ) (r : ℝ),
          ENNReal.ofReal (⨍ y in ball x r, |v y - ⨍ z in ball x r, v z|) ≤
            8 * eLpNorm (fderiv ℝ v) 2 (volume.restrict (ball x r)) ∧
          8 * eLpNorm (fderiv ℝ v) 2 (volume.restrict (ball x r)) ≤ ENNReal.ofReal C) ∧
        ∀ C' ≥ C, ∀ z, IsSubharmonic fun w ↦ v w + C' * ‖w - z‖ ^ 2 := by
  obtain ⟨E, U, M, C₀, C, H, hEp, hC₀, hC, hest⟩ := exists_estimate hset hp hc
  refine ⟨E, C₀, 8 * √(Real.pi * C) + C, hEp, hC₀, by positivity, ?_⟩
  filter_upwards [hest, eventually_gt_atTop 0] with N hD hN a θ P hP hP1
  intro v
  have h1 := hD a θ P hP hP1
  obtain ⟨L, hL⟩ := h1.lipschitz.exists_lipschitzWith_of_hasCompactSupport h1.compact
  have henergy := lintegral_energy_le h1 hP1
  have hsq : 0 ≤ √(Real.pi * C) := Real.sqrt_nonneg _
  refine ⟨fun x r ↦ ⟨oscillation_le_local hL x r, ?_⟩, fun C' hC' z ↦ ?_⟩
  · have h2 : eLpNorm (fderiv ℝ v) 2 (volume.restrict (ball x r)) ≤
        ENNReal.ofReal √(Real.pi * C) := by
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (measurable_fderiv ℝ v).aestronglyMeasurable]
      calc _ ≤ (ENNReal.ofReal (Real.pi * C)) ^ (1 / 2 : ℝ) := by
            simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
            gcongr
        _ = _ := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.sqrt_eq_rpow]
    calc _ ≤ ENNReal.ofReal 8 * ENNReal.ofReal √(Real.pi * C) := by
          rw [ENNReal.ofReal_ofNat]; exact mul_le_mul' le_rfl h2
      _ = ENNReal.ofReal (8 * √(Real.pi * C)) := (ENNReal.ofReal_mul (by norm_num)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  · refine isSubharmonic_add_sq (M := C) (ρ := rhoN Q D E c N a θ) hL (fun φ hφ hφc h0 ↦ ?_)
      (locallyIntegrable_rhoN H hc hN) ?_ (by linarith) (by linarith) z
    · have h2 := h1.laplacian φ hφ hφc (subset_univ _) h0
      rw [Limit.integral_area, Limit.integral_area] at h2
      exact le_of_mul_le_mul_left h2 (by positivity)
    · filter_upwards [Potential.ae_area_iff.1 h1.le] with w hw'
      exact hw'.trans (indicator_le_self' (fun _ _ ↦ hC.le) w)

end AKMW.Limit

end
