module

public import AKMW.Lib.Processes.GibbsMarginal
public import AKMW.Lib.Processes.WeightedKernel
public import AKMW.Defs.ConvergesL1Loc
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Dilations of functions on `ℂ^k` (paper 722-729)

`dilFun κ f = κ^{-2k} f(· / κ)`. For `κ_N → 1`, dilations preserve locally uniform convergence to a
continuous limit on an open set, they act continuously on `L¹(ℂ^k)` (approximation by continuous
functions of compact support), and they preserve convergence in `L¹_loc`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

@[expose] public noncomputable section

namespace AKMW.Processes

variable {k : ℕ}

/-- `κ^{-2k} f(z / κ)`. -/
def dilFun (κ : ℝ) (f : (Fin k → ℂ) → ℝ) (z : Fin k → ℂ) : ℝ :=
  (κ ^ (2 * k))⁻¹ * f fun i ↦ ((κ⁻¹ : ℝ) : ℂ) * z i

variable {κ : ℝ}

/-- Change of variables for a dilation of `ℂ^k`. -/
theorem lintegral_dilation_pi (hκ : κ ≠ 0) (F : (Fin k → ℂ) → ℝ≥0∞) :
    ∫⁻ z, F (fun i ↦ ((κ⁻¹ : ℝ) : ℂ) * z i) ∂(Measure.pi fun _ : Fin k ↦ area) =
      ENNReal.ofReal (κ ^ (2 * k)) * ∫⁻ z, F z ∂Measure.pi fun _ : Fin k ↦ area := by
  have h1 := lintegral_pi_chart 0 (inv_ne_zero hκ) 0 k F
  have h2 (z : ℂ) : chart 0 κ⁻¹ 0 z = ((κ⁻¹ : ℝ) : ℂ) * z := by simp [chart]
  simp only [h2] at h1
  have hp : 0 < κ ^ (2 * k) := (even_two_mul k).pow_pos hκ
  rw [← h1, ← mul_assoc, ← ENNReal.ofReal_mul hp.le, inv_pow, mul_inv_cancel₀ hp.ne',
    ENNReal.ofReal_one, one_mul]

theorem measurable_dilation (κ : ℝ) :
    Measurable fun (z : Fin k → ℂ) (i : Fin k) ↦ ((κ⁻¹ : ℝ) : ℂ) * z i :=
  Measurable.of_eval fun i ↦ (measurable_pi_apply i).const_mul _

theorem quasiMeasurePreserving_dilation (hκ : κ ≠ 0) :
    QuasiMeasurePreserving (fun (z : Fin k → ℂ) (i : Fin k) ↦ ((κ⁻¹ : ℝ) : ℂ) * z i)
      (Measure.pi fun _ ↦ area) (Measure.pi fun _ ↦ area) := by
  refine ⟨(measurable_dilation κ).aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  have h1 := lintegral_dilation_pi hκ (s.indicator fun _ : Fin k → ℂ ↦ (1 : ℝ≥0∞))
  rw [lintegral_indicator_const hs, h0, mul_zero, mul_zero] at h1
  rw [Measure.map_apply (measurable_dilation κ) hs, ← one_mul (Measure.pi _ _),
    ← lintegral_indicator_const (measurable_dilation κ hs), ← h1]
  rfl

/-- Dilations are isometries of `L¹`. -/
theorem lintegral_dilFun_sub (hκ : κ ≠ 0) (f g : (Fin k → ℂ) → ℝ) :
    ∫⁻ z, ‖dilFun κ f z - dilFun κ g z‖ₑ ∂(Measure.pi fun _ : Fin k ↦ area) =
      ∫⁻ z, ‖f z - g z‖ₑ ∂Measure.pi fun _ : Fin k ↦ area := by
  have hp : 0 < κ ^ (2 * k) := (even_two_mul k).pow_pos hκ
  have h1 (z : Fin k → ℂ) : ‖dilFun κ f z - dilFun κ g z‖ₑ = ENNReal.ofReal (κ ^ (2 * k))⁻¹ *
      (fun y ↦ ‖f y - g y‖ₑ) fun i ↦ ((κ⁻¹ : ℝ) : ℂ) * z i := by
    rw [dilFun, dilFun, ← mul_sub, eNorm_mul, Real.eNorm_eq_ofReal (inv_nonneg.2 hp.le)]
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_dilation_pi hκ fun y ↦ ‖f y - g y‖ₑ, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hp.le), inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one, one_mul]

theorem lintegral_dilFun (hκ : κ ≠ 0) (f : (Fin k → ℂ) → ℝ) :
    ∫⁻ z, ‖dilFun κ f z‖ₑ ∂(Measure.pi fun _ : Fin k ↦ area) =
      ∫⁻ z, ‖f z‖ₑ ∂Measure.pi fun _ : Fin k ↦ area := by
  have h1 := lintegral_dilFun_sub hκ f 0
  have h2 : dilFun κ (0 : (Fin k → ℂ) → ℝ) = 0 := by funext z; simp [dilFun]
  simpa only [h2, Pi.zero_apply, sub_zero] using h1

theorem aestronglyMeasurable_dilFun (hκ : κ ≠ 0) {f : (Fin k → ℂ) → ℝ}
    (hf : AEStronglyMeasurable f (Measure.pi fun _ ↦ area)) :
    AEStronglyMeasurable (dilFun κ f) (Measure.pi fun _ ↦ area) :=
  (hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_dilation hκ)).const_mul _

theorem integrable_dilFun (hκ : κ ≠ 0) {f : (Fin k → ℂ) → ℝ}
    (hf : Integrable f (Measure.pi fun _ ↦ area)) :
    Integrable (dilFun κ f) (Measure.pi fun _ ↦ area) := by
  refine ⟨aestronglyMeasurable_dilFun hκ hf.1, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_dilFun hκ]
  exact hf.2

theorem norm_dilation_le {c : ℝ} (hκ0 : 0 < κ) (hκ : κ⁻¹ < 2) (z : Fin k → ℂ) (hz : ‖z‖ ≤ c) :
    ‖fun i ↦ ((κ⁻¹ : ℝ) : ℂ) * z i‖ ≤ 2 * c := by
  have hc : 0 ≤ c := (norm_nonneg z).trans hz
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hκ0).le]
  have := (norm_le_pi_norm z i).trans hz
  gcongr

section Sequence

variable {κ : ℕ → ℝ}

theorem tendsto_inv_pow (hκ : Tendsto κ atTop (𝓝 1)) (k : ℕ) :
    Tendsto (fun j ↦ (κ j ^ (2 * k))⁻¹) atTop (𝓝 1) := by
  simpa using (hκ.pow (2 * k)).inv₀ (by simp)

theorem tendsto_ofReal_inv (hκ : Tendsto κ atTop (𝓝 1)) :
    Tendsto (fun j ↦ (((κ j)⁻¹ : ℝ) : ℂ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun j ↦ (κ j)⁻¹) atTop (𝓝 1) := by simpa using hκ.inv₀ one_ne_zero
  simpa only [Complex.ofReal_one, Function.comp_def] using
    (Complex.continuous_ofReal.tendsto _).comp h1

theorem eventually_scale (hκ : Tendsto κ atTop (𝓝 1)) :
    ∀ᶠ j in atTop, 0 < κ j ∧ κ j < 2 ∧ (κ j)⁻¹ < 2 := by
  have h1 : Tendsto (fun j ↦ (κ j)⁻¹) atTop (𝓝 1) := by simpa using hκ.inv₀ one_ne_zero
  filter_upwards [hκ.eventually (Ioi_mem_nhds one_pos), hκ.eventually (Iio_mem_nhds one_lt_two),
    h1.eventually (Iio_mem_nhds one_lt_two)] with j h2 h3 h4 using ⟨h2, h3, h4⟩

/-- Source 723-727: dilations by `κ_N → 1` preserve locally uniform convergence on an open set, by
continuity of the limit. -/
theorem tendstoLocallyUniformlyOn_dilFun (hκ : Tendsto κ atTop (𝓝 1))
    {ρ : ℕ → (Fin k → ℂ) → ℝ} {r : (Fin k → ℂ) → ℝ} {V : Set (Fin k → ℂ)} (hV : IsOpen V)
    (hr : ContinuousOn r V) (h : TendstoLocallyUniformlyOn ρ r atTop V) :
    TendstoLocallyUniformlyOn (fun j ↦ dilFun (κ j) (ρ j)) r atTop V := by
  rw [tendstoLocallyUniformlyOn_iff_tendsto hr] at h ⊢
  intro x hx
  have h1 := h x hx
  rw [hV.nhdsWithin_eq hx] at h1 ⊢
  have h2 : Tendsto (fun y : ℕ × (Fin k → ℂ) ↦ fun i ↦ (((κ y.1)⁻¹ : ℝ) : ℂ) * y.2 i)
      (atTop ×ˢ 𝓝 x) (𝓝 x) := by
    refine tendsto_pi_nhds.2 fun i ↦ ?_
    simpa using ((tendsto_ofReal_inv hκ).comp tendsto_fst).mul
      (((continuous_apply i).tendsto x).comp tendsto_snd)
  have h3 := ((tendsto_inv_pow hκ k).comp tendsto_fst).mul (h1.comp (tendsto_fst.prodMk h2))
  rw [one_mul] at h3
  exact h3

/-- Dilations of a continuous function of compact support converge in `L¹`. -/
theorem tendsto_lintegral_dilFun_of_continuous (hκ : Tendsto κ atTop (𝓝 1))
    {g : (Fin k → ℂ) → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (fun j ↦ ∫⁻ z, ‖dilFun (κ j) g z - g z‖ₑ ∂(Measure.pi fun _ : Fin k ↦ area)) atTop
      (𝓝 0) := by
  obtain ⟨c, hc⟩ := hgc.isCompact.isBounded.exists_norm_le
  obtain ⟨B, hB⟩ := hgc.exists_bound_of_continuous hg
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hK : IsCompact (closedBall (0 : Fin k → ℂ) (2 * |c|)) := isCompact_closedBall _ _
  rw [← lintegral_zero (μ := Measure.pi fun _ : Fin k ↦ area) (α := Fin k → ℂ)]
  refine tendsto_lintegral_filter_of_dominated_convergence
    ((closedBall (0 : Fin k → ℂ) (2 * |c|)).indicator fun _ ↦ ENNReal.ofReal (3 * B))
    (.of_forall fun j ↦ ?_) ?_ ?_ (ae_of_all _ fun z ↦ ?_)
  · exact (((hg.measurable.comp (measurable_dilation (κ j))).const_mul _).sub hg.measurable).eNorm
  · filter_upwards [eventually_scale hκ, (tendsto_inv_pow hκ k).eventually
      (Iio_mem_nhds one_lt_two)] with j ⟨h0, h2, h3⟩ h4
    refine ae_of_all _ fun z ↦ ?_
    by_cases hz : z ∈ closedBall (0 : Fin k → ℂ) (2 * |c|)
    · rw [indicator_of_mem hz, Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans ?_)
      have h5 : |dilFun (κ j) g z| ≤ 2 * B := by
        rw [dilFun, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (κ j ^ (2 * k))⁻¹)]
        have := hB fun i ↦ (((κ j)⁻¹ : ℝ) : ℂ) * z i
        rw [Real.norm_eq_abs] at this
        have h6 : (κ j ^ (2 * k))⁻¹ ≤ 2 := le_of_lt h4
        gcongr
      have h6 := hB z
      rw [Real.norm_eq_abs] at h6
      linarith
    · have hzero (y : Fin k → ℂ) (hy : |c| < ‖y‖) : g y = 0 := by
        by_contra h
        exact absurd ((hc y (subset_tsupport g h)).trans (le_abs_self c)) hy.not_ge
      rw [mem_closedBall_zero_iff, not_le] at hz
      have h5 : g z = 0 := hzero z (by linarith [abs_nonneg c])
      have h6 : g (fun i ↦ (((κ j)⁻¹ : ℝ) : ℂ) * z i) = 0 := by
        refine hzero _ ?_
        by_contra h7
        rw [not_lt] at h7
        have h8 : ‖z‖ ≤ κ j * |c| := by
          refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
          have h9 := (norm_le_pi_norm (fun i ↦ (((κ j)⁻¹ : ℝ) : ℂ) * z i) i).trans h7
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 h0).le] at h9
          rwa [inv_mul_le_iff₀ h0] at h9
        have h9 : κ j * |c| ≤ 2 * |c| := by gcongr
        linarith
      rw [dilFun, h5, h6, mul_zero, sub_zero, eNorm_zero]
      exact zero_le
  · rw [lintegral_indicator_const hK.measurableSet]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.measure_lt_top.ne
  · have h1 : Tendsto (fun j ↦ fun i ↦ (((κ j)⁻¹ : ℝ) : ℂ) * z i) atTop (𝓝 z) := by
      refine tendsto_pi_nhds.2 fun i ↦ ?_
      simpa using (tendsto_ofReal_inv hκ).mul_const (z i)
    have h2 := ((tendsto_inv_pow hκ k).mul ((hg.tendsto z).comp h1)).sub_const (g z)
    rw [one_mul, sub_self] at h2
    have h3 := h2.eNorm
    rw [eNorm_zero] at h3
    exact h3

/-- Source 728-729: dilations by `κ_N → 1` act continuously on `L¹(ℂ^k)`, by approximation by
continuous functions of compact support. -/
theorem tendsto_lintegral_dilFun (hκ : Tendsto κ atTop (𝓝 1)) {f : (Fin k → ℂ) → ℝ}
    (hf : Integrable f (Measure.pi fun _ ↦ area)) :
    Tendsto (fun j ↦ ∫⁻ z, ‖dilFun (κ j) f z - f z‖ₑ ∂(Measure.pi fun _ : Fin k ↦ area)) atTop
      (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε3 : ε / 3 ≠ 0 := (ENNReal.div_pos hε.ne' (by simp)).ne'
  obtain ⟨g, hgc, hfg, hg, hgi⟩ := hf.exists_hasCompactSupport_lintegral_sub_le hε3
  filter_upwards [eventually_scale hκ, (tendsto_lintegral_dilFun_of_continuous hκ hg
    hgc).eventually_le_const (pos_iff_ne_zero.2 hε3)] with j ⟨h0, _, _⟩ h1
  have hB : Measurable fun z ↦ ‖dilFun (κ j) g z - g z‖ₑ :=
    (((hg.measurable.comp (measurable_dilation (κ j))).const_mul _).sub hg.measurable).eNorm
  have hC : AEMeasurable (fun z ↦ ‖f z - g z‖ₑ) (Measure.pi fun _ : Fin k ↦ area) :=
    (hf.1.sub hgi.1).eNorm
  calc ∫⁻ z, ‖dilFun (κ j) f z - f z‖ₑ ∂(Measure.pi fun _ : Fin k ↦ area)
      ≤ ∫⁻ z, ((‖dilFun (κ j) f z - dilFun (κ j) g z‖ₑ + ‖dilFun (κ j) g z - g z‖ₑ) +
          ‖f z - g z‖ₑ) ∂(Measure.pi fun _ : Fin k ↦ area) := by
        refine lintegral_mono fun z ↦ ?_
        have h2 : dilFun (κ j) f z - f z = (dilFun (κ j) f z - dilFun (κ j) g z) +
          (dilFun (κ j) g z - g z) + (g z - f z) := by ring
        rw [h2, eNorm_sub_rev (f z)]
        exact (eNorm_add_le _ _).trans (by gcongr; exact eNorm_add_le _ _)
    _ = ∫⁻ z, ‖f z - g z‖ₑ ∂(Measure.pi fun _ : Fin k ↦ area) +
          ∫⁻ z, ‖dilFun (κ j) g z - g z‖ₑ ∂(Measure.pi fun _ : Fin k ↦ area) +
          ∫⁻ z, ‖f z - g z‖ₑ ∂(Measure.pi fun _ : Fin k ↦ area) := by
        rw [lintegral_add_right' _ hC, lintegral_add_right _ hB, lintegral_dilFun_sub h0.ne']
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by gcongr
    _ = ε := ENNReal.add_thirds ε

/-- Source 727-729: dilations by `κ_N → 1` preserve convergence in `L¹_loc(ℂ^k)`; for `N` large
the dilated compact set lies in the ball of twice the radius. No continuity or boundedness of the
limit is assumed. -/
theorem convergesL1Loc_dilFun (hκ : Tendsto κ atTop (𝓝 1)) {ρ : ℕ → (Fin k → ℂ) → ℝ}
    {r : (Fin k → ℂ) → ℝ} (h : ConvergesL1Loc ρ r) :
    ConvergesL1Loc (fun j ↦ dilFun (κ j) (ρ j)) r := by
  intro C hC
  obtain ⟨c, hc⟩ := hC.isBounded.exists_norm_le
  set K := closedBall (0 : Fin k → ℂ) (2 * |c|) with hKdef
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hK := hKc.measurableSet
  obtain ⟨h1, h2, h3⟩ := h K hKc
  have hCK : C ⊆ K := fun z hz ↦ by
    rw [hKdef, mem_closedBall_zero_iff]
    linarith [(hc z hz).trans (le_abs_self c), abs_nonneg c]
  have hmem {j : ℕ} (hj : 0 < κ j ∧ κ j < 2 ∧ (κ j)⁻¹ < 2) {z : Fin k → ℂ} (hz : z ∈ C) :
      (fun i ↦ (((κ j)⁻¹ : ℝ) : ℂ) * z i) ∈ K := by
    rw [hKdef, mem_closedBall_zero_iff]
    exact norm_dilation_le hj.1 hj.2.2 z ((hc z hz).trans (le_abs_self c))
  have hdil {j : ℕ} (hj : 0 < κ j ∧ κ j < 2 ∧ (κ j)⁻¹ < 2) (f : (Fin k → ℂ) → ℝ)
      {z : Fin k → ℂ} (hz : z ∈ C) : dilFun (κ j) (K.indicator f) z = dilFun (κ j) f z := by
    rw [dilFun, dilFun, indicator_of_mem (hmem hj hz)]
  have hrK : Integrable (K.indicator r) (Measure.pi fun _ ↦ area) :=
    (integrable_indicator_iff hK).2 h2
  refine ⟨?_, h2.mono_set hCK, ?_⟩
  · filter_upwards [h1, eventually_scale hκ] with j h4 h5
    refine ((integrable_dilFun h5.1.ne' ((integrable_indicator_iff hK).2 h4)).integrableOn
      (s := C)).congr_fun (fun z hz ↦ hdil h5 _ hz) hC.measurableSet
  · have h4 := h3.add (tendsto_lintegral_dilFun hκ hrK)
    rw [add_zero] at h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_scale hκ] with j h5
    have hm : AEMeasurable (fun z ↦ ‖dilFun (κ j) (K.indicator r) z - K.indicator r z‖ₑ)
        (Measure.pi fun _ : Fin k ↦ area) :=
      ((aestronglyMeasurable_dilFun h5.1.ne' hrK.1).sub hrK.1).eNorm
    calc ∫⁻ z in C, ‖dilFun (κ j) (ρ j) z - r z‖ₑ ∂(Measure.pi fun _ : Fin k ↦ area)
        ≤ ∫⁻ z in C, (‖dilFun (κ j) (K.indicator (ρ j)) z - dilFun (κ j) (K.indicator r) z‖ₑ +
            ‖dilFun (κ j) (K.indicator r) z - K.indicator r z‖ₑ)
              ∂(Measure.pi fun _ : Fin k ↦ area) := by
          refine setLIntegral_mono' hC.measurableSet fun z hz ↦ ?_
          rw [hdil h5 _ hz, hdil h5 _ hz, indicator_of_mem (hCK hz)]
          refine le_trans (le_of_eq ?_) (eNorm_add_le _ _)
          rw [sub_add_sub_cancel]
      _ ≤ ∫⁻ z, (‖dilFun (κ j) (K.indicator (ρ j)) z - dilFun (κ j) (K.indicator r) z‖ₑ +
            ‖dilFun (κ j) (K.indicator r) z - K.indicator r z‖ₑ)
              ∂(Measure.pi fun _ : Fin k ↦ area) := setLIntegral_le_lintegral _ _
      _ = _ := by
          rw [lintegral_add_right' _ hm, lintegral_dilFun_sub h5.1.ne', ← lintegral_indicator hK]
          congr 1
          refine lintegral_congr fun z ↦ ?_
          by_cases hz : z ∈ K <;> simp [hz]

end Sequence

end AKMW.Processes

end
