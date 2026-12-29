module

public import AKMW.Lib.Assembly.Main

/-!
# Change of the scale by a factor `κ_N → 1` (paper 720-742)

If `κ_N → 1`, replacing the scale `s_N` by `s_N / κ_N` does not change the local limit. The kernels
and the weights are composed with the dilation by `κ_N⁻¹`, their limits are preserved, and the
process step applies again.
-/

open MeasureTheory Filter Topology Set Metric Polynomial
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Assembly

open AKMW.Processes AKMW.Limit

variable {Q : ℂ → EReal} {N : ℕ} {a : ℂ} {s κ θ : ℝ} {w : ℂ → ℝ≥0∞}

theorem chart_div (a : ℂ) (s κ θ : ℝ) (z : ℂ) :
    chart a (s / κ) θ z = chart a s θ ((κ⁻¹ : ℝ) * z) := by
  simp only [chart]; push_cast; ring

theorem HN_div (Q : ℂ → EReal) (N : ℕ) (a : ℂ) (s κ θ : ℝ) (z : ℂ) :
    HN Q N a (s / κ) θ z = HN Q N a s θ ((κ⁻¹ : ℝ) * z) := by
  simp only [HN]; push_cast; ring

theorem MN_div (Q : ℂ → EReal) (w : ℂ → ℝ≥0∞) (N : ℕ) (a : ℂ) (s κ θ : ℝ) (z : ℂ) :
    MN Q w N a (s / κ) θ z = MN Q w N a s θ ((κ⁻¹ : ℝ) * z) := by
  simp only [MN, HN_div, chart_div]

theorem pull_div (Q : ℂ → EReal) (N : ℕ) (a : ℂ) (s κ θ : ℝ) (P : ℂ[X]) (z : ℂ) :
    pull Q N a (s / κ) θ P z = (κ⁻¹ : ℝ) * pull Q N a s θ P ((κ⁻¹ : ℝ) * z) := by
  simp only [pull, HN_div, chart_div]; push_cast; ring

theorem LN_div (Q : ℂ → EReal) (N : ℕ) (a : ℂ) (s κ θ : ℝ) (P : Fin N → ℂ[X]) (z v : ℂ) :
    LN Q N a (s / κ) θ P z v = ((κ⁻¹ ^ 2 : ℝ) : ℂ) *
      LN Q N a s θ P ((κ⁻¹ : ℝ) * z) ((κ⁻¹ : ℝ) * v) := by
  simp only [LN, pull_div, Finset.mul_sum, map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast; ring

theorem dilation_eq_chart (κ : ℝ) (z : ℂ) : ((κ⁻¹ : ℝ) : ℂ) * z = chart 0 κ⁻¹ 0 z := by
  simp [chart]

theorem lintegral_dilation (hκ : κ ≠ 0) (F : ℂ → ℝ≥0∞) :
    ∫⁻ z, F ((κ⁻¹ : ℝ) * z) ∂area = ENNReal.ofReal (κ ^ 2) * ∫⁻ z, F z ∂area := by
  simp_rw [dilation_eq_chart]
  rw [← lintegral_chart 0 (inv_ne_zero hκ) 0 F, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  rw [show κ ^ 2 * κ⁻¹ ^ 2 = 1 by field_simp, ENNReal.ofReal_one, one_mul]

theorem ae_dilation (hκ : κ ≠ 0) {p : ℂ → Prop} (h : ∀ᵐ z ∂area, p z) :
    ∀ᵐ z ∂area, p ((κ⁻¹ : ℝ) * z) := by
  have h1 : QuasiMeasurePreserving (chart 0 κ⁻¹ 0) area area :=
    ⟨(continuous_chart _ _ _).measurable.aemeasurable, by
      rw [map_chart_area 0 (inv_ne_zero hκ)]
      exact Measure.smul_absolutelyContinuous⟩
  filter_upwards [h1.ae h] with z hz
  rwa [dilation_eq_chart]

/-- Continuity of dilations in `L¹_loc` (726-729), here for a locally bounded function that is
continuous off a closed null set, and by dominated convergence instead of the printed approximation
by continuous functions. -/
theorem tendsto_lintegral_dilation {M : ℂ → ℝ} (hM : Measurable M) {U : Set ℂ} (hU : IsOpen U)
    (hU0 : area Uᶜ = 0) (hMU : ContinuousOn M U)
    (hMb : ∀ r : ℝ, ∃ B : ℝ, ∀ z, ‖z‖ ≤ r → |M z| ≤ B) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop (𝓝 1)) {C : Set ℂ} (hC : IsCompact C) :
    Tendsto (fun j ↦ ∫⁻ z in C, ‖M (((κ j)⁻¹ : ℝ) * z) - M z‖ₑ ∂area) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := hC.isBounded.exists_norm_le
  obtain ⟨B, hB⟩ := hMb (2 * |r|)
  have hκ' : Tendsto (fun j ↦ (κ j)⁻¹) atTop (𝓝 1) := by simpa using hκ.inv₀ one_ne_zero
  rw [← lintegral_zero (μ := area.restrict C) (α := ℂ)]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ ENNReal.ofReal (2 * B))
    (.of_forall fun j ↦ ?_) ?_ ?_ ?_
  · exact ((hM.comp (measurable_const_mul _)).sub hM).eNorm
  · filter_upwards [hκ'.eventually (Iio_mem_nhds one_lt_two), hκ'.eventually (Ioi_mem_nhds one_pos)]
      with j h1 h2
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    have h3 : ‖z‖ ≤ |r| := (hr z hz).trans (le_abs_self r)
    have h4 : ‖(((κ j)⁻¹ : ℝ) : ℂ) * z‖ ≤ 2 * |r| := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt h2)]
      have : (κ j)⁻¹ ≤ 2 := le_of_lt h1
      gcongr
    have h5 := hB _ h4
    have h6 := hB z (by linarith [abs_nonneg r])
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans ?_)
    linarith
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      rw [Measure.restrict_apply_univ]; exact hC.measure_lt_top.ne)
  · refine ae_restrict_of_ae ?_
    have h1 : ∀ᵐ z ∂area, z ∈ U := by rw [ae_iff]; exact hU0
    filter_upwards [h1] with z hz
    have h2 : Tendsto (fun j ↦ (((κ j)⁻¹ : ℝ) : ℂ) * z) atTop (𝓝 z) := by
      have := ((Complex.continuous_ofReal.tendsto _).comp hκ').mul_const z
      simpa using this
    have h3 := ((hMU.continuousAt (hU.mem_nhds hz)).tendsto.comp h2).sub_const (M z)
    rw [sub_self] at h3
    simpa using h3.eNorm

/-- (720-742): the inputs of the process step are stable under a change of the scales by factors
`κ_j → 1`, so the local limit holds for the scales `s_j / κ_j`. -/
theorem localLimit_dilate {n : ℕ → ℕ} {w : ℕ → ℂ → ℝ≥0∞} {a : ℕ → ℂ} {s κ θ : ℕ → ℝ}
    {P : ∀ j, Fin (n j) → ℂ[X]} {M : ℂ → ℝ} {Λ : ℂ → ℂ → ℂ} {U : Set ℂ}
    (hw : ∀ᶠ j in atTop, Measurable (w j)) (hfin : ∀ᶠ j in atTop, ∀ z, w j z ≠ ⊤)
    (hs : ∀ᶠ j in atTop, 0 < s j) (hP : ∀ᶠ j in atTop, IsOrthonormalPoly (w j) (n j) (P j))
    (hL : TendstoLocallyUniformly
      (fun j (x : ℂ × ℂ) ↦ LN Q (n j) (a j) (s j) (θ j) (P j) x.1 x.2) (fun x ↦ Λ x.1 x.2) atTop)
    (hΛ : Continuous fun x : ℂ × ℂ ↦ Λ x.1 x.2)
    (hM : Measurable M) (hM0 : ∀ z, 0 ≤ M z)
    (hMN : ∀ C : Set ℂ, IsCompact C → Tendsto (fun j ↦ ∫⁻ z in C,
      ‖(MN Q (w j) (n j) (a j) (s j) (θ j) z).toReal - M z‖ₑ ∂area) atTop (𝓝 0))
    (hB : ∀ C : Set ℂ, IsCompact C → ∃ B : ℝ, ∀ᶠ j in atTop, ∀ᵐ z ∂area.restrict C,
      MN Q (w j) (n j) (a j) (s j) (θ j) z ≤ ENNReal.ofReal B)
    (hMNU : TendstoLocallyUniformlyOn
      (fun j z ↦ (MN Q (w j) (n j) (a j) (s j) (θ j) z).toReal) M atTop U)
    (hMU : ContinuousOn M U) (hU : IsOpen U) (hU0 : area Uᶜ = 0)
    (hMb : ∀ r : ℝ, ∃ B : ℝ, ∀ z, ‖z‖ ≤ r → |M z| ≤ B) (hκ : Tendsto κ atTop (𝓝 1)) :
    LocalLimit n w a (fun j ↦ s j / κ j) θ (weightedKernel M Λ) U := by
  have hκ' : Tendsto (fun j ↦ (κ j)⁻¹) atTop (𝓝 1) := by simpa using hκ.inv₀ one_ne_zero
  have hκ1 : ∀ᶠ j in atTop, 0 < κ j := hκ.eventually (Ioi_mem_nhds one_pos)
  have hκ2 : ∀ᶠ j in atTop, κ j < 2 := hκ.eventually (Iio_mem_nhds one_lt_two)
  have hκ3 : ∀ᶠ j in atTop, (κ j)⁻¹ < 2 := hκ'.eventually (Iio_mem_nhds one_lt_two)
  have hκc : Tendsto (fun j ↦ (((κ j)⁻¹ : ℝ) : ℂ)) atTop (𝓝 1) := by
    simpa only [Complex.ofReal_one, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto _).comp hκ'
  -- the discs that contain the dilated compact sets
  have hsub {C : Set ℂ} {r : ℝ} (hr : ∀ z ∈ C, ‖z‖ ≤ r) {j : ℕ} (h1 : 0 < κ j) (h2 : (κ j)⁻¹ < 2)
      {z : ℂ} (hz : z ∈ C) : (((κ j)⁻¹ : ℝ) : ℂ) * z ∈ closedBall (0 : ℂ) (2 * |r|) := by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_pos.2 h1).le]
    have := (hr z hz).trans (le_abs_self r)
    gcongr
  refine localLimit_of_kernels (Q := Q) hw hfin ?_ hP ?_ hM hM0 (fun C hC ↦ ?_) (fun C hC ↦ ?_) ?_ hMU
  · filter_upwards [hs, hκ1] with j h1 h2 using div_pos h1 h2
  · -- the kernels
    rw [← tendstoLocallyUniformlyOn_univ] at hL ⊢
    refine (tendstoLocallyUniformlyOn_iff_tendsto hΛ.continuousOn).2 fun x _ ↦ ?_
    have h1 := (tendstoLocallyUniformlyOn_iff_tendsto hΛ.continuousOn).1 hL x (mem_univ x)
    rw [nhdsWithin_univ] at h1 ⊢
    have h2 : Tendsto (fun y : ℕ × (ℂ × ℂ) ↦ (((κ y.1)⁻¹ : ℝ) : ℂ)) (atTop ×ˢ 𝓝 x) (𝓝 1) :=
      hκc.comp tendsto_fst
    have h3 : Tendsto (fun y : ℕ × (ℂ × ℂ) ↦
        ((((κ y.1)⁻¹ : ℝ) : ℂ) * y.2.1, (((κ y.1)⁻¹ : ℝ) : ℂ) * y.2.2)) (atTop ×ˢ 𝓝 x) (𝓝 x) := by
      have h4 := (h2.mul ((continuous_fst.tendsto x).comp tendsto_snd)).prodMk_nhds
        (h2.mul ((continuous_snd.tendsto x).comp tendsto_snd))
      simpa using h4
    have h5 := (h2.pow 2).mul (h1.comp (tendsto_fst.prodMk h3))
    rw [one_pow, one_mul] at h5
    refine h5.congr fun y ↦ ?_
    simp only [Function.comp_apply]
    rw [LN_div]
    push_cast; ring
  · -- the weights in `L¹`
    obtain ⟨r, hr⟩ := hC.isBounded.exists_norm_le
    have hK := isCompact_closedBall (0 : ℂ) (2 * |r|)
    have h1 : Tendsto (fun j ↦ ENNReal.ofReal 4 * ∫⁻ z in closedBall (0 : ℂ) (2 * |r|),
        ‖(MN Q (w j) (n j) (a j) (s j) (θ j) z).toReal - M z‖ₑ ∂area +
          ∫⁻ z in C, ‖M (((κ j)⁻¹ : ℝ) * z) - M z‖ₑ ∂area) atTop (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal 4) (hMN _ hK) (.inr ENNReal.ofReal_ne_top)).add
        (tendsto_lintegral_dilation hM hU hU0 hMU hMb hκ hC)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hκ1, hκ2, hκ3] with j h2 h3 h4
    set F : ℂ → ℝ≥0∞ := fun z ↦ ‖(MN Q (w j) (n j) (a j) (s j) (θ j) z).toReal - M z‖ₑ with hF
    calc ∫⁻ z in C, ‖(MN Q (w j) (n j) (a j) (s j / κ j) (θ j) z).toReal - M z‖ₑ ∂area
        ≤ ∫⁻ z in C, ((closedBall (0 : ℂ) (2 * |r|)).indicator F (((κ j)⁻¹ : ℝ) * z) +
            ‖M (((κ j)⁻¹ : ℝ) * z) - M z‖ₑ) ∂area := by
          refine setLIntegral_mono' hC.measurableSet fun z hz ↦ ?_
          rw [indicator_of_mem (hsub hr h2 h4 hz), hF, MN_div]
          refine le_trans (le_of_eq ?_) (eNorm_add_le _ _)
          rw [sub_add_sub_cancel]
      _ = ∫⁻ z in C, (closedBall (0 : ℂ) (2 * |r|)).indicator F (((κ j)⁻¹ : ℝ) * z) ∂area +
            ∫⁻ z in C, ‖M (((κ j)⁻¹ : ℝ) * z) - M z‖ₑ ∂area :=
          lintegral_add_right _ ((hM.comp (measurable_const_mul _)).sub hM).eNorm
      _ ≤ _ := by
          gcongr
          refine (setLIntegral_le_lintegral _ _).trans ?_
          rw [lintegral_dilation h2.ne', lintegral_indicator measurableSet_closedBall]
          gcongr
          nlinarith
  · -- the bounds
    obtain ⟨r, hr⟩ := hC.isBounded.exists_norm_le
    obtain ⟨B, h1⟩ := hB _ (isCompact_closedBall (0 : ℂ) (2 * |r|))
    refine ⟨B, ?_⟩
    filter_upwards [h1, hκ1, hκ3] with j h2 h3 h4
    rw [ae_restrict_iff' measurableSet_closedBall] at h2
    rw [ae_restrict_iff' hC.measurableSet]
    filter_upwards [ae_dilation h3.ne' h2] with z hz hzC
    rw [MN_div]
    exact hz (hsub hr h3 h4 hzC)
  · -- the weights on `U`
    refine (tendstoLocallyUniformlyOn_iff_tendsto hMU).2 fun x hx ↦ ?_
    have h1 := (tendstoLocallyUniformlyOn_iff_tendsto hMU).1 hMNU x hx
    rw [hU.nhdsWithin_eq hx] at h1 ⊢
    have h2 : Tendsto (fun y : ℕ × ℂ ↦ (((κ y.1)⁻¹ : ℝ) : ℂ)) (atTop ×ˢ 𝓝 x) (𝓝 1) :=
      hκc.comp tendsto_fst
    have h3 : Tendsto (fun y : ℕ × ℂ ↦ (((κ y.1)⁻¹ : ℝ) : ℂ) * y.2) (atTop ×ˢ 𝓝 x) (𝓝 x) := by
      simpa using h2.mul tendsto_snd
    refine (h1.comp (tendsto_fst.prodMk h3)).congr fun y ↦ ?_
    simp only [Function.comp_apply]
    rw [MN_div]

end AKMW.Assembly

end
