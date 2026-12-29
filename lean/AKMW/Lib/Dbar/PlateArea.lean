module

public import AKMW.Lib.Dbar.Plate
public import AKMW.Lib.Limit.Seq

/-!
# The sets `E_{N,R}` (1473-1486)

`E_{N,R} = D_N ∩ (J + i[-R/2, R/2])`. For fixed large `R`, its Lebesgue measure tends to `ℓ R`, and
eventually `π |E_{N,R}| ≥ ℓ R / 2` and `Δ₀Ψ_N ≥ 2 · 1_{E_{N,R}}` in distributions on `ℂ`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ContDiff symmDiff

public section

namespace AKMW.Dbar

open AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D U : Set ℂ} {p : ℂ} {c θ' R α β : ℝ} {n : ℕ → ℕ}
  {a : ℕ → ℂ} {θ : ℕ → ℝ} {S : Set ℝ} {N : ℕ} {a' : ℂ}

/-- The rectangle `J + i[-R/2, R/2]`, `J = [α, β]`. -/
@[expose] def rect (α β R : ℝ) : Set ℂ := {z | z.re ∈ Icc α β ∧ z.im ∈ Icc (-(R / 2)) (R / 2)}

/-- `E_{N,R}` (1475-1477), for the rescaled set `D_N`. -/
@[expose] def plate (DN : Set ℂ) (α β R : ℝ) : Set ℂ := DN ∩ rect α β R

theorem measurableSet_rect : MeasurableSet (rect α β R) :=
  (measurable_re measurableSet_Icc).inter (measurable_im measurableSet_Icc)

theorem volume_rect (hαβ : α ≤ β) (R : ℝ) :
    volume (rect α β R) = ENNReal.ofReal ((β - α) * R) := by
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
    (s := Icc α β ×ˢ Icc (-(R / 2)) (R / 2))
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
  have h2 : Complex.measurableEquivRealProd ⁻¹' (Icc α β ×ˢ Icc (-(R / 2)) (R / 2)) =
      rect α β R := by
    ext z
    simp only [mem_preimage, mem_prod, Complex.measurableEquivRealProd_apply, rect, mem_setOf_eq]
  rw [h2, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)] at h
  rw [h]; congr 1; ring

/-- `J + i[-R/2, R/2] ⊂ B_R` for `R` large (1478). -/
theorem rect_subset_ball (hR : 2 * (|α| + |β|) < R) : rect α β R ⊆ ball 0 R := fun z hz ↦ by
  have h1 : |z.re| ≤ |α| + |β| := abs_le.2
    ⟨by linarith [hz.1.1, neg_abs_le α, abs_nonneg β], by
      linarith [hz.1.2, le_abs_self β, abs_nonneg α]⟩
  have h2 : |z.im| ≤ R / 2 := abs_le.2 hz.2
  rw [mem_ball_zero_iff]
  linarith [Complex.norm_le_abs_re_add_abs_im z]

theorem volume_eq_pi_mul_area (E : Set ℂ) : volume E = ENNReal.ofReal Real.pi * area E := by
  rw [area, Measure.smul_apply, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul Real.pi_pos.le,
    mul_inv_cancel₀ Real.pi_ne_zero, ENNReal.ofReal_one, one_mul]

/-- `π |E_{N,R}| → ℓ R` (1478-1480). -/
theorem tendsto_volume_plate {DN : ℕ → Set ℂ} (h : ConvergesInArea DN (strip S)) (hαβ : α ≤ β)
    (hJ : Icc α β ⊆ S) (hR : 2 * (|α| + |β|) < R) :
    Tendsto (fun j ↦ volume (plate (DN j) α β R)) atTop (𝓝 (ENNReal.ofReal ((β - α) * R))) := by
  have h1 : Tendsto (fun j ↦ volume ((DN j ∆ strip S) ∩ ball 0 R)) atTop (𝓝 0) := by
    simp only [volume_eq_pi_mul_area]
    simpa using ENNReal.Tendsto.const_mul (h R) (.inr (ENNReal.ofReal_ne_top (r := Real.pi)))
  rw [← volume_rect hαβ R]
  have h2 : Tendsto (fun j ↦ volume (rect α β R) - volume ((DN j ∆ strip S) ∩ ball 0 R)) atTop
      (𝓝 (volume (rect α β R))) := by
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := volume (rect α β R))) h1
      (.inr ENNReal.zero_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds (fun j ↦ ?_)
    fun j ↦ measure_mono inter_subset_right
  refine tsub_le_iff_right.2 ((measure_mono fun z hz ↦ ?_).trans (measure_union_le _ _))
  by_cases hD : z ∈ DN j
  · exact .inl ⟨hD, hz⟩
  · exact .inr ⟨.inr ⟨hJ hz.1, hD⟩, rect_subset_ball hR hz⟩

/-- `Δ₀Ψ_N ≥ 2 · 1_E` in distributions on `ℂ` (1480-1486), if `E ⊆ D_N ∩ B_R`, the chart maps `B_R`
into `U`, and `ΔQ ∘ ζ_N ≥ c / 2` on `E`. -/
theorem laplacianGE_PsiN_of_subset (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (H : Near Q σ D c U) (hN : 0 < N)
    (hU : ∀ z ∈ ball (0 : ℂ) R, chart a' (scale c N) θ' z ∈ U) {E : Set ℂ}
    (hE : MeasurableSet E) (hED : E ⊆ rescaledSet D a' (scale c N) θ') (hEB : E ⊆ ball 0 R)
    (hlow : ∀ z ∈ E, c / 2 ≤ fieldLap Q (chart a' (scale c N) θ' z)) :
    LaplacianGE (PsiN Q σ N a' (scale c N) θ') (E.indicator fun _ ↦ 2) univ := by
  intro φ hφ hc _ h0
  have hs := scale_pos H.c_pos hN
  have hc0 := H.c_pos
  have := H.prob
  rw [integral_PsiN_laplacian_resc hset hs hφ hc]
  have hd := resc_density (θ := θ') (a := a') H hN hU
  have hfin : IsFiniteMeasure (resc σ N a' (scale c N) θ') := by
    unfold resc
    have : IsFiniteMeasure (σ.map (chartInv a' (scale c N) θ')) := inferInstance
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  have iφ : Integrable φ (resc σ N a' (scale c N) θ') := by
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ.continuous
    exact Integrable.of_bound hφ.continuous.aestronglyMeasurable C (.of_forall hC)
  have h1 : ∫ z in E, φ z ∂resc σ N a' (scale c N) θ' ≤ ∫ z, φ z ∂resc σ N a' (scale c N) θ' :=
    setIntegral_le_integral iφ (.of_forall h0)
  have h2 : (area.restrict E) ≤ (resc σ N a' (scale c N) θ').restrict E := by
    have e : (resc σ N a' (scale c N) θ').restrict E =
        (area.restrict E).withDensity fun w ↦ ENNReal.ofReal (lapPsiN Q D c N a' θ' w / 2) := by
      have h3 := congrArg (fun μ : Measure ℂ ↦ μ.restrict E) hd.eq
      simp only [restrict_withDensity hE, Measure.restrict_restrict hE,
        inter_eq_left.2 hEB] at h3
      exact h3
    rw [e]
    nth_rw 1 [← withDensity_one (μ := area.restrict E)]
    refine withDensity_mono ((ae_restrict_iff' hE).2 (.of_forall fun z hz ↦ ?_))
    rw [Pi.one_apply, ENNReal.one_le_ofReal, lapPsiN, indicator_of_mem (hED hz)]
    have h4 := hlow z hz
    calc (1 : ℝ) = 4 / c * (c / 2) / 2 := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have h3 : ∫ z in E, φ z ∂area ≤ ∫ z in E, φ z ∂resc σ N a' (scale c N) θ' :=
    integral_mono_measure h2 (.of_forall h0) iφ.integrableOn
  have h4 : ∫ z, E.indicator (fun _ ↦ (2 : ℝ)) z * φ z ∂area = 2 * ∫ z in E, φ z ∂area := by
    rw [← integral_indicator hE, ← integral_const_mul (2 : ℝ) (E.indicator φ)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ E <;> simp [hz]
  rw [h4]
  linarith

/-- (1478-1486): for fixed large `R` and all large `j`, the set `E_{N,R}` has the properties used
for the kernel, and `Δ₀Ψ_N ≥ 2 · 1_E`. -/
theorem eventually_plate (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (H : SeqData Q σ D p c U n a θ S) (hαβ : α < β) (hJ : Icc α β ⊆ S)
    (hR : 2 * (|α| + |β|) < R) :
    ∀ᶠ j in atTop, IsPlate R α β (plate (rescaledSet D (a j) (scale c (n j)) (θ j)) α β R) ∧
      LaplacianGE (PsiN Q σ (n j) (a j) (scale c (n j)) (θ j))
        ((plate (rescaledSet D (a j) (scale c (n j)) (θ j)) α β R).indicator fun _ ↦ 2) univ := by
  have hc := H.near.c_pos
  have hR0 : 0 < R := lt_of_le_of_lt (by positivity) hR
  have hl := sub_pos.2 hαβ
  have h1 : ∀ᶠ j in atTop, ENNReal.ofReal ((β - α) * R / 2) <
      volume (plate (rescaledSet D (a j) (scale c (n j)) (θ j)) α β R) :=
    (tendsto_volume_plate H.area hαβ.le hJ hR).eventually_const_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (half_lt_self (by positivity)))
  have hL : ContinuousAt (fieldLap Q) p :=
    (continuousOn_fieldLap H.near.c2).continuousAt (H.near.c2.1.mem_nhds H.mem)
  have hV : {Z | c / 2 < fieldLap Q Z} ∈ 𝓝 p :=
    hL.eventually_const_lt (by rw [H.hc]; linarith)
  filter_upwards [h1, H.eventually_mem R, eventually_chart_mem hc H.n_tendsto H.a_tendsto θ hV R]
    with j h1 h2 h3
  have hEm : MeasurableSet (plate (rescaledSet D (a j) (scale c (n j)) (θ j)) α β R) :=
    ((continuous_chart _ _ _).measurable H.near.measD).inter measurableSet_rect
  have hEB : plate (rescaledSet D (a j) (scale c (n j)) (θ j)) α β R ⊆ ball 0 R :=
    inter_subset_right.trans (rect_subset_ball hR)
  refine ⟨⟨hR0, hαβ, hEm, fun z hz ↦ hz.2.1, h1.le,
    ((measure_mono hEB).trans_lt measure_ball_lt_top).ne⟩, ?_⟩
  exact laplacianGE_PsiN_of_subset hset H.near h2.1
    (fun z hz ↦ h2.2 z (mem_ball_zero_iff.1 hz).le) hEm inter_subset_left hEB
    fun z hz ↦ (h3 z (mem_ball_zero_iff.1 (hEB hz)).le).le

end AKMW.Dbar

end
