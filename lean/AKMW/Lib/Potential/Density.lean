module

public import AKMW.Lib.Potential.Contact
public import AKMW.Lib.Potential.Reduction
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# The density of the minimizer (paper 904-944)

For a minimizer `σ` with support `S` and an open set `U` where `Q` is `C²`:
`dσ = 1_S ΔQ dA` on `U`, `ΔQ ≥ 0` almost everywhere on `S ∩ U`, and `hatQ` is `C^{1,α}` on `U`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal ContDiff

public section

namespace AKMW.Potential

variable {Q : ℂ → EReal} {σ : Measure ℂ} {U S : Set ℂ}

/-- `ΔQ` is continuous where `Q` is `C²`. -/
theorem IsC2On.continuousOn_fieldLap (hC : IsC2On Q U) : ContinuousOn (fieldLap Q) U :=
  (hC.2.2.continuousOn_laplacian hC.1).div_const 4

/-- The density `ΔQ` is measurable on `S ∩ U`. -/
theorem IsC2On.aemeasurable_fieldLap (hC : IsC2On Q U) :
    AEMeasurable (fun z ↦ ENNReal.ofReal (fieldLap Q z)) (area.restrict (S ∩ U)) :=
  ((IsC2On.continuousOn_fieldLap hC).aemeasurable hC.1.measurableSet).ennreal_ofReal.mono_measure
    (Measure.restrict_mono inter_subset_right le_rfl)

/-- The density formula on a relatively compact part. -/
theorem IsMinimizer.density_of_compact (h : IsMinimizer Q σ) (hC : IsC2On Q U) {W : Set ℂ}
    (hWo : IsOpen W) (hWc : IsCompact (closure W)) (hWU : closure W ⊆ U) :
    σ.restrict W = (area.restrict (σ.support ∩ W)).withDensity
        (fun z ↦ ENNReal.ofReal (fieldLap Q z)) ∧
      ∀ᵐ z ∂area.restrict (σ.support ∩ W), 0 ≤ fieldLap Q z := by
  obtain ⟨f, hfm, hf0, hf, h1, h2⟩ := h.exists_density_contact hC hWo hWc hWU
  have hS : MeasurableSet σ.support := Measure.isClosed_support.measurableSet
  have hpi := Real.pi_pos
  have h3 : ∀ᵐ z ∂(volume : Measure ℂ).restrict W, z ∈ σ.support →
      fieldLap Q z = Real.pi * f z := by
    filter_upwards [h1] with z hz hs
    rw [fieldLap, lap, ← hz hs]
    ring
  constructor
  · have h4 : (fun z ↦ ENNReal.ofReal (f z)) =ᵐ[volume.restrict W]
        ENNReal.ofReal Real.pi⁻¹ • σ.support.indicator fun z ↦ ENNReal.ofReal (fieldLap Q z) := by
      filter_upwards [h2, h3] with z hz2 hz3
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases hs : z ∈ σ.support
      · rw [indicator_of_mem hs, hz3 hs, ← ENNReal.ofReal_mul (inv_nonneg.2 hpi.le),
          inv_mul_cancel_left₀ hpi.ne']
      · rw [indicator_of_notMem hs, hz2 hs, ENNReal.ofReal_zero, mul_zero]
    rw [hf, withDensity_congr_ae h4, withDensity_smul' _ _ ENNReal.ofReal_ne_top,
      withDensity_indicator hS, Measure.restrict_restrict hS, area_eq, Measure.restrict_smul,
      withDensity_smul_measure]
  · rw [ae_area_restrict_iff, ← Measure.restrict_restrict hS, ae_restrict_iff' hS]
    filter_upwards [h3] with z hz hs
    rw [hz hs]
    exact mul_nonneg hpi.le (hf0 z)

/-- **The density formula** (904-910, 937-944): `dσ = 1_S ΔQ dA` on every open set where `Q` is
`C²`, and `ΔQ ≥ 0` almost everywhere on the support there. -/
theorem IsMinimizer.density (h : IsMinimizer Q σ) (hC : IsC2On Q U) :
    σ.restrict U = (area.restrict (σ.support ∩ U)).withDensity
        (fun z ↦ ENNReal.ofReal (fieldLap Q z)) ∧
      ∀ᵐ z ∂area.restrict (σ.support ∩ U), 0 ≤ fieldLap Q z := by
  have hS : MeasurableSet σ.support := Measure.isClosed_support.measurableSet
  have hr : ∀ z ∈ U, ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ U := fun z hz ↦
    nhds_basis_closedBall.mem_iff.1 (hC.1.mem_nhds hz)
  choose! r hr0 hrU using hr
  obtain ⟨t, htU, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := U) (f := fun z ↦ ball z (r z))
    fun z hz ↦ mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z (hr0 z hz))
  have hUe : U = ⋃ z ∈ t, ball z (r z) := subset_antisymm hcov
    (iUnion₂_subset fun z hz ↦ ball_subset_closedBall.trans (hrU z (htU hz)))
  have hloc : ∀ z ∈ t, _ := fun z hz ↦ h.density_of_compact hC (W := ball z (r z)) isOpen_ball
    ((isCompact_closedBall z (r z)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
    (closure_ball_subset_closedBall.trans (hrU z (htU hz)))
  constructor
  · set ν := (area.restrict (σ.support ∩ U)).withDensity
      (fun z ↦ ENNReal.ofReal (fieldLap Q z)) with hν
    have h1 : ν.restrict U = ν := by
      rw [hν, restrict_withDensity hC.1.measurableSet, Measure.restrict_restrict hC.1.measurableSet,
        inter_left_comm, inter_self]
    rw [← h1]
    conv_lhs => rw [hUe]
    conv_rhs => rw [hUe]
    refine (Measure.restrict_biUnion_congr htc).2 fun z hz ↦ ?_
    have hzU : ball z (r z) ⊆ U := ball_subset_closedBall.trans (hrU z (htU hz))
    rw [(hloc z hz).1, hν, restrict_withDensity measurableSet_ball,
      Measure.restrict_restrict measurableSet_ball, inter_left_comm, inter_eq_left.2 hzU]
  · have h2 : σ.support ∩ U = ⋃ z ∈ t, σ.support ∩ ball z (r z) := by
      conv_lhs => rw [hUe]
      rw [inter_iUnion₂]
    rw [h2, ae_restrict_biUnion_iff _ htc]
    exact fun z hz ↦ (hloc z hz).2

/-- A measure with density `ΔQ` on `U` has bounded density on compact subsets of `U`. -/
theorem exists_restrict_le_of_density (hC : IsC2On Q U)
    (hd : σ.restrict U = (area.restrict (S ∩ U)).withDensity
      (fun z ↦ ENNReal.ofReal (fieldLap Q z))) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ≥0, σ.restrict K ≤ C • volume := by
  obtain ⟨M, hM⟩ := hK.bddAbove_image ((IsC2On.continuousOn_fieldLap hC).mono hKU)
  refine ⟨M.toNNReal * Real.pi⁻¹.toNNReal, Measure.le_iff.2 fun s hs ↦ ?_⟩
  have hsK : MeasurableSet (s ∩ K) := hs.inter hK.measurableSet
  calc σ.restrict K s = (σ.restrict U) (s ∩ K) := by
        rw [Measure.restrict_apply hs, Measure.restrict_apply hsK,
          inter_eq_left.2 (inter_subset_right.trans hKU)]
    _ = ∫⁻ z in s ∩ K, ENNReal.ofReal (fieldLap Q z) ∂area.restrict (S ∩ U) := by
        rw [hd, withDensity_apply _ hsK]
    _ ≤ ∫⁻ _ in s ∩ K, ENNReal.ofReal M ∂area.restrict (S ∩ U) :=
        setLIntegral_mono' hsK fun z hz ↦
          ENNReal.ofReal_le_ofReal (hM (mem_image_of_mem _ hz.2))
    _ ≤ ENNReal.ofReal M * area s := by
        rw [setLIntegral_const]
        exact mul_le_mul' le_rfl
          ((Measure.restrict_apply_le _ _).trans (measure_mono inter_subset_left))
    _ = (M.toNNReal * Real.pi⁻¹.toNNReal : ℝ≥0) • (volume : Measure ℂ) s := by
        rw [area_eq, smul_apply, smul_eq_mul, ENNReal.smul_def, smul_eq_mul,
          ENNReal.coe_mul, mul_assoc]
        rfl

/-- `hatQ` is `C¹`, with locally `α`-Hölder derivative for every `α < 1`, on an open set where
the minimizer has locally bounded density (930-935). -/
theorem IsMinimizer.contDiffOn_holder (h : IsMinimizer Q σ) (hU : IsOpen U)
    (hb : ∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0, σ.restrict K ≤ C • volume) :
    ContDiffOn ℝ 1 (fun z ↦ (hatQ Q σ z).toReal) U ∧
      ∀ α : ℝ, 0 < α → α < 1 → ∀ K ⊆ U, IsCompact K → ∃ C, ∀ z ∈ K, ∀ w ∈ K,
        ‖fderiv ℝ (fun z ↦ (hatQ Q σ z).toReal) z -
          fderiv ℝ (fun z ↦ (hatQ Q σ z).toReal) w‖ ≤ C * ‖z - w‖ ^ α := by
  have he : (fun z ↦ (hatQ Q σ z).toReal) = realHat Q σ := funext h.toReal_hatQ
  rw [he]
  have key : ∀ K ⊆ U, IsCompact K → ∃ W, IsOpen W ∧ K ⊆ W ∧ ContDiffOn ℝ 1 (realHat Q σ) W ∧
      ∀ α : ℝ, 0 < α → α < 1 → ∀ K ⊆ W, IsCompact K → ∃ C, ∀ z ∈ K, ∀ w ∈ K,
        ‖fderiv ℝ (realHat Q σ) z - fderiv ℝ (realHat Q σ) w‖ ≤ C * ‖z - w‖ ^ α := by
    intro K hKU hK
    obtain ⟨V, hVo, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
    obtain ⟨W, hWo, hKW, hWV, -⟩ := exists_open_between_and_isCompact_closure hK hVo hKV
    obtain ⟨C, hCV⟩ := hb _ hVU hVc
    have h1 := h.holder hVo (hVc.isBounded.subset subset_closure)
      ((Measure.restrict_mono subset_closure le_rfl).trans hCV) hWo hWV
    exact ⟨W, hWo, hKW, h1.1, h1.2⟩
  refine ⟨fun z hz ↦ ?_, fun α h0 h1 K hKU hK ↦ ?_⟩
  · obtain ⟨W, hWo, hzW, hW, -⟩ := key {z} (singleton_subset_iff.2 hz) isCompact_singleton
    exact (hW.contDiffAt (hWo.mem_nhds (hzW rfl))).contDiffWithinAt
  · obtain ⟨W, -, hKW, -, hW⟩ := key K hKU hK
    exact hW α h0 h1 K hKW hK

/-- `∫ hatQ Δ₀φ dA = ∫_S 4 ΔQ φ dA` for test functions supported in a set where
`dσ = 1_S ΔQ dA`. -/
theorem IsMinimizer.integral_hatQ_laplacian_of_density (h : IsMinimizer Q σ) {P : ℂ → EReal}
    (hC : IsC2On P U)
    (hd : σ.restrict U = (area.restrict (S ∩ U)).withDensity
      (fun z ↦ ENNReal.ofReal (fieldLap P z)))
    (hn : ∀ᵐ z ∂area.restrict (S ∩ U), 0 ≤ fieldLap P z) {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    ∫ z, (hatQ Q σ z).toReal * (Laplacian.laplacian φ : ℂ → ℝ) z ∂area =
      ∫ z in S, 4 * fieldLap P z * φ z ∂area := by
  have h0 : ∀ z ∉ U, φ z = 0 := fun z hz ↦ image_eq_zero_of_notMem_tsupport fun hzt ↦ hz (hs hzt)
  rw [h.integral_hatQ_mul_laplacian hφ hc, ← setIntegral_eq_integral_of_forall_compl_eq_zero h0, hd,
    integral_withDensity_eq_integral_toReal_smul₀ (IsC2On.aemeasurable_fieldLap hC)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul,
    ← Measure.restrict_restrict_of_subset (μ := area) (inter_subset_left : S ∩ U ⊆ S)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := area.restrict S) (s := U)
    (f := fun z ↦ 4 * fieldLap P z * φ z) fun z hz ↦ by rw [h0 z hz, mul_zero]]
  rw [Measure.restrict_restrict_of_subset inter_subset_left,
    Measure.restrict_restrict hC.1.measurableSet, inter_comm U S]
  refine integral_congr_ae (hn.mono fun z hz ↦ ?_)
  simp only [ENNReal.toReal_ofReal hz, smul_eq_mul]
  ring

end AKMW.Potential

end
