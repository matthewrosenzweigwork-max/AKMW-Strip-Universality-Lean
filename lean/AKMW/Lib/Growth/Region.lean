module

public import AKMW.Lib.Potential.Droplet
public import AKMW.Lib.Potential.Laplace
public import AKMW.Lib.Potential.Weights

/-!
# The region where the truncated logarithm is retained (paper 1112-1141, 1148-1160)

`Region Q σ D E U M` collects what the proof uses about `hatQ` off a closed set `E`: `hatQ` is `C¹`,
`Δ₀ hatQ = 4 1_D ΔQ` there with `0 ≤ ΔQ ≤ M`, `hatQ = Q` almost everywhere where the density is
positive, and `hatQ ≥ 2 log |Z| - O(1)` at infinity. For a local droplet `E = ∅`; in the
unrestricted problem `E` is the part of `D` at distance at least `3d/2` from `∂D`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal ContDiff

public section

namespace AKMW.Growth

open AKMW.Potential

/-- `hatQ` off the closed set `E`, on which the truncated logarithm is not used. -/
structure Region (Q : ℂ → EReal) (σ : Measure ℂ) (D E U : Set ℂ) (M : ℝ) : Prop where
  M_nonneg : 0 ≤ M
  isClosed : IsClosed E
  measD : MeasurableSet D
  c2 : IsC2On Q U
  cover : D \ E ⊆ U
  smooth : ContDiffOn ℝ 1 (fun z ↦ (hatQ Q σ z).toReal) Eᶜ
  laplacian : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Eᶜ →
    ∫ z, (hatQ Q σ z).toReal * (Laplacian.laplacian φ : ℂ → ℝ) z ∂area =
      ∫ z in D, 4 * fieldLap Q z * φ z ∂area
  bounds : ∀ᵐ z ∂area, z ∈ D \ E → 0 ≤ fieldLap Q z ∧ fieldLap Q z ≤ M
  eq : ∀ᵐ z ∂area, z ∈ D \ E → 0 < fieldLap Q z → hatQ Q σ z = Q z
  real : ∀ z, hatQ Q σ z = ((hatQ Q σ z).toReal : EReal)
  infinity : ∃ R B : ℝ, 1 ≤ R ∧ ∀ z, R ≤ ‖z‖ → 2 * Real.log ‖z‖ - B ≤ (hatQ Q σ z).toReal

variable {Q P : ℂ → EReal} {σ : Measure ℂ} {D E U K : Set ℂ}

theorem Region.of_isMinimizer (h : IsMinimizer P σ) (hPQ : ∀ z, hatQ P σ z = hatQ Q σ z)
    (hae : ∀ᵐ z ∂σ, P z = Q z) (hcar : σ Dᶜ = 0) (hD : MeasurableSet D) (hE : IsClosed E)
    (hK : IsCompact K) (hcov : D \ E ⊆ K) (hKU : K ⊆ U) (hC : IsC2On Q U)
    (hd : σ.restrict U = (area.restrict (D ∩ U)).withDensity
      (fun z ↦ ENNReal.ofReal (fieldLap Q z)))
    (hn : ∀ᵐ z ∂area.restrict (D ∩ U), 0 ≤ fieldLap Q z) :
    ∃ M : ℝ, 0 < M ∧ Region Q σ D E U M := by
  have := h.prob
  obtain ⟨M, hM⟩ := hK.bddAbove_image ((IsC2On.continuousOn_fieldLap hC).mono hKU)
  have hUm : MeasurableSet U := hC.1.measurableSet
  have hDU : MeasurableSet (D ∩ U) := hD.inter hUm
  have hcar' : ∀ᵐ z ∂σ, z ∈ D := mem_ae_iff.2 hcar
  refine ⟨max M 1, by positivity, by positivity, hE, hD, hC, hcov.trans hKU, ?_, fun φ hφ hc hs ↦ ?_, ?_, ?_,
    fun z ↦ ?_, ?_⟩
  · -- (888-890) on compact subsets of the complement of `E`
    have h1 := (h.contDiffOn_holder (U := Eᶜ) hE.isOpen_compl fun K₁ hK₁ hK₁c ↦ ?_).1
    · simpa only [hPQ] using h1
    · obtain ⟨C, hCσ⟩ := exists_restrict_le_of_density hC hd (hK₁c.inter hK)
        (inter_subset_right.trans hKU)
      refine ⟨C, le_trans (le_of_eq ?_) hCσ⟩
      refine Measure.restrict_congr_set ?_
      filter_upwards [hcar'] with z hz
      exact ⟨fun h1 ↦ ⟨h1, hcov ⟨hz, hK₁ h1⟩⟩, fun h1 ↦ h1.1⟩
  · -- the distributional Laplacian
    have h0 : ∀ z ∈ E, φ z = 0 := fun z hz ↦
      image_eq_zero_of_notMem_tsupport fun hzt ↦ hs hzt hz
    have h1 := h.integral_hatQ_mul_laplacian hφ hc
    simp only [hPQ] at h1
    have h2 : ∫ z, φ z ∂σ = ∫ z in U, φ z ∂σ := by
      refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
      filter_upwards [hcar'] with z hz hzU
      by_contra hcon
      exact hzU (hKU (hcov ⟨hz, fun hzE ↦ hcon (h0 z hzE)⟩))
    have h3 : ∫ z in D, 4 * fieldLap Q z * φ z ∂area =
        ∫ z in D ∩ U, 4 * fieldLap Q z * φ z ∂area := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD inter_subset_left fun z hz ↦ ?_
      have hzE : z ∈ E := by
        by_contra hcon
        exact hz.2 ⟨hz.1, hKU (hcov ⟨hz.1, hcon⟩)⟩
      rw [h0 z hzE, mul_zero]
    rw [h1, h2, h3, hd, integral_withDensity_eq_integral_toReal_smul₀
      (IsC2On.aemeasurable_fieldLap hC) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hn] with z hz
    rw [ENNReal.toReal_ofReal hz, smul_eq_mul, mul_assoc]
  · filter_upwards [(ae_restrict_iff' hDU).1 hn] with z hz hzD
    exact ⟨hz ⟨hzD.1, hKU (hcov hzD)⟩,
      (hM (mem_image_of_mem _ (hcov hzD))).trans (le_max_left _ _)⟩
  · have h1 : ∀ᵐ z ∂σ, hatQ Q σ z = Q z := by
      filter_upwards [h.ae_hatQ_eq, hae] with z h2 h3
      rw [← hPQ, h2, h3]
    have h2 := ae_restrict_of_ae (s := U) h1
    rw [hd, ae_withDensity_iff' (IsC2On.aemeasurable_fieldLap hC), ae_restrict_iff' hDU] at h2
    filter_upwards [h2] with z hz hzD hpos
    exact hz ⟨hzD.1, hKU (hcov hzD)⟩ (ENNReal.ofReal_pos.2 hpos).ne'
  · rw [← hPQ, h.hatQ_eq, EReal.toReal_coe]
  · obtain ⟨R, hR, hb⟩ := h.exists_abs_realHat_sub_le
    refine ⟨max (2 * R) 1, 2 - potConst P σ, le_max_right _ _, fun z hz ↦ ?_⟩
    have h1 : 2 * R ≤ ‖z‖ := (le_max_left _ _).trans hz
    have h2 := (abs_le.1 (hb z h1)).1
    have h3 : 4 * R / ‖z‖ ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [← hPQ, h.toReal_hatQ]
    linarith

/-- For a local droplet nothing is removed (1117-1118). -/
theorem _root_.AKMW.LocalDroplet.region (h : LocalDroplet Q σ D) :
    ∃ (U : Set ℂ) (M : ℝ), 0 < M ∧ Region Q σ D ∅ U M := by
  obtain ⟨U, hDU, hC⟩ := h.smooth
  have hD : MeasurableSet D := h.compact.isClosed.measurableSet
  refine ⟨U, Region.of_isMinimizer h.isMinimizer (hatQ_cutoff h.equilibrium.carried)
    (ae_cutoff_eq h.equilibrium.carried) h.equilibrium.carried hD isClosed_empty h.compact
    (by simp) hDU hC (h.restrict_eq hC.1) ?_⟩
  exact ae_restrict_of_ae_restrict_of_subset inter_subset_left h.nonneg

theorem _root_.AKMW.FreeSetting.isCompact (h : FreeSetting Q σ D) : IsCompact D := by
  rw [h.droplet]; exact h.equilibrium.compact

/-- The deep part `{Z ∈ D : dist(Z, ∂D) ≥ 3d/2}` of the droplet (1138-1141). -/
@[expose] def deep (D : Set ℂ) (d : ℝ) : Set ℂ := {Z ∈ D | 3 * d / 2 ≤ infDist Z (frontier D)}

/-- In the unrestricted problem the deep part of `D` is removed, if `Q` is `C²` on the part of `D`
at distance at most `3d/2` from `∂D`. -/
theorem _root_.AKMW.FreeSetting.region (h : FreeSetting Q σ D) (hC : IsC2On Q U) {d : ℝ}
    (hd : ∀ Z ∈ D, infDist Z (frontier D) ≤ 3 * d / 2 → Z ∈ U) :
    ∃ M : ℝ, 0 < M ∧ Region Q σ D (deep D d) U M := by
  have hDc := h.isCompact
  have hD : MeasurableSet D := hDc.isClosed.measurableSet
  have hcar : σ Dᶜ = 0 := by rw [h.droplet]; exact Measure.measure_compl_support
  obtain ⟨-, h1, h2, -⟩ := h.density_on hC
  refine Region.of_isMinimizer (K := {Z ∈ D | infDist Z (frontier D) ≤ 3 * d / 2}) h.isMinimizer
    (fun _ ↦ rfl) (.of_forall fun _ ↦ rfl) hcar hD ?_ ?_ ?_ (fun Z hZ ↦ hd Z hZ.1 hZ.2) hC h1 h2
  · exact hDc.isClosed.inter (isClosed_le continuous_const (continuous_infDist_pt _))
  · exact hDc.inter_right (isClosed_le (continuous_infDist_pt _) continuous_const)
  · rintro Z ⟨hZ, hZE⟩
    refine ⟨hZ, ?_⟩
    by_contra hcon
    exact hZE ⟨hZ, (not_le.1 hcon).le⟩

end AKMW.Growth

end
