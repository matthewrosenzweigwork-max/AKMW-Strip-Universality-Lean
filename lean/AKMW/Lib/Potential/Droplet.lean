module

public import AKMW.Lib.Potential.Density

/-!
# The density of the droplet measure (paper 91-92, 904-913)

The statements of `IsMinimizer.density` and of the regularity theorem for the two settings of the
paper, the equilibrium measure of a free potential and local droplets.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal NNReal ContDiff

public section

namespace AKMW.Potential

variable {P Q : ℂ → EReal} {σ : Measure ℂ} {D U : Set ℂ} {p : ℂ}

/-- A `C²` region may be made smaller. -/
theorem IsC2On.mono (hC : IsC2On Q U) {V : Set ℂ} (hV : IsOpen V) (hVU : V ⊆ U) : IsC2On Q V :=
  ⟨hV, fun z hz ↦ hC.2.1 z (hVU hz), hC.2.2.mono hVU⟩

/-- `Q` is upper semicontinuous at the points where it is `C²`. -/
theorem IsC2On.upperSemicontinuousAt (hC : IsC2On Q U) {z : ℂ} (hz : z ∈ U) :
    UpperSemicontinuousAt Q z :=
  ((IsC2On.continuousOn hC).continuousAt (hC.1.mem_nhds hz)).upperSemicontinuousAt

/-- The part of `U` where `ΔQ > 0` is open. -/
theorem IsC2On.isOpen_pos (hC : IsC2On Q U) : IsOpen (U ∩ {z | 0 < fieldLap Q z}) :=
  (IsC2On.continuousOn_fieldLap hC).isOpen_inter_preimage hC.1 isOpen_Ioi

/-- The conclusions near a point with `ΔQ > 0`, from the density formula. The minimization
problem may be for another potential `P` that agrees with `Q` almost everywhere for `σ`. -/
theorem IsMinimizer.near (h : IsMinimizer P σ) (hPQ : ∀ z, hatQ P σ z = hatQ Q σ z)
    (hae : ∀ᵐ z ∂σ, P z = Q z) (hC : IsC2On Q U) (hpos : ∀ z ∈ U, 0 < fieldLap Q z)
    (hD : MeasurableSet D) (hd : σ.restrict U =
      (area.restrict (D ∩ U)).withDensity (fun z ↦ ENNReal.ofReal (fieldLap Q z))) :
    (∀ φ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
        ∫ z, (hatQ Q σ z).toReal * (Laplacian.laplacian φ : ℂ → ℝ) z ∂area =
          ∫ z in D, 4 * fieldLap Q z * φ z ∂area) ∧
      (∀ᵐ z ∂area.restrict (D ∩ U), hatQ Q σ z = Q z) ∧
      ContDiffOn ℝ 1 (fun z ↦ (hatQ Q σ z).toReal) U ∧
      ∀ α : ℝ, 0 < α → α < 1 → ∀ K ⊆ U, IsCompact K → ∃ C, ∀ z ∈ K, ∀ w ∈ K,
        ‖fderiv ℝ (fun z ↦ (hatQ Q σ z).toReal) z -
          fderiv ℝ (fun z ↦ (hatQ Q σ z).toReal) w‖ ≤ C * ‖z - w‖ ^ α := by
  have he : hatQ Q σ = hatQ P σ := funext fun z ↦ (hPQ z).symm
  have hm : ∀ᵐ z ∂area.restrict (D ∩ U), z ∈ D ∩ U :=
    ae_restrict_mem (hD.inter hC.1.measurableSet)
  rw [he]
  refine ⟨fun φ hφ hc hs ↦ h.integral_hatQ_laplacian_of_density hC hd
    (hm.mono fun z hz ↦ (hpos z hz.2).le) hφ hc hs, ?_,
    h.contDiffOn_holder hC.1 fun K hKU hK ↦ exists_restrict_le_of_density hC hd hK hKU⟩
  have h1 : ∀ᵐ z ∂σ.restrict U, hatQ P σ z = Q z := by
    refine ae_restrict_of_ae ?_
    filter_upwards [h.ae_hatQ_eq, hae] with z h1 h2
    rw [h1, h2]
  rw [hd, ae_withDensity_iff' (IsC2On.aemeasurable_fieldLap hC)] at h1
  filter_upwards [h1, hm] with z h2 h3
  exact h2 (ENNReal.ofReal_pos.2 (hpos z h3.2)).ne'

/-- The density of a local droplet measure on an open set. -/
theorem _root_.AKMW.LocalDroplet.restrict_eq (h : LocalDroplet Q σ D) (hU : IsOpen U) :
    σ.restrict U =
      (area.restrict (D ∩ U)).withDensity (fun z ↦ ENNReal.ofReal (fieldLap Q z)) := by
  calc σ.restrict U = ((area.restrict D).withDensity
        fun z ↦ ENNReal.ofReal (fieldLap Q z)).restrict U := by rw [← h.density]
    _ = _ := by
        rw [restrict_withDensity hU.measurableSet, Measure.restrict_restrict hU.measurableSet,
          inter_comm]

/-- L2, both cases near a point `p` of `∂D` with `ΔQ(p) > 0` (911-913). -/
theorem density_near_point (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) :
    ∃ U, p ∈ U ∧ IsC2On Q U ∧ (∀ z ∈ U, 0 < fieldLap Q z) ∧
      σ.restrict U =
        (area.restrict (D ∩ U)).withDensity (fun z ↦ ENNReal.ofReal (fieldLap Q z)) ∧
      (∀ φ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
        ∫ z, (hatQ Q σ z).toReal * (Laplacian.laplacian φ : ℂ → ℝ) z ∂area =
          ∫ z in D, 4 * fieldLap Q z * φ z ∂area) ∧
      (∀ᵐ z ∂area.restrict (D ∩ U), hatQ Q σ z = Q z) ∧
      ContDiffOn ℝ 1 (fun z ↦ (hatQ Q σ z).toReal) U ∧
      ∀ α : ℝ, 0 < α → α < 1 → ∀ K ⊆ U, IsCompact K → ∃ C, ∀ z ∈ K, ∀ w ∈ K,
        ‖fderiv ℝ (fun z ↦ (hatQ Q σ z).toReal) z -
          fderiv ℝ (fun z ↦ (hatQ Q σ z).toReal) w‖ ≤ C * ‖z - w‖ ^ α := by
  rcases hset with h | h
  · obtain ⟨V, hV, hCV⟩ := h.smooth
    have hC : IsC2On Q (V ∩ {z | 0 < fieldLap Q z}) :=
      IsC2On.mono hCV (IsC2On.isOpen_pos hCV) inter_subset_left
    have hd := (h.isMinimizer.density hC).1
    rw [← h.droplet] at hd
    have hD : MeasurableSet D := by
      rw [h.droplet]; exact Measure.isClosed_support.measurableSet
    exact ⟨V ∩ {z | 0 < fieldLap Q z}, ⟨hV hp, hc⟩, hC, fun z hz ↦ hz.2, hd, h.isMinimizer.near (fun _ ↦ rfl)
      (.of_forall fun _ ↦ rfl) hC (fun z hz ↦ hz.2) hD hd⟩
  · obtain ⟨V, hV, hCV⟩ := h.smooth
    have hC : IsC2On Q (V ∩ {z | 0 < fieldLap Q z}) :=
      IsC2On.mono hCV (IsC2On.isOpen_pos hCV) inter_subset_left
    have hd := h.restrict_eq hC.1
    have h0 := h.equilibrium.carried
    exact ⟨V ∩ {z | 0 < fieldLap Q z}, ⟨hV (h.compact.isClosed.frontier_subset hp), hc⟩, hC,
      fun z hz ↦ hz.2, hd,
      h.isMinimizer.near (hatQ_cutoff h0) (ae_cutoff_eq h0) hC (fun z hz ↦ hz.2)
        h.compact.isClosed.measurableSet hd⟩

/-- `lem:density`, unrestricted case, on every open set where `Q` is `C²` (904-910): the
conclusions hold on all of `U`, in particular near all of `∂D`. -/
theorem _root_.AKMW.FreeSetting.density_on (h : FreeSetting Q σ D) (hC : IsC2On Q U) :
    (∀ z ∈ D ∩ U, hatQ Q σ z = Q z) ∧
      σ.restrict U =
        (area.restrict (D ∩ U)).withDensity (fun z ↦ ENNReal.ofReal (fieldLap Q z)) ∧
      (∀ᵐ z ∂area.restrict (D ∩ U), 0 ≤ fieldLap Q z) ∧
      ∀ φ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
        ∫ z, (hatQ Q σ z).toReal * (Laplacian.laplacian φ : ℂ → ℝ) z ∂area =
          ∫ z in D, 4 * fieldLap Q z * φ z ∂area := by
  obtain ⟨hd, hn⟩ := h.isMinimizer.density hC
  rw [← h.droplet] at hd hn
  refine ⟨fun z hz ↦ h.isMinimizer.hatQ_eq_of_mem (IsC2On.upperSemicontinuousAt hC hz.2)
    (h.droplet ▸ hz.1), hd, hn, fun φ hφ hc hs ↦
      h.isMinimizer.integral_hatQ_laplacian_of_density hC hd hn hφ hc hs⟩

/-- `C^{1,α}` regularity of `hatQ` on every open set where `Q` is `C²`, in particular near all of
`∂D` (930-935). -/
theorem _root_.AKMW.FreeSetting.contDiffOn_hatQ (h : FreeSetting Q σ D) (hC : IsC2On Q U) :
    ContDiffOn ℝ 1 (fun z ↦ (hatQ Q σ z).toReal) U ∧
      ∀ α : ℝ, 0 < α → α < 1 → ∀ K ⊆ U, IsCompact K → ∃ C, ∀ z ∈ K, ∀ w ∈ K,
        ‖fderiv ℝ (fun z ↦ (hatQ Q σ z).toReal) z -
          fderiv ℝ (fun z ↦ (hatQ Q σ z).toReal) w‖ ≤ C * ‖z - w‖ ^ α :=
  h.isMinimizer.contDiffOn_holder hC.1 fun _ hKU hK ↦ h.isMinimizer.exists_restrict_le hC hK hKU

/-- N01 (91-92): `dσ = ΔQ dA` in the interior of `D` wherever `Q` is `C²`. -/
theorem density_interior (h : FreeSetting Q σ D) (hC : IsC2On Q U) (hUD : U ⊆ interior D) :
    (∀ z ∈ U, 0 ≤ fieldLap Q z) ∧
      σ.restrict U = (area.restrict U).withDensity fun z ↦ ENNReal.ofReal (fieldLap Q z) := by
  obtain ⟨-, hd, hn, -⟩ := h.density_on hC
  rw [inter_eq_right.2 (hUD.trans interior_subset)] at hd hn
  refine ⟨fun z hz ↦ ?_, hd⟩
  by_contra hcon
  have hO : IsOpen (U ∩ {z | fieldLap Q z < 0}) :=
    (IsC2On.continuousOn_fieldLap hC).isOpen_inter_preimage hC.1 isOpen_Iio
  have h1 : area (U ∩ {z | fieldLap Q z < 0}) = 0 := by
    have h2 := (ae_restrict_iff' hC.1.measurableSet).1 hn
    refine measure_mono_null (fun w hw ↦ ?_) (ae_iff.1 h2)
    exact fun h3 ↦ (h3 hw.1).not_gt hw.2
  exact (hO.measure_pos volume ⟨z, hz, not_le.1 hcon⟩).ne' (area_eq_zero_iff.1 h1)

end AKMW.Potential

end
