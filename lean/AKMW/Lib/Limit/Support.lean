module

public import AKMW.Lib.Limit.Field
public import AKMW.Defs.ConvergesInArea
public import AKMW.Defs.IsStripInterval
public import AKMW.Defs.LocalDroplet
public import AKMW.Defs.RescaledSet
public import AKMW.Defs.Strip
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Convergence in area gives mass near `p` (435-441)

The data are indexed by `j`, with particle numbers `n j → ∞`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal symmDiff

public section

namespace AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D U : Set ℂ} {p : ℂ} {S : Set ℝ}

theorem area_apply_eq_zero {s : Set ℂ} : area s = 0 ↔ volume s = 0 := by
  have : ENNReal.ofReal Real.pi⁻¹ ≠ 0 := by simp [Real.pi_pos]
  simp [area, this]

theorem ae_area : ae area = ae (volume : Measure ℂ) :=
  Filter.ext fun s ↦ by simp only [mem_ae_iff, area_apply_eq_zero]

instance : (area).IsAddHaarMeasure := by
  unfold area
  exact Measure.IsAddHaarMeasure.smul _ (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top

theorem area_pos_of_isOpen {V : Set ℂ} (hV : IsOpen V) (hne : V.Nonempty) : 0 < area V := by
  rw [pos_iff_ne_zero, Ne, area_apply_eq_zero]
  exact (hV.measure_pos volume hne).ne'

theorem area_preimage_chart (a : ℂ) {s : ℝ} (hs : s ≠ 0) (θ : ℝ) {E : Set ℂ} (hE : area E = 0) :
    area (chart a s θ ⁻¹' E) = 0 := by
  have h := (chartHomeo a hs θ).toMeasurableEquiv.map_apply (μ := area) E
  have h' : ⇑(chartHomeo a hs θ).toMeasurableEquiv = chart a s θ := rfl
  rw [h', map_chart_area a hs] at h
  rw [← h]; simp [hE]

/-- The strip contains a closed disc. -/
theorem exists_closedBall_subset_strip (hS : IsStripInterval S) :
    ∃ z₀ : ℂ, ∃ r > 0, closedBall z₀ r ⊆ strip S := by
  obtain ⟨x, hx⟩ := hS.interior
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  refine ⟨x, r, hr, fun z hz ↦ h ?_⟩
  rw [mem_closedBall, Real.dist_eq]
  rw [mem_closedBall, dist_eq_norm] at hz
  simpa using (abs_re_le_norm (z - x)).trans hz

/-- For `j` large, `ζ_j` maps `ball 0 R` into a given neighborhood of `p`. -/
theorem eventually_chart_mem {c : ℝ} (hc : 0 < c) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p))
    (θ : ℕ → ℝ) {V : Set ℂ} (hV : V ∈ 𝓝 p) (R : ℝ) :
    ∀ᶠ j in atTop, ∀ z, ‖z‖ ≤ R → chart (a j) (scale c (n j)) (θ j) z ∈ V := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 hV
  have h2 : Tendsto (fun j ↦ scale c (n j) * R) atTop (𝓝 0) := by
    simpa using ((tendsto_scale hc).comp hn).mul_const R
  filter_upwards [Metric.tendsto_nhds.1 ha (r / 2) (by positivity),
    h2.eventually_lt_const (half_pos hr)] with j h1 h2 z hz
  refine h ?_
  have h3 := norm_chart_sub_center (a j) (scale_nonneg c (n j)) (θ j) z
  have h4 := mul_le_mul_of_nonneg_left hz (scale_nonneg c (n j))
  have h5 := dist_triangle (chart (a j) (scale c (n j)) (θ j) z) (a j) p
  rw [dist_eq_norm (chart _ _ _ _) (a j)] at h5
  rw [mem_ball]; linarith

/-- `D` has positive area in every neighborhood of `p`. -/
theorem area_inter_pos {c : ℝ} (hc : 0 < c) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) (hS : IsStripInterval S)
    (harea : ConvergesInArea (fun j ↦ rescaledSet D (a j) (scale c (n j)) (θ j)) (strip S))
    {V : Set ℂ} (hV : V ∈ 𝓝 p) : 0 < area (D ∩ V) := by
  rw [pos_iff_ne_zero]
  intro h0
  obtain ⟨z₀, r, hr, hB⟩ := exists_closedBall_subset_strip hS
  set R := ‖z₀‖ + r
  have hsub : ball z₀ r ⊆ strip S ∩ ball 0 R := fun z hz ↦
    ⟨hB (ball_subset_closedBall hz), by
      have h1 := norm_le_norm_add_norm_sub z₀ z
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      simp only [R]; linarith [norm_sub_rev z₀ z]⟩
  have hpos : 0 < area (ball z₀ r) := area_pos_of_isOpen isOpen_ball ⟨z₀, mem_ball_self hr⟩
  have hlt := (harea R).eventually_lt_const hpos
  obtain ⟨j, h1, h2, hN⟩ := (hlt.and ((eventually_chart_mem hc hn ha θ hV R).and
    (hn.eventually (eventually_gt_atTop 0)))).exists
  refine h1.not_ge ?_
  have hz := area_preimage_chart (a j) (scale_pos hc hN).ne' (θ j) h0
  calc area (ball z₀ r) ≤ area (((rescaledSet D (a j) (scale c (n j)) (θ j)) ∆ strip S ∩ ball 0 R) ∪
        chart (a j) (scale c (n j)) (θ j) ⁻¹' (D ∩ V)) := by
        refine measure_mono fun z hz ↦ ?_
        obtain ⟨hz1, hz2⟩ := hsub hz
        by_cases hD : chart (a j) (scale c (n j)) (θ j) z ∈ D
        · exact Or.inr ⟨hD, h2 z (mem_ball_zero_iff.1 hz2).le⟩
        · exact Or.inl ⟨Or.inr ⟨hz1, hD⟩, hz2⟩
    _ ≤ _ := measure_union_le _ _
    _ = _ := by rw [hz, add_zero]

/-- N13 (435-441), along `n j → ∞`. -/
theorem mem_support_of_area_along (h : LocalDroplet Q σ D) (hp : p ∈ frontier D)
    (hc : 0 < fieldLap Q p) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ)
    (hS : IsStripInterval S) (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S)) :
    p ∈ σ.support := by
  obtain ⟨U, hDU, hU⟩ := h.smooth
  have hpU : p ∈ U := hDU (h.compact.isClosed.frontier_subset hp)
  have hL := (continuousOn_fieldLap hU).continuousAt (hU.1.mem_nhds hpU)
  rw [Measure.mem_support_iff_forall]
  intro V hV
  obtain ⟨W, hWsub, hWo, hpW⟩ := _root_.mem_nhds_iff.1
    (inter_mem hV (hL.eventually_const_lt (half_lt_self hc)))
  have hpos := area_inter_pos hc hn ha θ hS harea (hWo.mem_nhds hpW)
  have hWm := hWo.measurableSet
  refine lt_of_lt_of_le ?_ (measure_mono fun z hz ↦ (hWsub hz).1)
  rw [h.density, withDensity_apply _ hWm, Measure.restrict_restrict hWm]
  calc 0 < ENNReal.ofReal (fieldLap Q p / 2) * area (D ∩ W) :=
        ENNReal.mul_pos (by simpa using hc) hpos.ne'
    _ = ∫⁻ _ in W ∩ D, ENNReal.ofReal (fieldLap Q p / 2) ∂area := by
        rw [setLIntegral_const, inter_comm]
    _ ≤ _ := setLIntegral_mono' (hWm.inter h.compact.measurableSet) fun z hz ↦
        ENNReal.ofReal_le_ofReal (hWsub hz.1).2.le

end AKMW.Limit

end
