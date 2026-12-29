module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import AKMW.Defs.ConvergesInArea
public import AKMW.Lib.Limit.Support

/-!
# Local convergence of sets (686-691)

If the sets `A n` agree with `{g ≤ 0}` on discs, away from arbitrarily thin neighbourhoods of
`{g = 0}`, then their indicators converge locally uniformly off `{g = 0}`, and the sets converge in
area if `{g = 0}` is a null set.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal symmDiff

public section

namespace AKMW.Geometry

/-- `A n → {g ≤ 0}` uniformly on discs, away from `{g = 0}`. -/
@[expose] def AgreeAway {ι : Type*} (l : Filter ι) (A : ι → Set ℂ) (g : ℂ → ℝ) : Prop :=
  ∀ R > 0, ∀ ε > 0, ∀ᶠ n in l, ∀ z, ‖z‖ ≤ R → (g z ≤ -ε → z ∈ A n) ∧ (ε ≤ g z → z ∉ A n)

variable {ι : Type*} {l : Filter ι} {A : ι → Set ℂ} {g : ℂ → ℝ}

theorem AgreeAway.tendstoLocallyUniformlyOn (h : AgreeAway l A g) (hg : Continuous g) {V : Set ℂ}
    (hV : ∀ z ∈ V, g z ≠ 0) : TendstoLocallyUniformlyOn (fun n ↦ (A n).indicator fun _ ↦ (1 : ℝ))
      ({z | g z ≤ 0}.indicator fun _ ↦ 1) l V := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro η hη z₀ hz₀
  have h0 : 0 < |g z₀| := abs_pos.2 (hV z₀ hz₀)
  refine ⟨ball z₀ 1 ∩ {z | |g z₀| / 2 < |g z|}, mem_nhdsWithin_of_mem_nhds (inter_mem
    (ball_mem_nhds _ one_pos) ((isOpen_lt continuous_const hg.abs).mem_nhds
      (by change |g z₀| / 2 < |g z₀|; linarith))), ?_⟩
  filter_upwards [h (‖z₀‖ + 1) (by positivity) (|g z₀| / 2) (by positivity)] with n hn z hz
  have hz1 : ‖z‖ ≤ ‖z₀‖ + 1 := by
    have h1 := norm_le_norm_add_norm_sub z₀ z
    have h2 : dist z z₀ < 1 := hz.1
    rw [dist_eq_norm, norm_sub_rev] at h2
    rw [norm_sub_rev] at h1
    linarith [norm_sub_rev z z₀]
  have hz2 : |g z₀| / 2 < |g z| := hz.2
  obtain ⟨h1, h2⟩ := hn z hz1
  rcases le_or_gt (g z) 0 with h3 | h3
  · rw [abs_of_nonpos h3] at hz2
    rw [indicator_of_mem (show z ∈ {z | g z ≤ 0} from h3), indicator_of_mem (h1 (by linarith))]
    simpa using hη
  · rw [abs_of_pos h3] at hz2
    rw [indicator_of_notMem (show z ∉ {z | g z ≤ 0} from not_le.2 h3),
      indicator_of_notMem (h2 hz2.le)]
    simpa using hη

theorem AgreeAway.tendsto_area (h : AgreeAway l A g) (hg : Continuous g)
    (h0 : area {z | g z = 0} = 0) (R : ℝ) :
    Tendsto (fun n ↦ area ((A n ∆ {z | g z ≤ 0}) ∩ ball 0 R)) l (𝓝 0) := by
  set B : ℕ → Set ℂ := fun k ↦ {z | |g z| ≤ 1 / ((k : ℝ) + 1)} ∩ ball 0 R with hB
  have hBm : ∀ k, MeasurableSet (B k) := fun k ↦
    (isClosed_le hg.abs continuous_const).measurableSet.inter measurableSet_ball
  have hBa : Antitone B := fun i j hij z hz ↦
    ⟨(show |g z| ≤ _ from hz.1).trans (one_div_le_one_div_of_le (by positivity) (by gcongr)), hz.2⟩
  have hfin : area (B 0) ≠ ∞ := measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne
  have hlim := tendsto_measure_iInter_atTop (μ := area) (fun k ↦ (hBm k).nullMeasurableSet) hBa
    ⟨0, hfin⟩
  have hz : area (⋂ k, B k) = 0 := by
    refine measure_mono_null (fun z hz ↦ ?_) h0
    have h1 : ∀ k : ℕ, |g z| ≤ 1 / ((k : ℝ) + 1) := fun k ↦ (mem_iInter.1 hz k).1
    exact abs_nonpos_iff.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat h1)
  rw [hz] at hlim
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.1 hlim) η hη).exists
  filter_upwards [h (|R| + 1) (by positivity) (1 / ((k : ℝ) + 1)) (by positivity)] with n hn
  refine (measure_mono fun z hz ↦ ?_).trans hk
  have hz1 : ‖z‖ < R := by simpa using hz.2
  obtain ⟨h1, h2⟩ := hn z (by linarith [le_abs_self R])
  refine ⟨?_, hz.2⟩
  by_contra hcon
  have hcon : 1 / ((k : ℝ) + 1) < |g z| := not_le.1 hcon
  have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
  rcases hz.1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have h4 : 0 < g z := not_le.1 h4
    rw [abs_of_pos h4] at hcon
    exact h2 hcon.le h3
  · have h3 : g z ≤ 0 := h3
    rw [abs_of_nonpos h3] at hcon
    exact h4 (h1 (by linarith))

/-- Vertical lines are null sets. -/
theorem area_re_eq (c : ℝ) : area {z : ℂ | z.re = c} = 0 := by
  rw [Limit.area_apply_eq_zero]
  have h : {z : ℂ | z.re = c} = measurableEquivRealProd ⁻¹' ({c} ×ˢ univ) := by
    ext z; simp [measurableEquivRealProd_apply]
  rw [h, volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_prod]
  simp

end AKMW.Geometry

end
