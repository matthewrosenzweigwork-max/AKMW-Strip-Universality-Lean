module

public import AKMW.Lib.Limit.Support

/-!
# The quantitative mass bound near `p` (435-441)

For a local droplet, if `|S_I ∩ B_R| > 0`, then
`σ(B_{R s_N}(a_N)) ≥ (c/2) s_N² |D_N ∩ B_R| > 0` for large `N`. Here `B_R(z)` is the open disc
(432-433), `|·|` is `area`, and `c = ΔQ(p)`. The data are indexed by `j`, with particle numbers
`n j → ∞`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal symmDiff

public section

namespace AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ} {S : Set ℝ}

/-- The chart pulls `B_{R s}(a)` back to `B_R`. -/
theorem chart_mem_ball_iff (a : ℂ) {s : ℝ} (hs : 0 < s) (θ R : ℝ) (z : ℂ) :
    chart a s θ z ∈ ball a (R * s) ↔ z ∈ ball 0 R := by
  rw [mem_ball, dist_eq_norm, norm_chart_sub_center a hs.le, mem_ball_zero_iff, mul_comm R s]
  exact mul_lt_mul_iff_right₀ hs

/-- Change of variables for areas: `|D ∩ B_{R s}(a)| = s² |D_N ∩ B_R|`. -/
theorem area_inter_ball_eq (hD : MeasurableSet D) (a : ℂ) {s : ℝ} (hs : 0 < s) (θ R : ℝ) :
    area (D ∩ ball a (R * s)) =
      ENNReal.ofReal (s ^ 2) * area (rescaledSet D a s θ ∩ ball 0 R) := by
  have hm : MeasurableSet (D ∩ ball a (R * s)) := hD.inter measurableSet_ball
  have hm' : MeasurableSet (rescaledSet D a s θ ∩ ball 0 R) :=
    ((continuous_chart a s θ).measurable hD).inter measurableSet_ball
  have h := lintegral_chart a hs.ne' θ
    ((D ∩ ball a (R * s)).indicator (1 : ℂ → ℝ≥0∞))
  rw [lintegral_indicator_one hm] at h
  rw [← h, ← lintegral_indicator_one hm']
  congr 1
  refine lintegral_congr fun z ↦ ?_
  have hiff : chart a s θ z ∈ D ∩ ball a (R * s) ↔ z ∈ rescaledSet D a s θ ∩ ball 0 R :=
    and_congr Iff.rfl (chart_mem_ball_iff a hs θ R z)
  by_cases hz : z ∈ rescaledSet D a s θ ∩ ball 0 R
  · rw [indicator_of_mem hz, indicator_of_mem (hiff.2 hz)]; rfl
  · rw [indicator_of_notMem hz, indicator_of_notMem (mt hiff.1 hz)]

/-- If `|S_I ∩ B_R| > 0`, then `|D_N ∩ B_R| > 0` for large `N`. -/
theorem eventually_area_inter_ball_pos {E : ℕ → Set ℂ} (harea : ConvergesInArea E (strip S))
    {R : ℝ} (hR : 0 < area (strip S ∩ ball 0 R)) :
    ∀ᶠ j in atTop, 0 < area (E j ∩ ball 0 R) := by
  filter_upwards [(harea R).eventually_lt_const hR] with j hj
  rw [pos_iff_ne_zero]
  intro h0
  refine hj.not_ge ?_
  calc area (strip S ∩ ball 0 R) ≤ area ((E j ∆ strip S ∩ ball 0 R) ∪ (E j ∩ ball 0 R)) := by
        refine measure_mono fun z hz ↦ ?_
        by_cases hE : z ∈ E j
        · exact Or.inr ⟨hE, hz.2⟩
        · exact Or.inl ⟨Or.inr ⟨hz.1, hE⟩, hz.2⟩
    _ ≤ _ := measure_union_le _ _
    _ = _ := by rw [h0, add_zero]

/-- The lower bound of (437-440), along `n j → ∞`; it holds for every real `R`. -/
theorem sigma_ball_ge_of_tendsto (h : LocalDroplet Q σ D) (hp : p ∈ frontier D)
    (hc : 0 < fieldLap Q p) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ) (R : ℝ) :
    ∀ᶠ j in atTop,
      ENNReal.ofReal (fieldLap Q p / 2 * scale (fieldLap Q p) (n j) ^ 2) *
          area (rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j) ∩ ball 0 R) ≤
        σ (ball (a j) (R * scale (fieldLap Q p) (n j))) := by
  obtain ⟨U, hDU, hU⟩ := h.smooth
  have hpU : p ∈ U := hDU (h.compact.isClosed.frontier_subset hp)
  have hL := (continuousOn_fieldLap hU).continuousAt (hU.1.mem_nhds hpU)
  have hV : {z | fieldLap Q p / 2 < fieldLap Q z} ∈ 𝓝 p :=
    hL.eventually_const_lt (half_lt_self hc)
  filter_upwards [eventually_chart_mem hc hn ha θ hV R,
    hn.eventually (eventually_gt_atTop 0)] with j hj hN
  set s := scale (fieldLap Q p) (n j)
  have hs : 0 < s := scale_pos hc hN
  have hDm := h.compact.measurableSet
  have hsub : ∀ Z ∈ ball (a j) (R * s), fieldLap Q p / 2 ≤ fieldLap Q Z := fun Z hZ ↦ by
    obtain ⟨z, rfl⟩ := (chartHomeo (a j) hs.ne' (θ j)).surjective Z
    have hz : z ∈ ball 0 R := (chart_mem_ball_iff (a j) hs (θ j) R z).1 hZ
    exact (hj z (mem_ball_zero_iff.1 hz).le).le
  rw [ENNReal.ofReal_mul (half_pos hc).le, mul_assoc, ← area_inter_ball_eq hDm (a j) hs (θ j) R,
    h.density, withDensity_apply _ measurableSet_ball,
    Measure.restrict_restrict measurableSet_ball, inter_comm D, ← setLIntegral_const]
  exact setLIntegral_mono' (measurableSet_ball.inter hDm) fun z hz ↦
    ENNReal.ofReal_le_ofReal (hsub z hz.1)

/-- (437-440), along `n j → ∞`: if `|S_I ∩ B_R| > 0`, then for large `j`
`σ(B_{R s}(a)) ≥ (c/2) s² |D_N ∩ B_R| > 0`, with open discs as in the source. -/
theorem sigma_ball_ge_along (h : LocalDroplet Q σ D) (hp : p ∈ frontier D)
    (hc : 0 < fieldLap Q p) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ)
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S))
    {R : ℝ} (hR : 0 < area (strip S ∩ ball 0 R)) :
    ∀ᶠ j in atTop,
      ENNReal.ofReal (fieldLap Q p / 2 * scale (fieldLap Q p) (n j) ^ 2) *
          area (rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j) ∩ ball 0 R) ≤
        σ (ball (a j) (R * scale (fieldLap Q p) (n j))) ∧
      0 < ENNReal.ofReal (fieldLap Q p / 2 * scale (fieldLap Q p) (n j) ^ 2) *
          area (rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j) ∩ ball 0 R) := by
  filter_upwards [sigma_ball_ge_of_tendsto h hp hc hn ha θ R,
    eventually_area_inter_ball_pos harea hR, hn.eventually (eventually_gt_atTop 0)]
    with j h1 h2 hN
  have hs := scale_pos hc hN
  exact ⟨h1, ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' h2.ne'⟩

/-- The bound of `sigma_ball_ge_along` for closed discs. -/
theorem sigma_closedBall_ge_along (h : LocalDroplet Q σ D) (hp : p ∈ frontier D)
    (hc : 0 < fieldLap Q p) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 p)) (θ : ℕ → ℝ)
    (harea : ConvergesInArea
      (fun j ↦ rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j)) (strip S))
    {R : ℝ} (hR : 0 < area (strip S ∩ ball 0 R)) :
    ∀ᶠ j in atTop,
      ENNReal.ofReal (fieldLap Q p / 2 * scale (fieldLap Q p) (n j) ^ 2) *
          area (rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j) ∩ ball 0 R) ≤
        σ (closedBall (a j) (R * scale (fieldLap Q p) (n j))) ∧
      0 < ENNReal.ofReal (fieldLap Q p / 2 * scale (fieldLap Q p) (n j) ^ 2) *
          area (rescaledSet D (a j) (scale (fieldLap Q p) (n j)) (θ j) ∩ ball 0 R) :=
  (sigma_ball_ge_along h hp hc hn ha θ harea hR).mono fun _ hj ↦
    ⟨hj.1.trans (measure_mono ball_subset_closedBall), hj.2⟩

end AKMW.Limit

end
