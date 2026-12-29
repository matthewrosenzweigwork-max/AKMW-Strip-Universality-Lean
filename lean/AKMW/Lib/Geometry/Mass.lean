module

public import AKMW.Lib.Potential.Droplet
public import AKMW.Lib.Geometry.LocalBranch
public import AKMW.Lib.Limit.Support

/-!
# Mass of the equilibrium measure near a boundary point (257-258, 672-676)

Near `p`, `σ` is `ΔQ dA` on `D`, and `ΔQ` is close to `c = ΔQ(p) > 0`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal

public section

namespace AKMW.Geometry

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p : ℂ}

/-- Near `p`, `σ(S)` is comparable to `c · area (D ∩ S)`, with constants close to `1`. -/
theorem sigma_bounds (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (hp : p ∈ frontier D)
    (hc : 0 < fieldLap Q p) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ S : Set ℂ, MeasurableSet S → S ⊆ ball p ρ →
      ENNReal.ofReal ((1 - ε) * fieldLap Q p) * area (D ∩ S) ≤ σ S ∧
      σ S ≤ ENNReal.ofReal ((1 + ε) * fieldLap Q p) * area (D ∩ S) := by
  obtain ⟨U, hpU, hU, -, hσ, -⟩ := Potential.density_near_point hset hp hc
  have hL := (Limit.continuousOn_fieldLap hU).continuousAt (hU.1.mem_nhds hpU)
  obtain ⟨ρ, hρ, h⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.1.mem_nhds hpU)
    (hL.eventually (Metric.ball_mem_nhds _ (mul_pos hε hc))))
  refine ⟨ρ, hρ, fun S hS hSρ ↦ ?_⟩
  have hSU : S ⊆ U := fun z hz ↦ (h (hSρ hz)).1
  have hb : ∀ z ∈ S, (1 - ε) * fieldLap Q p ≤ fieldLap Q z ∧
      fieldLap Q z ≤ (1 + ε) * fieldLap Q p := by
    intro z hz
    have h1 : dist (fieldLap Q z) (fieldLap Q p) < ε * fieldLap Q p := (h (hSρ hz)).2
    rw [Real.dist_eq, abs_lt] at h1
    constructor <;> linarith [h1.1, h1.2]
  have h1 : σ S = ∫⁻ z in S, ENNReal.ofReal (fieldLap Q z) ∂area.restrict (D ∩ U) := by
    rw [← withDensity_apply _ hS, ← hσ, Measure.restrict_apply hS, inter_eq_self_of_subset_left hSU]
  have h2 : area.restrict (D ∩ U) S = area (D ∩ S) := by
    rw [Measure.restrict_apply hS]
    congr 1; ext z
    exact ⟨fun hz ↦ ⟨hz.2.1, hz.1⟩, fun hz ↦ ⟨hz.2, hz.1, hSU hz.2⟩⟩
  rw [h1, ← h2, ← setLIntegral_const, ← setLIntegral_const]
  exact ⟨setLIntegral_mono' hS fun z hz ↦ ENNReal.ofReal_le_ofReal (hb z hz).1,
    setLIntegral_mono' hS fun z hz ↦ ENNReal.ofReal_le_ofReal (hb z hz).2⟩

/-- If `p ∈ supp σ`, then `D` has positive area near `p` (672-676), in both settings. -/
theorem area_pos_of_mem_support (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hs : p ∈ σ.support) (hc : 0 < fieldLap Q p) {r : ℝ} (hr : 0 < r) :
    0 < area (D ∩ ball p r) := by
  obtain ⟨ρ, hρ, h⟩ := sigma_bounds hset hp hc one_pos
  rw [pos_iff_ne_zero]
  intro h0
  have hm : 0 < min ρ r := by positivity
  have h1 := (h (ball p (min ρ r)) measurableSet_ball (ball_subset_ball (min_le_left _ _))).2
  have h2 : area (D ∩ ball p (min ρ r)) = 0 :=
    measure_mono_null (inter_subset_inter_right _ (ball_subset_ball (min_le_right _ _))) h0
  rw [h2, mul_zero] at h1
  exact absurd h1 (not_le.2 ((Measure.mem_support_iff_forall _).1 hs _ (ball_mem_nhds p hm)))

/-- (257-258) Under the arcs hypothesis `|D ∩ B_r(p)| > 0` for every `r > 0`. -/
theorem area_pos_of_branch {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ} (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) {r : ℝ} (hr : 0 < r) :
    0 < area (D ∩ ball p r) := by
  obtain ⟨hτ, -, r₀, -, h⟩ := exists_localBranch hD hB
  have hr₀ := h.pos
  obtain ⟨η₁, h1, h2⟩ := h.flat_left.abs_le one_pos
  obtain ⟨η₂, h3, h4⟩ := h.flat_right.abs_le one_pos
  obtain ⟨y, hy0, hy⟩ : ∃ y, 0 < y ∧ y < min (min η₁ η₂) (min (r₀ / 2) (r / 2)) :=
    exists_between (by positivity)
  have b1 : y < η₁ := hy.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have b2 : y < η₂ := hy.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have b3 : y < r₀ / 2 := hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have b4 : y < r / 2 := hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have a1 := abs_le.1 (h2 y ⟨hy0.le, b1.le⟩)
  have a2 := abs_le.1 (h4 y ⟨hy0.le, b2.le⟩)
  have hlt := h.lt y ⟨hy0, by linarith⟩
  set w : ℂ := (((fm y + fp y) / 2 : ℝ) : ℂ) + y * I with hw
  have hre : w.re = (fm y + fp y) / 2 := by simp [hw]
  have him : w.im = y := by simp [hw]
  have hn : ‖w‖ ≤ 2 * y := by
    refine (norm_le_abs_re_add_abs_im w).trans ?_
    rw [hre, him, abs_of_pos hy0]
    have : |(fm y + fp y) / 2| ≤ y := abs_le.2 ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩
    linarith
  have hint := h.mem_interior (w := w) (by linarith) (by rw [him]; exact hy0)
    (by rw [hre, him]; linarith) (by rw [hre, him]; linarith)
  have h5 : p + τ * w ∈ interior D := by
    have h6 := (frame p τ hτ).toHomeomorph.preimage_interior D
    have h7 : w ∈ interior (frame p τ hτ ⁻¹' D) := hint
    exact (Set.ext_iff.1 h6 w).2 h7
  have hO : IsOpen (interior D ∩ ball p r) := isOpen_interior.inter isOpen_ball
  exact (Limit.area_pos_of_isOpen hO ⟨_, h5, by rw [mem_ball, dist_frame_tip hτ]; linarith⟩).trans_le
    (measure_mono (inter_subset_inter_left _ interior_subset))

theorem isClosed_of_setting (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) : IsClosed D := by
  rcases hset with h | h
  · rw [h.droplet]; exact Measure.isClosed_support
  · exact h.compact.isClosed

/-- N08 (257-258). -/
theorem mem_support_of_branch (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p) {τ : ℂ} {fm fp : ℝ → ℝ} {y₀ : ℝ}
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) : p ∈ σ.support := by
  obtain ⟨ρ, hρ, h⟩ := sigma_bounds hset hp hc (half_pos one_pos)
  rw [Measure.mem_support_iff_forall]
  intro V hV
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  have hm : 0 < min ρ r := by positivity
  have h1 := (h (ball p (min ρ r)) measurableSet_ball (ball_subset_ball (min_le_left _ _))).1
  refine lt_of_lt_of_le ?_ (h1.trans (measure_mono
    ((ball_subset_ball (min_le_right _ _)).trans hrV)))
  exact ENNReal.mul_pos (by simpa using by linarith)
    (area_pos_of_branch (isClosed_of_setting hset) hB hm).ne'

end AKMW.Geometry

end
