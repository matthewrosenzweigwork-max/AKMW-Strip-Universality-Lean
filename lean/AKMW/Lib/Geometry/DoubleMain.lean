module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import AKMW.Lib.Geometry.Double
public import AKMW.Lib.Geometry.LocalBranch

/-!
# Double points satisfy the arcs hypothesis (665-676)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Geometry

variable {D : Set ℂ} {p τ : ℂ} {F₁ F₂ : ℝ → ℝ}

/-- Null sets are preserved by the frames. -/
theorem area_preimage_frame (hτ : ‖τ‖ = 1) {S : Set ℂ} (hS : area S = 0) :
    area ((fun w ↦ p + τ * w) ⁻¹' S) = 0 := by
  have h := Limit.area_preimage_chart p one_ne_zero (arg τ) hS
  have h2 : chart p 1 (arg τ) = fun w ↦ p + τ * w := by
    funext w
    have := norm_mul_exp_arg_mul_I τ
    rw [hτ, ofReal_one, one_mul] at this
    rw [chart, this]; simp
  rwa [h2] at h

/-- A set with at most one point on every horizontal line is a null set. -/
theorem area_eq_zero_of_slices {S : Set ℂ} (hS : MeasurableSet S)
    (h : ∀ z ∈ S, ∀ w ∈ S, z.im = w.im → z.re = w.re) : area S = 0 := by
  rw [Limit.area_apply_eq_zero]
  have hm : MeasurableSet (measurableEquivRealProd.symm ⁻¹' S) :=
    measurableEquivRealProd.symm.measurable hS
  rw [← (volume_preserving_equiv_real_prod.symm).measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_apply_symm hm, lintegral_eq_zero_iff' (measurable_measure_prodMk_right hm).aemeasurable]
  refine .of_forall fun y ↦ ?_
  refine Set.Subsingleton.measure_zero (fun x hx x' hx' ↦ ?_) _
  have h1 := h _ hx _ hx'
  simpa [measurableEquivRealProd_symm_apply] using h1

/-- Two analytic graphs tangent to the vertical, `F₁ < F₂` for `y > 0`, form a pair of arcs. -/
theorem exists_isArcPair (h1 : AnalyticAt ℝ F₁ 0) (h2 : AnalyticAt ℝ F₂ 0) (z1 : F₁ 0 = 0)
    (z2 : F₂ 0 = 0) (d1 : deriv F₁ 0 = 0) (d2 : deriv F₂ 0 = 0)
    (hlt : ∀ᶠ y in 𝓝[>] 0, F₁ y < F₂ y) : ∃ y₀ > 0, ∀ y₁ ∈ Ioc 0 y₀, IsArcPair F₁ F₂ y₁ := by
  obtain ⟨ε, hε, hA⟩ := Metric.eventually_nhds_iff.1
    (h1.eventually_analyticAt.and h2.eventually_analyticAt)
  obtain ⟨u, hu, hlt⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hlt
  refine ⟨min (ε / 2) u, lt_min (by positivity) hu, fun y₁ hy₁ ↦ ?_⟩
  have hs : ∀ y ∈ Ico 0 y₁, AnalyticAt ℝ F₁ y ∧ AnalyticAt ℝ F₂ y := fun y hy ↦ hA (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
    have := hy.2.trans_le (hy₁.2.trans (min_le_left _ _)); linarith)
  exact ⟨hy₁.1, fun y hy ↦ (hs y hy).1.contDiffAt.contDiffWithinAt,
    fun y hy ↦ (hs y hy).2.contDiffAt.contDiffWithinAt, z1, z2,
    (h1.differentiableAt.hasDerivAt.congr_deriv d1).hasDerivWithinAt,
    (h2.differentiableAt.hasDerivAt.congr_deriv d2).hasDerivWithinAt,
    fun y hy ↦ hlt ⟨hy.1, hy.2.trans_le (hy₁.2.trans (min_le_right _ _))⟩⟩

theorem analyticAt_neg_comp_neg {F : ℝ → ℝ} (h : AnalyticAt ℝ F 0) :
    AnalyticAt ℝ (fun y ↦ -F (-y)) 0 := by
  have h1 : AnalyticAt ℝ (fun y : ℝ ↦ -y) 0 := by fun_prop
  have h2 : AnalyticAt ℝ F (-0) := by simpa using h
  exact (AnalyticAt.fun_comp h2 h1).neg

theorem deriv_neg_comp_neg (F : ℝ → ℝ) (y : ℝ) : deriv (fun y ↦ -F (-y)) y = deriv F (-y) := by
  rw [deriv.fun_neg, deriv_comp_neg, neg_neg]

/-- (672-676) If the graphs coincided at heights accumulating at `0`, they would coincide near `0`
and `D` would have zero area near `p`. -/
theorem eventually_ne_of_area (hD : IsClosed D) (hτ : ‖τ‖ = 1) (h1 : AnalyticAt ℝ F₁ 0)
    (h2 : AnalyticAt ℝ F₂ 0) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ w : ℂ, ‖w‖ < ρ → (p + τ * w ∈ D ↔ F₁ w.im ≤ w.re ∧ w.re ≤ F₂ w.im))
    (harea : ∀ r > 0, 0 < area (D ∩ ball p r)) : ∀ᶠ y in 𝓝[≠] 0, F₂ y - F₁ y ≠ 0 := by
  refine (h2.sub h1).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h0 ↦ ?_
  obtain ⟨ε, hε, h0⟩ := Metric.eventually_nhds_iff.1 h0
  have hr : 0 < min ρ ε := by positivity
  refine (harea _ hr).ne' ?_
  have hS : area ((fun w ↦ p + τ * w) ⁻¹' (D ∩ ball p (min ρ ε))) = 0 := by
    refine area_eq_zero_of_slices ((hD.measurableSet.inter measurableSet_ball).preimage
      (by fun_prop)) ?_
    have key : ∀ z ∈ (fun w ↦ p + τ * w) ⁻¹' (D ∩ ball p (min ρ ε)), z.re = F₁ z.im := by
      rintro z ⟨hz1, hz2⟩
      have hz2 : ‖z‖ < min ρ ε := by rwa [mem_ball, dist_frame_tip hτ] at hz2
      obtain ⟨a1, a2⟩ := (h z (hz2.trans_le (min_le_left _ _))).1 hz1
      have a3 := h0 (y := z.im) (by
        rw [Real.dist_eq, sub_zero]
        exact ((abs_im_le_norm z).trans_lt hz2).trans_le (min_le_right _ _))
      simp only [Pi.sub_apply] at a3
      linarith
    intro z hz w hw hzw
    rw [key z hz, key w hw, hzw]
  have hτ' : ‖conj τ‖ = 1 := by rw [norm_conj, hτ]
  have h3 := area_preimage_frame (p := -(conj τ * p)) hτ' hS
  convert h3 using 2
  ext Z
  have h4 : τ * conj τ = 1 := by rw [mul_conj, normSq_eq_norm_sq, hτ]; simp
  have h5 : p + τ * (-(conj τ * p) + conj τ * Z) = Z := by linear_combination (Z - p) * h4
  simp only [mem_preimage, h5]

/-- N22, double points (665-676): both local branches. -/
theorem doublePoint_hasTwoBranches (hD : IsClosed D) (h : IsDoublePoint D p)
    (harea : ∀ r > 0, 0 < area (D ∩ ball p r)) :
    ∃ (τ : ℂ) (fm fp gm gp : ℝ → ℝ) (y₀ y₁ : ℝ), ‖τ‖ = 1 ∧ IsArcPair fm fp y₀ ∧
      IsArcPair gm gp y₁ ∧ ∃ r > 0,
        D ∩ ball p r = ({p} ∪ branch p τ fm fp y₀ ∪ branch p (-τ) gm gp y₁) ∩ ball p r := by
  obtain ⟨τ, hτ, F₁, F₂, a1, a2, z1, z2, d1, d2, hle, ρ, hρ, hF⟩ := doublePoint_structure h
  have hne := eventually_ne_of_area hD hτ a1 a2 hρ hF harea
  have hlt : ∀ᶠ y in 𝓝[≠] 0, F₁ y < F₂ y := by
    filter_upwards [hne, nhdsWithin_le_nhds hle] with y h1 h2
    exact lt_of_le_of_ne h2 fun h3 ↦ h1 (by rw [h3, sub_self])
  have hlt1 : ∀ᶠ y in 𝓝[>] (0 : ℝ), F₁ y < F₂ y :=
    hlt.filter_mono
    (nhdsWithin_mono 0 (s := Ioi (0 : ℝ)) (t := {0}ᶜ) fun y hy ↦ ne_of_gt hy)
  have hlt2 : ∀ᶠ y in 𝓝[>] (0 : ℝ), -F₂ (-y) < -F₁ (-y) := by
    have hT : Tendsto (fun y : ℝ ↦ -y) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (continuous_neg (G := ℝ)).tendsto 0
        rw [neg_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        have hy : 0 < y := hy
        exact (neg_lt_zero.2 hy).ne
    filter_upwards [hT.eventually hlt] with y hy
    linarith
  obtain ⟨y₀, hy₀, hP⟩ := exists_isArcPair a1 a2 z1 z2 d1 d2 hlt1
  obtain ⟨y₁, hy₁, hP'⟩ := exists_isArcPair (analyticAt_neg_comp_neg a2) (analyticAt_neg_comp_neg a1)
    (by simp [z2]) (by simp [z1]) (by rw [deriv_neg_comp_neg, neg_zero, d2])
    (by rw [deriv_neg_comp_neg, neg_zero, d1]) hlt2
  refine ⟨τ, F₁, F₂, fun y ↦ -F₂ (-y), fun y ↦ -F₁ (-y), y₀, y₁, hτ, hP y₀ ⟨hy₀, le_rfl⟩,
    hP' y₁ ⟨hy₁, le_rfl⟩, min ρ (min y₀ y₁), by positivity, ?_⟩
  ext Z
  refine and_congr_left fun hZ ↦ ?_
  obtain ⟨w, rfl⟩ := exists_frame (p := p) hτ Z
  rw [mem_ball, dist_frame_tip hτ] at hZ
  have hi := abs_lt.1 ((abs_im_le_norm w).trans_lt hZ)
  have b1 : min ρ (min y₀ y₁) ≤ y₀ := (min_le_right _ _).trans (min_le_left _ _)
  have b2 : min ρ (min y₀ y₁) ≤ y₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hw0 : p + τ * w ∈ ({p} : Set ℂ) ↔ w = 0 := by
    rw [mem_singleton_iff, ← dist_eq_zero, dist_frame_tip hτ, norm_eq_zero]
  rw [mem_union, mem_union, hw0, frame_mem_branch hτ, frame_mem_branch_neg hτ,
    hF w (hZ.trans_le (min_le_left _ _)), neg_neg, neg_le_neg_iff, neg_le_neg_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy w.im 0 with h3 | h3 | h3
    · exact Or.inr ⟨by linarith, by linarith [hi.1], h2, h1⟩
    · rw [h3, z1] at h1
      rw [h3, z2] at h2
      exact Or.inl (Or.inl (Complex.ext (le_antisymm h2 h1) h3))
    · exact Or.inl (Or.inr ⟨h3, by linarith [hi.2], h1, h2⟩)
  · rintro ((rfl | ⟨-, -, h1, h2⟩) | ⟨-, -, h1, h2⟩)
    · simp [z1, z2]
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h1⟩

end AKMW.Geometry

end
