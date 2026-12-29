module

public import AKMW.Lib.Potential.Droplet

/-!
# Printed intermediate claims in the proof of `lem:density`

* `droplet_harmonic_off` (942): `Q̂` is harmonic in `Dᶜ`.
* `jensen_display` (919-932): the display `eq:jensen`, with its middle term, the equality with the
  circle average, and the bound `C r²`, uniform near `∂D`.
* `weak_hessian_eq` (937-941): `D² Q̂ = D² Q` almost everywhere on `D` near `∂D`, for the weak
  second derivatives of `Q̂`.
-/

open MeasureTheory Filter Topology Set Metric Complex TopologicalSpace
open scoped ENNReal NNReal ContDiff Distributions

public section

namespace AKMW.Potential

open TauCeti

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D U : Set ℂ}

/-! ### Harmonicity off the droplet (942) -/

/-- `Q̂` is harmonic off the support of the minimizer. -/
theorem IsMinimizer.harmonicOnNhd_compl_support (h : IsMinimizer Q σ) :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ (hatQ Q σ z).toReal) σ.supportᶜ := by
  have := h.prob
  have he : (fun z ↦ (hatQ Q σ z).toReal) = realHat Q σ := funext h.toReal_hatQ
  have hO : IsOpen σ.supportᶜ := Measure.isClosed_support.isOpen_compl
  have h0 : σ.restrict σ.supportᶜ = 0 := Measure.restrict_eq_zero.2 Measure.measure_compl_support
  have hcont : ContinuousOn (realHat Q σ) σ.supportᶜ :=
    h.continuousOn_realHat hO (C := 0) (by rw [h0]; exact Measure.zero_le _)
  rw [he]
  refine (harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume) (Ω := ⟨σ.supportᶜ, hO⟩) hcont).2
    (weaklyHarmonicOn_iff.2 ⟨h.locallyIntegrable.locallyIntegrableOn _, fun φ ↦ ?_⟩)
  have h1 := h.integral_mul_laplacian φ.contDiff φ.hasCompactSupport
  have h2 : ∫ z, φ z ∂σ = 0 := by
    refine integral_eq_zero_of_ae ((ae_mem_support σ).mono fun z hz ↦ ?_)
    exact image_eq_zero_of_notMem_tsupport fun hzt ↦ φ.tsupport_subset hzt hz
  rw [h2, mul_zero] at h1
  rw [← h1]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [smul_eq_mul, mul_comm]

/-- Line 942: in the unrestricted setting `Q̂` is harmonic in `Dᶜ`. -/
theorem droplet_harmonic_off (h : FreeSetting Q σ D) :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ (hatQ Q σ z).toReal) Dᶜ := by
  rw [h.droplet]
  exact h.isMinimizer.harmonicOnNhd_compl_support

/-! ### The display `eq:jensen` (919-932) -/

/-- The middle term of `eq:jensen` equals the circle average minus the value at the center. -/
theorem IsMinimizer.integral_log_eq_circleAverage_sub (h : IsMinimizer Q σ) (c : ℂ) {R : ℝ}
    (hR : 0 < R) : 2 * ∫ w in ball c R, Real.log (R / ‖w - c‖) ∂σ =
      Real.circleAverage (realHat Q σ) c R - realHat Q σ c := by
  have := h.prob
  obtain ⟨h1, h2⟩ := h.circleAverage_eq c hR
  have h3 : ∫ w in ball c R, Real.log (R / ‖w - c‖) ∂σ =
      ∫ w, (Real.log (max R ‖c - w‖) - Real.log ‖c - w‖) ∂σ := by
    rw [← integral_indicator measurableSet_ball]
    have h5 : ∀ᵐ w ∂σ, w ≠ c := by rw [ae_iff]; simpa using h.finiteEnergy.noAtom c
    refine integral_congr_ae (h5.mono fun w hw ↦ ?_)
    have h6 : 0 < ‖c - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hw.symm)
    simp only
    by_cases h7 : w ∈ ball c R
    · rw [indicator_of_mem h7]
      rw [mem_ball, dist_comm, dist_eq_norm] at h7
      rw [max_eq_left h7.le, norm_sub_rev w c, Real.log_div hR.ne' h6.ne']
    · rw [indicator_of_notMem h7]
      rw [mem_ball, dist_comm, dist_eq_norm, not_lt] at h7
      rw [max_eq_right h7, sub_self]
  rw [h3, integral_sub h1 (h.integrable_log c), h2, realHat]
  ring

/-- The last inequality of `eq:jensen`, uniformly near a point where `Q` is `C²`. -/
theorem IsMinimizer.exists_circleAverage_sub_le (h : IsMinimizer Q σ) (hC : IsC2On Q U) {p : ℂ}
    (hp : p ∈ U) : ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ, ∀ z₀ ∈ ball p δ, z₀ ∈ σ.support → ∀ r, 0 < r → r < δ →
      Real.circleAverage (realHat Q σ) z₀ (2 * r) - realHat Q σ z₀ ≤ K * r ^ 2 := by
  obtain ⟨δ, hδ, hsub, K, hK, hT⟩ := exists_taylor_bound hC.1 hC.2.2 hp
  refine ⟨δ / 4, by positivity, 4 * K, fun z₀ hz₀ hs r hr hrδ ↦ ?_⟩
  have hz₀' : z₀ ∈ ball p (δ / 2) := ball_subset_ball (by linarith) hz₀
  have hz₀'' : z₀ ∈ ball p δ := ball_subset_ball (by linarith) hz₀
  have h1 : realHat Q σ z₀ = (Q z₀).toReal := by
    rw [← h.hatQ_eq_of_mem (IsC2On.upperSemicontinuousAt hC (hsub hz₀'')) hs, h.toReal_hatQ]
  have h3 : Real.circleAverage (realHat Q σ) z₀ (2 * r) ≤ Real.circleAverage
      (fun z ↦ ((Q z₀).toReal + K * (2 * r) ^ 2) +
        fderiv ℝ (fun z ↦ (Q z).toReal) z₀ (z - z₀)) z₀ (2 * r) := by
    refine Real.circleAverage_mono (h.circleIntegrable z₀ (by positivity)) ?_ fun z hz ↦ ?_
    · refine ContinuousOn.circleIntegrable' (Continuous.continuousOn ?_)
      fun_prop
    · rw [abs_of_pos (by positivity), mem_sphere, dist_eq_norm] at hz
      have h4 : z ∈ ball p δ := by
        rw [mem_ball] at hz₀ ⊢
        have h5 := dist_triangle z z₀ p
        rw [dist_eq_norm z z₀, hz] at h5
        linarith
      have h6 := hT z₀ hz₀' z (by rw [hz]; linarith)
      have h7 : realHat Q σ z ≤ (Q z).toReal := by
        have h8 := h.hatQ_le (IsC2On.upperSemicontinuousAt hC (hsub h4))
        rwa [h.hatQ_eq, ← IsC2On.coe_toReal hC (hsub h4), EReal.coe_le_coe_iff] at h8
      rw [hz] at h6
      linarith
  rw [circleAverage_affine] at h3
  rw [h1]
  linarith

/-- The last inequality of `eq:jensen`, uniformly near a compact set where `Q` is `C²`. -/
theorem IsMinimizer.exists_circleAverage_sub_le_of_isCompact (h : IsMinimizer Q σ)
    (hC : IsC2On Q U) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, ∀ z₀ ∈ V, z₀ ∈ σ.support →
      ∀ r, 0 < r → r < r₀ →
        Real.circleAverage (realHat Q σ) z₀ (2 * r) - realHat Q σ z₀ ≤ C * r ^ 2 := by
  refine hK.induction_on (p := fun s ↦ ∃ V, IsOpen V ∧ s ⊆ V ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ,
    ∀ z₀ ∈ V, z₀ ∈ σ.support → ∀ r, 0 < r → r < r₀ →
      Real.circleAverage (realHat Q σ) z₀ (2 * r) - realHat Q σ z₀ ≤ C * r ^ 2) ?_ ?_ ?_ ?_
  · exact ⟨∅, isOpen_empty, subset_rfl, 1, one_pos, 0, fun _ h0 ↦ h0.elim⟩
  · rintro s t hst ⟨V, hV, htV, h1⟩
    exact ⟨V, hV, hst.trans htV, h1⟩
  · rintro s t ⟨V, hV, hsV, r₁, hr₁, C₁, h1⟩ ⟨W, hW, htW, r₂, hr₂, C₂, h2⟩
    refine ⟨V ∪ W, hV.union hW, union_subset_union hsV htW, min r₁ r₂, lt_min hr₁ hr₂, max C₁ C₂,
      fun z₀ hz hs r hr hrr ↦ ?_⟩
    rcases hz with hz | hz
    · exact (h1 z₀ hz hs r hr (hrr.trans_le (min_le_left _ _))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg r))
    · exact (h2 z₀ hz hs r hr (hrr.trans_le (min_le_right _ _))).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg r))
  · intro p hp
    obtain ⟨δ, hδ, C, h1⟩ := h.exists_circleAverage_sub_le hC (hKU hp)
    exact ⟨ball p δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hδ), ball p δ, isOpen_ball,
      subset_rfl, δ, hδ, C, h1⟩

/-- Lines 919-932, the display `eq:jensen`. For every center `z₀` and radius `r`,
`2 log 2 σ(B_r(z₀)) ≤ 2 ∫_{|w - z₀| < 2r} log (2r / |w - z₀|) dσ(w)`, and the right side equals the
average of `Q̂` over the circle of radius `2r` minus `Q̂(z₀)`; for `z₀ ∈ D` near `∂D` and small `r`,
uniformly in `z₀`, this is at most `C r²`. -/
theorem jensen_display (h : FreeSetting Q σ D) :
    (∀ (z₀ : ℂ) (r : ℝ), 0 < r →
      2 * Real.log 2 * σ.real (ball z₀ r) ≤
          2 * ∫ w in ball z₀ (2 * r), Real.log (2 * r / ‖w - z₀‖) ∂σ ∧
        2 * ∫ w in ball z₀ (2 * r), Real.log (2 * r / ‖w - z₀‖) ∂σ =
          1 / (2 * Real.pi) * (∫ θ in (0 : ℝ)..2 * Real.pi,
            (hatQ Q σ (z₀ + 2 * r * cexp (θ * I))).toReal) - (hatQ Q σ z₀).toReal) ∧
    ∃ V, IsOpen V ∧ frontier D ⊆ V ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, ∀ z₀ ∈ D ∩ V,
      ∀ r : ℝ, 0 < r → r < r₀ →
        1 / (2 * Real.pi) * (∫ θ in (0 : ℝ)..2 * Real.pi,
          (hatQ Q σ (z₀ + 2 * r * cexp (θ * I))).toReal) - (hatQ Q σ z₀).toReal ≤ C * r ^ 2 := by
  have hm := h.isMinimizer
  have := hm.prob
  have havg : ∀ (z₀ : ℂ) (r : ℝ), 1 / (2 * Real.pi) * (∫ θ in (0 : ℝ)..2 * Real.pi,
      (hatQ Q σ (z₀ + 2 * r * cexp (θ * I))).toReal) - (hatQ Q σ z₀).toReal =
      Real.circleAverage (realHat Q σ) z₀ (2 * r) - realHat Q σ z₀ := by
    intro z₀ r
    rw [Real.circleAverage_def, smul_eq_mul, one_div, hm.toReal_hatQ]
    congr 2
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [hm.toReal_hatQ, circleMap]
    push_cast
    rfl
  constructor
  · intro z₀ r hr
    have h1 := hm.integral_log_eq_circleAverage_sub z₀ (R := 2 * r) (by positivity)
    refine ⟨?_, by rw [havg, h1]⟩
    rw [h1]
    refine le_trans ?_ (hm.jensen z₀ hr)
    have h2 : 0 ≤ 2 * Real.log 2 := by positivity
    exact mul_le_mul_of_nonneg_left (measureReal_mono ball_subset_closedBall) h2
  · obtain ⟨U, hU, hC⟩ := h.smooth
    have hK : IsCompact (frontier D) := by
      rw [h.droplet]
      exact hm.compact.of_isClosed_subset isClosed_frontier
        Measure.isClosed_support.frontier_subset
    obtain ⟨V, hV, hKV, r₀, hr₀, C, h1⟩ := hm.exists_circleAverage_sub_le_of_isCompact hC hK hU
    refine ⟨V, hV, hKV, r₀, hr₀, C, fun z₀ hz r hr hrr ↦ ?_⟩
    rw [havg]
    exact h1 z₀ hz.2 (h.droplet ▸ hz.1) r hr hrr

/-! ### Second derivatives on the droplet (937-941) -/

/-- Lines 937-941 for a general region: any weak derivative `H` of the gradient of `Q̂` agrees almost
everywhere with `D² Q` where `Q̂ = Q`. -/
theorem weak_hessian_eq_of_eq {W : Opens ℂ} (hC : IsC2On Q W)
    (hq : ContDiffOn ℝ 1 (fun z ↦ (hatQ Q σ z).toReal) W) {H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (hH : HasWeakFDerivOn volume W (fderiv ℝ fun z ↦ (hatQ Q σ z).toReal) H) :
    ∀ᵐ z ∂(volume : Measure ℂ).restrict W, hatQ Q σ z = Q z →
      fderiv ℝ (fun w ↦ (hatQ Q σ w).toReal) z = fderiv ℝ (fun w ↦ (Q w).toReal) z ∧
        H z = fderiv ℝ (fderiv ℝ fun w ↦ (Q w).toReal) z := by
  have hO : IsOpen (W : Set ℂ) := W.isOpen
  have hQ1 : ContDiffOn ℝ 1 (fderiv ℝ fun w ↦ (Q w).toReal) W :=
    hC.2.2.fderiv_of_isOpen hO (by norm_num)
  have key : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {u : ℂ → F},
      ContDiffOn ℝ 1 u W → HasWeakFDerivOn volume W u (fderiv ℝ u) := fun hu ↦
    hasWeakFDerivOn_of_differentiableOn
      ((hu.continuousOn_fderiv_of_isOpen hO le_rfl).locallyIntegrableOn hO.measurableSet)
      fun x hx ↦ (hu.contDiffAt (hO.mem_nhds hx)).differentiableAt (by norm_num)
  have h1 := (key hq).ae_eq_on_eq (key (hC.2.2.of_le (by norm_num)))
  have h2 := hH.ae_eq_on_eq (key hQ1)
  filter_upwards [h1, h2] with z h3 h4 h5
  have h6 := h3 (by rw [h5])
  exact ⟨h6, h4 h6⟩

/-- The gradient of `Q̂` has a weak derivative on relatively compact parts of the region where `Q`
is `C²` (930-935). -/
theorem IsMinimizer.exists_weak_hessian (h : IsMinimizer Q σ) (hC : IsC2On Q U) {W : Opens ℂ}
    (hWc : IsCompact (closure (W : Set ℂ))) (hWU : closure (W : Set ℂ) ⊆ U) :
    ContDiffOn ℝ 1 (fun z ↦ (hatQ Q σ z).toReal) W ∧
      ∃ H, HasWeakFDerivOn volume W (fderiv ℝ fun z ↦ (hatQ Q σ z).toReal) H := by
  have := h.prob
  have he : (fun z ↦ (hatQ Q σ z).toReal) = realHat Q σ := funext h.toReal_hatQ
  rw [he]
  obtain ⟨V, hVo, hWV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hWc hC.1 hWU
  obtain ⟨C, hCV⟩ := h.exists_restrict_le hC hVc hVU
  have hCV' : σ.restrict V ≤ C • volume :=
    (Measure.restrict_mono subset_closure le_rfl).trans hCV
  have hVb := hVc.isBounded.subset subset_closure
  have h1 := (h.holder hVo hVb hCV' W.isOpen hWV).1
  obtain ⟨f, hfm, hf0, hfC, hfV, hf⟩ := exists_density hVo.measurableSet hCV'
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨u, hu, -⟩ := h.exists_wkp (V := ⟨V, hVo⟩) (W := W) (p := 2) hVb hWV hfm hf0 hfC hfV hf
    (by norm_num) (by norm_num)
  have h2 : HasWeakFDerivOn volume W (realHat Q σ)
      (fun x ↦ innerSL ℝ (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x)) :=
    (Wkp.hasWeakFDerivOn_value (Wkp.lowerOrder 1 u)).congr_ae (by rwa [← Wkp.value_succ])
  have h3 := h2.ae_eq_fderiv
    ((h1.continuousOn_fderiv_of_isOpen W.isOpen le_rfl).locallyIntegrableOn W.isOpen.measurableSet)
    fun x hx ↦ (h1.contDiffAt (W.isOpen.mem_nhds hx)).differentiableAt (by norm_num)
  have h4 := (Wkp.hasWeakFDerivOn_iteratedGradient 0 u).clm_comp (innerSL ℝ (E := ℂ))
  exact ⟨h1, _, h4.congr_ae h3⟩

/-- Lines 937-941: near `∂D` the weak second derivative of `Q̂` exists, and
`D² Q̂ = D² Q` almost everywhere on `D`; the first derivatives agree there as well. -/
theorem weak_hessian_eq (h : FreeSetting Q σ D) :
    ∃ W : Opens ℂ, frontier D ⊆ W ∧ IsC2On Q W ∧
      ContDiffOn ℝ 1 (fun z ↦ (hatQ Q σ z).toReal) W ∧
      ∃ H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ,
        HasWeakFDerivOn volume W (fderiv ℝ fun z ↦ (hatQ Q σ z).toReal) H ∧
        ∀ᵐ z ∂area.restrict (D ∩ W),
          fderiv ℝ (fun w ↦ (hatQ Q σ w).toReal) z = fderiv ℝ (fun w ↦ (Q w).toReal) z ∧
            H z = fderiv ℝ (fderiv ℝ fun w ↦ (Q w).toReal) z := by
  have hm := h.isMinimizer
  obtain ⟨U, hU, hC⟩ := h.smooth
  have hK : IsCompact (frontier D) := by
    rw [h.droplet]
    exact hm.compact.of_isClosed_subset isClosed_frontier Measure.isClosed_support.frontier_subset
  obtain ⟨W, hWo, hKW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure hK hC.1 hU
  have hCW : IsC2On Q W := IsC2On.mono hC hWo (subset_closure.trans hWU)
  obtain ⟨hq, H, hH⟩ := hm.exists_weak_hessian hC (W := ⟨W, hWo⟩) hWc hWU
  refine ⟨⟨W, hWo⟩, hKW, hCW, hq, H, hH, ?_⟩
  have hD : MeasurableSet D := by
    rw [h.droplet]; exact Measure.isClosed_support.measurableSet
  have h1 := weak_hessian_eq_of_eq (W := ⟨W, hWo⟩) hCW hq hH
  rw [ae_area_restrict_iff]
  filter_upwards [ae_restrict_mem (hD.inter hWo.measurableSet),
    ae_restrict_of_ae_restrict_of_subset inter_subset_right h1] with z hz h2
  exact h2 ((h.density_on hCW).1 z hz)

end AKMW.Potential

end
