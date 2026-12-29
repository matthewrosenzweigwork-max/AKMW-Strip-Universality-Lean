module

public import AKMW.Lib.Potential.Regularity
public import AKMW.Lib.Potential.BoundedDensity
public import AKMW.Defs.FieldLap
public import TauCeti.Analysis.Sobolev.WeakDeriv.LevelSet.FDeriv
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace

/-!
# Coincidence of the second derivatives on the support (paper 937-944)

Weak derivatives of two functions agree almost everywhere where the functions agree. Applied to
`hatQ` and `Q` and to their gradients, this gives `dσ = 1_S ΔQ dA` where `Q` is `C²`, `S` being
the support of the minimizer.
-/

open MeasureTheory Filter Topology Set Metric Complex TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal ContDiff

public section

namespace AKMW.Potential

open TauCeti

variable {Q : ℂ → EReal} {σ : Measure ℂ} {U : Set ℂ}

/-- Two functions in `W^{2,p}` have the same weak Hessian almost everywhere where they agree. -/
theorem ae_iteratedGradient_eq {W : Opens ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u u' : Wkp (volume : Measure ℂ) W p 2) :
    ∀ᵐ x ∂(volume : Measure ℂ).restrict W, Wkp.value 2 u x = Wkp.value 2 u' x →
      Wkp.iteratedGradient 1 u x = Wkp.iteratedGradient 1 u' x := by
  have h1 := (Wkp.hasWeakFDerivOn_value (Wkp.lowerOrder 1 u)).ae_eq_on_eq
    (Wkp.hasWeakFDerivOn_value (Wkp.lowerOrder 1 u'))
  have h2 := (Wkp.hasWeakFDerivOn_iteratedGradient 0 u).ae_eq_on_eq
    (Wkp.hasWeakFDerivOn_iteratedGradient 0 u')
  filter_upwards [h1, h2] with x h3 h4 h5
  refine h4 ?_
  have h6 := h3 (by rw [← Wkp.value_succ, ← Wkp.value_succ]; exact h5)
  exact innerSL_inj.1 h6

/-- The density of the minimizer on a relatively compact part of a region where `Q` is `C²`. -/
theorem IsMinimizer.exists_density_contact (h : IsMinimizer Q σ) (hC : IsC2On Q U) {W : Set ℂ}
    (hWo : IsOpen W) (hWc : IsCompact (closure W)) (hWU : closure W ⊆ U) :
    ∃ f : ℂ → ℝ, Measurable f ∧ (∀ z, 0 ≤ f z) ∧
      σ.restrict W = (volume.restrict W).withDensity (fun z ↦ ENNReal.ofReal (f z)) ∧
      (∀ᵐ z ∂volume.restrict W, z ∈ σ.support →
        4 * Real.pi * f z = (Laplacian.laplacian fun w ↦ (Q w).toReal : ℂ → ℝ) z) ∧
      ∀ᵐ z ∂volume.restrict W, z ∉ σ.support → f z = 0 := by
  have := h.prob
  obtain ⟨V, hVo, hWV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hWc hC.1 hWU
  obtain ⟨C, hCV⟩ := h.exists_restrict_le hC hVc hVU
  have hCV' : σ.restrict V ≤ C • volume :=
    (Measure.restrict_mono subset_closure le_rfl).trans hCV
  obtain ⟨f, hfm, hf0, hfC, hfV, hf⟩ := exists_density hVo.measurableSet hCV'
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨u, hu, hut⟩ := h.exists_wkp (V := ⟨V, hVo⟩) (W := ⟨W, hWo⟩) (p := 2)
    (hVc.isBounded.subset subset_closure) hWV hfm hf0 hfC hfV hf (by norm_num) (by norm_num)
  obtain ⟨u', hu'⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (p := 2)
    (Omega := ⟨W, hWo⟩) 2 hC.1 hC.2.2 hWc subset_closure hWU
  have hWV' : W ⊆ V := subset_closure.trans hWV
  have hq : ContDiffOn ℝ 2 (fun w ↦ (Q w).toReal) W := hC.2.2.mono (subset_closure.trans hWU)
  have hut' := Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 u' (by exact_mod_cast hq) hu'
  have hres : σ.restrict W = (volume.restrict W).withDensity (fun z ↦ ENNReal.ofReal (f z)) := by
    rw [← restrict_withDensity hWo.measurableSet, ← hf, Measure.restrict_restrict hWo.measurableSet,
      inter_eq_left.2 hWV']
  refine ⟨f, hfm, hf0, hres, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem hWo.measurableSet, hu, hut, hu', hut',
      ae_iteratedGradient_eq u u'] with z hz h1 h2 h3 h4 h5 hs
    have hzU : z ∈ U := hWU (subset_closure hz)
    have h6 : realHat Q σ z = (Q z).toReal := by
      rw [← h.toReal_hatQ, h.hatQ_eq_of_mem ((IsC2On.continuousOn hC).continuousAt
        (hC.1.mem_nhds hzU)).upperSemicontinuousAt hs]
    have h7 := h5 (by rw [h1, h3, h6])
    rw [laplacian_eq_trace_iteratedGradientChain_one, ← h4, ← h7]
    exact h2.symm
  · have h1 : (volume.restrict W).withDensity (fun z ↦ ENNReal.ofReal (f z)) σ.supportᶜ = 0 := by
      rw [← hres]
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans Measure.measure_compl_support.le)
        zero_le
    rw [withDensity_apply _ Measure.isClosed_support.measurableSet.compl,
      lintegral_eq_zero_iff hfm.ennreal_ofReal] at h1
    have h2 := (ae_restrict_iff' Measure.isClosed_support.measurableSet.compl).1 h1
    filter_upwards [h2] with z hz hs
    exact le_antisymm (ENNReal.ofReal_eq_zero.1 (hz hs)) (hf0 z)

end AKMW.Potential

end
