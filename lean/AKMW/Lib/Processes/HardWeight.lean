module

public import AKMW.Lib.Limit.MNLimit
public import AKMW.Lib.Processes.WeightedKernel
public import Mathlib.Analysis.Convex.Measure

/-!
# Hard walls: the weights off the boundary of the strip (paper 524-530, 1636-1641)

`m_∞ = 1_{S_I} e^{-|z|²}` is continuous off `∂S_I`. If the indicators of the rescaled droplets
converge to `1_{S_I}` locally uniformly off `∂S_I`, then the droplets converge in area, and for
`λ_N = ∞` the weights `M_N = 1_{D_N} e^{-V_N}` converge to `m_∞` locally uniformly off `∂S_I`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal symmDiff

public section

namespace AKMW.Processes

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D U : Set ℂ} {p : ℂ} {c : ℝ} {n : ℕ → ℕ} {a : ℕ → ℂ}
  {θ : ℕ → ℝ} {S : Set ℝ}

/-- An indicator is locally constant off the frontier. -/
theorem eventually_indicator_eq {X : Type*} [TopologicalSpace X] {s : Set X} {x : X}
    (hx : x ∉ frontier s) (f : X → ℝ) :
    s.indicator f =ᶠ[𝓝 x] fun y ↦ s.indicator (fun _ ↦ (1 : ℝ)) x * f y := by
  by_cases h : x ∈ closure s
  · have h1 : x ∈ interior s := by
      by_contra h2; exact hx ⟨h, h2⟩
    filter_upwards [mem_interior_iff_mem_nhds.1 h1] with y hy
    rw [indicator_of_mem hy, indicator_of_mem (interior_subset h1), one_mul]
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
    rw [indicator_of_notMem fun h2 ↦ hy (subset_closure h2),
      indicator_of_notMem fun h2 ↦ h (subset_closure h2), zero_mul]

theorem continuousOn_indicator_compl_frontier {X : Type*} [TopologicalSpace X] (s : Set X)
    {f : X → ℝ} (hf : Continuous f) : ContinuousOn (s.indicator f) (frontier s)ᶜ := fun _ hx ↦
  ((continuousAt_const.mul hf.continuousAt).congr
    (eventually_indicator_eq hx f).symm).continuousWithinAt

theorem mLim_top (S : Set ℝ) :
    mLim S ⊤ = (strip S).indicator fun z ↦ Real.exp (-‖z‖ ^ 2) := by
  ext z; rw [mLim, ite_eq_left rfl]

/-- `m_∞` is continuous off the walls. -/
theorem continuousOn_mLim_top (S : Set ℝ) : ContinuousOn (mLim S ⊤) (frontier (strip S))ᶜ := by
  rw [mLim_top]
  exact continuousOn_indicator_compl_frontier _ (by fun_prop)

/-- Source 1636-1641: for `λ_N = ∞`, locally uniform convergence of `1_{D_N}` to `1_{S_I}` off
`∂S_I` gives locally uniform convergence of `M_N` to `m_∞` off `∂S_I`. -/
theorem tendstoLocallyUniformlyOn_MN_top (H : Limit.SeqData Q σ D p c U n a θ S)
    (hind : TendstoLocallyUniformlyOn
      (fun j ↦ (rescaledSet D (a j) (scale c (n j)) (θ j)).indicator fun _ ↦ (1 : ℝ))
      ((strip S).indicator fun _ ↦ 1) atTop (frontier (strip S))ᶜ) :
    TendstoLocallyUniformlyOn (fun j z ↦
      (MN Q (weight Q σ D (n j) ⊤) (n j) (a j) (scale c (n j)) (θ j) z).toReal) (mLim S ⊤) atTop
      (frontier (strip S))ᶜ := by
  refine (tendstoLocallyUniformlyOn_iff_tendsto (continuousOn_mLim_top S)).2 fun x hx ↦ ?_
  have h1 := (tendstoLocallyUniformlyOn_iff_tendsto
    (continuousOn_indicator_compl_frontier (strip S) continuous_const)).1 hind x hx
  have h2 : Tendsto (fun y : ℕ × ℂ ↦ Real.exp (-VN Q (n y.1) (a y.1) (scale c (n y.1)) (θ y.1) y.2))
      (atTop ×ˢ 𝓝[(frontier (strip S))ᶜ] x) (𝓝 (Real.exp (-‖x‖ ^ 2))) :=
    ((Real.continuous_exp.tendsto _).comp
      ((Limit.locallyUniform_iff (by fun_prop)).1 H.VN_tendsto x).neg).mono_left
        (prod_mono_right _ nhdsWithin_le_nhds)
  have h3 := h1.mul h2
  have h4 : (strip S).indicator (fun _ ↦ (1 : ℝ)) x * Real.exp (-‖x‖ ^ 2) = mLim S ⊤ x := by
    rw [mLim_top]
    by_cases h : x ∈ strip S <;> simp [h]
  rw [h4] at h3
  refine h3.congr' ?_
  have h5 : ∀ᶠ y in 𝓝[(frontier (strip S))ᶜ] x, ‖y‖ ≤ ‖x‖ + 1 :=
    nhdsWithin_le_nhds ((continuous_norm.tendsto x).eventually_le_const (lt_add_one _))
  filter_upwards [(H.eventually_mem (‖x‖ + 1)).prod_mk h5] with y hy
  rw [H.near.MN_top (hy.1.2 y.2 hy.2)]
  by_cases h : y.2 ∈ rescaledSet D (a y.1) (scale c (n y.1)) (θ y.1)
  · rw [indicator_of_mem h, indicator_of_mem h, one_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul, ENNReal.toReal_zero]

theorem area_frontier_strip (hS : IsStripInterval S) : area (frontier (strip S)) = 0 := by
  have h1 : Convex ℝ (strip S) := hS.ordConnected.convex.is_linear_preimage reCLM.isLinear
  rw [area, smul_apply, h1.addHaar_frontier volume, smul_zero]

/-- Locally uniform convergence of the indicators off the walls implies convergence in area. -/
theorem convergesInArea_of_indicator {E : ℕ → Set ℂ} (hE : ∀ j, MeasurableSet (E j))
    (hS : IsStripInterval S)
    (hind : TendstoLocallyUniformlyOn (fun j ↦ (E j).indicator fun _ ↦ (1 : ℝ))
      ((strip S).indicator fun _ ↦ 1) atTop (frontier (strip S))ᶜ) :
    ConvergesInArea E (strip S) := by
  intro R
  have hSm := Limit.measurableSet_strip hS
  have hm (j : ℕ) : MeasurableSet (E j ∆ strip S) := (hE j).symmDiff hSm
  have h1 := tendsto_lintegral_of_dominated_convergence (μ := area.restrict (ball 0 R))
    (F := fun j ↦ (E j ∆ strip S).indicator fun _ ↦ (1 : ℝ≥0∞)) (f := fun _ ↦ 0) (fun _ ↦ 1)
    (fun j ↦ measurable_const.indicator (hm j))
    (fun j ↦ ae_of_all _ fun z ↦ indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) z)
    (by simpa using (isBounded_ball.measure_lt_top (μ := area)).ne) ?_
  · simp only [lintegral_zero] at h1
    refine h1.congr fun j ↦ ?_
    rw [lintegral_indicator_const (hm j), one_mul, Measure.restrict_apply (hm j)]
  · have h2 : ∀ᵐ z ∂area, z ∉ frontier (strip S) := measure_eq_zero_iff_ae_notMem.1
      (area_frontier_strip hS)
    filter_upwards [ae_restrict_of_ae h2] with z hz
    have h3 := hind.tendsto_at (show z ∈ (frontier (strip S))ᶜ from hz)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h3.eventually (ball_mem_nhds _ one_pos)] with j hj
    by_cases h4 : z ∈ E j <;> by_cases h5 : z ∈ strip S <;>
      simp [h4, h5, Set.mem_symmDiff, Real.dist_eq] at hj ⊢

end AKMW.Processes

end
