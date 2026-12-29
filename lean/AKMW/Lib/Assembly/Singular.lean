module

public import AKMW.Lib.Assembly.Dilate
public import AKMW.Lib.Fourier.StripKernel
public import AKMW.Lib.Geometry.Center
public import AKMW.Lib.Geometry.Strip

/-!
# Local limits near the singularity, for the centers at depth `T s_N` (paper 678-742)

From convergence in area of the rescaled droplets to the strip `|x| ≤ T` (`eq:uniformsides`).
-/

open MeasureTheory Filter Topology Set Metric Polynomial Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Assembly

open AKMW.Processes AKMW.Limit

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {p τ : ℂ} {fm fp : ℝ → ℝ} {y₀ T r : ℝ}
  {a : ℕ → ℂ} {θ : ℕ → ℝ}

theorem isStripInterval_Icc (hT : 0 < T) : IsStripInterval (Icc (-T) T) :=
  ⟨isClosed_Icc, ordConnected_Icc, by rw [interior_Icc]; exact nonempty_Ioo.2 (by linarith)⟩

theorem compl_frontier_strip (hT : 0 < T) :
    (frontier (strip (Icc (-T) T)))ᶜ = {z | |z.re| ≠ T} := by
  have h1 : strip (Icc (-T) T) = re ⁻¹' Icc (-T) T := rfl
  rw [h1, frontier_preimage_re, frontier_Icc (by linarith)]
  ext z
  change ¬(z.re = -T ∨ z.re = T) ↔ |z.re| ≠ T
  rw [Ne, abs_eq hT.le, or_comm]

theorem isClosed_droplet (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) : IsClosed D := by
  rcases hset with h | h
  · rw [h.droplet]; exact Measure.isClosed_support
  · exact h.compact.isClosed

theorem eventually_scale_pos {c : ℝ} (hc : 0 < c) : ∀ᶠ N : ℕ in atTop, 0 < scale c N := by
  filter_upwards [eventually_gt_atTop 0] with N hN using Limit.scale_pos hc hN

theorem weight_top (N : ℕ) : weight Q σ D N ⊤ = D.indicator (expWeight Q N) := by
  rw [weight, ite_eq_left rfl]

/-- The centers at depth `T s_N` tend to the tip. -/
theorem tendsto_center (hD : IsClosed D)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hT : 0 < T) (hr : 0 < r)
    {c : ℝ} (hc : 0 < c) (ha : ∀ᶠ N in atTop,
      IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p (T * scale c N) (a N)) :
    Tendsto a atTop (𝓝 p) := by
  obtain ⟨w, h1, h2, -⟩ := Geometry.exists_seq (δ := fun N ↦ T * scale c N) hD hB hr
    ((eventually_scale_pos hc).mono fun N h ↦ by positivity)
    (by simpa using (tendsto_scale hc).const_mul T) ha
  have h3 := (h2.const_mul τ).const_add p
  rw [mul_zero, add_zero] at h3
  exact h3.congr fun N ↦ (h1 N).symm

/-- `th:akmw`, free case (218-241, proof 678-695), under the arcs hypothesis. -/
theorem singular_free (hset : FreeSetting Q σ D) (hp : p ∈ frontier D)
    (hc : 0 < fieldLap Q p) (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀)
    (hT : 0 < T) (hr : 0 < r)
    (ha : ∀ᶠ N in atTop, IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p
      (T * scale (fieldLap Q p) N) (a N)) (hθ : AsymptoticallyTangent θ τ) :
    LocalLimit id (fun N ↦ expWeight Q N) a (fun N ↦ scale (fieldLap Q p) N) θ (Kfree T) univ := by
  have hD := isClosed_droplet (Or.inl hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
  have h := local_area_universality_along (n := id) (lam := fun _ ↦ 1) (lamInf := 1)
    (Or.inl hset) hp hc tendsto_id (tendsto_center hD hB hT hr hc ha) θ (isStripInterval_Icc hT)
    (Geometry.droplet_tendsto_strip hD hB hT hr (eventually_scale_pos hc) (tendsto_scale hc) ha
      hθ).2 (fun _ ↦ one_ne_zero) tendsto_const_nhds
  simp only [Potential.weight_one hset, Fourier.Kker_strip_one hT] at h
  exact localLimit_mono h fun _ _ ↦ ENNReal.one_ne_top

/-- `th:akmw`, hard case (218-241, proof 678-695), under the arcs hypothesis. -/
theorem singular_hard (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D)
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hT : 0 < T) (hr : 0 < r)
    (ha : ∀ᶠ N in atTop, IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p
      (T * scale (fieldLap Q p) N) (a N)) (hθ : AsymptoticallyTangent θ τ) :
    LocalLimit id (fun N ↦ D.indicator (expWeight Q N)) a (fun N ↦ scale (fieldLap Q p) N) θ
      (Khard T) {z | |z.re| ≠ T} := by
  have hD := isClosed_droplet hset
  have h := hard_local_limit_along (n := id) hset hp hc tendsto_id
    (tendsto_center hD hB hT hr hc ha) θ (isStripInterval_Icc hT)
    (Geometry.droplet_tendsto_strip hD hB hT hr (eventually_scale_pos hc) (tendsto_scale hc) ha
      hθ).1
  simpa only [id_eq, weight_top, Fourier.Kker_strip_top hT, compl_frontier_strip hT] using h

/-! ### The scale of AKMW (720-742) -/

theorem scale_eq_div {c c' : ℝ} (hc : 0 < c) (N : ℕ) :
    scale c' N = scale c N / √(c' / c) := by
  simp only [scale]
  rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_div' _ hc.le]
  have h1 : √c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  rw [mul_inv, mul_inv, mul_div_assoc, div_div_eq_mul_div, inv_mul_cancel₀ h1, one_div]

/-- (721) `κ_N = (ΔQ(a_N)/c)^{1/2} → 1`. -/
theorem tendsto_kappa (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (hp : p ∈ frontier D)
    (hc : 0 < fieldLap Q p) (ha : Tendsto a atTop (𝓝 p)) :
    Tendsto (fun N ↦ √(fieldLap Q (a N) / fieldLap Q p)) atTop (𝓝 1) := by
  have hU : ∃ U, p ∈ U ∧ IsC2On Q U := by
    rcases hset with h | h
    · obtain ⟨U, h1, h2⟩ := h.smooth
      exact ⟨U, h1 hp, h2⟩
    · obtain ⟨U, h1, h2⟩ := h.smooth
      exact ⟨U, h1 (h.compact.isClosed.frontier_subset hp), h2⟩
  obtain ⟨U, hpU, hU⟩ := hU
  have h1 := (((continuousOn_fieldLap hU).continuousAt (hU.1.mem_nhds hpU)).tendsto.comp
    ha).div_const (fieldLap Q p)
  rw [div_self hc.ne'] at h1
  simpa using h1.sqrt

theorem mLim_abs_le_one {S : Set ℝ} {lam : ℝ≥0∞} (h : lam = 1 ∨ lam = ⊤) (z : ℂ) :
    |mLim S lam z| ≤ 1 := by
  have h1 : Real.exp (-‖z‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖z‖])
  rcases h with rfl | rfl
  · rw [mLim, ite_eq_right ENNReal.one_ne_top]
    simp [abs_of_pos (Real.exp_pos _)]
  · rw [mLim_top, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) z)]
    exact (indicator_le_self' (fun _ _ ↦ (Real.exp_pos _).le) z).trans h1

theorem continuous_Lker {S : Set ℝ} (hS : IsStripInterval S) (lam : ℝ≥0∞) :
    Continuous fun x : ℂ × ℂ ↦ Lker S lam x.1 x.2 := by
  have h1 : Continuous fun x : ℂ × ℂ ↦ (x.1, conj x.2) := by fun_prop
  have h2 := (differentiable_Lker hS lam).continuous.comp h1
  simpa only [Function.comp_def, conj_conj] using h2

/-- (720-742): the local limits at the singularity hold as well with the scale
`(N ΔQ(a_N))^{-1/2}` of AKMW. -/
theorem singular_rescaled {hard : Prop} [Decidable hard]
    (hset : FreeSetting Q σ D ∨ (LocalDroplet Q σ D ∧ hard))
    (hp : p ∈ frontier D) (hc : 0 < fieldLap Q p)
    (hB : HasOneBranch D p τ fm fp y₀ ∨ HasTwoBranches D p τ fm fp y₀) (hT : 0 < T) (hr : 0 < r)
    (ha : ∀ᶠ N in atTop, IsClosestAtDepth (branch p τ fm fp y₀ ∩ closedBall p r) D p
      (T * scale (fieldLap Q p) N) (a N)) (hθ : AsymptoticallyTangent θ τ) :
    let w : ℕ → ℂ → ℝ≥0∞ := fun N ↦ if hard then D.indicator (expWeight Q N) else expWeight Q N
    let K : ℂ → ℂ → ℂ := if hard then Khard T else Kfree T
    LocalLimit id w a (fun N ↦ scale (fieldLap Q (a N)) N) θ K {z | hard → |z.re| ≠ T} := by
  intro w K
  have hset' : FreeSetting Q σ D ∨ LocalDroplet Q σ D := hset.imp id And.left
  have hD := isClosed_droplet hset'
  have hS := isStripInterval_Icc hT
  have hap := tendsto_center hD hB hT hr hc ha
  have hstrip := Geometry.droplet_tendsto_strip hD hB hT hr (eventually_scale_pos hc)
    (tendsto_scale hc) ha hθ
  have hκ := tendsto_kappa hset' hp hc hap
  simp only [fun N ↦ scale_eq_div (c' := fieldLap Q (a N)) hc N]
  by_cases hh : hard
  · have hw : w = fun N ↦ weight Q σ D N ⊤ := by funext N; simp only [w, ite_eq_left hh, weight_top]
    have hK : K = weightedKernel (mLim (Icc (-T) T) ⊤) (Lker (Icc (-T) T) ⊤) := by
      rw [← Kker_eq_weightedKernel, Fourier.Kker_strip_top hT]; simp only [K, ite_eq_left hh]
    have hU : {z : ℂ | hard → |z.re| ≠ T} = (frontier (strip (Icc (-T) T)))ᶜ := by
      rw [compl_frontier_strip hT]; simp only [hh, forall_const]
    obtain ⟨P, h1, h2, h3, h4, h5, h6, h7, -⟩ := exists_kernels (n := id) (lam := fun _ ↦ ⊤)
      (lamInf := ⊤) (hset.imp id fun h ↦ ⟨h.1, fun _ ↦ rfl⟩) hp hc tendsto_id hap θ hS
      hstrip.2 (fun _ ↦ ENNReal.top_ne_zero) tendsto_const_nhds
    rw [hw, hK, hU]
    exact localLimit_dilate (n := id) h1 h2 h3 h4 h5 (continuous_Lker hS ⊤)
      (Fourier.measurable_mLim hS.measurableSet ⊤) (Fourier.mLim_nonneg _ ⊤) h6 h7
      (tendsto_MN_hard (n := id) hset' hp hc tendsto_id hap θ hS hstrip.1) (continuousOn_mLim_top _)
      isClosed_frontier.isOpen_compl (by rw [compl_compl]; exact area_frontier_strip hS)
      (fun _ ↦ ⟨1, fun z _ ↦ mLim_abs_le_one (.inr rfl) z⟩) hκ
  · have hfree : FreeSetting Q σ D := hset.resolve_right fun h ↦ hh h.2
    have hw : w = fun N ↦ weight Q σ D N 1 := by
      funext N; simp only [w, ite_eq_right hh, Potential.weight_one hfree]
    have hK : K = weightedKernel (mLim (Icc (-T) T) 1) (Lker (Icc (-T) T) 1) := by
      rw [← Kker_eq_weightedKernel, Fourier.Kker_strip_one hT]; simp only [K, ite_eq_right hh]
    have hU : {z : ℂ | hard → |z.re| ≠ T} = univ := by
      simp only [hh, false_imp_iff, ofPred_true]
    obtain ⟨P, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_kernels (n := id) (lam := fun _ ↦ 1)
      (lamInf := 1) (Or.inl hfree) hp hc tendsto_id hap θ hS
      hstrip.2 (fun _ ↦ one_ne_zero) tendsto_const_nhds
    have h8 := h8 ENNReal.one_ne_top
    rw [hw, hK, hU]
    exact localLimit_dilate (n := id) h1 h2 h3 h4 h5 (continuous_Lker hS 1)
      (Fourier.measurable_mLim hS.measurableSet 1) (Fourier.mLim_nonneg _ 1) h6 h7
      h8.tendstoLocallyUniformlyOn (continuous_mLim_of_ne_top _ ENNReal.one_ne_top).continuousOn
      isOpen_univ (by simp) (fun _ ↦ ⟨1, fun z _ ↦ mLim_abs_le_one (.inl rfl) z⟩) hκ

end AKMW.Assembly

end
