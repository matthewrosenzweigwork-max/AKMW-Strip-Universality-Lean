module

public import AKMW.Lib.Dbar.Dual
public import AKMW.Defs.DbarEq
public import TauCeti.Analysis.InnerProductSpace.WeakSolution
public import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Hörmander's estimate with a local curvature bound (1386-1430)

The dual inequality and the representation theorem in `L²` give a solution of `∂̄u = h` with
`∫ |u|² e^{-Φ} dA ≤ (4/c) ∫ |h|² e^{-Φ} dA`, for `Φ` locally bounded, `Δ₀Φ ≥ 0` on `ℂ` and
`Δ₀Φ ≥ c` near the support of `h`. The representation theorem is applied once, to `Φ` itself.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace

public section

namespace AKMW.Dbar

variable {Φ : ℂ → ℝ} {φ g h : ℂ → ℂ} {c : ℝ} {K U : Set ℂ}

theorem inner_toLp {f g : ℂ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ⟪hg.toLp g, hf.toLp f⟫_ℂ = ∫ x, f x * conj (g x) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply]

/-- The weight `e^{Φ/2}` as a complex function. -/
@[expose] noncomputable def hw (Φ : ℂ → ℝ) (z : ℂ) : ℂ := (Real.exp (Φ z / 2) : ℂ)

theorem norm_hw (Φ : ℂ → ℝ) (z : ℂ) : ‖hw Φ z‖ = Real.exp (Φ z / 2) := by
  rw [hw, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem norm_hw_sq (Φ : ℂ → ℝ) (z : ℂ) : ‖hw Φ z‖ ^ 2 = Real.exp (Φ z) := by
  rw [norm_hw, ← Real.exp_nat_mul]; congr 1; push_cast; ring

theorem measurable_hw (h : LocBdd Φ) : Measurable (hw Φ) :=
  measurable_ofReal.comp (Real.measurable_exp.comp (h.meas.div_const 2))

theorem memLp_hw_mul (h : LocBdd Φ) (hg : Continuous g) (hc : HasCompactSupport g) :
    MemLp (fun z ↦ hw Φ z * g z) 2 volume := by
  have hm : AEStronglyMeasurable (fun z ↦ hw Φ z * g z) volume :=
    ((measurable_hw h).mul hg.measurable).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  refine (integrable_normSq_mul_exp h hg hc).congr (.of_forall fun z ↦ ?_)
  simp only [norm_mul, mul_pow, norm_hw_sq]; ring

/-- Test functions as a submodule. -/
@[expose] def test : Submodule ℂ (ℂ → ℂ) where
  carrier := {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ}
  add_mem' h1 h2 := ⟨h1.1.add h2.1, h1.2.add h2.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' c _ h := ⟨contDiff_const.smul h.1, h.2.smul_left⟩

theorem continuous_dbar_test (φ : test) : Continuous (dbar φ.1) :=
  (contDiff_dbar (m := 1) (n := 2) (φ.2.1.of_le (by simp)) (by norm_num)).continuous

/-- `φ ↦ e^{Φ/2} ∂̄φ`. -/
@[expose] noncomputable def opS (h : LocBdd Φ) : test →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℂ) where
  toFun φ := (memLp_hw_mul h (continuous_dbar_test φ) (hasCompactSupport_dbar φ.2.2)).toLp _
  map_add' φ ψ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (.of_forall fun z ↦ ?_)
    have := dbar_add (z := z) (φ.2.1.differentiable (by simp) z) (ψ.2.1.differentiable (by simp) z)
    change hw Φ z * dbar (fun w ↦ φ.1 w + ψ.1 w) z = hw Φ z * dbar φ.1 z + hw Φ z * dbar ψ.1 z
    rw [this]; ring
  map_smul' a φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (.of_forall fun z ↦ ?_)
    have := dbar_const_mul (z := z) a (φ.2.1.differentiable (by simp) z)
    change hw Φ z * dbar (fun w ↦ a * φ.1 w) z = a * (hw Φ z * dbar φ.1 z)
    rw [this]; ring

/-- `φ ↦ 1_K e^{Φ/2} φ`. -/
@[expose] noncomputable def opI (h : LocBdd Φ) (hK : MeasurableSet K) :
    test →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℂ) where
  toFun φ := ((memLp_hw_mul h φ.2.1.continuous φ.2.2).indicator hK.nullMeasurableSet).toLp _
  map_add' φ ψ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (.of_forall fun z ↦ ?_)
    change K.indicator (fun z ↦ hw Φ z * (φ.1 z + ψ.1 z)) z =
      K.indicator (fun z ↦ hw Φ z * φ.1 z) z + K.indicator (fun z ↦ hw Φ z * ψ.1 z) z
    by_cases hz : z ∈ K
    · simp only [indicator_of_mem hz]; ring
    · simp [indicator_of_notMem hz]
  map_smul' a φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (.of_forall fun z ↦ ?_)
    change K.indicator (fun z ↦ hw Φ z * (a * φ.1 z)) z =
      a * K.indicator (fun z ↦ hw Φ z * φ.1 z) z
    by_cases hz : z ∈ K
    · simp only [indicator_of_mem hz]; ring
    · simp [indicator_of_notMem hz]

theorem norm_opS_sq (h : LocBdd Φ) (φ : test) :
    ‖opS h φ‖ ^ 2 = ∫ z, ‖dbar φ.1 z‖ ^ 2 * Real.exp (Φ z) := by
  refine (MemLp.norm_toLp_sq (memLp_hw_mul h (continuous_dbar_test φ)
    (hasCompactSupport_dbar φ.2.2))).trans (integral_congr_ae (.of_forall fun z ↦ ?_))
  simp only [norm_mul, mul_pow, norm_hw_sq]; ring

theorem norm_opI_sq (h : LocBdd Φ) (hK : MeasurableSet K) (φ : test) :
    ‖opI h hK φ‖ ^ 2 = ∫ z in K, ‖φ.1 z‖ ^ 2 * Real.exp (Φ z) := by
  refine (MemLp.norm_toLp_sq ((memLp_hw_mul h φ.2.1.continuous φ.2.2).indicator
    hK.nullMeasurableSet)).trans ?_
  rw [← integral_indicator hK]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ K
  · simp only [indicator_of_mem hz, norm_mul, mul_pow, norm_hw_sq]; ring
  · simp [indicator_of_notMem hz]

theorem inner_opS (h : LocBdd Φ) (y : Lp ℂ 2 (volume : Measure ℂ)) (φ : test) :
    ⟪y, opS h φ⟫_ℂ = ∫ z, hw Φ z * dbar φ.1 z * conj (y z) := by
  have := inner_toLp (memLp_hw_mul h (continuous_dbar_test φ) (hasCompactSupport_dbar φ.2.2))
    (Lp.memLp y)
  rwa [Lp.toLp_coeFn] at this

theorem inner_opI (h : LocBdd Φ) (hK : MeasurableSet K) (hg : MemLp g 2 volume) (φ : test) :
    ⟪hg.toLp g, opI h hK φ⟫_ℂ = ∫ z, K.indicator (fun z ↦ hw Φ z * φ.1 z) z * conj (g z) :=
  inner_toLp ((memLp_hw_mul h φ.2.1.continuous φ.2.2).indicator hK.nullMeasurableSet) hg

theorem integral_area_complex (f : ℂ → ℂ) :
    ∫ z, f z ∂area = ((Real.pi⁻¹ : ℝ) : ℂ) * ∫ z, f z := by
  rw [area, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), real_smul]

theorem integrableOn_area_iff {E : Type*} [NormedAddCommGroup E] {f : ℂ → E} {s : Set ℂ} :
    IntegrableOn f s area ↔ IntegrableOn f s volume := by
  rw [IntegrableOn, area, Measure.restrict_smul, integrable_smul_measure
    (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top, IntegrableOn]

theorem locallyIntegrable_area_iff {E : Type*} [NormedAddCommGroup E] {f : ℂ → E} :
    LocallyIntegrable f area ↔ LocallyIntegrable f volume :=
  forall_congr' fun _ ↦ exists_congr fun _ ↦ and_congr Iff.rfl integrableOn_area_iff

theorem lintegral_area' (f : ℂ → ℝ≥0∞) :
    ∫⁻ z, f z ∂area = ENNReal.ofReal Real.pi⁻¹ * ∫⁻ z, f z := by
  rw [area, lintegral_smul_measure, smul_eq_mul]

/-- L5 with weak hypotheses on `Φ`: measurable, locally bounded, mollifications with nonnegative
Laplacian, and `Δ₀Φ ≥ c` on a neighborhood of the support of the datum. -/
theorem exists_dbarEq_of_moll (hΦ : LocBdd Φ)
    (h0 : ∀ j z, 0 ≤ (Laplacian.laplacian (moll Φ j) : ℂ → ℝ) z) (hc : 0 < c)
    (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) (hU : IsOpen U) (hsub : tsupport h ⊆ U)
    (hlap : LaplacianGE Φ (fun _ ↦ c) U) :
    ∃ u : ℂ → ℂ, DbarEq u h ∧
      ∫⁻ z, ‖u z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φ z)) ∂area ≤
        ENNReal.ofReal (4 / c) * ∫⁻ z, ‖h z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φ z)) ∂area := by
  set K := tsupport h with hK
  have hKm : MeasurableSet K := (isClosed_tsupport h).measurableSet
  have hcc : Continuous fun z ↦ conj (h z) := continuous_conj.comp hh.continuous
  have hccs : HasCompactSupport fun z ↦ conj (h z) :=
    hhc.comp_left (g := fun x : ℂ ↦ conj x) (by simp)
  have hf := memLp_hw_mul hΦ.neg hcc hccs
  set s : ℝ := Real.sqrt c / 2 with hs
  have hs0 : 0 < s := by positivity
  have hs2 : s ^ 2 = c / 4 := by rw [hs, div_pow, Real.sq_sqrt hc.le]; norm_num
  have hdual : ∀ φ : test, s * ‖opI hΦ hKm φ‖ ≤ ‖opS hΦ φ‖ := by
    intro φ
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
    rw [mul_pow, hs2, norm_opI_sq, norm_opS_sq]
    exact dual_of_laplacianGE hΦ h0 hhc hU hsub hlap (φ.2.1.of_le (by simp)) φ.2.2
  obtain ⟨T, hT, -, hTe⟩ :=
    LinearMap.exists_continuousLinearMap_inner_apply_eq_of_mul_norm_le (opS hΦ) (opI hΦ hKm) hs0
      hdual
  set y := T (hf.toLp _) with hy
  have hyL : MemLp y 2 volume := Lp.memLp y
  have hynorm : ‖y‖ ^ 2 ≤ 4 / c * ‖hf.toLp _‖ ^ 2 := by
    have h1 : ‖y‖ ≤ s⁻¹ * ‖hf.toLp _‖ := (T.le_opNorm _).trans (by gcongr)
    calc ‖y‖ ^ 2 ≤ (s⁻¹ * ‖hf.toLp _‖) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, inv_pow, hs2, inv_div]
  refine ⟨fun z ↦ -(conj (y z) * hw Φ z), ⟨?_, fun φ hφ hφc ↦ ?_⟩, ?_⟩
  · -- local integrability
    have h1 : LocallyIntegrable (fun z ↦ -(conj (y z) * hw Φ z)) volume := by
      rw [locallyIntegrable_iff]
      intro k hk
      obtain ⟨C, hC⟩ := hΦ.bdd k hk
      have h2 : IntegrableOn y k volume :=
        locallyIntegrable_iff.1 (hyL.locallyIntegrable one_le_two) k hk
      have h3 : IntegrableOn (fun z ↦ conj (y z)) k volume :=
        h2.norm.mono' (continuous_conj.comp_aestronglyMeasurable h2.aestronglyMeasurable)
          (.of_forall fun z ↦ by simp)
      refine (Integrable.mul_bdd (c := Real.exp (C / 2)) h3
        (measurable_hw hΦ).aestronglyMeasurable ?_).neg
      refine (ae_restrict_iff' hk.measurableSet).2 (.of_forall fun z hz ↦ ?_)
      rw [norm_hw]
      gcongr
      exact (abs_le.1 (hC z hz)).2
    exact locallyIntegrable_area_iff.2 h1
  · -- the equation
    have h1 := hTe (hf.toLp _) ⟨φ, hφ, hφc⟩
    have h2 := inner_opS hΦ y ⟨φ, hφ, hφc⟩
    have h3 : ⟪hf.toLp _, opI hΦ hKm ⟨φ, hφ, hφc⟩⟫_ℂ = ∫ z, h z * φ z := by
      refine (inner_opI hΦ hKm hf _).trans (integral_congr_ae (.of_forall fun z ↦ ?_))
      by_cases hz : z ∈ K
      · have : hw Φ z * hw (fun z ↦ -Φ z) z = 1 := by
          rw [hw, hw, ← ofReal_mul, ← Real.exp_add]; simp [neg_div]
        have hcw : conj (hw (fun z ↦ -Φ z) z) = hw (fun z ↦ -Φ z) z := conj_ofReal _
        simp only [indicator_of_mem hz, map_mul, conj_conj, hcw]
        linear_combination (φ z * h z) * this
      · simp [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz]
    rw [h2, h3] at h1
    rw [integral_area_complex, integral_area_complex, ← h1, ← mul_neg, ← integral_neg]
    congr 1
    exact integral_congr_ae (.of_forall fun z ↦ by simp only; ring)
  · -- the estimate
    have hen : ∀ (a : ℂ) (z : ℂ), ‖a * hw Φ z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φ z)) =
        ‖a‖ₑ ^ 2 := fun a z ↦ by
      rw [enorm_mul, mul_pow, mul_assoc, ← ofReal_norm (hw Φ z), ← ENNReal.ofReal_pow (norm_nonneg _),
        norm_hw_sq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      simp
    have h1 : ∫⁻ z, ‖-(conj (y z) * hw Φ z)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φ z)) =
        ENNReal.ofReal (‖y‖ ^ 2) := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, hyL.ofReal_integral_norm_sq_eq_lintegral_enorm]
      refine lintegral_congr fun z ↦ ?_
      rw [enorm_neg, hen, ← ofReal_norm, RCLike.norm_conj, ofReal_norm]
    have h2 : ∫⁻ z, ‖h z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φ z)) =
        ENNReal.ofReal (‖hf.toLp _‖ ^ 2) := by
      rw [hf.norm_toLp_sq, hf.ofReal_integral_norm_sq_eq_lintegral_enorm]
      refine lintegral_congr fun z ↦ ?_
      rw [enorm_mul, mul_pow, ← ofReal_norm (hw _ z), ← ENNReal.ofReal_pow (norm_nonneg _),
        norm_hw_sq, mul_comm, ← ofReal_norm (conj (h z)), RCLike.norm_conj, ofReal_norm]
    rw [lintegral_area', lintegral_area', h1, h2, mul_left_comm,
      ← ENNReal.ofReal_mul (p := 4 / c) (by positivity)]
    gcongr

/-- L5 for `Φ` measurable and locally bounded with `Δ₀Φ ≥ 0` in distributions on `ℂ`. -/
theorem exists_dbarEq_of_laplacianGE (hΦ : LocBdd Φ) (h0 : LaplacianGE Φ (fun _ ↦ 0) univ)
    (hc : 0 < c) (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) (hU : IsOpen U)
    (hsub : tsupport h ⊆ U) (hlap : LaplacianGE Φ (fun _ ↦ c) U) :
    ∃ u : ℂ → ℂ, DbarEq u h ∧
      ∫⁻ z, ‖u z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φ z)) ∂area ≤
        ENNReal.ofReal (4 / c) * ∫⁻ z, ‖h z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φ z)) ∂area :=
  exists_dbarEq_of_moll hΦ (laplacian_moll_nonneg hΦ h0) hc hh hhc hU hsub hlap

theorem volume_real_ball_eq (z : ℂ) (r : ℝ) :
    volume.real (ball z r) = volume.real (ball (0 : ℂ) r) := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_ball_center]

theorem setIntegral_ball_sub (f : ℂ → ℝ) (z : ℂ) (r : ℝ) :
    ∫ s in ball (0 : ℂ) r, f (z - s) = ∫ w in ball z r, f w := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← integral_sub_left_eq_self ((ball z r).indicator f) volume z]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  have : z - s ∈ ball z r ↔ s ∈ ball (0 : ℂ) r := by
    rw [mem_ball, mem_ball_zero_iff, dist_eq_norm, sub_sub_cancel_left, norm_neg]
  beta_reduce
  by_cases hs : s ∈ ball (0 : ℂ) r
  · rw [indicator_of_mem hs, indicator_of_mem (this.2 hs)]
  · rw [indicator_of_notMem hs, indicator_of_notMem fun h ↦ hs (this.1 h)]

/-- The submean inequality for `dA` averages in unnormalized form for Lebesgue measure. -/
theorem _root_.AKMW.IsSubharmonic.mul_le (hs : IsSubharmonic Φ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    volume.real (ball (0 : ℂ) r) * Φ z ≤ ∫ s in ball (0 : ℂ) r, Φ (z - s) := by
  have hV : 0 < volume.real (ball z r) :=
    ENNReal.toReal_pos (measure_ball_pos volume z hr).ne' measure_ball_lt_top.ne
  have h1 := hs.submean z r hr
  have hp : (0 : ℝ) < Real.pi⁻¹ := by positivity
  rw [setAverage_eq, measureReal_def, area, Measure.restrict_smul, integral_smul_measure,
    Measure.smul_apply] at h1
  simp only [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le] at h1
  rw [← measureReal_def, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hp.ne', one_mul,
    ← div_eq_inv_mul, le_div_iff₀ hV] at h1
  rw [setIntegral_ball_sub, ← volume_real_ball_eq z, mul_comm]
  exact h1

/-- The mollifications of a subharmonic function have nonnegative Laplacian (1414-1418). -/
theorem _root_.AKMW.IsSubharmonic.laplacian_moll_nonneg (hs : IsSubharmonic Φ) (j : ℕ) (z : ℂ) :
    0 ≤ (Laplacian.laplacian (moll Φ j) : ℂ → ℝ) z := by
  have hd : ContDiff ℝ 2 (moll Φ j) := (contDiff_moll hs.locBdd j).of_le (by simp)
  refine laplacian_nonneg_of_submean hd (continuous_laplacian_real hd) z fun r hr ↦ ?_
  have h1 := moll_submean hs.locBdd (fun z ↦ hs.mul_le hr z) j z
  rwa [setIntegral_ball_sub, ← volume_real_ball_eq z] at h1

/-- L5, `lem:horm` (1386-1394). -/
theorem hormander_core (hs : IsSubharmonic Φ) (hc : 0 < c) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (hU : IsOpen U) (hsub : tsupport h ⊆ U)
    (hlap : LaplacianGE Φ (fun _ ↦ c) U) :
    ∃ u : ℂ → ℂ, DbarEq u h ∧
      ∫⁻ z, ‖u z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φ z)) ∂area ≤
        ENNReal.ofReal (4 / c) * ∫⁻ z, ‖h z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Φ z)) ∂area :=
  exists_dbarEq_of_moll hs.locBdd hs.laplacian_moll_nonneg hc hh hhc hU hsub hlap

end AKMW.Dbar

end
