module

public import AKMW.Lib.Examples.DeltoidGreen
public import AKMW.Lib.Potential.LogKernel
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Green's identity for the regularized logarithm on the deltoid

With `V(w) = |w|²/2 - Re w³/6 - 3/8` and `L = log (|w - z|² + ε²)`, and the limit `ε → 0`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate Real

public section

namespace AKMW.Examples

/-- The value of the potential on the deltoid. -/
@[expose] noncomputable def cuspV (w : ℂ) : ℝ :=
  (w.re ^ 2 + w.im ^ 2) / 2 - (w.re ^ 3 - 3 * w.re * w.im ^ 2) / 6 - 3 / 8

theorem cuspV_eq (w : ℂ) : cuspV w = ‖w‖ ^ 2 / 2 - (w ^ 3).re / 6 - 3 / 8 := by
  have h : (w ^ 3).re = w.re ^ 3 - 3 * w.re * w.im ^ 2 := by
    rw [pow_succ, pow_two, mul_re, mul_re, mul_im]; ring
  rw [cuspV, h, Complex.sq_norm, normSq_apply]; ring

theorem continuous_cuspV : Continuous cuspV := by unfold cuspV; fun_prop

/-! ### Green's identity for the regularized logarithm -/

section Regularized

variable (z : ℂ) (ε : ℝ)

/-- `|w - z|² + ε²`. -/
@[expose] noncomputable def nq (w : ℂ) : ℝ := (w.re - z.re) ^ 2 + (w.im - z.im) ^ 2 + ε ^ 2

/-- The first component of the boundary form. -/
@[expose] noncomputable def formM (w : ℂ) : ℝ :=
  cuspV w * ((w.re - z.re) / nq z ε w) -
    Real.log (nq z ε w) / 2 * (w.re - w.re ^ 2 / 2 + w.im ^ 2 / 2)

/-- The second component of the boundary form. -/
@[expose] noncomputable def formP (w : ℂ) : ℝ :=
  -(cuspV w * ((w.im - z.im) / nq z ε w) -
    Real.log (nq z ε w) / 2 * (w.im + w.re * w.im))

variable {z ε}

theorem nq_pos (hε : ε ≠ 0) (w : ℂ) : 0 < nq z ε w := by
  have : 0 < ε ^ 2 := by positivity
  unfold nq; positivity

theorem green_regularized (hε : ε ≠ 0) :
    ∫ w in deltoid, (cuspV w * (2 * ε ^ 2 / nq z ε w ^ 2) - Real.log (nq z ε w)) =
      ∫ t in (-π)..π, (formP z ε (cuspG (circ t)) * (bdry t).re +
        formM z ε (cuspG (circ t)) * (bdry t).im) := by
  have hn : ∀ w, nq z ε w ≠ 0 := fun w ↦ (nq_pos hε w).ne'
  set x : ℂ →L[ℝ] ℝ := reCLM with hx
  set y : ℂ →L[ℝ] ℝ := imCLM with hy
  have hX : ∀ w : ℂ, HasFDerivAt (fun w : ℂ ↦ w.re) x w := fun w ↦ reCLM.hasFDerivAt
  have hY : ∀ w : ℂ, HasFDerivAt (fun w : ℂ ↦ w.im) y w := fun w ↦ imCLM.hasFDerivAt
  set Dn : ℂ → ℂ →L[ℝ] ℝ := fun w ↦ (2 * (w.re - z.re)) • x + (2 * (w.im - z.im)) • y with hDn
  have dn : ∀ w, HasFDerivAt (nq z ε) (Dn w) w := by
    intro w
    have h := ((((hX w).sub_const z.re).pow 2).add (((hY w).sub_const z.im).pow 2)).add_const
      (ε ^ 2)
    exact h.congr_fderiv (by simp [hDn])
  set DV : ℂ → ℂ →L[ℝ] ℝ := fun w ↦ (w.re - w.re ^ 2 / 2 + w.im ^ 2 / 2) • x +
    (w.im + w.re * w.im) • y with hDV
  have dV : ∀ w, HasFDerivAt cuspV (DV w) w := by
    intro w
    have h := (((((hX w).pow 2).add ((hY w).pow 2)).mul_const (2 : ℝ)⁻¹).sub
      ((((hX w).pow 3).sub (((hX w).const_mul 3).mul ((hY w).pow 2))).mul_const
        (6 : ℝ)⁻¹)).sub_const (3 / 8)
    have h' : cuspV = fun w : ℂ ↦ (w.re ^ 2 + w.im ^ 2) * (2 : ℝ)⁻¹ -
        (w.re ^ 3 - 3 * w.re * w.im ^ 2) * (6 : ℝ)⁻¹ - 3 / 8 := by
      funext w; rw [cuspV]; ring
    rw [h']
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [hDV]
    ring
  set DVx : ℂ → ℂ →L[ℝ] ℝ := fun w ↦ (1 - w.re) • x + w.im • y with hDVx
  set DVy : ℂ → ℂ →L[ℝ] ℝ := fun w ↦ w.im • x + (1 + w.re) • y with hDVy
  have dVx : ∀ w, HasFDerivAt (fun w : ℂ ↦ w.re - w.re ^ 2 / 2 + w.im ^ 2 / 2) (DVx w) w := by
    intro w
    have h := ((hX w).sub (((hX w).pow 2).mul_const (2 : ℝ)⁻¹)).add
      (((hY w).pow 2).mul_const (2 : ℝ)⁻¹)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [hDVx]
    ring
  have dVy : ∀ w, HasFDerivAt (fun w : ℂ ↦ w.im + w.re * w.im) (DVy w) w := by
    intro w
    have h := (hY w).add ((hX w).mul (hY w))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [hDVy]
    ring
  set DL : ℂ → ℂ →L[ℝ] ℝ := fun w ↦ ((w.re - z.re) / nq z ε w) • x +
    ((w.im - z.im) / nq z ε w) • y with hDL
  have dL : ∀ w, HasFDerivAt (fun w ↦ Real.log (nq z ε w) / 2) (DL w) w := by
    intro w
    have h := ((dn w).log (hn w)).mul_const (2 : ℝ)⁻¹
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [hDL, hDn]
    field_simp
  set DLx : ℂ → ℂ →L[ℝ] ℝ := fun w ↦ (nq z ε w)⁻¹ • x -
    ((w.re - z.re) / nq z ε w ^ 2) • Dn w with hDLx
  set DLy : ℂ → ℂ →L[ℝ] ℝ := fun w ↦ (nq z ε w)⁻¹ • y -
    ((w.im - z.im) / nq z ε w ^ 2) • Dn w with hDLy
  have dinv : ∀ w, HasFDerivAt (fun w ↦ (nq z ε w)⁻¹) ((-(nq z ε w ^ 2)⁻¹) • Dn w) w :=
    fun w ↦ (hasDerivAt_inv (hn w)).comp_hasFDerivAt w (dn w)
  have dLx : ∀ w, HasFDerivAt (fun w ↦ (w.re - z.re) / nq z ε w) (DLx w) w := by
    intro w
    have h := ((hX w).sub_const z.re).mul (dinv w)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [hDLx]
    ring
  have dLy : ∀ w, HasFDerivAt (fun w ↦ (w.im - z.im) / nq z ε w) (DLy w) w := by
    intro w
    have h := ((hY w).sub_const z.im).mul (dinv w)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [hDLy]
    ring
  set M' : ℂ → ℂ →L[ℝ] ℝ := fun w ↦
    cuspV w • DLx w + ((w.re - z.re) / nq z ε w) • DV w -
      ((Real.log (nq z ε w) / 2) • DVx w + (w.re - w.re ^ 2 / 2 + w.im ^ 2 / 2) • DL w) with hM'
  set P' : ℂ → ℂ →L[ℝ] ℝ := fun w ↦
    -(cuspV w • DLy w + ((w.im - z.im) / nq z ε w) • DV w -
      ((Real.log (nq z ε w) / 2) • DVy w + (w.im + w.re * w.im) • DL w)) with hP'
  have dM : ∀ w, HasFDerivAt (formM z ε) (M' w) w := fun w ↦
    ((dV w).mul (dLx w)).sub ((dL w).mul (dVx w))
  have dP : ∀ w, HasFDerivAt (formP z ε) (P' w) w := fun w ↦
    (((dV w).mul (dLy w)).sub ((dL w).mul (dVy w))).neg
  have cn : Continuous (nq z ε) := by unfold nq; fun_prop
  have cinv : Continuous fun w ↦ (nq z ε w)⁻¹ := cn.inv₀ hn
  have clog : Continuous fun w ↦ Real.log (nq z ε w) / 2 := (cn.log hn).div_const 2
  have cdn : Continuous Dn := by simp only [hDn]; fun_prop
  have cx : Continuous fun w ↦ (w.re - z.re) / nq z ε w :=
    (continuous_re.sub continuous_const).div cn hn
  have cy : Continuous fun w ↦ (w.im - z.im) / nq z ε w :=
    (continuous_im.sub continuous_const).div cn hn
  have cDL : Continuous DL := (cx.smul continuous_const).add (cy.smul continuous_const)
  have cDLx : Continuous DLx := (cinv.smul continuous_const).sub
    (((continuous_re.sub continuous_const).div (cn.pow 2) fun w ↦ pow_ne_zero 2 (hn w)).smul cdn)
  have cDLy : Continuous DLy := (cinv.smul continuous_const).sub
    (((continuous_im.sub continuous_const).div (cn.pow 2) fun w ↦ pow_ne_zero 2 (hn w)).smul cdn)
  have cDV : Continuous DV := by simp only [hDV]; fun_prop
  have cDVx : Continuous DVx := by simp only [hDVx]; fun_prop
  have cDVy : Continuous DVy := by simp only [hDVy]; fun_prop
  have cVx : Continuous fun w : ℂ ↦ w.re - w.re ^ 2 / 2 + w.im ^ 2 / 2 := by fun_prop
  have cVy : Continuous fun w : ℂ ↦ w.im + w.re * w.im := by fun_prop
  have cM' : Continuous M' := ((continuous_cuspV.smul cDLx).add (cx.smul cDV)).sub
    ((clog.smul cDVx).add (cVx.smul cDL))
  have cP' : Continuous P' := (((continuous_cuspV.smul cDLy).add (cy.smul cDV)).sub
    ((clog.smul cDVy).add (cVy.smul cDL))).neg
  rw [← green_deltoid dM dP cM' cP']
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  have h1 : x 1 = 1 := by simp [hx]
  have h2 : x I = 0 := by simp [hx]
  have h3 : y 1 = 0 := by simp [hy]
  have h4 : y I = 1 := by simp [hy]
  simp only [hM', hP', hDLx, hDLy, hDV, hDVx, hDVy, hDL, hDn, add_apply, _root_.sub_apply,
    _root_.neg_apply, _root_.smul_apply, h1, h2, h3, h4, smul_eq_mul]
  have h5 : nq z ε w = (w.re - z.re) ^ 2 + (w.im - z.im) ^ 2 + ε ^ 2 := rfl
  have h6 := hn w
  field_simp
  rw [h5]
  ring

end Regularized

/-! ### The limit `ε → 0` -/

/-- The integral of the approximate identity. -/
theorem integral_approx_identity : ∫ u : ℂ, 2 / (1 + ‖u‖ ^ 2) ^ 2 = 2 * π := by
  rw [integral_fun_norm_addHaar volume fun r : ℝ ↦ 2 / (1 + r ^ 2) ^ 2,
    Complex.finrank_real_complex]
  have hb : volume.real (ball (0 : ℂ) 1) = π := by
    rw [Measure.real, Complex.volume_ball]
    simp
  have hd : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun r : ℝ ↦ -(1 + r ^ 2)⁻¹)
      (r * (2 / (1 + r ^ 2) ^ 2)) r := by
    intro r _
    have h := (((hasDerivAt_pow 2 r).const_add 1).inv (by positivity)).neg
    exact h.congr_deriv (by push_cast; ring)
  have ht : Tendsto (fun r : ℝ ↦ -(1 + r ^ 2)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℝ ↦ (1 + r ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))
    simpa using h.neg
  have hi := integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun r hr ↦ by
    have : (0 : ℝ) < r := hr
    positivity) ht
  have h1 : ∫ r in Ioi (0 : ℝ), r ^ (2 - 1) • (2 / (1 + r ^ 2) ^ 2) = 1 := by
    simp only [Nat.add_one_sub_one, pow_one, smul_eq_mul]
    rw [hi]
    norm_num
  rw [h1, hb]
  simp

theorem integrable_approx_identity : Integrable fun u : ℂ ↦ 2 / (1 + ‖u‖ ^ 2) ^ 2 := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := volume) (r := 4)
    (by rw [Complex.finrank_real_complex]; norm_num)
  refine (h.const_mul 2).congr (.of_forall fun u ↦ ?_)
  have h1 : (0 : ℝ) ≤ 1 + ‖u‖ ^ 2 := by positivity
  simp only
  rw [show -(4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1, Real.rpow_natCast,
    div_eq_mul_inv]

theorem tendsto_approx_identity {z : ℂ} (hz : cuspF z < 0) :
    Tendsto (fun k : ℕ ↦ ∫ w in deltoid,
      cuspV w * (2 * (1 / (k + 1 : ℝ)) ^ 2 / nq z (1 / (k + 1 : ℝ)) w ^ 2)) atTop
      (𝓝 (2 * π * cuspV z)) := by
  set e : ℕ → ℝ := fun k ↦ 1 / (k + 1 : ℝ) with he
  have he0 : ∀ k, 0 < e k := fun k ↦ by simp only [he]; positivity
  have helim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : MeasurableSet deltoid := isCompact_deltoid.isClosed.measurableSet
  obtain ⟨B, hB⟩ := isCompact_deltoid.exists_bound_of_continuousOn continuous_cuspV.continuousOn
  set F : ℕ → ℂ → ℝ := fun k u ↦ deltoid.indicator cuspV (z + e k • u) * (2 / (1 + ‖u‖ ^ 2) ^ 2)
    with hF
  have hchange : ∀ k, ∫ w in deltoid, cuspV w * (2 * (e k) ^ 2 / nq z (e k) w ^ 2) =
      ∫ u, F k u := by
    intro k
    set f : ℂ → ℝ := deltoid.indicator fun w ↦ cuspV w * (2 * (e k) ^ 2 / nq z (e k) w ^ 2) with hf
    have h1 : ∫ u, f (z + e k • u) = ((e k) ^ 2)⁻¹ * ∫ w, f w := by
      rw [Measure.integral_comp_smul volume (fun u ↦ f (z + u)) (e k),
        integral_add_left_eq_self f z, Complex.finrank_real_complex, smul_eq_mul,
        abs_of_nonneg (by positivity)]
    have h2 : ∀ u, f (z + e k • u) = ((e k) ^ 2)⁻¹ * F k u := by
      intro u
      have h3 : nq z (e k) (z + e k • u) = (e k) ^ 2 * (1 + ‖u‖ ^ 2) := by
        rw [nq, Complex.sq_norm, normSq_apply]
        simp only [add_re, add_im, real_smul, re_ofReal_mul, im_ofReal_mul]
        ring
      have h4 : (e k) ≠ 0 := (he0 k).ne'
      have h5 : (0 : ℝ) < 1 + ‖u‖ ^ 2 := by positivity
      simp only [hf, hF]
      by_cases hu : z + e k • u ∈ deltoid
      · rw [indicator_of_mem hu, indicator_of_mem hu, h3]
        field_simp
      · rw [indicator_of_notMem hu, indicator_of_notMem hu, zero_mul, mul_zero]
    rw [← integral_indicator hm, ← hf]
    simp only [h2] at h1
    rw [integral_const_mul] at h1
    have h6 : ((e k) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (he0 k).ne')
    exact (mul_left_cancel₀ h6 h1).symm
  have hlim : Tendsto (fun k ↦ ∫ u, F k u) atTop (𝓝 (∫ u : ℂ, cuspV z * (2 / (1 + ‖u‖ ^ 2) ^ 2))) := by
    refine tendsto_integral_of_dominated_convergence (fun u ↦ |B| * (2 / (1 + ‖u‖ ^ 2) ^ 2))
      (fun k ↦ ?_) (integrable_approx_identity.const_mul _) (fun k ↦ .of_forall fun u ↦ ?_)
      (.of_forall fun u ↦ ?_)
    · refine Measurable.aestronglyMeasurable (Measurable.mul ?_ (by fun_prop))
      exact (continuous_cuspV.measurable.indicator hm).comp (by fun_prop)
    · have h1 : (0 : ℝ) ≤ 2 / (1 + ‖u‖ ^ 2) ^ 2 := by positivity
      rw [hF, norm_mul, Real.norm_of_nonneg h1]
      refine mul_le_mul_of_nonneg_right ?_ h1
      by_cases hu : z + e k • u ∈ deltoid
      · rw [indicator_of_mem hu]
        exact (hB _ hu).trans (le_abs_self _)
      · rw [indicator_of_notMem hu, norm_zero]
        exact abs_nonneg _
    · have h1 : Tendsto (fun k ↦ z + e k • u) atTop (𝓝 z) := by
        have h := (helim.smul_const u).const_add z
        rwa [zero_smul, add_zero] at h
      have h2 : ∀ᶠ w in 𝓝 z, w ∈ deltoid := by
        refine Filter.eventually_of_mem ((isOpen_lt continuous_cuspF continuous_const).mem_nhds
          (show z ∈ {b | cuspF b < 0} from hz)) fun w hw ↦ ?_
        rw [deltoid_eq]
        exact le_of_lt (show cuspF w < 0 from hw)
      have h3 : Tendsto (fun k ↦ cuspV (z + e k • u)) atTop (𝓝 (cuspV z)) :=
        (continuous_cuspV.tendsto z).comp h1
      refine (h3.congr' ?_).mul_const _
      exact (h1.eventually h2).mono fun k hk ↦ (indicator_of_mem hk _).symm
  have hval : ∫ u : ℂ, cuspV z * (2 / (1 + ‖u‖ ^ 2) ^ 2) = 2 * π * cuspV z := by
    rw [integral_const_mul, integral_approx_identity, mul_comm]
  rw [hval] at hlim
  exact hlim.congr fun k ↦ (hchange k).symm

theorem integrableOn_log_deltoid (z : ℂ) :
    IntegrableOn (fun w ↦ Real.log ‖z - w‖) deltoid :=
  (TauCeti.locallyIntegrable_log_norm_sub (μ := (volume : Measure ℂ)) z).integrableOn_isCompact
    isCompact_deltoid

theorem tendsto_log_regularized (z : ℂ) :
    Tendsto (fun k : ℕ ↦ ∫ w in deltoid, Real.log (nq z (1 / (k + 1 : ℝ)) w)) atTop
      (𝓝 (2 * ∫ w in deltoid, Real.log ‖z - w‖)) := by
  set e : ℕ → ℝ := fun k ↦ 1 / (k + 1 : ℝ) with he
  have he0 : ∀ k, 0 < e k := fun k ↦ by simp only [he]; positivity
  have he1 : ∀ k, e k ≤ 1 := fun k ↦ by
    simp only [he]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have helim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : MeasurableSet deltoid := isCompact_deltoid.isClosed.measurableSet
  have hfin : volume deltoid ≠ ⊤ := isCompact_deltoid.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict deltoid) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have hn : ∀ k w, nq z (e k) w = ‖z - w‖ ^ 2 + (e k) ^ 2 := by
    intro k w
    rw [nq, norm_sub_rev, Complex.sq_norm, normSq_apply, sub_re, sub_im]
    ring
  set K : ℝ := Real.log ((‖z‖ + 2) ^ 2 + 1) with hK
  rw [← integral_const_mul]
  have hae : ∀ᵐ w ∂volume.restrict deltoid, w ∈ deltoid ∧ w ≠ z := by
    refine (ae_restrict_mem hm).and (ae_restrict_of_ae ?_)
    rw [ae_iff]; simp
  refine tendsto_integral_of_dominated_convergence (fun w ↦ |2 * Real.log ‖z - w‖| + |K|)
    (fun k ↦ ?_) (((integrableOn_log_deltoid z).const_mul 2).abs.add (integrable_const _))
    (fun k ↦ hae.mono fun w hw ↦ ?_) (hae.mono fun w hw ↦ ?_)
  · refine Measurable.aestronglyMeasurable (Measurable.log ?_)
    unfold nq; fun_prop
  · have hd : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hw.2.symm)
    have hw2 : ‖w‖ ≤ 2 := mem_closedBall_zero_iff.1 (deltoid_subset hw.1)
    have hd2 : ‖z - w‖ ≤ ‖z‖ + 2 := (norm_sub_le z w).trans (by linarith)
    have h1 : 2 * Real.log ‖z - w‖ ≤ Real.log (nq z (e k) w) := by
      rw [show 2 * Real.log ‖z - w‖ = Real.log (‖z - w‖ ^ 2) by rw [Real.log_pow]; norm_num, hn]
      exact Real.log_le_log (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
    have h2 : Real.log (nq z (e k) w) ≤ K := by
      rw [hn, hK]
      refine Real.log_le_log (by positivity) (add_le_add ?_ ?_)
      · exact pow_le_pow_left₀ (norm_nonneg _) hd2 2
      · exact pow_le_one₀ (he0 k).le (he1 k)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le (2 * Real.log ‖z - w‖), abs_nonneg K]
    · linarith [le_abs_self K, abs_nonneg (2 * Real.log ‖z - w‖)]
  · have hd : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hw.2.symm)
    have h1 : Tendsto (fun k ↦ nq z (e k) w) atTop (𝓝 (‖z - w‖ ^ 2)) := by
      have h := (helim.pow 2).const_add (‖z - w‖ ^ 2)
      rw [zero_pow two_ne_zero, add_zero] at h
      exact h.congr fun k ↦ (hn k w).symm
    have h2 := h1.log (pow_ne_zero 2 hd.ne')
    rw [Real.log_pow] at h2
    exact h2

end AKMW.Examples

end
