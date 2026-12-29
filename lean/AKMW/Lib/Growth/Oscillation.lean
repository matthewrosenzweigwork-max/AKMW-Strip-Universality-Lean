module

public import TauCeti.Analysis.Sobolev.W1p.BoundedMeanOscillation
public import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Mean oscillation and nested averages (paper 1184-1205)

For a Lipschitz function with compact support in the plane, the mean oscillation on every disc is
at most `8 ‖∇v‖₂`, whatever the radius (1187-1190). Consequently the averages over two nested discs
of comparable size differ by a bounded amount (1201-1205).
-/

open MeasureTheory Filter Topology Set Metric Complex TopologicalSpace Module
open scoped ENNReal NNReal

public section

namespace AKMW.Growth

variable {v : ℂ → ℝ} {K : ℝ≥0} {E : ℝ}

theorem memLp_fderiv (hv : LipschitzWith K v) (hc : HasCompactSupport v) :
    MemLp (fderiv ℝ v) 2 volume := by
  have hm : AEStronglyMeasurable (fderiv ℝ v) volume :=
    (measurable_fderiv ℝ v).aestronglyMeasurable
  have h1 : MemLp (fderiv ℝ v) 2 (volume.restrict (tsupport v)) := by
    have : IsFiniteMeasure ((volume : Measure ℂ).restrict (tsupport v)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hc.measure_lt_top⟩
    exact MemLp.of_bound hm.restrict (K : ℝ)
      (.of_forall fun z ↦ norm_fderiv_le_of_lipschitz ℝ hv)
  rw [← memLp_indicator_iff_restrict (isClosed_tsupport v).nullMeasurableSet] at h1
  convert h1 using 1
  symm
  rw [indicator_eq_self]
  intro z hz
  by_contra hcon
  exact hz (fderiv_of_notMem_tsupport ℝ hcon)

/-- (1184-1190): the mean oscillation of `v` on every disc is at most `8 ‖∇v‖₂`. -/
theorem oscillation_le (hv : LipschitzWith K v) (hc : HasCompactSupport v)
    (hE : ∫⁻ z, ‖fderiv ℝ v z‖ₑ ^ 2 ≤ ENNReal.ofReal E) (x : ℂ) (r : ℝ) :
    ⨍ y in ball x r, |v y - ⨍ z in ball x r, v z| ≤ 8 * √E := by
  have hw : TauCeti.HasWeakFDerivOn volume ⊤ v (fderiv ℝ v) :=
    hv.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv
  have h2 : (2 : ℝ≥0∞) = (finrank ℝ ℂ : ℝ≥0∞) := by rw [Complex.finrank_real_complex]; norm_num
  have hvL : MemLp v 2 (volume.restrict ((⊤ : Opens ℂ) : Set ℂ)) :=
    (hv.continuous.memLp_of_hasCompactSupport hc).restrict _
  obtain ⟨u, hu, hgu⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hvL
    ((memLp_fderiv hv hc).restrict _) hw
  have hu' : (TauCeti.W1p.value u : ℂ → ℝ) =ᵐ[volume] v := by simpa using hu
  have hgu' : (TauCeti.W1p.gradient u : ℂ → ℂ) =ᵐ[volume]
      fun x ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ v x) := by simpa using hgu
  have h1 := TauCeti.W1p.setLAverage_enorm_value_sub_setAverage_ball_le h2 (x := x) (r := r)
    (subset_univ _) u
  have e1 : ⨍ z in ball x r, TauCeti.W1p.value u z = ⨍ z in ball x r, v z := by
    rw [setAverage_eq, setAverage_eq, integral_congr_ae (ae_restrict_of_ae hu')]
  rw [e1] at h1
  have e2 : ⨍⁻ y in ball x r, ‖TauCeti.W1p.value u y - ⨍ z in ball x r, v z‖ₑ =
      ⨍⁻ y in ball x r, ‖v y - ⨍ z in ball x r, v z‖ₑ := by
    rw [setLAverage_eq, setLAverage_eq]
    congr 1
    refine lintegral_congr_ae (ae_restrict_of_ae (hu'.mono fun y hy ↦ ?_))
    simp only [hy]
  rw [e2] at h1
  have h3 : eLpNorm (TauCeti.W1p.gradient u) 2 (volume.restrict (ball x r)) ≤
      ENNReal.ofReal √E := by
    calc eLpNorm (TauCeti.W1p.gradient u) 2 (volume.restrict (ball x r))
        ≤ eLpNorm (TauCeti.W1p.gradient u) 2 volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = eLpNorm (fderiv ℝ v) 2 volume := by
          rw [eLpNorm_congr_ae hgu']
          have hm : AEStronglyMeasurable (fderiv ℝ v) volume :=
            (measurable_fderiv ℝ v).aestronglyMeasurable
          refine eLpNorm_congr_norm_ae ?_ hm
            (Eventually.of_forall fun z ↦ LinearIsometryEquiv.norm_map _ _)
          exact (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp_aestronglyMeasurable hm
      _ = (∫⁻ z, ‖fderiv ℝ v z‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
            (measurable_fderiv ℝ v).aestronglyMeasurable]
          simp
      _ ≤ (ENNReal.ofReal E) ^ (1 / 2 : ℝ) := by gcongr
      _ = ENNReal.ofReal √E := by
          rcases le_total 0 E with h0 | h0
          · rw [ENNReal.ofReal_rpow_of_nonneg h0 (by norm_num), Real.sqrt_eq_rpow]
          · rw [ENNReal.ofReal_of_nonpos h0, Real.sqrt_eq_zero_of_nonpos h0]; simp
  have h4 : (volume (ball (0 : ℂ) 1)) ^ (-(finrank ℝ ℂ : ℝ)⁻¹) ≤ 1 := by
    refine ENNReal.rpow_le_one_of_one_le_of_neg ?_ (by simp)
    rw [Complex.volume_ball]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.one_le_coe_iff]
    exact_mod_cast (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ Real.pi)
  have h5 : ⨍⁻ y in ball x r, ‖v y - ⨍ z in ball x r, v z‖ₑ ≤ ENNReal.ofReal (8 * √E) := by
    refine h1.trans ?_
    rw [Complex.finrank_real_complex] at h4 ⊢
    calc _ ≤ (2 : ℝ≥0∞) ^ (2 + 1) * 1 * ENNReal.ofReal √E := by gcongr
      _ = ENNReal.ofReal (8 * √E) := by
          rw [ENNReal.ofReal_mul (by norm_num), mul_one]
          norm_num
  have h6 : ⨍ y in ball x r, |v y - ⨍ z in ball x r, v z| =
      (⨍⁻ y in ball x r, ‖v y - ⨍ z in ball x r, v z‖ₑ).toReal := by
    have hm : AEStronglyMeasurable (fun y ↦ v y - ⨍ z in ball x r, v z)
        (volume.restrict (ball x r)) :=
      (hv.continuous.sub continuous_const).aestronglyMeasurable
    simp only [← Real.norm_eq_abs]
    rw [setAverage_eq, setLAverage_eq, integral_norm_eq_lintegral_eNorm hm, ENNReal.toReal_div,
      measureReal_def, smul_eq_mul, inv_mul_eq_div]
  rw [h6]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h5

/-- (1201-1205): the averages over nested discs of comparable size. -/
theorem abs_average_sub_le (hv : LipschitzWith K v) (hc : HasCompactSupport v)
    (hE : ∫⁻ z, ‖fderiv ℝ v z‖ₑ ^ 2 ≤ ENNReal.ofReal E) {x y : ℂ} {r R : ℝ} (hr : 0 < r)
    (hR : R ≤ 2 * r) (hsub : ball x r ⊆ ball y R) :
    |(⨍ z in ball x r, v z) - ⨍ z in ball y R, v z| ≤ 32 * √E := by
  have hR0 : 0 < R := by
    by_contra hcon
    rw [ball_eq_empty.2 (not_lt.1 hcon)] at hsub
    exact hsub (mem_ball_self hr)
  set m := ⨍ z in ball y R, v z with hm
  have hcont : Continuous fun z ↦ v z - m := hv.continuous.sub continuous_const
  have hi : ∀ (c : ℂ) (t : ℝ), IntegrableOn (fun z ↦ v z - m) (ball c t) := fun c t ↦
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall c t)).mono_set
      ball_subset_closedBall
  have hiv : IntegrableOn v (ball x r) :=
    (hv.continuous.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall
  have hvol : ∀ (c : ℂ) (t : ℝ), 0 < t → volume.real (ball c t) = Real.pi * t ^ 2 := by
    intro c t ht
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal ht.le]
    simp [mul_comm]
  have hpi := Real.pi_pos
  have h1 : (⨍ z in ball x r, v z) - m = ⨍ z in ball x r, (v z - m) := by
    rw [setAverage_eq, setAverage_eq, integral_sub hiv (integrableOn_const measure_ball_lt_top.ne),
      setIntegral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul, hvol x r hr]
    field_simp
  have h2 : ∫ z in ball x r, |v z - m| ≤ ∫ z in ball y R, |v z - m| :=
    setIntegral_mono_set (hi y R).abs (.of_forall fun z ↦ abs_nonneg _)
      (.of_forall fun _ h ↦ hsub h)
  have h3 := oscillation_le hv hc hE y R
  rw [← hm, setAverage_eq, smul_eq_mul, hvol y R hR0, inv_mul_le_iff₀ (by positivity)] at h3
  rw [h1, setAverage_eq, smul_eq_mul, hvol x r hr, abs_mul, abs_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  refine (abs_integral_le_integral_abs.trans h2).trans (h3.trans ?_)
  have h4 : R ^ 2 ≤ 4 * r ^ 2 := by nlinarith
  calc Real.pi * R ^ 2 * (8 * √E) ≤ Real.pi * (4 * r ^ 2) * (8 * √E) := by gcongr
    _ = Real.pi * r ^ 2 * (32 * √E) := by ring

end AKMW.Growth

end
