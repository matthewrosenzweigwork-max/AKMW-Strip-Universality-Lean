module

public import AKMW.Lib.Examples.DeltoidPotential
public import AKMW.Lib.Examples.Disc
public import AKMW.Lib.Examples.Fields
public import AKMW.Lib.Examples.Sufficiency
public import AKMW.Defs.LocalDroplet
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# The deltoid is a local droplet

`2 1_D dA` on the deltoid is the local droplet of `Q(z) = 2|z|² - (2/3) Re z³`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate Real

public section

namespace AKMW.Examples

/-- The field of the deltoid droplet. -/
@[expose] noncomputable def cuspQ (z : ℂ) : ℝ := 2 * ‖z‖ ^ 2 - 2 / 3 * (z ^ 3).re

theorem contDiff_cuspQ : ContDiff ℝ 2 cuspQ := by
  have h1 : ContDiff ℝ 2 fun z : ℂ ↦ ‖z‖ ^ 2 := contDiff_norm_sq ℝ
  have h2 : ContDiff ℝ 2 fun z : ℂ ↦ (z ^ 3).re := reCLM.contDiff.comp (contDiff_id.pow 3)
  exact (contDiff_const.mul h1).sub (contDiff_const.mul h2)

theorem continuous_cuspQ : Continuous cuspQ := contDiff_cuspQ.continuous

theorem fieldLap_cuspQ (z : ℂ) : fieldLap (fun w ↦ (cuspQ w : EReal)) z = 2 := by
  rw [fieldLap_coe]
  have hq : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) z := (contDiff_norm_sq ℝ).contDiffAt
  have hh : InnerProductSpace.HarmonicAt (fun w : ℂ ↦ (w ^ 3).re) z :=
    (analyticAt_id.pow 3).harmonicAt_re
  have hΔq : Laplacian.laplacian (fun w : ℂ ↦ ‖w‖ ^ 2) z = 4 := by
    have h := TauCeti.laplacian_norm_sub_sq (0 : ℂ) z
    simp only [sub_zero] at h
    rw [h, Complex.finrank_real_complex]
    norm_num
  have ha : ContDiffAt ℝ 2 ((2 : ℝ) • fun w : ℂ ↦ ‖w‖ ^ 2) z := hq.const_smul (2 : ℝ)
  have hb : ContDiffAt ℝ 2 ((-(2 / 3) : ℝ) • fun w : ℂ ↦ (w ^ 3).re) z :=
    hh.1.const_smul (-(2 / 3) : ℝ)
  have h1 : cuspQ = (2 : ℝ) • (fun w : ℂ ↦ ‖w‖ ^ 2) +
      (-(2 / 3) : ℝ) • (fun w : ℂ ↦ (w ^ 3).re) := by
    funext w
    simp only [cuspQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have sa : Laplacian.laplacian ((2 : ℝ) • fun w : ℂ ↦ ‖w‖ ^ 2) z = 8 := by
    rw [InnerProductSpace.laplacian_smul _ hq, hΔq]; norm_num
  have sb : Laplacian.laplacian ((-(2 / 3) : ℝ) • fun w : ℂ ↦ (w ^ 3).re) z = 0 := by
    have h0 : Laplacian.laplacian (fun w : ℂ ↦ (w ^ 3).re) z = 0 := hh.2.eq_of_nhds
    rw [InnerProductSpace.laplacian_smul _ hh.1, h0, smul_zero]
  rw [h1, ha.laplacian_add hb, sa, sb]
  norm_num

theorem area_deltoid : area deltoid = ENNReal.ofReal (1 / 2) := by
  have h : volume deltoid = ENNReal.ofReal (π / 2) := by
    rw [← volume_real_deltoid, Measure.real,
      ENNReal.ofReal_toReal isCompact_deltoid.measure_lt_top.ne]
  rw [area, smul_apply, h, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem isProbability_cusp : IsProbabilityMeasure ((2 : ℝ≥0∞) • area.restrict deltoid) := by
  refine ⟨?_⟩
  rw [smul_apply, Measure.restrict_apply_univ, area_deltoid, smul_eq_mul,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.ofReal_one]

theorem integral_log_cusp {z : ℂ} (hz : z ∈ deltoid) :
    ∫ w, Real.log ‖z - w‖ ∂((2 : ℝ≥0∞) • area.restrict deltoid) = 2 * cuspV z := by
  rw [integral_smul_measure, integral_area_restrict, integral_log_deltoid hz, smul_eq_mul,
    ENNReal.toReal_ofNat, inv_mul_cancel_left₀ Real.pi_ne_zero]

theorem cusp_compl_null : ((2 : ℝ≥0∞) • area.restrict deltoid) deltoidᶜ = 0 := by
  rw [smul_apply, Measure.restrict_apply' isCompact_deltoid.isClosed.measurableSet,
    compl_inter_self, measure_empty, smul_zero]

theorem isEquilibrium_cusp :
    IsEquilibrium deltoid (fun w ↦ (cuspQ w : EReal))
      ((2 : ℝ≥0∞) • area.restrict deltoid) := by
  have := isProbability_cusp
  have h : ∀ z ∈ deltoid, (cuspQ z : EReal) =
      ((3 / 2 + 2 * ∫ w, Real.log ‖z - w‖ ∂((2 : ℝ≥0∞) • area.restrict deltoid) : ℝ) : EReal) := by
    intro z hz
    rw [integral_log_cusp hz, cuspV_eq, cuspQ]
    congr 1
    ring
  refine isEquilibrium_of_variational (R := 2) (k := 2 * ENNReal.ofReal π⁻¹)
    (fun z ↦ EReal.coe_ne_bot _)
    (continuous_coe_real_ereal.comp continuous_cuspQ).lowerSemicontinuous
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
    (smul_area_restrict_le deltoid_subset 2) cusp_compl_null (3 / 2)
    (fun z hz ↦ (h z hz).ge) ?_
  have h2 : ∀ᵐ z ∂((2 : ℝ≥0∞) • area.restrict deltoid), z ∈ deltoid :=
    mem_ae_iff.2 cusp_compl_null
  exact h2.mono h

/-- The deltoid is the local droplet of `2|z|² - (2/3) Re z³`. -/
theorem localDroplet_cusp :
    LocalDroplet (fun w ↦ (cuspQ w : EReal)) ((2 : ℝ≥0∞) • area.restrict deltoid) deltoid where
  compact := isCompact_deltoid
  area_pos := by rw [area_deltoid]; norm_num
  smooth := ⟨univ, subset_univ _, isC2On_coe isOpen_univ contDiff_cuspQ.contDiffOn⟩
  nonneg := .of_forall fun z ↦ by rw [fieldLap_cuspQ]; norm_num
  density := by
    simp only [fieldLap_cuspQ]
    rw [withDensity_const, ENNReal.ofReal_ofNat]
  equilibrium := isEquilibrium_cusp

theorem support_cusp (h : deltoid ⊆ closure (interior deltoid)) :
    ((2 : ℝ≥0∞) • area.restrict deltoid).support = deltoid :=
  support_smul_area_restrict isCompact_deltoid.isClosed h two_ne_zero

theorem deltoid_subset_closure_interior : deltoid ⊆ closure (interior deltoid) := by
  have h1 : {z | cuspF z < 0} ⊆ interior deltoid := by
    refine interior_maximal (fun z (hz : cuspF z < 0) ↦ ?_)
      (isOpen_lt continuous_cuspF continuous_const)
    rw [deltoid_eq]
    exact le_of_lt hz
  refine Subset.trans ?_ (closure_mono h1)
  rw [← cuspG_image_ball, deltoid_eq_image, ← closure_ball (0 : ℂ) one_ne_zero]
  exact image_closure_subset_closure_image continuous_cuspG

end AKMW.Examples

end
