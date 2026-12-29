module

public import AKMW.Lib.Dbar.Transfer
public import AKMW.Lib.Potential.Laplace
public import AKMW.Lib.Potential.LogKernel
public import TauCeti.Analysis.Complex.LogOneAddNormSq
public import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# The curvature of `b_{N,R}` (1504-1509)

`eq:curv`: `Δ₀ b = 4 R² ∫ (R² + |z - w|²)⁻² dν(w) - 4 π ν` in distributions on `ℂ`.
-/

open MeasureTheory Filter Topology Set Metric Complex TopologicalSpace
open scoped ENNReal ContDiff Distributions

public section

namespace AKMW.Dbar

variable {R : ℝ} {φ : ℂ → ℝ} {ν : Measure ℂ}

/-- The regular part `4 R² / (R² + |u|²)²` of the curvature (1506-1507). -/
@[expose] noncomputable def curvKer (R : ℝ) (u : ℂ) : ℝ := 4 * R ^ 2 / (‖u‖ ^ 2 + R ^ 2) ^ 2

theorem curvKer_nonneg (R : ℝ) (u : ℂ) : 0 ≤ curvKer R u := by unfold curvKer; positivity

theorem continuous_curvKer (hR : 0 < R) : Continuous (curvKer R) := by
  unfold curvKer
  exact continuous_const.div (by fun_prop) fun u ↦ by positivity

theorem curvKer_le (hR : 0 < R) (u : ℂ) : curvKer R u ≤ 4 / R ^ 2 := by
  have h2 : 0 < R ^ 2 := by positivity
  rw [curvKer, div_le_div_iff₀ (by positivity) h2]
  have h3 : R ^ 2 * R ^ 2 ≤ (‖u‖ ^ 2 + R ^ 2) ^ 2 := by
    rw [← sq]; gcongr; linarith [sq_nonneg ‖u‖]
  linarith

/-- Green's identity for `log (|z - w|² + R²)`. -/
theorem integral_log_add_mul_laplacian (hR : 0 < R) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (w : ℂ) :
    ∫ z, Real.log (‖z - w‖ ^ 2 + R ^ 2) * (Laplacian.laplacian φ : ℂ → ℝ) z =
      ∫ z, curvKer R (z - w) * φ z := by
  have hu : ContDiff ℝ 2 fun z : ℂ ↦ Real.log (‖z - w‖ ^ 2 + R ^ 2) :=
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const).log
      fun z ↦ by simp only [id]; positivity
  have h := ContDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume)
    (Ω := (⊤ : Opens ℂ)) hu.contDiffOn ⟨φ, hφ, hc, by simp⟩
  refine Eq.trans (integral_congr_ae (.of_forall fun z ↦ ?_)) (h.trans
    (integral_congr_ae (.of_forall fun z ↦ ?_)))
  · simp only [smul_eq_mul]; exact mul_comm _ _
  · change φ z • (Laplacian.laplacian (fun z : ℂ ↦ Real.log (‖z - w‖ ^ 2 + R ^ 2)) : ℂ → ℝ) z = _
    simp only [TauCeti.laplacian_log_norm_sub_sq_add (by positivity : 0 < R ^ 2), curvKer,
      smul_eq_mul]
    exact mul_comm _ _

/-- `Δ₀ log |· - w| = 2 π δ_w` (1504). -/
theorem integral_log_mul_laplacian (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (w : ℂ) :
    ∫ z, Real.log ‖z - w‖ * (Laplacian.laplacian φ : ℂ → ℝ) z = 2 * Real.pi * φ w := by
  have h := (Measure.dirac w).integral_laplacian_mul_logarithmicPotential
    (integrable_dirac (by simp)) (hφ.of_le (by simp)) hc
  rw [integral_dirac] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [Measure.logarithmicPotential_def, integral_dirac]
  exact mul_comm _ _

theorem integrable_log_mul_laplacian (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (w : ℂ) :
    Integrable fun z ↦ Real.log ‖z - w‖ * (Laplacian.laplacian φ : ℂ → ℝ) z := by
  have h1 : LocallyIntegrable (fun z : ℂ ↦ Real.log ‖z - w‖) volume := by
    have h := (TauCeti.locallyIntegrable_log_norm (E := ℂ) (μ := volume))
    rw [locallyIntegrable_iff] at h ⊢
    intro K hK
    have hK' : IsCompact ((fun z ↦ z - w) '' K) := hK.image (by fun_prop)
    have h2 := h _ hK'
    have h3 := (measurePreserving_sub_right volume w).integrableOn_comp_preimage
      (Homeomorph.subRight w).measurableEmbedding (f := fun z : ℂ ↦ Real.log ‖z‖)
      (s := (fun z ↦ z - w) '' K)
    exact (h3.2 h2).mono_set (subset_preimage_image _ _)
  simpa using h1.integrable_smul_right_of_hasCompactSupport (Potential.continuous_laplacian hφ)
    (Potential.hasCompactSupport_laplacian hc)

/-- The identity of (1463-1466): `log (1 + R²/|u|²) = log (|u|² + R²) - 2 log |u|`, `u ≠ 0`. -/
theorem transferKer_eq {u : ℂ} (hu : u ≠ 0) :
    transferKer R u = Real.log (‖u‖ ^ 2 + R ^ 2) - 2 * Real.log ‖u‖ := by
  have h : 0 < ‖u‖ ^ 2 := by have := norm_pos_iff.2 hu; positivity
  rw [transferKer, show 1 + R ^ 2 / ‖u‖ ^ 2 = (‖u‖ ^ 2 + R ^ 2) / ‖u‖ ^ 2 by field_simp,
    Real.log_div (by positivity) h.ne', Real.log_pow]
  norm_num

/-- The curvature of the kernel with a fixed pole. -/
theorem integral_transferKer_mul_laplacian (hR : 0 < R) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (w : ℂ) :
    ∫ z, transferKer R (z - w) * (Laplacian.laplacian φ : ℂ → ℝ) z =
      (∫ z, curvKer R (z - w) * φ z) - 4 * Real.pi * φ w := by
  have i1 : Integrable fun z ↦ Real.log (‖z - w‖ ^ 2 + R ^ 2) *
      (Laplacian.laplacian φ : ℂ → ℝ) z := by
    refine Continuous.integrable_of_hasCompactSupport (Continuous.mul (Continuous.log (by fun_prop)
      fun z ↦ by positivity) (Potential.continuous_laplacian hφ))
      (Potential.hasCompactSupport_laplacian hc).mul_left
  have i2 := (integrable_log_mul_laplacian hφ hc w).const_mul 2
  have h : ∀ᵐ z : ℂ, transferKer R (z - w) * (Laplacian.laplacian φ : ℂ → ℝ) z =
      Real.log (‖z - w‖ ^ 2 + R ^ 2) * (Laplacian.laplacian φ : ℂ → ℝ) z -
        2 * (Real.log ‖z - w‖ * (Laplacian.laplacian φ : ℂ → ℝ) z) := by
    have h0 : ∀ᵐ z : ℂ, z ≠ w := by simp [ae_iff]
    filter_upwards [h0] with z hz
    rw [transferKer_eq (sub_ne_zero.2 hz)]; ring
  rw [integral_congr_ae h, integral_sub i1 i2, integral_const_mul,
    integral_log_add_mul_laplacian hR hφ hc, integral_log_mul_laplacian hφ hc]
  ring

/-- `eq:curv` (1504-1509), tested against `φ`; Lebesgue measure on both sides. -/
theorem integral_transfer_mul_laplacian [IsFiniteMeasure ν] (hR : 0 < R)
    (hi : ∀ z, Integrable (fun w ↦ transferKer R (z - w)) ν) {B : ℝ}
    (hB : ∀ z, transfer R ν z ≤ B) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ z, transfer R ν z * (Laplacian.laplacian φ : ℂ → ℝ) z =
      (∫ z, (∫ w, curvKer R (z - w) ∂ν) * φ z) - 4 * Real.pi * ∫ w, φ w ∂ν := by
  have hLc := Potential.continuous_laplacian hφ
  have hLs := Potential.hasCompactSupport_laplacian hc
  have hLi : Integrable (Laplacian.laplacian φ : ℂ → ℝ) :=
    hLc.integrable_of_hasCompactSupport hLs
  have hsub : Measurable fun x : ℂ × ℂ ↦ x.1 - x.2 := measurable_fst.sub measurable_snd
  have hm : Measurable fun x : ℂ × ℂ ↦
      transferKer R (x.1 - x.2) * (Laplacian.laplacian φ : ℂ → ℝ) x.1 :=
    ((measurable_transferKer R).comp hsub).mul (hLc.measurable.comp measurable_fst)
  have ip : Integrable (fun x : ℂ × ℂ ↦
      transferKer R (x.1 - x.2) * (Laplacian.laplacian φ : ℂ → ℝ) x.1) (volume.prod ν) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨.of_forall fun z ↦ (hi z).mul_const ((Laplacian.laplacian φ : ℂ → ℝ) z), ?_⟩
    have e : ∀ z, ∫ w, ‖transferKer R (z - w) * (Laplacian.laplacian φ : ℂ → ℝ) z‖ ∂ν =
        transfer R ν z * ‖(Laplacian.laplacian φ : ℂ → ℝ) z‖ := fun z ↦ by
      simp only [norm_mul, Real.norm_of_nonneg (transferKer_nonneg _ _)]
      rw [integral_mul_const, transfer]
    simp only [e]
    refine hLi.norm.bdd_mul (c := B) (measurable_transfer R ν).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (transfer_nonneg _ _ _)]; exact hB z
  have iφ : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hc
  have ic : Integrable (fun x : ℂ × ℂ ↦ curvKer R (x.1 - x.2) * φ x.1) (volume.prod ν) := by
    refine (iφ.comp_fst ν).bdd_mul (c := 4 / R ^ 2)
      ((continuous_curvKer hR).measurable.comp hsub).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (curvKer_nonneg _ _)]; exact curvKer_le hR _
  have iν : Integrable φ ν := by
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ.continuous
    exact Integrable.of_bound hφ.continuous.aestronglyMeasurable C (.of_forall hC)
  calc _ = ∫ z, ∫ w, transferKer R (z - w) * (Laplacian.laplacian φ : ℂ → ℝ) z ∂ν := by
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        simp only [integral_mul_const, transfer]
    _ = ∫ w, (∫ z, transferKer R (z - w) * (Laplacian.laplacian φ : ℂ → ℝ) z) ∂ν :=
        integral_integral_swap ip
    _ = ∫ w, ((∫ z, curvKer R (z - w) * φ z) - 4 * Real.pi * φ w) ∂ν :=
        integral_congr_ae (.of_forall fun w ↦ integral_transferKer_mul_laplacian hR hφ hc w)
    _ = (∫ w, (∫ z, curvKer R (z - w) * φ z) ∂ν) - 4 * Real.pi * ∫ w, φ w ∂ν := by
        have ic' : Integrable (fun w ↦ ∫ z, curvKer R (z - w) * φ z) ν := ic.integral_prod_right
        rw [integral_sub ic' (iν.const_mul _), integral_const_mul]
    _ = _ := by
        have h := integral_integral_swap (f := fun z w ↦ curvKer R (z - w) * φ z) ic
        rw [← h]
        congr 1
        exact integral_congr_ae (.of_forall fun z ↦ integral_mul_const _ _)

end AKMW.Dbar

end
