module

public import TauCeti.Analysis.PDE.EnergyForm.LipschitzTest
public import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
public import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The truncation of a function with bounded Laplacian (paper 1144-1172)

Let `w` be `C¹` on an open set `O` with `Δ₀ w = -ρ` in distributions, and let `v` be Lipschitz with
compact support in `O` and equal to `max w 0` on `O`. We prove `Δ₀ v ≥ -ρ` on the whole plane
(1152-1155) and `∫ |∇v|² ≤ ∫ ρ v` (1168-1173). Instead of mollifying `v`, we test the equation of
`w` against the Lipschitz functions `v` and `φ v / (v + ε)` themselves.
-/

open MeasureTheory Filter Topology Set Metric Complex TopologicalSpace
open scoped ENNReal NNReal ContDiff Gradient Distributions RealInnerProductSpace

public section

namespace AKMW.Growth

/-- `v` is the truncation `max w 0`, where `Δ₀ w = -ρ` on `O` and `v` vanishes near the
complement of `O`. -/
structure Truncated (O : Set ℂ) (w v ρ : ℂ → ℝ) (K : ℝ≥0) : Prop where
  isOpen : IsOpen O
  smooth : ContDiffOn ℝ 1 w O
  eq : ∀ z ∈ O, v z = max (w z) 0
  lip : LipschitzWith K v
  compact : HasCompactSupport v
  supp : tsupport v ⊆ O
  locInt : LocallyIntegrable ρ volume
  nonneg : ∀ᵐ z, 0 ≤ ρ z
  weak : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
    ∫ z, w z * (Laplacian.laplacian φ : ℂ → ℝ) z = -∫ z, ρ z * φ z

variable {O : Set ℂ} {w v ρ φ : ℂ → ℝ} {K : ℝ≥0}

theorem fderiv_apply_gradient (f g : ℂ → ℝ) (z : ℂ) :
    fderiv ℝ f z (∇ g z) = ⟪∇ f z, ∇ g z⟫ := by
  rw [gradient, gradient, InnerProductSpace.toDual_symm_apply]

theorem fderiv_apply_gradient_comm (f g : ℂ → ℝ) (z : ℂ) :
    fderiv ℝ f z (∇ g z) = fderiv ℝ g z (∇ f z) := by
  rw [fderiv_apply_gradient, fderiv_apply_gradient, real_inner_comm]

theorem norm_gradient (f : ℂ → ℝ) (z : ℂ) : ‖∇ f z‖ = ‖fderiv ℝ f z‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

theorem fderiv_apply_gradient_self (f : ℂ → ℝ) (z : ℂ) :
    fderiv ℝ f z (∇ f z) = ‖fderiv ℝ f z‖ ^ 2 := by
  rw [fderiv_apply_gradient, real_inner_self_eq_norm_sq, norm_gradient]

namespace Truncated

theorem v_nonneg (h : Truncated O w v ρ K) (z : ℂ) : 0 ≤ v z := by
  by_cases hz : z ∈ O
  · rw [h.eq z hz]; exact le_max_right _ _
  · rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hz (h.supp h')]

/-- Where `v` vanishes, so does its gradient. -/
theorem fderiv_eq_zero (h : Truncated O w v ρ K) {z : ℂ} (hz : v z = 0) : fderiv ℝ v z = 0 :=
  IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y ↦ by rw [hz]; exact h.v_nonneg y)

/-- Where `v` is positive, its gradient is that of `w`. -/
theorem fderiv_eq (h : Truncated O w v ρ K) {z : ℂ} (hzO : z ∈ O) (hz : 0 < v z) :
    fderiv ℝ v z = fderiv ℝ w z := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [h.isOpen.mem_nhds hzO, h.lip.continuous.continuousAt.eventually (lt_mem_nhds hz)]
    with y hy hy0
  rw [h.eq y hy] at hy0 ⊢
  exact max_eq_left (by by_contra hc; rw [max_eq_right (not_le.1 hc).le] at hy0; exact hy0.false)

theorem fderiv_v_gradient_w (h : Truncated O w v ρ K) {z : ℂ} (hzO : z ∈ O) :
    fderiv ℝ v z (∇ w z) = ‖fderiv ℝ v z‖ ^ 2 := by
  rcases (h.v_nonneg z).eq_or_lt with h0 | h0
  · rw [h.fderiv_eq_zero h0.symm]; simp
  · rw [h.fderiv_eq hzO h0, fderiv_apply_gradient_self]

theorem continuousOn_gradient (h : Truncated O w v ρ K) : ContinuousOn (∇ w) O :=
  (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp_continuousOn
    (h.smooth.continuousOn_fderiv_of_isOpen h.isOpen le_rfl)

/-- The equation of `w`, tested against a nonnegative Lipschitz function. -/
theorem test (h : Truncated O w v ρ K) {ψ : ℂ → ℝ} {L : ℝ≥0} (hψ : LipschitzWith L ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ O) (h0 : ∀ z, 0 ≤ ψ z) :
    ∫ z in O, fderiv ℝ ψ z (∇ w z) ≤ ∫ z in O, ρ z * ψ z := by
  refine TauCeti.PDE.integral_fderiv_apply_le_integral_mul_of_lipschitzWith h.isOpen
    (h.continuousOn_gradient.locallyIntegrableOn h.isOpen.measurableSet)
    (h.locInt.locallyIntegrableOn O) (fun φ hφ hφc hφs _ ↦ ?_) hψ hc hs h0
  have hw : TauCeti.HasWeakFDerivOn volume ⟨O, h.isOpen⟩ w (fderiv ℝ w) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      ((h.smooth.continuousOn_fderiv_of_isOpen h.isOpen le_rfl).locallyIntegrableOn
        h.isOpen.measurableSet)
      fun z hz ↦ (h.smooth.differentiableOn one_ne_zero).differentiableAt (h.isOpen.mem_nhds hz)
  have h1 := hw.integral_laplacian_smul_eq_neg_integral_apply_gradient
    (⟨φ, hφ, hφc, hφs⟩ : 𝓓((⟨O, h.isOpen⟩ : Opens ℂ), ℝ))
  have h2 := h.weak φ hφ hφc hφs
  have e1 : ∫ z in O, fderiv ℝ φ z (∇ w z) = ∫ z, fderiv ℝ φ z (∇ w z) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [fderiv_of_notMem_tsupport ℝ fun h' ↦ hz (hφs h')]; simp
  have e2 : ∫ z in O, ρ z * φ z = ∫ z, ρ z * φ z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hz (hφs h'), mul_zero]
  rw [e1, e2]
  refine le_of_eq ?_
  have h3 : ∫ z, fderiv ℝ w z (∇ φ z) = ∫ z, ρ z * φ z := by
    have h4 : ∫ z, (Laplacian.laplacian φ : ℂ → ℝ) z • w z = -∫ z, fderiv ℝ w z (∇ φ z) := h1
    simp only [smul_eq_mul, mul_comm _ (w _)] at h4
    rw [h2] at h4
    exact (neg_injective h4).symm
  rw [← h3]
  exact integral_congr_ae (.of_forall fun z ↦ fderiv_apply_gradient_comm φ w z)

theorem integrable_rho_mul (h : Truncated O w v ρ K) {ψ : ℂ → ℝ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) : Integrable fun z ↦ ρ z * ψ z := by
  simpa only [smul_eq_mul, mul_comm] using
    h.locInt.integrable_smul_left_of_hasCompactSupport hψ hc

theorem norm_fderiv_le (h : Truncated O w v ρ K) (z : ℂ) : ‖fderiv ℝ v z‖ ≤ K :=
  norm_fderiv_le_of_lipschitz ℝ h.lip

/-- `∫ |∇v|² ≤ ∫ ρ v` (1168-1173), as real integrals. -/
theorem energy (h : Truncated O w v ρ K) :
    ∫ z, ‖fderiv ℝ v z‖ ^ 2 ≤ ∫ z, ρ z * v z := by
  have h1 := h.test h.lip h.compact h.supp h.v_nonneg
  rw [setIntegral_congr_fun h.isOpen.measurableSet fun z hz ↦ h.fderiv_v_gradient_w hz,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [fderiv_of_notMem_tsupport ℝ fun h' ↦ hz (h.supp h')]; simp,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hz (h.supp h'), mul_zero]] at h1
  exact h1

theorem integrable_fderiv_sq (h : Truncated O w v ρ K) :
    Integrable fun z ↦ ‖fderiv ℝ v z‖ ^ 2 := by
  have hm : AEStronglyMeasurable (fun z ↦ ‖fderiv ℝ v z‖ ^ 2) volume :=
    ((measurable_fderiv ℝ v).norm.pow_const 2).aestronglyMeasurable
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport v) fun z hz ↦ ?_).1
    (IntegrableOn.of_bound h.compact.measure_lt_top hm.restrict ((K : ℝ) ^ 2)
      (.of_forall fun z ↦ ?_))
  · by_contra hcon
    exact hz (by simp [fderiv_of_notMem_tsupport ℝ hcon])
  · rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.norm_fderiv_le z) 2

/-- `∫ |∇v|² ≤ ∫ ρ v` (1168-1173), as integrals in `[0, ∞]`. -/
theorem lintegral_energy (h : Truncated O w v ρ K) :
    ∫⁻ z, ‖fderiv ℝ v z‖ₑ ^ 2 ≤ ∫⁻ z, ENNReal.ofReal (v z * ρ z) := by
  have h1 : ∀ z, ‖fderiv ℝ v z‖ₑ ^ 2 = ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2) := fun z ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have h2 : ∀ z, v z * ρ z = ρ z * v z := fun z ↦ mul_comm _ _
  simp only [h1, h2]
  rw [← ofReal_integral_eq_lintegral_ofReal h.integrable_fderiv_sq
      (.of_forall fun z ↦ by positivity),
    ← ofReal_integral_eq_lintegral_ofReal (h.integrable_rho_mul h.lip.continuous h.compact)
      (h.nonneg.mono fun z hz ↦ mul_nonneg hz (h.v_nonneg z))]
  exact ENNReal.ofReal_le_ofReal h.energy

end Truncated

end AKMW.Growth

end
