module

public import AKMW.Lib.Potential.HatQGlobal
public import AKMW.Lib.Potential.Reduction
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl

/-!
# The distributional Laplacian of `hatQ` and its behaviour at infinity

`Δ₀ hatQ = 4π σ` on the whole plane, for Lebesgue measure; with `dA` the constant is `4`. At
infinity `hatQ(z) = c + 2 log |z| + O(1/|z|)`.
-/

open MeasureTheory Filter Topology Set Metric Complex TopologicalSpace
open scoped ENNReal ContDiff Distributions

public section

namespace AKMW.Potential

variable {Q : ℂ → EReal} {σ μ : Measure ℂ}

/-- The Laplacian of a test function has integral zero. -/
theorem integral_laplacian_eq_zero {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ z, (Laplacian.laplacian φ : ℂ → ℝ) z = 0 := by
  let ψ : 𝓓((⊤ : Opens ℂ), ℝ) := ⟨φ, hφ, hc, subset_univ _⟩
  have h1 : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ ↦ (1 : ℝ)) ((⊤ : Opens ℂ) : Set ℂ) :=
    fun x _ ↦ InnerProductSpace.harmonicAt_const _
  have h2 := (h1.weaklyHarmonicOn (μ := volume)).integral_laplacian_smul_eq_zero ψ
  have hψ : (ψ : ℂ → ℝ) = φ := rfl
  simp only [hψ, smul_eq_mul, mul_one] at h2
  exact h2

/-- The Laplacian of a test function is continuous with compact support. -/
theorem continuous_laplacian {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (Laplacian.laplacian φ : ℂ → ℝ) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  have h1 : Continuous (iteratedFDeriv ℝ 2 φ) := hφ.continuous_iteratedFDeriv (by simp)
  fun_prop

theorem hasCompactSupport_laplacian {φ : ℂ → ℝ} (hc : HasCompactSupport φ) :
    HasCompactSupport (Laplacian.laplacian φ : ℂ → ℝ) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  refine (hc.iteratedFDeriv (𝕜 := ℝ) 2).mono fun z hz h0 ↦ hz ?_
  simp only
  rw [h0]
  simp

/-- `hatQ` is locally integrable. -/
theorem IsMinimizer.locallyIntegrable (h : IsMinimizer Q σ) : LocallyIntegrable (realHat Q σ) := by
  have := h.prob
  have h1 := σ.locallyIntegrable_logarithmicPotential (integrable_posLog h.compact)
  have h2 : realHat Q σ = fun z ↦ potConst Q σ + 2 * σ.logarithmicPotential z := by
    funext z
    rw [realHat, Measure.logarithmicPotential_def]
  rw [h2]
  exact (locallyIntegrable_const _).add (h1.smul (2 : ℝ))


/-- `Δ₀ hatQ = 4π σ` in distributions on `ℂ`, for Lebesgue measure. -/
theorem IsMinimizer.integral_mul_laplacian (h : IsMinimizer Q σ) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ z, realHat Q σ z * (Laplacian.laplacian φ : ℂ → ℝ) z = 4 * Real.pi * ∫ z, φ z ∂σ := by
  have := h.prob
  have h1 := σ.integral_laplacian_mul_logarithmicPotential (integrable_posLog h.compact)
    (hφ.of_le (by simp)) hc
  have hL := continuous_laplacian hφ
  have hLc := hasCompactSupport_laplacian hc
  have h2 : Integrable fun z ↦ (Laplacian.laplacian φ : ℂ → ℝ) z * σ.logarithmicPotential z :=
    (σ.locallyIntegrable_logarithmicPotential
      (integrable_posLog h.compact)).integrable_smul_left_of_hasCompactSupport hL hLc
  have h3 : ∀ z, realHat Q σ z * (Laplacian.laplacian φ : ℂ → ℝ) z =
      potConst Q σ * (Laplacian.laplacian φ : ℂ → ℝ) z +
        2 * ((Laplacian.laplacian φ : ℂ → ℝ) z * σ.logarithmicPotential z) := by
    intro z
    rw [realHat, Measure.logarithmicPotential_def]
    ring
  simp only [h3]
  rw [integral_add ((hL.integrable_of_hasCompactSupport hLc).const_mul _) (h2.const_mul 2),
    integral_const_mul, integral_const_mul, integral_laplacian_eq_zero hφ hc, h1]
  ring

theorem integral_area (f : ℂ → ℝ) : ∫ z, f z ∂area = Real.pi⁻¹ * ∫ z, f z := by
  rw [area_eq, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 Real.pi_pos.le),
    smul_eq_mul]

/-- `Δ₀ hatQ = 4 σ` in distributions on `ℂ`, for `dA`. -/
theorem IsMinimizer.integral_hatQ_mul_laplacian (h : IsMinimizer Q σ) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ z, (hatQ Q σ z).toReal * (Laplacian.laplacian φ : ℂ → ℝ) z ∂area = 4 * ∫ z, φ z ∂σ := by
  simp only [h.toReal_hatQ]
  rw [integral_area, h.integral_mul_laplacian hφ hc]
  have := Real.pi_pos.ne'
  field_simp

/-- The logarithm centered at a point of a ball, far from the ball. -/
theorem abs_log_sub_log_le {z w : ℂ} {R : ℝ} (hw : ‖w‖ ≤ R) (hz : 2 * R ≤ ‖z‖) (hz0 : 0 < ‖z‖) :
    |Real.log ‖z - w‖ - Real.log ‖z‖| ≤ 2 * R / ‖z‖ := by
  have h1 := TauCeti.abs_planarNewtonianKernel_sub_sub_le hw hz hz0
  have hpi := Real.pi_pos
  rw [TauCeti.planarNewtonianKernel_def, TauCeti.planarNewtonianKernel_def] at h1
  have h2 : Real.log ‖z - w‖ - Real.log ‖z‖ = -(2 * Real.pi) *
      (-(2 * Real.pi)⁻¹ * Real.log ‖z - w‖ - -(2 * Real.pi)⁻¹ * Real.log ‖z‖) := by
    field_simp
    ring
  rw [h2, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  calc _ ≤ 2 * Real.pi * (Real.pi⁻¹ * (R / ‖z‖)) := by gcongr
    _ = 2 * R / ‖z‖ := by field_simp

/-- `hatQ(z) = c + 2 log |z| + O(1/|z|)` at infinity. -/
theorem IsMinimizer.exists_abs_realHat_sub_le (h : IsMinimizer Q σ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z, 2 * R ≤ ‖z‖ →
      |realHat Q σ z - (potConst Q σ + 2 * Real.log ‖z‖)| ≤ 4 * R / ‖z‖ := by
  have := h.prob
  obtain ⟨R, hR0, hR⟩ := exists_ae_norm_le h.compact
  refine ⟨R, hR0, fun z hz ↦ ?_⟩
  have hz0 : 0 < ‖z‖ := by linarith
  have hi := h.integrable_log z
  have h1 : ∫ w, Real.log ‖z - w‖ ∂σ - Real.log ‖z‖ =
      ∫ w, (Real.log ‖z - w‖ - Real.log ‖z‖) ∂σ := by
    rw [integral_sub hi (integrable_const _)]
    simp
  have h2 : ‖∫ w, (Real.log ‖z - w‖ - Real.log ‖z‖) ∂σ‖ ≤ 2 * R / ‖z‖ * σ.real univ :=
    norm_integral_le_of_norm_le_const (hR.mono fun w hw ↦ abs_log_sub_log_le hw hz hz0)
  rw [probReal_univ, mul_one, ← h1, Real.norm_eq_abs] at h2
  have h3 : realHat Q σ z - (potConst Q σ + 2 * Real.log ‖z‖) =
      2 * (∫ w, Real.log ‖z - w‖ ∂σ - Real.log ‖z‖) := by rw [realHat]; ring
  rw [h3, abs_mul, abs_two]
  calc _ ≤ 2 * (2 * R / ‖z‖) := by gcongr
    _ = 4 * R / ‖z‖ := by ring

end AKMW.Potential

end
