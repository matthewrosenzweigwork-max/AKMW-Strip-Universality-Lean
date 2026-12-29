module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
public import TauCeti.Analysis.InnerProductSpace.Laplacian.MeanValueInequality
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import AKMW.Lib.Growth.Averages

/-!
# The submean inequality and the pointwise bound (paper 1214-1216)

If `Δ₀ v ≥ -ρ` in distributions with `ρ ≤ M`, then `v(z)` is at most the average of `v` over
`B_δ(z)` plus `M δ² / 8`. With the logarithmic growth of the averages this bounds `v`.
-/

open MeasureTheory Filter Topology Set Metric Complex TopologicalSpace
open scoped ENNReal NNReal ContDiff Convolution

public section

namespace AKMW.Growth

variable {v ρ : ℂ → ℝ} {K : ℝ≥0} {E M δ : ℝ}

/-- `Δ₀ v ≥ -ρ` in distributions on the plane, for Lebesgue measure. -/
@[expose] def WeakLapGE (v ρ : ℂ → ℝ) : Prop :=
  ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ z, 0 ≤ φ z) →
    ∫ z, -ρ z * φ z ≤ ∫ z, v z * (Laplacian.laplacian φ : ℂ → ℝ) z

/-- A mollification of `v` has Laplacian at least `-M` pointwise. -/
theorem neg_le_laplacian_mollify (hv : Continuous v) (hw : WeakLapGE v ρ)
    (hρ : LocallyIntegrable ρ volume) (hM : ∀ᵐ z, ρ z ≤ M) (b : ContDiffBump (0 : ℂ)) (x : ℂ) :
    -M ≤ (Laplacian.laplacian (b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) :
      ℂ → ℝ) x := by
  set η : ℂ → ℝ := b.normed volume with hη
  have hηs : ContDiff ℝ ∞ η := b.contDiff_normed
  have hηc : HasCompactSupport η := b.hasCompactSupport_normed
  set ψ : ℂ → ℝ := fun y ↦ η (x - y) with hψ
  have hψs : ContDiff ℝ ∞ ψ := hηs.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hηc.comp_homeomorph (Homeomorph.subLeft x)
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y ↦ b.nonneg_normed _
  have h1 : (Laplacian.laplacian (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) : ℂ → ℝ) x =
      ∫ y, v y * (Laplacian.laplacian ψ : ℂ → ℝ) y := by
    rw [← convolution_flip, HasCompactSupport.laplacian_convolution_right _ hηc
      hv.locallyIntegrable (hηs.of_le (by simp)), convolution_def]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have h2 := congrFun (TauCeti.laplacian_comp_sub_left η x) y
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [mul_comm]
    exact congrArg (v y * ·) h2.symm
  rw [h1]
  refine le_trans ?_ (hw ψ hψs hψc hψ0)
  have h3 : ∫ y, ψ y = 1 := by
    rw [hψ]
    exact (integral_sub_left_eq_self η volume x).trans b.integral_normed
  have h4 : ∫ y, -M * ψ y = -M := by rw [integral_const_mul, h3, mul_one]
  rw [← h4]
  refine integral_mono_ae ((hψs.continuous.integrable_of_hasCompactSupport hψc).const_mul _) ?_ ?_
  · have h5 := (hρ.integrable_smul_left_of_hasCompactSupport hψs.continuous hψc).neg
    refine h5.congr (.of_forall fun y ↦ ?_)
    simp only [Pi.neg_apply, smul_eq_mul]
    ring
  · filter_upwards [hM] with y hy
    exact mul_le_mul_of_nonneg_right (by linarith) (hψ0 y)

/-- (1214-1215): the submean inequality `v(z) ≤ v_{B_δ(z)} + M δ² / 8`. -/
theorem submean_le (hv : LipschitzWith K v) (hw : WeakLapGE v ρ)
    (hρ : LocallyIntegrable ρ volume) (hM : ∀ᵐ z, ρ z ≤ M) (hδ : 0 < δ) (z : ℂ) :
    v z ≤ (⨍ y in ball z δ, v y) + M * δ ^ 2 / 8 := by
  have hV : 0 < volume.real (ball z δ) :=
    ENNReal.toReal_pos (measure_ball_pos volume z hδ).ne' measure_ball_lt_top.ne
  have hvi : IntegrableOn v (ball z δ) :=
    (hv.continuous.continuousOn.integrableOn_compact (isCompact_closedBall z δ)).mono_set
      ball_subset_closedBall
  -- the inequality up to an error `2 K ε`
  have key : ∀ ε : ℝ, 0 < ε → v z ≤ (⨍ y in ball z δ, v y) + M * δ ^ 2 / 8 + 2 * (K * ε) := by
    intro ε hε
    let b : ContDiffBump (0 : ℂ) := ⟨ε / 2, ε, by positivity, by linarith⟩
    set u : ℂ → ℝ := b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v with hu
    have hus : ContDiff ℝ 2 u :=
      b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed
        hv.continuous.locallyIntegrable
    have hclose : ∀ x, |u x - v x| ≤ K * ε := fun x ↦ by
      rw [← Real.dist_eq]
      refine ContDiffBump.dist_normed_convolution_le hv.continuous.aestronglyMeasurable
        fun y hy ↦ (hv.dist_le_mul y x).trans ?_
      gcongr
      exact (mem_ball.1 hy).le
    have h1 := TauCeti.mul_le_setIntegral_ball_add_of_neg_le_laplacian (μ := volume) (x₀ := z)
      (R := δ) (K := M) hus.contDiffOn hus.continuous.continuousOn
      fun x _ ↦ neg_le_laplacian_mollify hv.continuous hw hρ hM b x
    have hui : IntegrableOn u (ball z δ) :=
      (hus.continuous.continuousOn.integrableOn_compact (isCompact_closedBall z δ)).mono_set
        ball_subset_closedBall
    have h2 : ∫ x in ball z δ, u x ≤ (∫ x in ball z δ, v x) + volume.real (ball z δ) * (K * ε) := by
      have h3 : ∫ x in ball z δ, u x ≤ ∫ x in ball z δ, (v x + K * ε) :=
        integral_mono hui (hvi.add (integrableOn_const measure_ball_lt_top.ne)) fun x ↦ by
          have := (abs_le.1 (hclose x)).2
          simp only
          linarith
      rwa [integral_add hvi (integrableOn_const measure_ball_lt_top.ne), setIntegral_const,
        smul_eq_mul] at h3
    rw [Complex.finrank_real_complex] at h1
    have h4 : volume.real (ball z δ) * u z ≤ volume.real (ball z δ) *
        ((⨍ y in ball z δ, v y) + M * δ ^ 2 / 8 + K * ε) := by
      refine (h1.trans (add_le_add h2 le_rfl)).trans (le_of_eq ?_)
      rw [setAverage_eq, smul_eq_mul]
      push_cast
      field_simp
      ring
    have h5 := le_of_mul_le_mul_left h4 hV
    have h6 := (abs_le.1 (hclose z)).1
    linarith
  refine le_of_forall_pos_le_add fun t ht ↦ ?_
  have h7 := key (t / (2 * (K + 1))) (by positivity)
  refine h7.trans (add_le_add le_rfl ?_)
  have hK : (0 : ℝ) ≤ K := K.2
  rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- (1206-1216): the bound `v(z) ≤ C' (1 + log (2 + |z|))`; the constant depends only on the disc
`B_δ(z_*)`, the bound `A` of the average over it, the bound `E` of the Dirichlet integral and the
bound `M` of `ρ`. -/
theorem exists_log_bound (hδ : 0 < δ) (z₀ : ℂ) (E M A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v ρ : ℂ → ℝ) (K : ℝ≥0), LipschitzWith K v → HasCompactSupport v →
      WeakLapGE v ρ → LocallyIntegrable ρ volume → (∀ᵐ z, ρ z ≤ M) →
      ∫⁻ z, ‖fderiv ℝ v z‖ₑ ^ 2 ≤ ENNReal.ofReal E → ⨍ y in ball z₀ δ, v y ≤ A →
      ∀ z, v z ≤ C * (1 + Real.log (2 + ‖z‖)) := by
  obtain ⟨C, hC, hk⟩ := exists_scales hδ z₀
  refine ⟨C * (32 * √E) + (|A| + |M| * δ ^ 2 / 8 + 1), by positivity,
    fun v ρ K hv hc hw hρ hM hE hA z ↦ ?_⟩
  obtain ⟨k, hk1, hk2⟩ := hk z
  have h1 := average_le_of_dyadic hv hc hE hδ hk1
  have h2 := submean_le hv hw hρ hM hδ z
  have h3 : (2 * k + 2 : ℝ) * (32 * √E) ≤ C * (1 + Real.log (2 + ‖z‖)) * (32 * √E) := by gcongr
  have hlz : 0 ≤ Real.log (2 + ‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
  have h4 : M * δ ^ 2 / 8 ≤ |M| * δ ^ 2 / 8 := by gcongr; exact le_abs_self M
  have h5 : (|A| + |M| * δ ^ 2 / 8 + 1) ≤
      (|A| + |M| * δ ^ 2 / 8 + 1) * (1 + Real.log (2 + ‖z‖)) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have h6 := le_abs_self A
  rw [add_mul]
  linarith

end AKMW.Growth

end
