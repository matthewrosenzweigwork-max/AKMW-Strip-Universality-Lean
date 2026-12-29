module

public import AKMW.Lib.Fourier.Tail

/-!
# Continuity of the kernel at zero confinement (787-789)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate

public section

namespace AKMW.Fourier

variable {S : Set ℝ}

theorem tendsto_toReal_zero : Tendsto ENNReal.toReal (𝓝[>] 0) (𝓝 0) := by
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa using this

theorem eventually_ne_top : ∀ᶠ lam : ℝ≥0∞ in 𝓝[>] 0, lam ≠ ⊤ :=
  (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds ENNReal.zero_lt_top)).mono
    fun _ h ↦ LT.lt.ne h

/-- `J_λ(t) → J_0(t)` as `λ → 0`, for `t ∈ 2I°`. -/
theorem tendsto_J_zero (hS : IsStripInterval S) {t : ℝ} (ht : t ∈ freq S) :
    Tendsto (fun lam ↦ J S lam t) (𝓝[>] 0) (𝓝 (J S 0 t)) := by
  have hd := continuous_dI S
  have key : Tendsto (fun lam : ℝ≥0∞ ↦ ∫ x : ℝ,
      Real.exp (2 * t * x - 2 * x ^ 2 + 2 * (1 - lam.toReal) * dI S x ^ 2)) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ, Real.exp (2 * t * x - 2 * x ^ 2 +
        2 * (1 - (0 : ℝ≥0∞).toReal) * dI S x ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (integrable_J_integrand ENNReal.zero_ne_top (eJ_lt_top hS.measurableSet 0 ht).ne) ?_
    · exact Eventually.of_forall fun lam ↦ (by fun_prop : Continuous _).aestronglyMeasurable
    · refine Eventually.of_forall fun lam ↦ ae_of_all _ fun x ↦ ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.2 ?_
      have h1 : 0 ≤ lam.toReal := ENNReal.toReal_nonneg
      rw [ENNReal.toReal_zero]
      nlinarith [mul_nonneg h1 (sq_nonneg (dI S x))]
    · refine ae_of_all _ fun x ↦ ?_
      have hc : Continuous fun c : ℝ ↦
        Real.exp (2 * t * x - 2 * x ^ 2 + 2 * (1 - c) * dI S x ^ 2) := by fun_prop
      rw [ENNReal.toReal_zero]
      exact (hc.tendsto 0).comp tendsto_toReal_zero
  rw [← J_of_ne_top S ENNReal.zero_ne_top] at key
  refine key.congr' ?_
  filter_upwards [eventually_ne_top] with lam h
  exact (J_of_ne_top S h t).symm

/-- `K_λ → K_0` pointwise as `λ → 0`. -/
theorem tendsto_Kker_zero (hS : IsStripInterval S) (z w : ℂ) :
    Tendsto (fun lam ↦ Kker S lam z w) (𝓝[>] 0) (𝓝 (Kker S 0 z w)) := by
  obtain ⟨c, hc, hJ⟩ := exists_le_J hS
  have hE := (isOpen_freq S).measurableSet
  have hpi : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.2 (by positivity)
  have h1 : Tendsto (fun lam : ℝ≥0∞ ↦ ∫ t in freq S,
      gam (z + conj w - t) * ((J S 1 t / J S lam t : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (∫ t in freq S, gam (z + conj w - t) * ((J S 1 t / J S 0 t : ℝ) : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ ‖gam (z + conj w - t)‖ * (Real.sqrt (Real.pi / 2) / c)) ?_ ?_
      ((integrable_gam_sub _).norm.mul_const _).integrableOn ?_
    · refine Eventually.of_forall fun lam ↦ ?_
      have m1 := measurable_J hS.measurableSet lam
      have m2 := measurable_J hS.measurableSet 1
      exact (by fun_prop : Measurable _).aestronglyMeasurable
    · refine Eventually.of_forall fun lam ↦ ?_
      filter_upwards [ae_restrict_mem hE] with t ht
      have h2 := J_pos hS lam ht
      rw [norm_mul, norm_real, Real.norm_of_nonneg (div_nonneg (J_one_pos S t).le h2.le)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [div_le_div_iff₀ h2 hc, J_one]
      calc _ = Real.sqrt (Real.pi / 2) * (c * Real.exp (t ^ 2 / 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hJ lam t ht) hpi.le
    · filter_upwards [ae_restrict_mem hE] with t ht
      refine Tendsto.const_mul _ ((continuous_ofReal.tendsto _).comp ?_)
      exact tendsto_const_nhds.div (tendsto_J_zero hS ht) (J_pos hS 0 ht).ne'
  have h2 : Tendsto (fun lam : ℝ≥0∞ ↦
      (Real.exp ((1 - lam.toReal) * (dI S z.re ^ 2 + dI S w.re ^ 2)) : ℂ)) (𝓝[>] 0)
      (𝓝 (Real.exp ((1 - (0 : ℝ≥0∞).toReal) * (dI S z.re ^ 2 + dI S w.re ^ 2)) : ℂ)) := by
    have hc : Continuous fun c : ℝ ↦
      (Real.exp ((1 - c) * (dI S z.re ^ 2 + dI S w.re ^ 2)) : ℂ) := by fun_prop
    rw [ENNReal.toReal_zero]
    exact (hc.tendsto 0).comp tendsto_toReal_zero
  rw [Kker_of_ne_top S ENNReal.zero_ne_top]
  refine ((h2.const_mul (ginibre z w)).mul h1).congr' ?_
  filter_upwards [eventually_ne_top] with lam h
  exact (Kker_of_ne_top S h z w).symm

end AKMW.Fourier

end
