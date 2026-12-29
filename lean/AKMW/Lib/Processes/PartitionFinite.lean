module

public import AKMW.Lib.Processes.OrthoPoly
public import AKMW.Lib.Processes.WeightBounds
public import AKMW.Lib.Processes.GibbsDet

/-!
# The partition function is finite and positive

For `λ_N ≠ 0`, every nonzero polynomial of degree `< N` has finite and positive norm in
`L²(w_N dA)`, and `0 < Z_N < ∞` (paper 460-480, 896-902).
-/

open MeasureTheory Filter Topology Set Polynomial
open scoped ENNReal

public section

namespace AKMW.Processes

variable {Q : ℂ → EReal} {σ : Measure ℂ} {D : Set ℂ} {N : ℕ} {lam : ℝ≥0∞} {w : ℂ → ℝ≥0∞}

/-- A polynomial of degree `< N` is `O((1 + |Z|)^{N-1})`. -/
theorem exists_norm_eval_le {P : ℂ[X]} (hP : P.degree < N) (hP0 : P ≠ 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ Z : ℂ, ‖P.eval Z‖ ≤ A * (1 + ‖Z‖) ^ (N - 1) := by
  refine ⟨∑ i ∈ Finset.range N, ‖P.coeff i‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
    fun Z ↦ ?_⟩
  rw [eval_eq_sum_range' ((natDegree_lt_iff_degree_lt hP0).2 hP), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h1 : i ≤ N - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.1 hi)
  exact (pow_le_pow_left₀ (norm_nonneg _) (by linarith) i).trans
    (pow_le_pow_right₀ (by linarith [norm_nonneg Z]) h1)

/-- Polynomials of degree `< N` have finite norm for a weight decaying faster than
`(1 + |Z|)^{-2N}`. -/
theorem lintegral_eval_sq_lt_top (hN : 1 ≤ N) {C δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ᵐ z ∂area, w z ≤ ENNReal.ofReal (C * (1 + ‖z‖) ^ (-(2 * N + δ))))
    {P : ℂ[X]} (hP : P.degree < N) (hP0 : P ≠ 0) :
    ∫⁻ Z, ‖P.eval Z‖ₑ ^ 2 * w Z ∂area < ∞ := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_eval_le hP hP0
  have h1 : Integrable (fun Z : ℂ ↦ A ^ 2 * C * (1 + ‖Z‖) ^ (-(2 + δ))) area :=
    (integrable_one_add_norm (by rw [Complex.finrank_real_complex]; push_cast; linarith)).const_mul _
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) h1.lintegral_lt_top
  filter_upwards [hw] with Z hZ
  have h2 : (0 : ℝ) < 1 + ‖Z‖ := by positivity
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hA Z) 2))
    hZ).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h3 : ((1 + ‖Z‖) ^ (N - 1)) ^ 2 * (1 + ‖Z‖) ^ (-(2 * N + δ)) = (1 + ‖Z‖) ^ (-(2 + δ)) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add h2]
    congr 1
    rw [Nat.cast_mul, Nat.cast_sub hN]
    push_cast; ring
  rw [← h3]; ring

/-- Nonzero polynomials have nonzero norm for a weight that is not almost everywhere zero. -/
theorem lintegral_eval_sq_pos (hw : Measurable w) (h0 : area {z | w z ≠ 0} ≠ 0) {P : ℂ[X]}
    (hP0 : P ≠ 0) : 0 < ∫⁻ Z, ‖P.eval Z‖ₑ ^ 2 * w Z ∂area := by
  have hm := P.continuous.measurable
  rw [pos_iff_ne_zero, Ne, lintegral_eq_zero_iff (by fun_prop)]
  intro h
  refine h0 (measure_mono_null (t := {z | P.eval z = 0} ∪
    {z | ¬ ‖P.eval z‖ₑ ^ 2 * w z = 0}) (fun z hz ↦ ?_) (measure_union_null ?_ h))
  · by_cases hz0 : P.eval z = 0
    · exact .inl hz0
    · refine .inr fun h1 ↦ ?_
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact hz0 (by simpa using h2)
      · exact hz h2
  · refine Set.Finite.measure_zero ?_ _
    refine (P.roots.toFinset.finite_toSet).subset fun z hz ↦ ?_
    simpa [hP0] using hz

/-- N27 (460-480, 896-902), in library form. -/
theorem partition_finite (hset : FreeSetting Q σ D ∨ LocalDroplet Q σ D) (hlam : lam ≠ 0)
    (hloc : FreeSetting Q σ D ∨ lam = ⊤) (hN : 1 ≤ N) :
    (∀ P : ℂ[X], P.degree < N → P ≠ 0 →
      0 < ∫⁻ Z, ‖P.eval Z‖ₑ ^ 2 * weight Q σ D N lam Z ∂area ∧
      ∫⁻ Z, ‖P.eval Z‖ₑ ^ 2 * weight Q σ D N lam Z ∂area < ⊤) ∧
    0 < partition (weight Q σ D N lam) N ∧ partition (weight Q σ D N lam) N < ⊤ ∧
    IsProbabilityMeasure (gibbs (weight Q σ D N lam) N) := by
  have hw := measurable_weight hset hloc hN hlam
  have hfin := weight_ne_top hset hloc hN hlam
  obtain ⟨C, -, δ, hδ, hle⟩ := exists_weight_le hset hloc hN hlam
  have h1 (P : ℂ[X]) (hP : P.degree < N) (hP0 : P ≠ 0) :
      0 < ∫⁻ Z, ‖P.eval Z‖ₑ ^ 2 * weight Q σ D N lam Z ∂area ∧
      ∫⁻ Z, ‖P.eval Z‖ₑ ^ 2 * weight Q σ D N lam Z ∂area < ⊤ :=
    ⟨lintegral_eval_sq_pos hw (area_weight_ne_zero hset hloc hN hlam) hP0,
      lintegral_eval_sq_lt_top hN hδ hle hP hP0⟩
  obtain ⟨P, hP⟩ := exists_isOrthonormalPoly hw hfin h1
  obtain ⟨h2, h3, -⟩ := partition_and_density hw hfin hP
  refine ⟨h1, pos_iff_ne_zero.2 h2, lt_top_iff_ne_top.2 h3, ⟨?_⟩⟩
  rw [gibbs, smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel h2 h3

end AKMW.Processes

end
