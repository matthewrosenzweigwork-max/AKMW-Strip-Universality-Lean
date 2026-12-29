module

public import AKMW.Lib.Fourier.Transform
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Density of `C_c^∞(2I°)` (1337-1351)
-/

open MeasureTheory Filter Topology Set Metric Complex
open scoped ENNReal ComplexConjugate ContDiff

public section

namespace AKMW.Fourier

variable {S : Set ℝ} {lam : ℝ≥0∞} {b : ℝ → ℂ}

/-- A smooth cutoff between compact subsets of an open set. -/
theorem exists_cutoff {K U : Set ℝ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧ (∀ x ∈ K, χ x = 1) ∧
      ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := by
  obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    isOpen_interior hK.isClosed hKK'
  have hsub : tsupport χ ⊆ K' := by
    rw [tsupport, h3]
    exact closure_minimal interior_subset hK'.isClosed
  exact ⟨χ, h1, hK'.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hK'U,
    fun x hx ↦ (h4 x).1 hx, fun x ↦ h2 (mem_range_self x)⟩

theorem enorm_sub_sq_le {x y : ℂ} : ‖x + y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := norm_add_le x y
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg (x + y), norm_nonneg x, norm_nonneg y]

/-- Smooth functions with compact support in `2I°` are dense. -/
theorem exists_smooth_approx (hS : IsStripInterval S) (lam : ℝ≥0∞) (hb : Measurable b)
    (h : bnormSq S lam b < ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ b' : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) b' ∧ HasCompactSupport b' ∧ tsupport b' ⊆ freq S ∧
      bnormSq S lam (b - b') < ε := by
  wlog hεt : ε ≠ ⊤ generalizing ε
  · obtain ⟨b', h1, h2, h3, h4⟩ := this one_pos ENNReal.one_ne_top
    exact ⟨b', h1, h2, h3, h4.trans_le (by rw [not_not.1 hεt]; exact le_top)⟩
  have hE := (isOpen_freq S).measurableSet
  have hJm := measurable_eJ hS.measurableSet lam
  -- the finite measure `|b|² J dt` on `2I°`
  set ν : Measure ℝ := (volume.restrict (freq S)).withDensity fun t ↦ ‖b t‖ₑ ^ 2 * eJ S lam t
    with hν
  have hνfin : ∫⁻ t in freq S, ‖b t‖ₑ ^ 2 * eJ S lam t < ⊤ :=
    (ENNReal.mul_lt_top_iff.1 h).elim (·.2) fun h' ↦ h'.elim
      (fun h0 ↦ absurd h0 (by simp [Real.pi_pos])) fun h0 ↦ h0 ▸ ENNReal.zero_lt_top
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity hνfin.ne
  have hπ1 : ENNReal.ofReal Real.pi⁻¹ ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi]))
  have hε4 : ε / 4 ≠ 0 := (ENNReal.div_pos hε.ne' (by norm_num)).ne'
  obtain ⟨K, hKE, hK, hKν⟩ := hE.exists_isCompact_sdiff_lt (measure_ne_top ν _) hε4
  obtain ⟨χ, hχ, hχc, hχE, hχ1, hχ01⟩ := exists_cutoff hK (isOpen_freq S) hKE
  obtain ⟨M, hM, hJM⟩ := exists_eJ_le hS.measurableSet hχc.isCompact hχE
  -- `b` restricted to `K` is square integrable
  have hg := gaussSq_lt_top hS h
  have hf2 : MemLp (K.indicator b) 2 := by
    refine (memLp_two_iff (hb.indicator hK.measurableSet).aestronglyMeasurable).2 ?_
    refine lt_of_le_of_lt ?_ hg
    rw [gaussSq, ← lintegral_indicator hE]
    refine lintegral_mono fun t ↦ ?_
    by_cases ht : t ∈ K
    · rw [indicator_of_mem ht, indicator_of_mem (hKE ht)]
      refine le_mul_of_one_le_right' ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
    · simp [indicator_of_notMem ht]
  obtain ⟨δ, hδ, hδM⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * (M * ENNReal.ofReal δ ^ 2) < ε / 2 := by
    have hc : Tendsto (fun δ : ℝ ↦ 2 * (M * ENNReal.ofReal δ ^ 2)) (𝓝[>] 0)
        (𝓝 (2 * (M * ENNReal.ofReal 0 ^ 2))) := by
      refine (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul
        (ENNReal.Tendsto.pow (ENNReal.continuous_ofReal.tendsto 0)) (.inr hM.ne)) (.inr (by simp))).mono_left
          nhdsWithin_le_nhds
    have h0 : 2 * (M * ENNReal.ofReal 0 ^ 2) < ε / 2 := by
      have : 0 < ε / 2 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
      simpa using this
    obtain ⟨δ, h1, h2⟩ := ((hc.eventually_lt_const h0).and self_mem_nhdsWithin).exists
    exact ⟨δ, h2, h1⟩
  obtain ⟨φ, hφc, hφ, hφδ⟩ := hf2.exist_eLpNorm_sub_le (by norm_num) one_le_two hδ
  refine ⟨fun t ↦ (χ t : ℂ) * φ t, ?_, ?_, ?_, ?_⟩
  · exact (ofRealCLM.contDiff.comp hχ).mul hφ
  · exact hφc.mul_left
  · refine (closure_mono fun t ht ↦ ?_).trans hχE
    intro h0
    exact ht (by simp [h0])
  · have hpt (t : ℝ) (_ : t ∈ freq S) : ‖(b - fun t ↦ (χ t : ℂ) * φ t) t‖ₑ ^ 2 * eJ S lam t ≤
        2 * (Kᶜ.indicator (fun t ↦ ‖b t‖ₑ ^ 2 * eJ S lam t) t) +
          2 * (M * ‖(K.indicator b - φ) t‖ₑ ^ 2) := by
      have hsplit : (b - fun t ↦ (χ t : ℂ) * φ t) t =
          Kᶜ.indicator b t + (χ t : ℂ) * (K.indicator b - φ) t := by
        by_cases ht : t ∈ K
        · simp [ht, hχ1 t ht]
        · simp [ht]; ring
      rw [hsplit]
      refine (mul_le_mul_left enorm_sub_sq_le _).trans ?_
      rw [add_mul, mul_assoc, mul_assoc]
      refine add_le_add (le_of_eq ?_) ?_
      · by_cases ht : t ∈ K <;> simp [ht]
      · gcongr 2 * ?_
        by_cases ht : t ∈ tsupport χ
        · rw [mul_comm]
          refine mul_le_mul' (hJM lam t ht) (pow_le_pow_left₀ zero_le ?_ 2)
          rw [eNorm_mul]
          refine mul_le_of_le_one_left' ?_
          rw [← ofReal_norm, norm_real, Real.norm_of_nonneg (hχ01 t).1, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hχ01 t).2
        · simp [image_eq_zero_of_notMem_tsupport ht]
    have hφm := hφ.continuous.measurable
    have hKb := hb.indicator hK.measurableSet
    calc bnormSq S lam (b - fun t ↦ (χ t : ℂ) * φ t)
        ≤ ∫⁻ t in freq S, ‖(b - fun t ↦ (χ t : ℂ) * φ t) t‖ₑ ^ 2 * eJ S lam t :=
          mul_le_of_le_one_left' hπ1
      _ ≤ ∫⁻ t in freq S, (2 * (Kᶜ.indicator (fun t ↦ ‖b t‖ₑ ^ 2 * eJ S lam t) t) +
          2 * (M * ‖(K.indicator b - φ) t‖ₑ ^ 2)) := setLIntegral_mono' hE hpt
      _ = 2 * ν (freq S \ K) + 2 * (M * ∫⁻ t in freq S, ‖(K.indicator b - φ) t‖ₑ ^ 2) := by
          rw [lintegral_add_left (((by fun_prop : Measurable fun t ↦ ‖b t‖ₑ ^ 2 *
            eJ S lam t).indicator hK.measurableSet.compl).const_mul 2),
            lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp),
            lintegral_const_mul' _ _ hM.ne, lintegral_indicator hK.measurableSet.compl,
            hν, withDensity_apply _ (hE.diff hK.measurableSet),
            Measure.restrict_restrict hK.measurableSet.compl,
            Measure.restrict_restrict (hE.diff hK.measurableSet)]
          congr 4
          ext t; simp; tauto
      _ ≤ 2 * (ε / 4) + 2 * (M * ENNReal.ofReal δ ^ 2) := by
          gcongr
          refine (setLIntegral_le_lintegral _ _).trans ?_
          rw [← eLpNorm_two_sq (hKb.sub hφm).aestronglyMeasurable]
          gcongr
      _ < ε / 2 + ε / 2 := by
          have : 2 * (ε / 4) = ε / 2 := by
            rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc]
            congr 1
            rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
              ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
          rw [this]
          exact ENNReal.add_lt_add_left (ENNReal.div_ne_top hεt (by simp)) hδM
      _ = ε := ENNReal.add_halves ε

/-- `‖b‖_λ < ∞` for `b ∈ C_c(2I°)` and every `λ`, `λ = 0` included. -/
theorem bnormSq_lt_top_of_compactSupport (hS : MeasurableSet S) (lam : ℝ≥0∞) (hb : Continuous b)
    (hc : HasCompactSupport b) (hbS : tsupport b ⊆ freq S) : bnormSq S lam b < ⊤ := by
  obtain ⟨M, hM, hJM⟩ := exists_eJ_le hS hc.isCompact hbS
  have h2 : ∫⁻ t, ‖b t‖ₑ ^ 2 < ⊤ :=
    (memLp_two_iff hb.aestronglyMeasurable).1 (hb.memLp_of_hasCompactSupport hc)
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((setLIntegral_le_lintegral _ _).trans_lt ?_)
  refine lt_of_le_of_lt (lintegral_mono (g := fun t ↦ M * ‖b t‖ₑ ^ 2) fun t ↦ ?_) ?_
  · by_cases ht : t ∈ tsupport b
    · rw [mul_comm]
      exact mul_le_mul_left (hJM lam t ht) _
    · simp [image_eq_zero_of_notMem_tsupport ht]
  · rw [lintegral_const_mul' _ _ hM.ne]
    exact ENNReal.mul_lt_top hM h2

theorem mLim_zero (S : Set ℝ) (z : ℂ) : mLim S 0 z = Real.exp (-PsiLim S z) := by
  rw [mLim_of_ne_top S ENNReal.zero_ne_top, PsiLim]
  congr 1
  simp only [ENNReal.toReal_zero]
  ring

end AKMW.Fourier

end
