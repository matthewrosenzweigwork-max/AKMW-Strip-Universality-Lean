module

public import AKMW.Lib.Processes.JanossyLimit

/-!
# The Janossy densities define a law, with convergence in total variation (paper 1671-1674)

The nonnegative densities `j_k / k!` of total mass `1` define a probability `Q` on finite
configurations in `E`, and the estimate of `∑_k ‖j_{N,k} - j_k‖ / k!` (1664-1668) bounds the
difference of the laws in `E` for all events at once. This gives convergence in total variation.
The limit law constructed in `LimitLaw.lean` is not used.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

public section

namespace AKMW.Processes

open TauCeti

variable {E : Set ℂ}

/-- The events of exactly `k` points in a bounded window `E`, `k ≥ 0`, exhaust the probability. -/
theorem hasSum_measureReal_count (P : Measure (PointMeasure ℂ)) [IsFiniteMeasure P]
    (hE : MeasurableSet E) (hEb : Bornology.IsBounded E) {A : Set (PointMeasure ℂ)}
    (hA : MeasurableSet A) :
    HasSum (fun k : ℕ ↦ P.real {ξ | ξ.count E = k ∧ ξ.restrict E ∈ A})
      ((P.map fun ξ ↦ ξ.restrict E).real A) := by
  have hr := PointMeasure.measurable_restrict hE
  have hm (k : ℕ) : MeasurableSet {ξ : PointMeasure ℂ | ξ.count E = k ∧ ξ.restrict E ∈ A} :=
    ((PointMeasure.measurable_count hE) (measurableSet_singleton _)).inter (hr hA)
  have hd : Pairwise (Function.onFun Disjoint
      fun k : ℕ ↦ {ξ : PointMeasure ℂ | ξ.count E = k ∧ ξ.restrict E ∈ A}) := by
    intro k l hkl
    refine disjoint_left.2 fun ξ h1 h2 ↦ hkl ?_
    exact Nat.cast_injective (R := ℕ∞) (h1.1.symm.trans h2.1)
  have hU : ⋃ k : ℕ, {ξ : PointMeasure ℂ | ξ.count E = k ∧ ξ.restrict E ∈ A} =
      (fun ξ ↦ ξ.restrict E) ⁻¹' A := by
    ext ξ
    simp only [mem_iUnion, mem_preimage]
    refine ⟨fun ⟨k, hk⟩ ↦ hk.2, fun h ↦ ⟨(ξ.count E).toNat, ?_, h⟩⟩
    exact (ENat.natCast_toNat (ξ.count_lt_top (isBounded_iff_isCompact_closure.1 hEb)).ne).symm
  rw [map_measureReal_apply hr hA, ← hU]
  have h1 := measure_iUnion (μ := P) hd hm
  have h2 : ∑' k : ℕ, P {ξ : PointMeasure ℂ | ξ.count E = k ∧ ξ.restrict E ∈ A} ≠ ∞ := by
    rw [← h1]; exact measure_ne_top _ _
  rw [measureReal_def, h1, ENNReal.tsum_toReal_eq fun k ↦ measure_ne_top _ _]
  exact ENNReal.hasSum_toReal h2

/-- The law in `E` of a finite configuration as a series in the Janossy densities. -/
theorem HasDensities.hasSum_janossy {P : Measure (PointMeasure ℂ)}
    {ρ : ∀ k : ℕ, (Fin k → ℂ) → ℝ} {C : ℝ} (h : HasDensities P ρ) (hE : MeasurableSet E)
    (hEb : Bornology.IsBounded E) (hb : WindowBound ρ E C) {A : Set (PointMeasure ℂ)}
    (hA : MeasurableSet A) :
    HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ *
      ∫ z, A.indicator (fun _ ↦ (1 : ℝ)) (cfg z Finset.univ) * janossy ρ E k z
        ∂windowMeasure E k) ((P.map fun ξ ↦ ξ.restrict E).real A) := by
  have := isFiniteMeasure_restrict_area hEb
  have := h.isProbabilityMeasure
  refine (hasSum_measureReal_count P hE hEb hA).congr_fun fun k ↦ ?_
  rw [h.integral_indicator_mul_janossy hE hb k hA, inv_mul_cancel_left₀ (by positivity)]

theorem measurable_indicator_cfg {A : Set (PointMeasure ℂ)} (hA : MeasurableSet A) (k : ℕ) :
    Measurable fun z : Fin k → ℂ ↦ A.indicator (fun _ ↦ (1 : ℝ)) (cfg z Finset.univ) :=
  (measurable_const.indicator hA).comp (measurable_cfg _)

theorem norm_indicator_one_le {X : Type*} (A : Set X) (x : X) :
    ‖A.indicator (fun _ ↦ (1 : ℝ)) x‖ ≤ 1 := by
  by_cases h : x ∈ A <;> simp [h]

/-- Integration of an event against two integrable densities. -/
theorem eNorm_integral_indicator_sub_le {k : ℕ} {μ : Measure (Fin k → ℂ)}
    {f g : (Fin k → ℂ) → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    {A : Set (PointMeasure ℂ)} (hA : MeasurableSet A) :
    ‖∫ z, A.indicator (fun _ ↦ (1 : ℝ)) (cfg z Finset.univ) * f z ∂μ -
      ∫ z, A.indicator (fun _ ↦ (1 : ℝ)) (cfg z Finset.univ) * g z ∂μ‖ₑ ≤
        ∫⁻ z, ‖f z - g z‖ₑ ∂μ := by
  have hm := (measurable_indicator_cfg hA k).aestronglyMeasurable (μ := μ)
  have hb : ∀ᵐ z ∂μ, ‖A.indicator (fun _ ↦ (1 : ℝ)) (cfg z Finset.univ)‖ ≤ 1 :=
    ae_of_all _ fun z ↦ norm_indicator_one_le A _
  rw [← integral_sub (hf.bdd_mul hm hb) (hg.bdd_mul hm hb)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z ↦ ?_)
  beta_reduce
  rw [← mul_sub]
  by_cases hz : cfg z Finset.univ ∈ A <;> simp [hz]

variable {P : ℕ → Measure (PointMeasure ℂ)} {ρ : ℕ → ∀ k : ℕ, (Fin k → ℂ) → ℝ}
  {r : ∀ k : ℕ, (Fin k → ℂ) → ℝ}

/-- The series of the limit Janossy densities over an event converges. -/
theorem DensityLimit.summable_janossy (h : DensityLimit P ρ r) (hE : MeasurableSet E)
    (hEb : Bornology.IsBounded E) (A : Set (PointMeasure ℂ)) :
    Summable fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ *
      ∫ z, A.indicator (fun _ ↦ (1 : ℝ)) (cfg z Finset.univ) * janossy r E k z
        ∂windowMeasure E k := by
  have := isFiniteMeasure_restrict_area hEb
  obtain ⟨C, -, h2⟩ := h.exists_windowBound hE hEb
  refine Summable.of_norm_bounded (h.hasSum_integral_janossy hE hEb).summable fun k ↦ ?_
  have hj := h2.integrable_janossy k
  rw [norm_mul, norm_inv, Real.norm_natCast]
  gcongr
  refine norm_integral_le_of_norm_le hj ?_
  filter_upwards [h.janossy_nonneg hE hEb k] with z hz
  rw [norm_mul, Real.norm_of_nonneg hz]
  exact mul_le_of_le_one_left hz (norm_indicator_one_le A _)

/-- Source 1671-1674: the limit Janossy densities define a probability `Q` on configurations in
`E`; the laws in `E` differ from `Q` on every event by at most `∑_k ‖j_{N,k} - j_k‖ / k!`; hence
they converge to `Q` in total variation. -/
theorem DensityLimit.exists_janossy_law (h : DensityLimit P ρ r) (hE : MeasurableSet E)
    (hEb : Bornology.IsBounded E) :
    ∃ Q : Measure (PointMeasure ℂ), IsProbabilityMeasure Q ∧
      (∀ A, MeasurableSet A → HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ *
        ∫ z, A.indicator (fun _ ↦ (1 : ℝ)) (cfg z Finset.univ) * janossy r E k z
          ∂windowMeasure E k) (Q.real A)) ∧
      (∀ᶠ j in atTop, ∀ A, MeasurableSet A →
        ENNReal.ofReal |((P j).map fun ξ ↦ ξ.restrict E).real A - Q.real A| ≤
          ∑' k : ℕ, (k.factorial : ℝ≥0∞)⁻¹ *
            ∫⁻ z, ‖janossy (ρ j) E k z - janossy r E k z‖ₑ ∂windowMeasure E k) ∧
      Tendsto (fun j ↦ etvDist ((P j).map fun ξ ↦ ξ.restrict E) Q) atTop (𝓝 0) := by
  have := isFiniteMeasure_restrict_area hEb
  obtain ⟨C, h1, h2⟩ := h.exists_windowBound hE hEb
  set L : Set (PointMeasure ℂ) → ℝ := fun A ↦ ∑' k : ℕ, (k.factorial : ℝ)⁻¹ *
    ∫ z, A.indicator (fun _ ↦ (1 : ℝ)) (cfg z Finset.univ) * janossy r E k z
      ∂windowMeasure E k with hL
  set δ : ℕ → ℝ≥0∞ := fun j ↦ ∑' k : ℕ, (k.factorial : ℝ≥0∞)⁻¹ *
    ∫⁻ z, ‖janossy (ρ j) E k z - janossy r E k z‖ₑ ∂windowMeasure E k with hδ
  have hδ0 : Tendsto δ atTop (𝓝 0) := h.tendsto_tsum_janossy hE hEb
  -- the estimate, for all events at once
  have hest : ∀ᶠ j in atTop, ∀ A, MeasurableSet A →
      ENNReal.ofReal |((P j).map fun ξ ↦ ξ.restrict E).real A - L A| ≤ δ j := by
    filter_upwards [h1, h.hasDensities] with j h3 h4 A hA
    rw [← Real.eNorm_eq_ofReal_abs,
      ← ((h4.hasSum_janossy hE hEb h3 hA).sub (h.summable_janossy hE hEb A).hasSum).tsum_eq]
    refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun k ↦ ?_)
    rw [← mul_sub, eNorm_mul]
    have h5 : ‖(k.factorial : ℝ)⁻¹‖ₑ = (k.factorial : ℝ≥0∞)⁻¹ := by
      rw [← ofReal_norm, norm_inv, Real.norm_natCast,
        ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
    rw [h5]
    gcongr
    exact eNorm_integral_indicator_sub_le (h3.integrable_janossy k) (h2.integrable_janossy k) hA
  have hlt : ∀ᶠ j in atTop, δ j < 1 := hδ0.eventually_lt_const one_pos
  have hδr : Tendsto (fun j ↦ (δ j).toReal) atTop (𝓝 0) := by
    have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hδ0
    rwa [ENNReal.toReal_zero] at h3
  have hreal : ∀ᶠ j in atTop, ∀ A, MeasurableSet A →
      |((P j).map fun ξ ↦ ξ.restrict E).real A - L A| ≤ (δ j).toReal := by
    filter_upwards [hest, hlt] with j h3 h4 A hA
    exact (ENNReal.ofReal_le_iff_le_toReal (h4.trans ENNReal.one_lt_top).ne).1 (h3 A hA)
  have hprob : ∀ᶠ j in atTop, IsProbabilityMeasure ((P j).map fun ξ ↦ ξ.restrict E) := by
    filter_upwards [h.hasDensities] with j h3
    have := h3.isProbabilityMeasure
    infer_instance
  obtain ⟨Q, hQ, hQL⟩ := exists_measure_of_uniform_limit hprob hδr hreal
  refine ⟨Q, hQ, fun A hA ↦ ?_, ?_, tendsto_etvDist_of_uniform hprob hδr ?_⟩
  · rw [hQL A hA]
    exact (h.summable_janossy hE hEb A).hasSum
  · filter_upwards [hest] with j h3 A hA
    rw [hQL A hA]
    exact h3 A hA
  · filter_upwards [hreal] with j h3 A hA
    rw [hQL A hA]
    exact h3 A hA

end AKMW.Processes

end
