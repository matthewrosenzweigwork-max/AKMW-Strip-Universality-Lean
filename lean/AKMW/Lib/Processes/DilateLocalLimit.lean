module

public import AKMW.Lib.Processes.DilateLimit
public import AKMW.Lib.Processes.LocalLimitLaw
public import AKMW.Lib.Processes.VagueLaw
public import AKMW.Defs.LocalLimit

/-!
# Change of the scale in a local limit theorem (paper 720-742)

If the rescaled processes converge at the scale `s_N`, they converge to the same limit at the scale
`s_N / κ_N` for every `κ_N → 1`. Only the convergence at the scale `s_N` and the continuity of the
limiting `k`-point functions on the open set `U` are used; nothing is assumed about the weights or
the reproducing kernels.
-/

open MeasureTheory Filter Topology Set Function
open scoped ENNReal

public section

namespace AKMW.Processes

open TauCeti

variable {P : Measure (PointMeasure ℂ)} {K : ℂ → ℂ → ℂ} {n : ℕ → ℕ} {w : ℕ → ℂ → ℝ≥0∞}
  {a : ℕ → ℂ} {s θ : ℕ → ℝ} {U : Set ℂ}

/-- The factorial moment measures of a determinantal process have the densities `det K`. -/
theorem hasMomentDensities_of_isDeterminantal (h : IsDeterminantal P id K area) :
    HasMomentDensities P (detK K) := fun _ _ B c _ hB hBb hd ↦
  h.lintegral_factorialCountMoment B c hB (fun j ↦ isBounded_iff_isCompact_closure.1 (hBb j)) hd

theorem locallyIntegrable_of_convergesL1Loc {k : ℕ} {ρ : ℕ → (Fin k → ℂ) → ℝ}
    {r : (Fin k → ℂ) → ℝ} (h : ConvergesL1Loc ρ r) :
    LocallyIntegrable r (Measure.pi fun _ ↦ area) :=
  locallyIntegrable_iff.2 fun C hC ↦ (h C hC).2.1

/-- The mass of the Gibbs measure is `0` or `1`. -/
theorem gibbs_eq_zero_or (w : ℂ → ℝ≥0∞) (N : ℕ) :
    gibbs w N = 0 ∨ IsProbabilityMeasure (gibbs w N) := by
  by_cases h : partition w N ≠ 0 ∧ partition w N ≠ ∞
  · exact Or.inr (isProbabilityMeasure_gibbs h.1 h.2)
  · refine Or.inl (Measure.measure_univ_eq_zero.1 ?_)
    rw [gibbs, smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      smul_eq_mul]
    change (partition w N)⁻¹ * partition w N = 0
    rcases not_and_or.1 h with h | h
    · rw [not_not.1 h, mul_zero]
    · rw [not_not.1 h, ENNReal.inv_top, zero_mul]

/-- Rescaled processes that converge locally in total variation to a probability are eventually
probabilities, that is, the partition functions are eventually positive and finite. -/
theorem eventually_isProbabilityMeasure_processLaw [IsProbabilityMeasure P]
    (h : ConvergesLocallyInTV (fun j ↦ processLaw (w j) (n j) (a j) (s j) (θ j)) P) :
    ∀ᶠ j in atTop, IsProbabilityMeasure (processLaw (w j) (n j) (a j) (s j) (θ j)) := by
  filter_upwards [(h ∅ .empty Bornology.isBounded_empty).eventually (Iio_mem_nhds one_pos)]
    with j hj
  rcases gibbs_eq_zero_or (w j) (n j) with h0 | h1
  · rw [processLaw, h0, Measure.map_zero, Measure.map_zero, etvDist_zero_left,
      measure_univ] at hj
    exact absurd hj (lt_irrefl _)
  · rw [processLaw]
    infer_instance

/-- **Source 720-742.** If the rescaled processes with the scales `s j` have the local limit with
kernel `K`, so do those with the scales `s j / κ j`, for every `κ j → 1`. The convergence of the
`k`-point functions is locally uniform on `U^k` if `U` is open and the limit is continuous there. -/
theorem localLimit_div (hU : IsOpen U)
    (hK : ∀ k, 1 ≤ k → ContinuousOn (detK K k) {z | ∀ i, z i ∈ U}) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop (𝓝 1)) (h : LocalLimit n w a s θ K U) :
    LocalLimit n w a (fun j ↦ s j / κ j) θ K U := by
  obtain ⟨P, hP, -, hTV, hk⟩ := h
  have hprob := hP.isProbabilityMeasure
  have h1 := ConvergesLocallyInTV.dilate hTV (hasMomentDensities_of_isDeterminantal hP)
    (fun k h1 ↦ locallyIntegrable_of_convergesL1Loc (hk k h1).1) hκ
  have h2 : ConvergesLocallyInTV
      (fun j ↦ processLaw (w j) (n j) (a j) (s j / κ j) (θ j)) P := by
    intro B hB hBb
    refine (h1 B hB hBb).congr' ?_
    filter_upwards [eventually_scale hκ] with j h3
    rw [processLaw_div h3.1.ne']
  have h3 (k : ℕ) : (fun j ↦ kPoint (w j) (n j) (a j) (s j / κ j) (θ j) k) =
      fun j ↦ dilFun (κ j) (kPoint (w j) (n j) (a j) (s j) (θ j) k) := by
    funext j z
    exact kPoint_div _ _ _ _ _ _ _ _
  refine ⟨P, hP, convergesInLaw_of_locallyInTV
    (eventually_isProbabilityMeasure_processLaw h2) h2, h2, fun k h4 ↦ ?_⟩
  obtain ⟨h5, h6⟩ := hk k h4
  have hUk : IsOpen {z : Fin k → ℂ | ∀ i, z i ∈ U} := by
    have := isOpen_set_pi (s := fun _ : Fin k ↦ U) finite_univ fun _ _ ↦ hU
    simpa only [Set.pi, mem_univ, true_implies] using this
  rw [h3 k]
  exact ⟨convergesL1Loc_dilFun hκ h5, tendstoLocallyUniformlyOn_dilFun hκ hUk (hK k h4) h6⟩

end AKMW.Processes

end
