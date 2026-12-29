module

public import AKMW.Lib.Processes.JanossyLaw
public import AKMW.Lib.Processes.JanossyInverse
public import AKMW.Lib.Processes.VagueLaw

/-!
# Limits of Janossy densities (paper 1661-1685)

The weighted sum of the `L¹(E^k)` distances of the Janossy densities is bounded by the double sum
of the `L¹(E^{k+l})` distances of the correlation densities, and tends to `0`. The limit Janossy
densities are nonnegative almost everywhere, have total mass `1`, and give the limit law of the
configuration in `E`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

public section

namespace AKMW.Processes

open TauCeti

variable {E : Set ℂ} {C C' : ℝ}

section Bound

variable {ρ ρ' : ∀ k : ℕ, (Fin k → ℂ) → ℝ} [IsFiniteMeasure (area.restrict E)]

theorem WindowBound.ae_integrable_append (h : WindowBound ρ E C) (k : ℕ) :
    ∀ᵐ z ∂windowMeasure E k, ∀ l,
      Integrable (fun u ↦ ρ (k + l) (Fin.append z u)) (windowMeasure E l) := by
  filter_upwards [ae_all_iff.2 (h.ae_append k)] with z hz l
  exact Integrable.of_bound ((h.measurable _).comp
    ((measurable_append k l).comp measurable_prodMk_left)).aestronglyMeasurable _ (hz l)

theorem eNorm_alternating (l : ℕ) :
    ‖(-1 : ℝ) ^ l / l.factorial‖ₑ = (l.factorial : ℝ≥0∞)⁻¹ := by
  rw [← ofReal_norm, norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_natCast,
    one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]

/-- Source 1664-1668, for one `k`:
`‖j_k - j'_k‖_{L¹(E^k)} ≤ ∑_l 1/l! ‖ρ_{k+l} - ρ'_{k+l}‖_{L¹(E^{k+l})}`. -/
theorem WindowBound.lintegral_janossy_sub_le (h : WindowBound ρ E C) (h' : WindowBound ρ' E C')
    (k : ℕ) :
    ∫⁻ z, ‖janossy ρ E k z - janossy ρ' E k z‖ₑ ∂windowMeasure E k ≤
      ∑' l : ℕ, (l.factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ y, ‖ρ (k + l) y - ρ' (k + l) y‖ₑ ∂windowMeasure E (k + l) := by
  have hm (n : ℕ) : Measurable fun y ↦ ‖ρ n y - ρ' n y‖ₑ :=
    ((h.measurable n).sub (h'.measurable n)).eNorm
  have hm2 (l : ℕ) : Measurable fun p : (Fin k → ℂ) × (Fin l → ℂ) ↦
      ‖ρ (k + l) (Fin.append p.1 p.2) - ρ' (k + l) (Fin.append p.1 p.2)‖ₑ :=
    (hm (k + l)).comp (measurable_append k l)
  have h1 : ∀ᵐ z ∂windowMeasure E k, ‖janossy ρ E k z - janossy ρ' E k z‖ₑ ≤
      ∑' l : ℕ, (l.factorial : ℝ≥0∞)⁻¹ * ∫⁻ u,
        ‖ρ (k + l) (Fin.append z u) - ρ' (k + l) (Fin.append z u)‖ₑ ∂windowMeasure E l := by
    filter_upwards [h.hasSum_janossy k, h'.hasSum_janossy k, h.ae_integrable_append k,
      h'.ae_integrable_append k] with z h2 h3 h4 h5
    rw [← (h2.sub h3).tsum_eq]
    refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun l ↦ ?_)
    rw [janossyTerm, janossyTerm, ← mul_sub, ← integral_sub (h4 l) (h5 l), eNorm_mul,
      eNorm_alternating]
    gcongr
    exact eNorm_integral_le_lintegral_eNorm _
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_tsum fun l ↦ ((hm2 l).lintegral_prod_right'.const_mul _).aemeasurable]
  refine tsum_le_tsum fun l ↦ ?_
  rw [lintegral_const_mul _ (hm2 l).lintegral_prod_right']
  gcongr
  have h6 := (measurePreserving_append E k l).lintegral_comp (hm (k + l))
  rw [← h6, lintegral_prod _ (hm2 l).aemeasurable]

/-- Source 1664-1668: the bound of the display, for two families of densities. -/
theorem WindowBound.tsum_janossy_sub_le (h : WindowBound ρ E C) (h' : WindowBound ρ' E C') :
    ∑' k : ℕ, (k.factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ z, ‖janossy ρ E k z - janossy ρ' E k z‖ₑ ∂windowMeasure E k ≤
      ∑' p : ℕ × ℕ, (p.1.factorial : ℝ≥0∞)⁻¹ * (p.2.factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ y, ‖ρ (p.1 + p.2) y - ρ' (p.1 + p.2) y‖ₑ ∂windowMeasure E (p.1 + p.2) := by
  rw [tsum_prod (f := fun k l : ℕ ↦ (k.factorial : ℝ≥0∞)⁻¹ * (l.factorial : ℝ≥0∞)⁻¹ *
    ∫⁻ y, ‖ρ (k + l) y - ρ' (k + l) y‖ₑ ∂windowMeasure E (k + l))]
  refine tsum_le_tsum fun k ↦ ?_
  simp_rw [mul_assoc]
  rw [ENNReal.tsum_mul_left]
  gcongr
  exact h.lintegral_janossy_sub_le h' k

/-- The majorant `2 (C |E|)^{k+l} / (k! l!)` of the display (1669). -/
theorem WindowBound.lintegral_sub_le (h : WindowBound ρ E C) (h' : WindowBound ρ' E C) (n : ℕ) :
    ∫⁻ y, ‖ρ n y - ρ' n y‖ₑ ∂windowMeasure E n ≤ ENNReal.ofReal (2 * (C * area.real E) ^ n) := by
  have h1 : ∀ᵐ y ∂windowMeasure E n, ‖ρ n y - ρ' n y‖ₑ ≤ ENNReal.ofReal (2 * C ^ n) := by
    filter_upwards [h.bound n, h'.bound n] with y h2 h3
    rw [← ofReal_norm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans ?_)
    linarith
  refine (lintegral_mono_ae h1).trans (le_of_eq ?_)
  rw [lintegral_const, ← ofReal_measureReal, windowMeasure_real_univ,
    ← ENNReal.ofReal_mul (mul_nonneg zero_le_two (pow_nonneg h.nonneg n)), mul_pow, mul_assoc]

end Bound

variable {P : ℕ → Measure (PointMeasure ℂ)} {ρ : ℕ → ∀ k : ℕ, (Fin k → ℂ) → ℝ}
  {r : ∀ k : ℕ, (Fin k → ℂ) → ℝ}

theorem isFiniteMeasure_restrict_area (hEb : Bornology.IsBounded E) :
    IsFiniteMeasure (area.restrict E) :=
  isFiniteMeasure_restrict.2 (hEb.measure_lt_top (μ := area)).ne

/-- Common bounds for the densities and their limits on a bounded window. -/
theorem DensityLimit.exists_windowBound (h : DensityLimit P ρ r) (hE : MeasurableSet E)
    (hEb : Bornology.IsBounded E) :
    ∃ C, (∀ᶠ j in atTop, WindowBound (ρ j) E C) ∧ WindowBound r E C := by
  obtain ⟨C, hC, h1, h2⟩ := h.bound E hE hEb
  simp_rw [restrict_pi_eq] at h1 h2
  refine ⟨C, ?_, hC, h.measurable, h2⟩
  filter_upwards [h1, h.hasDensities] with j h3 h4 using ⟨hC, h4.measurable, h3⟩

/-- Source 1664-1669: the double sum of the `L¹` distances of the correlation densities tends to
`0`, by dominated convergence with majorant `2 (C |E|)^{k+l} / (k! l!)`. -/
theorem DensityLimit.tendsto_tsum_density (h : DensityLimit P ρ r) (hE : MeasurableSet E)
    (hEb : Bornology.IsBounded E) :
    Tendsto (fun j ↦ ∑' p : ℕ × ℕ, (p.1.factorial : ℝ≥0∞)⁻¹ * (p.2.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ y, ‖ρ j (p.1 + p.2) y - r (p.1 + p.2) y‖ₑ ∂windowMeasure E (p.1 + p.2))
      atTop (𝓝 0) := by
  have := isFiniteMeasure_restrict_area hEb
  obtain ⟨C, h1, h2⟩ := h.exists_windowBound hE hEb
  have hx : 0 ≤ C * area.real E := mul_nonneg h2.nonneg measureReal_nonneg
  set b : ℕ × ℕ → ℝ := fun p ↦ 2 * ((C * area.real E) ^ p.1 / p.1.factorial *
    ((C * area.real E) ^ p.2 / p.2.factorial)) with hb
  have hbs : Summable b :=
    ((Real.summable_pow_div_factorial (C * area.real E)).mul_of_nonneg
      (Real.summable_pow_div_factorial (C * area.real E)) (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)).mul_left 2
  have h3 := tendsto_lintegral_filter_of_dominated_convergence' (μ := Measure.count) (l := atTop)
    (F := fun j (p : ℕ × ℕ) ↦ (p.1.factorial : ℝ≥0∞)⁻¹ * (p.2.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ y, ‖ρ j (p.1 + p.2) y - r (p.1 + p.2) y‖ₑ ∂windowMeasure E (p.1 + p.2))
    (f := fun _ ↦ 0) (fun p ↦ ENNReal.ofReal (b p))
    (Eventually.of_forall fun j ↦ (measurable_of_countable _).aemeasurable) ?_ ?_ ?_
  · simpa only [lintegral_count, tsum_zero] using h3
  · filter_upwards [h1] with j h4
    refine ae_of_all _ fun p ↦ ?_
    have h5 := h4.lintegral_sub_le h2 (p.1 + p.2)
    refine (mul_le_mul_right h5 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hb]
    beta_reduce
    rw [pow_add]
    ring
  · rw [lintegral_count]
    exact hbs.tsum_ofReal_ne_top
  · refine ae_of_all _ fun p ↦ ?_
    have h6 := h.tendsto (p.1 + p.2) E hE hEb
    simp_rw [restrict_pi_eq] at h6
    have h7 := ENNReal.Tendsto.const_mul (a := (p.1.factorial : ℝ≥0∞)⁻¹ *
      (p.2.factorial : ℝ≥0∞)⁻¹) h6 (Or.inr (ENNReal.mul_ne_top
        (ENNReal.inv_ne_top.2 (by positivity)) (ENNReal.inv_ne_top.2 (by positivity))))
    simpa using h7

/-- Source 1664-1668: `∑_k ‖j_{N,k} - j_k‖_{L¹(E^k)} / k! → 0`. -/
theorem DensityLimit.tendsto_tsum_janossy (h : DensityLimit P ρ r) (hE : MeasurableSet E)
    (hEb : Bornology.IsBounded E) :
    Tendsto (fun j ↦ ∑' k : ℕ, (k.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ z, ‖janossy (ρ j) E k z - janossy r E k z‖ₑ ∂windowMeasure E k) atTop (𝓝 0) := by
  have := isFiniteMeasure_restrict_area hEb
  obtain ⟨C, h1, h2⟩ := h.exists_windowBound hE hEb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h.tendsto_tsum_density hE hEb) (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [h1] with j h3 using h3.tsum_janossy_sub_le h2

/-- Each Janossy density converges in `L¹(E^k)`. -/
theorem DensityLimit.tendsto_janossy (h : DensityLimit P ρ r) (hE : MeasurableSet E)
    (hEb : Bornology.IsBounded E) (k : ℕ) :
    Tendsto (fun j ↦ ∫⁻ z, ‖janossy (ρ j) E k z - janossy r E k z‖ₑ ∂windowMeasure E k)
      atTop (𝓝 0) := by
  have hk : (k.factorial : ℝ≥0∞) ≠ 0 := by positivity
  have h1 := ENNReal.Tendsto.const_mul (a := (k.factorial : ℝ≥0∞)) (h.tendsto_tsum_janossy hE hEb)
    (Or.inr (ENNReal.natCast_ne_top _))
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
    fun j ↦ ?_
  have h2 := le_tsum (fun k : ℕ ↦ (k.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ z, ‖janossy (ρ j) E k z - janossy r E k z‖ₑ ∂windowMeasure E k) k
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h2 (k.factorial : ℝ≥0∞))
  rw [← mul_assoc, ENNReal.mul_inv_cancel hk (ENNReal.natCast_ne_top _), one_mul]

/-- Source 1670: the limit Janossy densities are nonnegative almost everywhere. -/
theorem DensityLimit.janossy_nonneg (h : DensityLimit P ρ r) (hE : MeasurableSet E)
    (hEb : Bornology.IsBounded E) (k : ℕ) :
    ∀ᵐ z ∂windowMeasure E k, 0 ≤ janossy r E k z := by
  have := isFiniteMeasure_restrict_area hEb
  obtain ⟨C, h1, h2⟩ := h.exists_windowBound hE hEb
  refine ae_nonneg_of_forall_setIntegral_nonneg (h2.integrable_janossy k) fun s _ _ ↦ ?_
  refine ge_of_tendsto (tendsto_setIntegral_of_L1 _ (h2.integrable_janossy k).aestronglyMeasurable
    (h1.mono fun j hj ↦ hj.integrable_janossy k) (h.tendsto_janossy hE hEb k) s) ?_
  filter_upwards [h1, h.hasDensities] with j h3 h4
  exact integral_nonneg_of_ae (ae_restrict_of_ae (h4.janossy_nonneg hE h3 k))

/-- The density of order `0` is `1` (convention of source 1648-1649). -/
theorem HasDensities.density_zero {Q : Measure (PointMeasure ℂ)} {q : ∀ k : ℕ, (Fin k → ℂ) → ℝ}
    (h : HasDensities Q q) (z : Fin 0 → ℂ) : q 0 z = 1 := by
  obtain ⟨N, G, hG, -, hF⟩ := h.exists_law
  have h1 := hF 0 (fun _ ↦ 1) measurable_const
  have h2 (y : Fin 0 → ℂ) : q 0 y = q 0 z := congrArg _ (Subsingleton.elim _ _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul, lintegral_const,
    measure_univ, mul_one, one_mul, h2, Measure.pi_univ, Finset.univ_eq_empty,
    Finset.prod_empty] at h1
  have h3 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_ofReal (h.nonneg 0 z), ENNReal.toReal_one] at h3
  exact h3.symm

theorem DensityLimit.density_zero (h : DensityLimit P ρ r) (z : Fin 0 → ℂ) : r 0 z = 1 := by
  have h1 := h.tendsto 0 ∅ MeasurableSet.empty Bornology.isBounded_empty
  have h2 : (fun j ↦ ∫⁻ y in univ.pi fun _ ↦ (∅ : Set ℂ), ‖ρ j 0 y - r 0 y‖ₑ
      ∂Measure.pi fun _ ↦ area) =ᶠ[atTop] fun _ ↦ ‖1 - r 0 z‖ₑ := by
    filter_upwards [h.hasDensities] with j hj
    have h3 (y : Fin 0 → ℂ) : ‖ρ j 0 y - r 0 y‖ₑ = ‖1 - r 0 z‖ₑ := by
      rw [hj.density_zero y, Subsingleton.elim y z]
    simp_rw [h3]
    rw [lintegral_const, Measure.restrict_apply_univ, Measure.pi_pi, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one]
  have h4 := tendsto_nhds_unique (tendsto_const_nhds.congr' h2.symm) h1
  rw [eNorm_eq_zero, sub_eq_zero] at h4
  exact h4.symm

/-- Source 1670-1671: the limit Janossy densities have total mass `1`. -/
theorem DensityLimit.hasSum_integral_janossy (h : DensityLimit P ρ r) (hE : MeasurableSet E)
    (hEb : Bornology.IsBounded E) :
    HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * ∫ z, janossy r E k z ∂windowMeasure E k) 1 := by
  have := isFiniteMeasure_restrict_area hEb
  obtain ⟨C, -, h2⟩ := h.exists_windowBound hE hEb
  exact h2.hasSum_integral_janossy h.density_zero

/-- Source 1678-1685: `∑_l 1/l! ∫_{E^l} j_{k+l}(z, w) dw = ρ_k(z)` for almost every
`z ∈ E^k`, for the limit densities. -/
theorem DensityLimit.hasSum_integral_janossy_append (h : DensityLimit P ρ r)
    (hE : MeasurableSet E) (hEb : Bornology.IsBounded E) (k : ℕ) :
    ∀ᵐ z ∂windowMeasure E k, HasSum (fun l : ℕ ↦ (l.factorial : ℝ)⁻¹ *
      ∫ w, janossy r E (k + l) (Fin.append z w) ∂windowMeasure E l) (r k z) := by
  have := isFiniteMeasure_restrict_area hEb
  obtain ⟨C, -, h2⟩ := h.exists_windowBound hE hEb
  exact h2.hasSum_integral_janossy_append k

/-- Source 1671-1674, for a limit law `P'` that is given: if the laws converge to `P'` in total
variation on bounded Borel sets (hypothesis `hP`), then the law of `P'` in `E` with exactly `k`
points there has density `j_k / k!`. -/
theorem DensityLimit.integral_indicator_mul_janossy (h : DensityLimit P ρ r)
    {P' : Measure (PointMeasure ℂ)} [IsProbabilityMeasure P'] (hP : ConvergesLocallyInTV P P')
    (hE : MeasurableSet E) (hEb : Bornology.IsBounded E) (k : ℕ) {A : Set (PointMeasure ℂ)}
    (hA : MeasurableSet A) :
    ∫ z, A.indicator (fun _ ↦ (1 : ℝ)) (cfg z Finset.univ) * janossy r E k z ∂windowMeasure E k =
      k.factorial * P'.real {ξ | ξ.count E = k ∧ ξ.restrict E ∈ A} := by
  have := isFiniteMeasure_restrict_area hEb
  obtain ⟨C, h1, h2⟩ := h.exists_windowBound hE hEb
  set s : Set (Fin k → ℂ) := (fun z ↦ cfg z Finset.univ) ⁻¹' A with hs
  have hsm : MeasurableSet s := measurable_cfg _ hA
  have hset (q : ∀ k : ℕ, (Fin k → ℂ) → ℝ) :
      ∫ z, A.indicator (fun _ ↦ (1 : ℝ)) (cfg z Finset.univ) * janossy q E k z ∂windowMeasure E k =
        ∫ z in s, janossy q E k z ∂windowMeasure E k := by
    rw [← integral_indicator hsm]
    congr 1
    funext z
    by_cases hz : cfg z Finset.univ ∈ A
    · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ s from hz), one_mul]
    · rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ s from hz), zero_mul]
  have h3 := tendsto_setIntegral_of_L1 _ (h2.integrable_janossy k).aestronglyMeasurable
    (h1.mono fun j hj ↦ hj.integrable_janossy k) (h.tendsto_janossy hE hEb k) s
  have hS : MeasurableSet {ξ : PointMeasure ℂ | ξ.count E = k ∧ ξ.restrict E ∈ A} :=
    ((PointMeasure.measurable_count hE) (measurableSet_singleton _)).inter
      (PointMeasure.measurable_restrict hE hA)
  have h4 := tendsto_measure_of_local (h.hasDensities.mono fun j hj ↦ hj.isProbabilityMeasure) hP
    hE hEb hS fun ξ ↦ by
      simp only [mem_ofPred_eq]
      rw [PointMeasure.restrict_restrict _ hE, inter_self, PointMeasure.count_restrict _ _ hE,
        inter_self]
  have h5 := ((ENNReal.tendsto_toReal (measure_ne_top P' _)).comp h4).const_mul (k.factorial : ℝ)
  rw [hset]
  refine tendsto_nhds_unique h3 (h5.congr' ?_)
  filter_upwards [h1, h.hasDensities] with j h6 h7
  rw [← hset, h7.integral_indicator_mul_janossy hE h6 k hA]
  rfl

end AKMW.Processes

end
