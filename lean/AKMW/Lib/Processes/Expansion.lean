module

public import AKMW.Lib.Processes.Mobius
public import AKMW.Lib.Processes.Area
public import TauCeti.MeasureTheory.Measure.PointMeasure.Tuple
public import TauCeti.MeasureTheory.Measure.PointMeasure.Restrict
public import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Restricted laws of finite configurations as series in the correlation densities

Let `P` be the law of the point measure of finitely many random points with correlation densities
`ρ k`. The probability that the configuration in a set `E` lies in `A` is
`∑_m (1/m!) ∫_{E^m} ρ_m(z) U_m(z) dz`, where `U_m` is the Möbius transform of `1_A`.
-/

open MeasureTheory Set
open scoped ENNReal

@[expose] public noncomputable section

namespace AKMW.Processes

open TauCeti

/-- The laws of the point measures of finitely many labelled points with correlation densities
`ρ k`, `k ≥ 0`, with respect to `dA`. -/
structure HasDensities (P : Measure (PointMeasure ℂ)) (ρ : ∀ k : ℕ, (Fin k → ℂ) → ℝ) : Prop where
  /-- The densities are measurable. -/
  measurable (k : ℕ) : Measurable (ρ k)
  /-- The densities are nonnegative. -/
  nonneg (k : ℕ) (z : Fin k → ℂ) : 0 ≤ ρ k z
  /-- The law comes from a labelled configuration with these factorial moment densities. -/
  exists_law : ∃ (N : ℕ) (G : Measure (Fin N → ℂ)), IsProbabilityMeasure G ∧
    P = G.map PointMeasure.ofTuple ∧ ∀ (k : ℕ) (F : (Fin k → ℂ) → ℝ≥0∞), Measurable F →
      ∫⁻ x, ∑ e : Fin k ↪ Fin N, F (x ∘ e) ∂G =
        ∫⁻ z, F z * ENNReal.ofReal (ρ k z) ∂Measure.pi fun _ ↦ area

section Configuration

variable {ι : Type*}

/-- The configuration of the points with labels in `R`. -/
def cfg (z : ι → ℂ) (R : Finset ι) : PointMeasure ℂ := ∑ i ∈ R, PointMeasure.dirac (z i)

theorem toMeasure_cfg (z : ι → ℂ) (R : Finset ι) :
    (cfg z R : Measure ℂ) = ∑ i ∈ R, Measure.dirac (z i) := by
  simp [cfg]

theorem measurable_cfg (R : Finset ι) : Measurable fun z : ι → ℂ ↦ cfg z R := by
  refine PointMeasure.measurable_iff.2 (Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_)
  simp only [toMeasure_cfg, FunLike.coe_sum, Finset.sum_apply, Measure.dirac_apply' _ hA]
  exact Finset.measurable_fun_sum R fun i _ ↦
    ((measurable_one (α := ℝ≥0∞)).indicator hA).comp (measurable_pi_apply i)

theorem cfg_map {κ : Type*} (x : κ → ℂ) (e : ι ↪ κ) (R : Finset ι) :
    cfg x (R.map e) = cfg (x ∘ e) R := by
  simp [cfg]

/-- The Möbius transform of the indicator of `A` at a tuple of points. -/
def cmob (A : Set (PointMeasure ℂ)) (m : ℕ) (z : Fin m → ℂ) : ℝ :=
  mob (fun R ↦ A.indicator 1 (cfg z R)) Finset.univ

theorem measurable_cmob {A : Set (PointMeasure ℂ)} (hA : MeasurableSet A) (m : ℕ) :
    Measurable (cmob A m) := by
  unfold cmob mob
  refine Finset.measurable_fun_sum _ fun R _ ↦ ?_
  exact ((measurable_one.indicator hA).comp (measurable_cfg R)).const_mul _

theorem abs_cmob_le (A : Set (PointMeasure ℂ)) (m : ℕ) (z : Fin m → ℂ) :
    |cmob A m z| ≤ 2 ^ m := by
  have h := abs_mob_le (g := fun R ↦ A.indicator (1 : PointMeasure ℂ → ℝ) (cfg z R))
    (fun R ↦ ?_) (Finset.univ : Finset (Fin m))
  · simpa [cmob] using h
  · by_cases hR : cfg z R ∈ A <;> simp [hR]

open Classical in
theorem restrict_ofTuple {N : ℕ} (x : Fin N → ℂ) {E : Set ℂ} (hE : MeasurableSet E) :
    (PointMeasure.ofTuple x).restrict E = cfg x {i | x i ∈ E} := by
  rw [PointMeasure.ofTuple_def, PointMeasure.restrict_finsetSum, cfg, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ PointMeasure.restrict_dirac (x i) hE

open Classical in
/-- Inclusion-exclusion for the configuration in `E`. -/
theorem indicator_restrict_eq {N : ℕ} (x : Fin N → ℂ) {E : Set ℂ} (hE : MeasurableSet E)
    (A : Set (PointMeasure ℂ)) :
    A.indicator (1 : PointMeasure ℂ → ℝ) ((PointMeasure.ofTuple x).restrict E) =
      ∑ m ∈ Finset.range (N + 1), (m.factorial : ℝ)⁻¹ *
        ∑ e : Fin m ↪ Fin N, (univ.pi fun _ ↦ E).indicator (cmob A m) (x ∘ e) := by
  rw [restrict_ofTuple x hE, eq_sum_embedding
    (fun R ↦ A.indicator (1 : PointMeasure ℂ → ℝ) (cfg x R)) {i | x i ∈ E}, Fintype.card_fin]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, cfg_map, indicator, mem_univ_pi,
    Function.comp_apply, cmob]
  simp

end Configuration

variable {P : Measure (PointMeasure ℂ)} {ρ : ∀ k : ℕ, (Fin k → ℂ) → ℝ}

theorem HasDensities.isProbabilityMeasure (h : HasDensities P ρ) : IsProbabilityMeasure P := by
  obtain ⟨N, G, hG, rfl, -⟩ := h.exists_law
  infer_instance

/-- The total mass of the `k`-th density. -/
theorem lintegral_density {N k : ℕ} {G : Measure (Fin N → ℂ)} [IsProbabilityMeasure G]
    (h : ∀ F : (Fin k → ℂ) → ℝ≥0∞, Measurable F → ∫⁻ x, ∑ e : Fin k ↪ Fin N, F (x ∘ e) ∂G =
      ∫⁻ z, F z * ENNReal.ofReal (ρ k z) ∂Measure.pi fun _ ↦ area) :
    ∫⁻ z, ENNReal.ofReal (ρ k z) ∂(Measure.pi fun _ ↦ area) = (N.descFactorial k : ℝ≥0∞) := by
  have h1 := h (fun _ ↦ 1) measurable_const
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
    Fintype.card_fin, nsmul_eq_mul, mul_one, lintegral_const, measure_univ] at h1
  exact h1.symm

theorem HasDensities.integrable (h : HasDensities P ρ) (k : ℕ) :
    Integrable (ρ k) (Measure.pi fun _ ↦ area) := by
  obtain ⟨N, G, hG, -, hF⟩ := h.exists_law
  refine ⟨(h.measurable k).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (h.nonneg k)), lintegral_density (hF k)]
  exact ENNReal.natCast_lt_top _

/-- The factorial moment identity for bounded real functions. -/
theorem integral_sum_embedding {N k : ℕ} {G : Measure (Fin N → ℂ)} [IsProbabilityMeasure G]
    (hρ : Measurable (ρ k)) (hρ0 : ∀ z, 0 ≤ ρ k z)
    (h : ∀ F : (Fin k → ℂ) → ℝ≥0∞, Measurable F → ∫⁻ x, ∑ e : Fin k ↪ Fin N, F (x ∘ e) ∂G =
      ∫⁻ z, F z * ENNReal.ofReal (ρ k z) ∂Measure.pi fun _ ↦ area)
    {Φ : (Fin k → ℂ) → ℝ} (hΦ : Measurable Φ) {C : ℝ} (hC : ∀ z, |Φ z| ≤ C) :
    ∫ x, ∑ e : Fin k ↪ Fin N, Φ (x ∘ e) ∂G = ∫ z, ρ k z * Φ z ∂Measure.pi fun _ ↦ area := by
  have hma (e : Fin k ↪ Fin N) : Measurable fun x : Fin N → ℂ ↦ x ∘ e :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (e i)
  have h1 : ∑ e : Fin k ↪ Fin N, G.map (fun x ↦ x ∘ e) =
      (Measure.pi fun _ ↦ area).withDensity fun z ↦ ENNReal.ofReal (ρ k z) := by
    refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
    rw [lintegral_finsetSum_measure, lintegral_withDensity_eq_lintegral_mul _ hρ.ennreal_ofReal hF]
    simp_rw [lintegral_map hF (hma _)]
    rw [← lintegral_finsetSum (f := fun (e : Fin k ↪ Fin N) (x : Fin N → ℂ) ↦ F (x ∘ e)) _
      fun e _ ↦ hF.comp (hma e), h F hF]
    exact lintegral_congr fun z ↦ by rw [Pi.mul_apply, mul_comm]
  have hint (μ : Measure (Fin k → ℂ)) [IsFiniteMeasure μ] : Integrable Φ μ :=
    Integrable.of_bound hΦ.aestronglyMeasurable C (ae_of_all _ hC)
  have h2 (e : Fin k ↪ Fin N) : ∫ x, Φ (x ∘ e) ∂G = ∫ z, Φ z ∂G.map fun x ↦ x ∘ e :=
    (integral_map (hma e).aemeasurable hΦ.aestronglyMeasurable).symm
  rw [integral_finsetSum _ fun e _ ↦ ?_]
  · simp_rw [h2]
    rw [← integral_finsetSum_measure fun e _ ↦ hint _, h1,
      MeasureTheory.integral_withDensity_ofReal hρ.aemeasurable (ae_of_all _ hρ0)]
    simp only [smul_eq_mul]
  · exact Integrable.of_bound (hΦ.comp (hma e)).aestronglyMeasurable C (ae_of_all _ fun x ↦ hC _)

/-- The `m`-th term of the series for the probability that the configuration in `E` lies in `A`. -/
def term (ρ : ∀ k : ℕ, (Fin k → ℂ) → ℝ) (E : Set ℂ) (A : Set (PointMeasure ℂ)) (m : ℕ) : ℝ :=
  (m.factorial : ℝ)⁻¹ * ∫ z in univ.pi fun _ : Fin m ↦ E, ρ m z * cmob A m z
    ∂Measure.pi fun _ ↦ area

/-- The probability that the configuration in `E` lies in `A`, as a series in the correlation
densities. -/
theorem HasDensities.hasSum_term (h : HasDensities P ρ) {E : Set ℂ} (hE : MeasurableSet E)
    {A : Set (PointMeasure ℂ)} (hA : MeasurableSet A) :
    HasSum (term ρ E A) ((P.map fun ξ ↦ ξ.restrict E).real A) := by
  obtain ⟨N, G, hG, rfl, hF⟩ := h.exists_law
  have hEm (m : ℕ) : MeasurableSet (univ.pi fun _ : Fin m ↦ E) := MeasurableSet.univ_pi fun _ ↦ hE
  have hr := PointMeasure.measurable_restrict hE
  have hma {m : ℕ} (e : Fin m ↪ Fin N) : Measurable fun x : Fin N → ℂ ↦ x ∘ e :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (e i)
  have hΦm (m : ℕ) := (measurable_cmob hA m).indicator (hEm m)
  have hΦb (m : ℕ) (z : Fin m → ℂ) :
      |(univ.pi fun _ ↦ E).indicator (cmob A m) z| ≤ 2 ^ m := by
    by_cases hz : z ∈ univ.pi fun _ ↦ E
    · rw [indicator_of_mem hz]; exact abs_cmob_le A m z
    · rw [indicator_of_notMem hz, abs_zero]; positivity
  have hterm (m : ℕ) : term ρ E A m = (m.factorial : ℝ)⁻¹ *
      ∫ x, ∑ e : Fin m ↪ Fin N, (univ.pi fun _ ↦ E).indicator (cmob A m) (x ∘ e) ∂G := by
    rw [integral_sum_embedding (h.measurable m) (h.nonneg m) (hF m) (hΦm m) (hΦb m), term,
      ← integral_indicator (hEm m)]
    congr 2
    funext z
    by_cases hz : z ∈ univ.pi fun _ ↦ E <;> simp [hz]
  have hzero (m : ℕ) (hm : m ∉ Finset.range (N + 1)) : term ρ E A m = 0 := by
    have : IsEmpty (Fin m ↪ Fin N) := Function.Embedding.isEmpty_of_card_lt (by simpa using hm)
    rw [hterm]
    simp
  have hval : ((G.map PointMeasure.ofTuple).map fun ξ ↦ ξ.restrict E).real A =
      ∑ m ∈ Finset.range (N + 1), term ρ E A m := by
    rw [Measure.map_map hr PointMeasure.measurable_ofTuple, ← integral_indicator_one hA,
      integral_map (hr.comp PointMeasure.measurable_ofTuple).aemeasurable
        (measurable_one.indicator hA).aestronglyMeasurable]
    simp only [Function.comp_apply]
    simp_rw [indicator_restrict_eq _ hE A, hterm]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun m _ ↦ integral_const_mul _ _
    · refine fun m _ ↦ (integrable_finsetSum _ fun e _ ↦ ?_).const_mul _
      exact Integrable.of_bound ((hΦm m).comp (hma e)).aestronglyMeasurable (2 ^ m)
        (ae_of_all _ fun x ↦ hΦb m _)
  rw [hval]
  exact hasSum_sum_of_ne_finset_zero hzero

end AKMW.Processes

end
