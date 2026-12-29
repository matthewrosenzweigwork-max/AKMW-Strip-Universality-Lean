module

public import AKMW.Lib.Processes.CountMoments
public import TauCeti.MeasureTheory.Measure.PointMeasure.Basic
public import TauCeti.Probability.RandomMeasure.Exhaustion
public import TauCeti.Probability.Moments.LaplaceDeterminacy.Multivariate

/-!
# Factorial count moments determine the law of a point process

Two laws of point processes with the same factorial count moments on disjoint bounded windows are
equal, if every bounded window `W` has a finite moment `𝔼 2^{ξ(W)}`.
-/

open MeasureTheory Finset Function
open scoped ENNReal

public section

namespace AKMW.Processes

open TauCeti

/-- Two laws of count vectors with a finite moment `𝔼 2^{∑ cᵢ}` and the same factorial moments
are equal, read in `[0, ∞]^m`. -/
theorem map_natCast_eq_of_factorialMoments {m : ℕ} {ν ν' : Measure (Fin m → ℕ)}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hexp : ∫⁻ c, 2 ^ (∑ i, c i) ∂ν ≠ ∞) (hexp' : ∫⁻ c, 2 ^ (∑ i, c i) ∂ν' ≠ ∞)
    (h : ∀ l : Fin m → ℕ, ∫ c, ∏ i, ((c i).descFactorial (l i) : ℝ) ∂ν =
      ∫ c, ∏ i, ((c i).descFactorial (l i) : ℝ) ∂ν') :
    ν.map (fun c i ↦ (c i : ℝ≥0∞)) = ν'.map (fun c i ↦ (c i : ℝ≥0∞)) := by
  have hcast : Measurable (fun (c : Fin m → ℕ) (i : Fin m) ↦ (c i : ℝ≥0∞)) := Measurable.of_discrete
  refine TauCeti.Measure.ext_of_forall_lintegral_prod_exp_neg_pow_eq fun k ↦ ?_
  have hmeas : Measurable fun x : Fin m → ℝ≥0∞ ↦ ∏ i, EReal.exp (-(x i : EReal)) ^ k i := by
    fun_prop
  set u : Fin m → ℝ := fun i ↦ Real.exp (-(k i : ℝ)) - 1 with hu
  have hu1 (i : Fin m) : -1 ≤ u i ∧ u i ≤ 0 := by
    have h1 := Real.exp_pos (-(k i : ℝ))
    have h2 : Real.exp (-(k i : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
    constructor <;> simp only [hu] <;> linarith
  have hpt (c : Fin m → ℕ) : ∏ i, EReal.exp (-(((c i : ℕ) : ℝ≥0∞) : EReal)) ^ k i =
      ENNReal.ofReal (∏ i, (1 + u i) ^ c i) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ pow_nonneg (by linarith [(hu1 i).1]) _]
    refine prod_congr rfl fun i _ ↦ ?_
    have h1 : (-(((c i : ℕ) : ℝ≥0∞) : EReal)) = ((-(c i : ℝ) : ℝ) : EReal) := by
      push_cast
      rfl
    rw [h1, EReal.exp_coe, ← ENNReal.ofReal_pow (Real.exp_pos _).le]
    congr 1
    rw [hu, add_sub_cancel, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    congr 1
    ring
  have hval (μ : Measure (Fin m → ℕ)) [IsProbabilityMeasure μ] :
      ∫⁻ x, ∏ i, EReal.exp (-(x i : EReal)) ^ k i ∂(μ.map fun c i ↦ (c i : ℝ≥0∞)) =
        ENNReal.ofReal (∫ c, ∏ i, (1 + u i) ^ c i ∂μ) := by
    rw [lintegral_map hmeas hcast]
    simp_rw [hpt]
    have h01 (c : Fin m → ℕ) : 0 ≤ ∏ i, (1 + u i) ^ c i :=
      prod_nonneg fun i _ ↦ pow_nonneg (by linarith [(hu1 i).1]) _
    refine (ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ h01)).symm
    refine Integrable.of_bound (C := 1) Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun c ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h01 c)]
    exact prod_le_one₀ (fun i _ ↦ pow_nonneg (by linarith [(hu1 i).1]) _)
      fun i _ ↦ pow_le_one₀ (by linarith [(hu1 i).1]) (by linarith [(hu1 i).2])
  rw [hval ν, hval ν']
  have := integral_prod_ite_eq hexp hexp' h hu1 univ (fun _ ↦ 0)
  simp only [mem_univ, ite_true] at this
  rw [this]

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- The vector of the counts of finitely many windows. -/
theorem measurable_countVec {m : ℕ} {A : Fin m → Set S} (hA : ∀ i, MeasurableSet (A i)) :
    Measurable fun (ξ : PointMeasure S) (i : Fin m) ↦ (ξ.count (A i)).toNat :=
  Measurable.of_eval fun i ↦ PointMeasure.measurable_comp_toNat_count (hA i) fun n ↦ n

/-- The number of points in a finite disjoint union of bounded windows. -/
theorem sum_toNat_count {m : ℕ} {A : Fin m → Set S} (hA : ∀ i, MeasurableSet (A i))
    (hc : ∀ i, IsCompact (closure (A i))) (hd : Pairwise (Disjoint on A)) (ξ : PointMeasure S) :
    ∑ i, (ξ.count (A i)).toNat = (ξ.count (⋃ i, A i)).toNat := by
  rw [ξ.count_iUnion hd hA, tsum_fintype]
  have h (i : Fin m) : ξ.count (A i) = ((ξ.count (A i)).toNat : ℕ∞) :=
    (ENat.natCast_toNat (ξ.count_lt_top (hc i)).ne).symm
  have h2 : ∑ i, ξ.count (A i) = ((∑ i, (ξ.count (A i)).toNat : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum]
    exact sum_congr rfl fun i _ ↦ h i
  rw [h2, ENat.toNat_natCast]

/-- An assignment of `∑ lᵢ` indices to `m` windows with `lᵢ` indices in the `i`th window. -/
theorem exists_assignment {m : ℕ} (l : Fin m → ℕ) :
    ∃ c : Fin (∑ i, l i) → Fin m, ∀ j, #{p | c p = j} = l j := by
  classical
  refine ⟨fun p ↦ (finSigmaFinEquiv.symm p).1, fun j ↦ ?_⟩
  have h1 : #{p : Fin (∑ i, l i) | (finSigmaFinEquiv.symm p).1 = j} =
      #{q : (i : Fin m) × Fin (l i) | q.1 = j} :=
    card_equiv finSigmaFinEquiv.symm (by simp)
  rw [h1, ← Fintype.card_subtype, Fintype.card_congr (Equiv.sigmaSubtype j), Fintype.card_fin]

/-- **Factorial count moments determine the law of a point process**, if every bounded window `W`
has a finite moment `𝔼 2^{ξ(W)}`. -/
theorem ext_of_factorialCountMoment [R1Space S] [SigmaCompactSpace S] [OpensMeasurableSpace S]
    {P P' : Measure (PointMeasure S)} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (h : ∀ (m n : ℕ) (B : Fin m → Set S) (c : Fin n → Fin m), (∀ j, MeasurableSet (B j)) →
      (∀ j, IsCompact (closure (B j))) → Pairwise (Disjoint on B) →
      ∫⁻ ξ, ξ.factorialCountMoment B c ∂P = ∫⁻ ξ, ξ.factorialCountMoment B c ∂P')
    (hexp : ∀ W : Set S, MeasurableSet W → IsCompact (closure W) →
      ∫⁻ ξ, 2 ^ (ξ.count W).toNat ∂P ≠ ∞)
    (hexp' : ∀ W : Set S, MeasurableSet W → IsCompact (closure W) →
      ∫⁻ ξ, 2 ^ (ξ.count W).toNat ∂P' ≠ ∞) : P = P' := by
  have hmap : P.map (fun ξ : PointMeasure S ↦ (ξ : Measure S)) =
      P'.map (fun ξ : PointMeasure S ↦ (ξ : Measure S)) := by
    refine Measure.map_eq_of_forall_map_eval_eq_of_isCompact_closure
      PointMeasure.measurable_toMeasure.aemeasurable
      PointMeasure.measurable_toMeasure.aemeasurable fun m A hA hd ↦ ?_
    have hAm (i : Fin m) := (hA i).1
    have hAc (i : Fin m) := (hA i).2
    have ha := measurable_countVec hAm
    have hW : IsCompact (closure (⋃ i, A i)) := by
      rw [closure_iUnion_of_finite]
      exact isCompact_iUnion hAc
    have hcast : Measurable (fun (c : Fin m → ℕ) (i : Fin m) ↦ (c i : ℝ≥0∞)) :=
      Measurable.of_discrete
    have hfac : (fun (ξ : PointMeasure S) (i : Fin m) ↦ (ξ : Measure S) (A i)) =
        fun ξ i ↦ (((ξ.count (A i)).toNat : ℕ) : ℝ≥0∞) := by
      funext ξ i
      rw [ξ.natCast_toNat_count (hAc i), ξ.coe_count]
    change P.map (fun (ξ : PointMeasure S) (i : Fin m) ↦ (ξ : Measure S) (A i)) =
      P'.map (fun (ξ : PointMeasure S) (i : Fin m) ↦ (ξ : Measure S) (A i))
    rw [hfac]
    have hsplit (μ : Measure (PointMeasure S)) :
        μ.map (fun ξ i ↦ (((ξ.count (A i)).toNat : ℕ) : ℝ≥0∞)) =
          (μ.map fun ξ i ↦ (ξ.count (A i)).toNat).map (fun c i ↦ (c i : ℝ≥0∞)) :=
      (Measure.map_map hcast ha).symm
    rw [hsplit P, hsplit P']
    have hlin (μ : Measure (PointMeasure S)) :
        ∫⁻ c, 2 ^ (∑ i, c i) ∂(μ.map fun ξ i ↦ (ξ.count (A i)).toNat) =
          ∫⁻ ξ, 2 ^ (ξ.count (⋃ i, A i)).toNat ∂μ := by
      rw [lintegral_map (Measurable.of_discrete) ha]
      simp_rw [sum_toNat_count hAm hAc hd]
    refine map_natCast_eq_of_factorialMoments (by rw [hlin]; exact hexp _ (.iUnion hAm) hW)
      (by rw [hlin]; exact hexp' _ (.iUnion hAm) hW) fun l ↦ ?_
    obtain ⟨c, hc⟩ := exists_assignment l
    have hint (μ : Measure (PointMeasure S)) :
        ∫ v, ∏ i, ((v i).descFactorial (l i) : ℝ) ∂(μ.map fun ξ i ↦ (ξ.count (A i)).toNat) =
          (∫⁻ ξ, ξ.factorialCountMoment A c ∂μ).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun v ↦ prod_nonneg fun i _ ↦ Nat.cast_nonneg _)
        Measurable.of_discrete.aestronglyMeasurable, lintegral_map Measurable.of_discrete ha]
      congr 1
      refine lintegral_congr fun ξ ↦ ?_
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ Nat.cast_nonneg _,
        PointMeasure.factorialCountMoment_def]
      refine prod_congr rfl fun i _ ↦ ?_
      rw [ENNReal.ofReal_natCast, hc i]
    rw [hint, hint, h _ _ A c hAm hAc hd]
  ext s hs
  obtain ⟨t, ht, rfl⟩ := hs
  have h1 := congrArg (fun μ ↦ μ t) hmap
  simpa only [Measure.map_apply PointMeasure.measurable_toMeasure ht] using h1

end AKMW.Processes

end
