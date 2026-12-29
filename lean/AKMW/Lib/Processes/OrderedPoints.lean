module

public import AKMW.Lib.Processes.DilatePoint
public import AKMW.Lib.Processes.Area
public import TauCeti.MeasureTheory.Measure.IntegerValued.Enumeration.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# The points in a window, ordered uniformly at random (paper 735-739)

For a bounded window `E` the points of a configuration in `E` are enumerated measurably. The law of
the `k` points in `E`, ordered uniformly at random and weighted by the probability of exactly `k`
points, is dominated by `1/k!` times the `k`-th factorial moment measure. If the factorial moment
measures have locally integrable densities, this law has an `L¹` density. No bound `C^k` on the
densities is assumed.
-/

open MeasureTheory Filter Topology Set Function
open scoped ENNReal

@[expose] public noncomputable section

namespace AKMW.Processes

open TauCeti

variable {P : Measure (PointMeasure ℂ)} {r : ∀ k : ℕ, (Fin k → ℂ) → ℝ} {E : Set ℂ}
  {x : PointMeasure ℂ → ℕ → ℂ} {k : ℕ}

/-- The factorial moment measures of `P` have the densities `r k`, `k ≥ 1`: for windows
`B c(1) × ⋯ × B c(k)`, with `B` a family of disjoint bounded Borel sets, the mean number of ordered
`k`-tuples of points is the integral of `r k`; where `r k` is negative, the density is `0`
(`ENNReal.ofReal`). This is the form of the last field of
`TauCeti.IsDeterminantal`; `Enumerates.sum_momentPart_eq` is the form for all Borel sets in
`E^k`. -/
def HasMomentDensities (P : Measure (PointMeasure ℂ)) (r : ∀ k : ℕ, (Fin k → ℂ) → ℝ) : Prop :=
  ∀ (k m : ℕ) (B : Fin m → Set ℂ) (c : Fin k → Fin m), 1 ≤ k → (∀ j, MeasurableSet (B j)) →
    (∀ j, Bornology.IsBounded (B j)) → Pairwise (Disjoint on B) →
    ∫⁻ ξ, ξ.factorialCountMoment B c ∂P =
      ∫⁻ z in univ.pi fun i ↦ B (c i), ENNReal.ofReal (r k z) ∂Measure.pi fun _ ↦ area

/-- `x` enumerates the points in `E`, with multiplicity: if there are `n`, they are
`x ξ 0, …, x ξ (n-1)`. -/
structure Enumerates (x : PointMeasure ℂ → ℕ → ℂ) (E : Set ℂ) : Prop where
  measurable : Measurable x
  ofTuple_eq (ξ : PointMeasure ℂ) (n : ℕ) (h : ξ.count E = n) :
    PointMeasure.ofTuple (fun i : Fin n ↦ x ξ i) = ξ.restrict E

/-- The points in a bounded window have a measurable enumeration. -/
theorem exists_enumerates (hE : MeasurableSet E) (hEb : Bornology.IsBounded E) :
    ∃ x, Enumerates x E := by
  have hm : Measurable fun ξ : PointMeasure ℂ ↦ (ξ.restrict E : Measure ℂ) :=
    PointMeasure.measurable_toMeasure.comp (PointMeasure.measurable_restrict hE)
  have huniv (ξ : PointMeasure ℂ) : (ξ.restrict E : Measure ℂ) univ = (ξ.count E : ℝ≥0∞) := by
    rw [PointMeasure.toMeasure_restrict, Measure.restrict_apply_univ, PointMeasure.coe_count]
  have hfin (ξ : PointMeasure ℂ) : IsFiniteMeasure (ξ.restrict E : Measure ℂ) := by
    refine ⟨?_⟩
    rw [huniv, ENat.toENNReal_lt_top]
    exact ξ.count_lt_top (isBounded_iff_isCompact_closure.1 hEb)
  obtain ⟨e, he, hnone, hsum⟩ :=
    hm.exists_finite_occurrence_enumeration hfin fun ξ ↦ (ξ.restrict E).isIntegerValued
  have hget : Measurable fun o : Option ℂ ↦ o.getD 0 := by
    have h1 : (fun o : Option ℂ ↦ o.getD 0) = fun o ↦ o.elim 0 id := by
      funext o; cases o <;> rfl
    rw [h1]
    exact Option.measurable_elim 0 measurable_id
  refine ⟨fun ξ n ↦ (e ξ n).getD 0, ?_, fun ξ n h ↦ ?_⟩
  · exact Measurable.of_eval fun n ↦ hget.comp ((measurable_pi_apply n).comp he)
  · refine PointMeasure.ext (Measure.ext fun A hA ↦ ?_)
    rw [hsum ξ, Measure.sum_apply _ hA, ofTuple_eq_cfg, toMeasure_cfg]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    have hn (i : ℕ) : e ξ i = none ↔ n ≤ i := by
      rw [hnone, huniv, h]
      simp
    rw [tsum_eq_sum (s := Finset.range n) fun i hi ↦ ?_, Finset.sum_range]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (mt (hn i).1 i.2.not_ge)
      simp [hy]
    · rw [(hn i).2 (not_lt.1 fun h ↦ hi (Finset.mem_range.2 h))]
      simp

/-- The part of the factorial moment measure of order `k` in the window that comes from the
configurations with exactly `n` points in the window. -/
def momentPart (P : Measure (PointMeasure ℂ)) (x : PointMeasure ℂ → ℕ → ℂ) (E : Set ℂ) (k n : ℕ) :
    Measure (Fin k → ℂ) :=
  ∑ a : Fin k ↪ Fin n, (P.restrict {ξ | ξ.count E = n}).map fun ξ i ↦ x ξ (a i)

/-- The law of the `k` points in `E`, ordered uniformly at random and weighted by the probability
of exactly `k` points (735-737). -/
def orderedLaw (P : Measure (PointMeasure ℂ)) (x : PointMeasure ℂ → ℕ → ℂ) (E : Set ℂ) (k : ℕ) :
    Measure (Fin k → ℂ) :=
  (k.factorial : ℝ≥0∞)⁻¹ •
    ∑ σ : Equiv.Perm (Fin k), (P.restrict {ξ | ξ.count E = k}).map fun ξ i ↦ x ξ (σ i)

namespace Enumerates

theorem measurable_tuple (h : Enumerates x E) {n : ℕ} (a : Fin k → Fin n) :
    Measurable fun ξ (i : Fin k) ↦ x ξ (a i) :=
  Measurable.of_eval fun i ↦ (measurable_pi_apply ((a i : Fin n) : ℕ)).comp h.measurable

/-- The ordered law recovers the law of the configuration in `E` on the event of exactly `k`
points. -/
theorem orderedLaw_apply (h : Enumerates x E) (P : Measure (PointMeasure ℂ))
    (k : ℕ) {A : Set (PointMeasure ℂ)} (hA : MeasurableSet A) :
    orderedLaw P x E k {z | PointMeasure.ofTuple z ∈ A} =
      P {ξ | ξ.count E = k ∧ ξ.restrict E ∈ A} := by
  have hm : MeasurableSet {z : Fin k → ℂ | PointMeasure.ofTuple z ∈ A} :=
    PointMeasure.measurable_ofTuple hA
  have h1 (σ : Equiv.Perm (Fin k)) : ((P.restrict {ξ | ξ.count E = k}).map
      fun ξ i ↦ x ξ (σ i)) {z | PointMeasure.ofTuple z ∈ A} =
        P {ξ | ξ.count E = k ∧ ξ.restrict E ∈ A} := by
    rw [Measure.map_apply (h.measurable_tuple σ) hm,
      Measure.restrict_apply (h.measurable_tuple σ hm)]
    congr 1
    ext ξ
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    rw [and_comm]
    refine and_congr_right fun hk ↦ ?_
    rw [← h.ofTuple_eq ξ k hk,
      ← PointMeasure.ofTuple_comp_equiv (fun i : Fin k ↦ x ξ i) σ]
    rfl
  rw [orderedLaw, smul_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    smul_eq_mul, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _), one_mul]

/-- The ordered law is `1/k!` times the part of the factorial moment measure from the
configurations with exactly `k` points. -/
theorem orderedLaw_eq (P : Measure (PointMeasure ℂ)) (x : PointMeasure ℂ → ℕ → ℂ) (E : Set ℂ)
    (k : ℕ) : orderedLaw P x E k = (k.factorial : ℝ≥0∞)⁻¹ • momentPart P x E k k := by
  rw [orderedLaw, momentPart]
  congr 1
  refine Fintype.sum_equiv
    ⟨fun σ ↦ σ.toEmbedding, fun a ↦ a.equivOfFiniteSelfEmbedding, fun σ ↦ ?_, fun a ↦ ?_⟩ _ _
    fun σ ↦ rfl
  · ext i
    exact congrArg Fin.val (DFunLike.congr_fun
      (Embedding.toEmbedding_equivOfFiniteSelfEmbedding σ.toEmbedding) i)
  · exact Embedding.toEmbedding_equivOfFiniteSelfEmbedding a

/-- The factorial moment measure on products of disjoint windows. -/
theorem sum_momentPart_pi (h : Enumerates x E) (hE : MeasurableSet E)
    (hEb : Bornology.IsBounded E) {m : ℕ} {B : Fin m → Set ℂ} (hB : ∀ j, MeasurableSet (B j))
    (hd : Pairwise (Disjoint on B)) (c : Fin k → Fin m) :
    Measure.sum (momentPart P x E k) (univ.pi fun i ↦ B (c i)) =
      ∫⁻ ξ, ξ.factorialCountMoment (fun j ↦ B j ∩ E) c ∂P := by
  have hs : MeasurableSet (univ.pi fun i ↦ B (c i)) := MeasurableSet.univ_pi fun i ↦ hB (c i)
  have hm (n : ℕ) : MeasurableSet {ξ : PointMeasure ℂ | ξ.count E = n} :=
    (PointMeasure.measurable_count hE) (measurableSet_singleton _)
  have hdis : Pairwise (Disjoint on fun n : ℕ ↦ {ξ : PointMeasure ℂ | ξ.count E = n}) :=
    fun k l hkl ↦ disjoint_left.2 fun ξ h1 h2 ↦
      hkl (Nat.cast_injective (R := ℕ∞) (Eq.trans (Eq.symm h1) h2))
  have hU : ⋃ n : ℕ, {ξ : PointMeasure ℂ | ξ.count E = n} = univ := by
    refine eq_univ_of_forall fun ξ ↦ mem_iUnion.2 ⟨(ξ.count E).toNat, ?_⟩
    exact (ENat.natCast_toNat (ξ.count_lt_top (isBounded_iff_isCompact_closure.1 hEb)).ne).symm
  rw [Measure.sum_apply _ hs, ← setLIntegral_univ, ← hU, lintegral_iUnion hm hdis]
  refine tsum_congr fun n ↦ ?_
  rw [momentPart, FunLike.coe_sum, Finset.sum_apply]
  have h1 (a : Fin k ↪ Fin n) : ((P.restrict {ξ | ξ.count E = n}).map fun ξ i ↦ x ξ (a i))
      (univ.pi fun i ↦ B (c i)) = ∫⁻ ξ in {ξ | ξ.count E = n},
        (univ.pi fun i ↦ B (c i)).indicator 1 (fun i ↦ x ξ (a i)) ∂P := by
    rw [← lintegral_indicator_one hs, lintegral_map (measurable_one.indicator hs)
      (h.measurable_tuple a)]
  simp_rw [h1]
  rw [← lintegral_finsetSum (f := fun (a : Fin k ↪ Fin n) (ξ : PointMeasure ℂ) ↦
    (univ.pi fun i ↦ B (c i)).indicator (1 : (Fin k → ℂ) → ℝ≥0∞) fun i ↦ x ξ (a i)) _ fun a _ ↦
      (measurable_one.indicator hs).comp (h.measurable_tuple a)]
  refine setLIntegral_congr_fun (hm n) fun ξ hξ ↦ ?_
  have h2 := PointMeasure.factorialCountMoment_ofTuple hB hd c fun i : Fin n ↦ x ξ i
  rw [h.ofTuple_eq ξ n hξ] at h2
  have h3 : (ξ.restrict E).factorialCountMoment B c =
      ξ.factorialCountMoment (fun j ↦ B j ∩ E) c := by
    simp only [PointMeasure.factorialCountMoment_def, PointMeasure.count_restrict' ξ hE]
  rw [← h3, h2]
  rfl

/-- The products of `k` windows from a finite family of disjoint Borel sets. -/
def windowProducts (k : ℕ) : Set (Set (Fin k → ℂ)) :=
  {S | ∃ (m : ℕ) (B : Fin m → Set ℂ) (c : Fin k → Fin m), (∀ j, MeasurableSet (B j)) ∧
    Pairwise (Disjoint on B) ∧ S = univ.pi fun i ↦ B (c i)}

theorem isPiSystem_windowProducts (k : ℕ) : IsPiSystem (windowProducts k) := by
  rintro _ ⟨m, B, c, hB, hd, rfl⟩ _ ⟨m', B', c', hB', hd', rfl⟩ _
  refine ⟨m * m', fun p ↦ B (finProdFinEquiv.symm p).1 ∩ B' (finProdFinEquiv.symm p).2,
    fun i ↦ finProdFinEquiv (c i, c' i), fun p ↦ (hB _).inter (hB' _), fun p q hpq ↦ ?_, ?_⟩
  · by_cases h1 : (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1
    · have h2 : (finProdFinEquiv.symm p).2 ≠ (finProdFinEquiv.symm q).2 := fun h2 ↦
        hpq (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
      exact (hd' h2).mono inter_subset_right inter_subset_right
    · exact (hd h1).mono inter_subset_left inter_subset_left
  · ext z
    simp only [mem_inter_iff, Set.mem_pi, mem_univ, true_implies, Equiv.symm_apply_apply]
    exact forall_and.symm

theorem generateFrom_windowProducts (k : ℕ) :
    (MeasurableSpace.pi : MeasurableSpace (Fin k → ℂ)) =
      MeasurableSpace.generateFrom (windowProducts k) := by
  refine le_antisymm (iSup_le fun i ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
  · rintro _ ⟨A, hA, rfl⟩
    let B : Fin 2 → Set ℂ := ![A, Aᶜ]
    have h1 : (fun z : Fin k → ℂ ↦ z i) ⁻¹' A =
        ⋃ c : {c : Fin k → Fin 2 // c i = 0}, univ.pi fun j ↦ B (c.1 j) := by
      classical
      ext z
      simp only [mem_preimage, mem_iUnion, Set.mem_pi, mem_univ, true_implies]
      refine ⟨fun hz ↦ ⟨⟨fun j ↦ if z j ∈ A then 0 else 1, by simp [hz]⟩, fun j ↦ ?_⟩,
        fun ⟨c, hc⟩ ↦ ?_⟩
      · by_cases hj : z j ∈ A <;> simp [B, hj]
      · have h2 := hc i
        rw [c.2] at h2
        exact h2
    change MeasurableSet[MeasurableSpace.generateFrom (windowProducts k)]
      ((fun z : Fin k → ℂ ↦ z i) ⁻¹' A)
    rw [h1]
    refine MeasurableSet.iUnion fun c ↦ MeasurableSpace.measurableSet_generateFrom
      ⟨2, B, c.1, fun j ↦ ?_, fun p q hpq ↦ ?_, rfl⟩
    · fin_cases j
      · exact hA
      · exact MeasurableSet.compl hA
    · fin_cases p <;> fin_cases q
      · exact absurd rfl hpq
      · exact disjoint_compl_right
      · exact disjoint_compl_left
      · exact absurd rfl hpq
  · rintro _ ⟨m, B, c, hB, -, rfl⟩
    exact MeasurableSet.univ_pi fun i ↦ hB (c i)

/-- The factorial moment measure of order `k ≥ 1` in the window has the density `r k`, on all Borel
sets of `ℂ^k`. -/
theorem sum_momentPart_eq (h : Enumerates x E) (hE : MeasurableSet E)
    (hEb : Bornology.IsBounded E) (hr : HasMomentDensities P r)
    (hrE : IntegrableOn (r k) (univ.pi fun _ ↦ E) (Measure.pi fun _ ↦ area)) (hk : 1 ≤ k) :
    Measure.sum (momentPart P x E k) =
      ((Measure.pi fun _ : Fin k ↦ area).restrict (univ.pi fun _ ↦ E)).withDensity
        fun z ↦ ENNReal.ofReal (r k z) := by
  have hfin : IsFiniteMeasure (((Measure.pi fun _ : Fin k ↦ area).restrict
      (univ.pi fun _ ↦ E)).withDensity fun z ↦ ENNReal.ofReal (r k z)) :=
    isFiniteMeasure_withDensity_ofReal hrE.2
  have h1 (m : ℕ) (B : Fin m → Set ℂ) (c : Fin k → Fin m) (hB : ∀ j, MeasurableSet (B j))
      (hd : Pairwise (Disjoint on B)) :
      ((Measure.pi fun _ : Fin k ↦ area).restrict (univ.pi fun _ ↦ E)).withDensity
        (fun z ↦ ENNReal.ofReal (r k z)) (univ.pi fun i ↦ B (c i)) =
      Measure.sum (momentPart P x E k) (univ.pi fun i ↦ B (c i)) := by
    have hs : MeasurableSet (univ.pi fun i ↦ B (c i)) := MeasurableSet.univ_pi fun i ↦ hB (c i)
    rw [h.sum_momentPart_pi hE hEb hB hd c, hr k m _ c hk (fun j ↦ (hB j).inter hE)
      (fun j ↦ hEb.subset inter_subset_right)
      (fun i j hij ↦ (hd hij).mono inter_subset_left inter_subset_left),
      withDensity_apply _ hs, Measure.restrict_restrict hs, ← pi_inter_distrib]
  refine (ext_of_generate_finite _ (generateFrom_windowProducts k) (isPiSystem_windowProducts k)
    ?_ ?_).symm
  · rintro _ ⟨m, B, c, hB, hd, rfl⟩
    exact h1 m B c hB hd
  · have h2 := h1 1 (fun _ ↦ univ) (fun _ ↦ 0) (fun _ ↦ .univ)
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij
    rwa [pi_univ] at h2

/-- Source 735-739: the law of the `k` points in `E`, ordered uniformly at random and weighted by
the probability of exactly `k` points, is dominated by `1/k!` times the `k`-th factorial moment
measure. -/
theorem orderedLaw_le (h : Enumerates x E) (hE : MeasurableSet E)
    (hEb : Bornology.IsBounded E) (hr : HasMomentDensities P r)
    (hrE : IntegrableOn (r k) (univ.pi fun _ ↦ E) (Measure.pi fun _ ↦ area)) (hk : 1 ≤ k) :
    orderedLaw P x E k ≤ (k.factorial : ℝ≥0∞)⁻¹ •
      ((Measure.pi fun _ : Fin k ↦ area).restrict (univ.pi fun _ ↦ E)).withDensity
        fun z ↦ ENNReal.ofReal (r k z) := by
  rw [orderedLaw_eq, ← h.sum_momentPart_eq hE hEb hr hrE hk]
  gcongr
  exact Measure.le_sum _ k

/-- Source 739: the ordered law has a density, integrable on `ℂ^k`; also for `k = 0`, where it is
the point mass of the empty configuration. -/
theorem exists_density_orderedLaw [IsFiniteMeasure P] (h : Enumerates x E) (hE : MeasurableSet E)
    (hEb : Bornology.IsBounded E) (hr : HasMomentDensities P r)
    (hrE : 1 ≤ k → IntegrableOn (r k) (univ.pi fun _ ↦ E) (Measure.pi fun _ ↦ area)) :
    ∃ f : (Fin k → ℂ) → ℝ, Integrable f (Measure.pi fun _ ↦ area) ∧ (∀ z, 0 ≤ f z) ∧
      orderedLaw P x E k =
        (Measure.pi fun _ ↦ area).withDensity fun z ↦ ENNReal.ofReal (f z) := by
  have hfin : IsFiniteMeasure (orderedLaw P x E k) := by
    refine ⟨?_⟩
    have h1 := h.orderedLaw_apply P k (A := univ) .univ
    simp only [mem_univ, ofPred_true, and_true] at h1
    rw [h1]
    exact measure_lt_top _ _
  have hac : orderedLaw P x E k ≪ Measure.pi fun _ ↦ area := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [Measure.pi_of_empty]
      refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
      rw [Measure.dirac_apply' _ hs, indicator_eq_zero_iff_notMem] at h0
      have h1 : s = ∅ := eq_empty_of_forall_notMem fun z hz ↦ h0 (by
        convert hz)
      rw [h1, measure_empty]
    · refine (Measure.absolutelyContinuous_of_le (h.orderedLaw_le hE hEb hr (hrE hk) hk)).trans ?_
      exact ((withDensity_absolutelyContinuous _ _).trans
        Measure.restrict_le_self.absolutelyContinuous).smul_left _
  refine ⟨fun z ↦ ((orderedLaw P x E k).rnDeriv (Measure.pi fun _ ↦ area) z).toReal,
    Measure.integrable_toReal_rnDeriv, fun z ↦ ENNReal.toReal_nonneg, ?_⟩
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hac]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_ne_top (orderedLaw P x E k) (Measure.pi fun _ ↦ area)] with z hz
  rw [ENNReal.ofReal_toReal hz]

end Enumerates

end AKMW.Processes

end
