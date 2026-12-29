module

public import TauCeti.MeasureTheory.Measure.PointMeasure.Tuple
public import TauCeti.MeasureTheory.Measure.PointMeasure.Restrict
public import TauCeti.MeasureTheory.Measure.IntegerValued.Enumeration.Basic
public import TauCeti.MeasureTheory.Measure.ProjectiveLimit.Nat
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Gluing laws of point configurations

Laws `Q m` of point measures on an increasing sequence of windows `E m`, each the restriction of
the next one, come from one law on the point measures of `ℂ`. The configuration in every shell is
encoded by a finite tuple, and the laws of the codes are glued by the Kolmogorov extension theorem.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

@[expose] public noncomputable section

namespace AKMW.Processes

open TauCeti

/-- The configuration of the first `k` points of a sequence. -/
def decode (p : ℕ × (ℕ → ℂ)) : PointMeasure ℂ := PointMeasure.ofTuple fun i : Fin p.1 ↦ p.2 i

theorem measurable_decode : Measurable decode := by
  refine measurable_from_prod_countable_right fun k ↦ ?_
  exact PointMeasure.measurable_ofTuple.comp
    (Measurable.of_eval fun i : Fin k ↦ measurable_pi_apply (i : ℕ))

/-- The configuration in a bounded window can be encoded measurably by a finite tuple. -/
theorem exists_encode {A : Set ℂ} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    ∃ e : PointMeasure ℂ → ℕ × (ℕ → ℂ), Measurable e ∧ ∀ ξ, decode (e ξ) = ξ.restrict A := by
  have hfin (ξ : PointMeasure ℂ) : (ξ : Measure ℂ) A < ∞ := hAb.measure_lt_top
  have hm : Measurable fun ξ : PointMeasure ℂ ↦ (ξ.restrict A : Measure ℂ) :=
    PointMeasure.measurable_toMeasure.comp (PointMeasure.measurable_restrict hA)
  obtain ⟨e, he, hnone, hsum⟩ := hm.exists_finite_occurrence_enumeration
    (fun ξ ↦ ⟨by simpa using hfin ξ⟩) fun ξ ↦ (ξ.restrict A).isIntegerValued
  have hmass (ξ : PointMeasure ℂ) :
      (ξ.restrict A : Measure ℂ) univ = ((ξ.count A).toNat : ℝ≥0∞) := by
    rw [ξ.natCast_toNat_count hAb.isCompact_closure, ξ.coe_count]
    simp
  refine ⟨fun ξ ↦ ((ξ.count A).toNat, fun n ↦ (e ξ n).getD 0), ?_, fun ξ ↦ ?_⟩
  · refine Measurable.prodMk (PointMeasure.measurable_comp_toNat_count hA fun n ↦ n) ?_
    refine Measurable.of_eval fun n ↦ ?_
    have h1 : Measurable fun o : Option ℂ ↦ o.getD 0 := Option.measurable_iff.2 measurable_id
    exact h1.comp ((measurable_pi_apply n).comp he)
  · refine PointMeasure.ext ?_
    rw [hsum ξ, decode, PointMeasure.toMeasure_ofTuple, configurationMeasure_def]
    set k := (ξ.count A).toNat with hk
    have hn (n : ℕ) : e ξ n = none ↔ k ≤ n := by
      rw [hnone, hmass, Nat.cast_le]
    ext s hs
    rw [Measure.sum_apply _ hs, tsum_eq_sum (s := Finset.range k) fun n hn' ↦ ?_,
      FunLike.coe_sum, Finset.sum_apply, ← Fin.sum_univ_eq_sum_range
        (fun n ↦ ((e ξ n).elim 0 Measure.dirac : Measure ℂ) s)]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 fun h ↦ absurd ((hn i).1 h) (not_le.2 i.2)
      simp [hz]
    · rw [(hn n).2 (by simpa using hn')]
      simp

/-- The shells of an increasing sequence of windows. -/
def shell (E : ℕ → Set ℂ) : ℕ → Set ℂ
  | 0 => E 0
  | n + 1 => E (n + 1) \ E n

section Shell

variable {E : ℕ → Set ℂ}

theorem shell_subset (E : ℕ → Set ℂ) (i : ℕ) : shell E i ⊆ E i := by
  cases i with
  | zero => exact subset_rfl
  | succ n => exact sdiff_subset

theorem measurableSet_shell (hE : ∀ n, MeasurableSet (E n)) (i : ℕ) :
    MeasurableSet (shell E i) := by
  cases i with
  | zero => exact hE 0
  | succ n => exact (hE _).diff (hE _)

theorem inter_shell_eq_empty (hEm : Monotone E) {n i : ℕ} (h : n < i) {B : Set ℂ}
    (hB : B ⊆ E n) : B ∩ shell E i = ∅ := by
  cases i with
  | zero => omega
  | succ i =>
    refine eq_empty_iff_forall_notMem.2 fun z hz ↦ hz.2.2 (hEm (Nat.lt_succ_iff.1 h) (hB hz.1))

/-- The configuration in a window is the superposition of the configurations in the shells. -/
theorem restrict_eq_sum_shell (hE : ∀ n, MeasurableSet (E n)) (hEm : Monotone E)
    (ξ : PointMeasure ℂ) (n : ℕ) :
    ξ.restrict (E n) = ∑ i ∈ Finset.range (n + 1), ξ.restrict (shell E i) := by
  induction n with
  | zero => simp [shell]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hd : Disjoint (E n) (shell E (n + 1)) := disjoint_sdiff_right
    refine PointMeasure.ext ?_
    rw [PointMeasure.toMeasure_add, PointMeasure.toMeasure_restrict,
      PointMeasure.toMeasure_restrict, PointMeasure.toMeasure_restrict,
      ← Measure.restrict_union hd (measurableSet_shell hE (n + 1))]
    congr 1
    exact (union_sdiff_cancel (hEm n.le_succ)).symm

/-- Superposition of configurations in the shells. -/
theorem exists_superpose (hE : ∀ n, MeasurableSet (E n)) (hEm : Monotone E)
    (hcov : ∀ K : Set ℂ, IsCompact K → ∃ n, K ⊆ E n) :
    ∃ g : (ℕ → ℕ × (ℕ → ℂ)) → PointMeasure ℂ, Measurable g ∧ ∀ n x,
      (g x).restrict (E n) =
        ∑ i ∈ Finset.range (n + 1), (decode (x i)).restrict (shell E i) := by
  have hshell := measurableSet_shell hE
  -- beyond the `n`-th shell nothing is seen by a subset of `E n`
  have hzero (x : ℕ → ℕ × (ℕ → ℂ)) {n : ℕ} {B : Set ℂ} (hBm : MeasurableSet B) (hB : B ⊆ E n)
      (i : ℕ) (hi : i ∉ Finset.range (n + 1)) :
      ((decode (x i)).restrict (shell E i) : Measure ℂ) B = 0 := by
    rw [PointMeasure.toMeasure_restrict, Measure.restrict_apply hBm,
      inter_shell_eq_empty hEm (by simpa using hi) hB, measure_empty]
  let μ (x : ℕ → ℕ × (ℕ → ℂ)) : Measure ℂ :=
    Measure.sum fun i ↦ ((decode (x i)).restrict (shell E i) : Measure ℂ)
  have hfin (x : ℕ → ℕ × (ℕ → ℂ)) : IsFiniteMeasureOnCompacts (μ x) := by
    refine ⟨fun K hK ↦ ?_⟩
    obtain ⟨n, hn⟩ := hcov K hK
    rw [Measure.sum_apply _ hK.measurableSet, tsum_eq_sum (hzero x hK.measurableSet hn)]
    exact ENNReal.sum_lt_top.2 fun i _ ↦ hK.measure_lt_top
  have hint (x : ℕ → ℕ × (ℕ → ℂ)) : (μ x).IsIntegerValued :=
    Measure.IsIntegerValued.sum fun i ↦ PointMeasure.isIntegerValued _
  refine ⟨fun x ↦ PointMeasure.mk (μ x) (hint x), ?_, fun n x ↦ ?_⟩
  · refine PointMeasure.measurable_iff.2 (Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_)
    simp only [PointMeasure.toMeasure_mk, μ, Measure.sum_apply _ hB]
    refine Measurable.tsum fun i ↦ ?_
    exact (Measure.measurable_coe hB).comp (PointMeasure.measurable_toMeasure.comp
      ((PointMeasure.measurable_restrict (hshell i)).comp
        (measurable_decode.comp (measurable_pi_apply i))))
  · refine PointMeasure.ext (Measure.ext fun B hB ↦ ?_)
    rw [PointMeasure.toMeasure_restrict, Measure.restrict_apply hB, PointMeasure.toMeasure_mk,
      Measure.sum_apply _ (hB.inter (hE n)),
      tsum_eq_sum (hzero x (hB.inter (hE n)) inter_subset_right),
      PointMeasure.toMeasure_finsetSum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
    rw [PointMeasure.toMeasure_restrict, Measure.restrict_apply (hB.inter (hE n)),
      Measure.restrict_apply hB, inter_assoc,
      inter_eq_right.2 ((shell_subset E i).trans (hEm hi'))]

/-- Consistent laws of the configurations in an increasing sequence of windows come from one law
on the point measures of `ℂ`. -/
theorem exists_glued_law (hE : ∀ n, MeasurableSet (E n)) (hEb : ∀ n, Bornology.IsBounded (E n))
    (hEm : Monotone E) (hcov : ∀ K : Set ℂ, IsCompact K → ∃ n, K ⊆ E n)
    {Q : ℕ → Measure (PointMeasure ℂ)} (hQ : ∀ n, IsProbabilityMeasure (Q n))
    (hself : ∀ n, (Q n).map (fun ξ ↦ ξ.restrict (E n)) = Q n)
    (hcons : ∀ n, (Q (n + 1)).map (fun ξ ↦ ξ.restrict (E n)) = Q n) :
    ∃ P : Measure (PointMeasure ℂ), IsProbabilityMeasure P ∧
      ∀ n, P.map (fun ξ ↦ ξ.restrict (E n)) = Q n := by
  have hshell := measurableSet_shell hE
  choose e he hdec using fun i ↦
    exists_encode (hshell i) ((hEb i).subset (shell_subset E i))
  -- the code of the shell `i` depends only on the configuration in the shell
  let c (i : ℕ) (ξ : PointMeasure ℂ) : ℕ × (ℕ → ℂ) := e i (ξ.restrict (shell E i))
  have hc (i : ℕ) : Measurable (c i) :=
    (he i).comp (PointMeasure.measurable_restrict (hshell i))
  have hcdec (i : ℕ) (ξ : PointMeasure ℂ) :
      (decode (c i ξ)).restrict (shell E i) = ξ.restrict (shell E i) := by
    simp only [c, hdec, PointMeasure.restrict_restrict _ (hshell i), inter_self]
  have hcr {i n : ℕ} (hi : i ≤ n) (ξ : PointMeasure ℂ) : c i (ξ.restrict (E n)) = c i ξ := by
    simp only [c, PointMeasure.restrict_restrict _ (hshell i),
      inter_eq_left.2 ((shell_subset E i).trans (hEm hi))]
  let pre (n : ℕ) (ξ : PointMeasure ℂ) : ∀ _ : Finset.Iic n, ℕ × (ℕ → ℂ) := fun i ↦ c i ξ
  have hpre (n : ℕ) : Measurable (pre n) := Measurable.of_eval fun i ↦ hc i
  have hprob (n : ℕ) : IsProbabilityMeasure ((Q n).map (pre n)) := by
    have := hQ n
    infer_instance
  obtain ⟨μ, hμ, hμn⟩ := TauCeti.Measure.exists_map_frestrictLe_eq
    (X := fun _ ↦ ℕ × (ℕ → ℂ)) (fun n ↦ (Q n).map (pre n)) fun n ↦ by
      have h1 : (Q n).map (pre n) = (Q (n + 1)).map (pre n ∘ fun ξ ↦ ξ.restrict (E n)) := by
        rw [← Measure.map_map (hpre n) (PointMeasure.measurable_restrict (hE n)), hcons n]
      have h2 : Measurable (Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ ℕ × (ℕ → ℂ)) n.le_succ) :=
        Preorder.measurable_frestrictLe₂ n.le_succ
      rw [h1]
      refine (Measure.map_map h2 (hpre (n + 1))).trans ?_
      congr 1
      funext ξ i
      exact (hcr (Finset.mem_Iic.1 i.2) ξ).symm
  obtain ⟨g, hg, hgE⟩ := exists_superpose hE hEm hcov
  refine ⟨μ.map g, inferInstance, fun n ↦ ?_⟩
  -- the configuration in `E n` is a function of the first codes
  let G (y : ∀ _ : Finset.Iic n, ℕ × (ℕ → ℂ)) : PointMeasure ℂ :=
    ∑ i : Finset.Iic n, (decode (y i)).restrict (shell E i)
  have hG : Measurable G := by
    refine PointMeasure.measurable_iff.2 (Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_)
    simp only [G, PointMeasure.toMeasure_finsetSum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.measurable_fun_sum _ fun i _ ↦ ?_
    exact (Measure.measurable_coe hB).comp (PointMeasure.measurable_toMeasure.comp
      ((PointMeasure.measurable_restrict (hshell i)).comp
        (measurable_decode.comp (measurable_pi_apply i))))
  have hsum (f : ℕ → PointMeasure ℂ) :
      ∑ i : Finset.Iic n, f i = ∑ i ∈ Finset.range (n + 1), f i := by
    rw [Finset.sum_coe_sort (Finset.Iic n) f, Nat.range_succ_eq_Iic]
  have h2 : (fun ξ : PointMeasure ℂ ↦ ξ.restrict (E n)) ∘ g = G ∘ Preorder.frestrictLe n := by
    funext x
    rw [Function.comp_apply, hgE n x]
    exact (hsum fun i ↦ (decode (x i)).restrict (shell E i)).symm
  have h3 : G ∘ pre n = fun ξ ↦ ξ.restrict (E n) := by
    funext ξ
    rw [restrict_eq_sum_shell hE hEm ξ n, ← hsum fun i ↦ ξ.restrict (shell E i)]
    exact Finset.sum_congr rfl fun i _ ↦ hcdec i ξ
  rw [Measure.map_map (PointMeasure.measurable_restrict (hE n)) hg, h2,
    ← Measure.map_map hG (Preorder.measurable_frestrictLe n), hμn n,
    Measure.map_map hG (hpre n), h3, hself n]

end Shell

end AKMW.Processes

end
