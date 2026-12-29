module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import AKMW.Lib.Processes.VagueBorel
public import AKMW.Lib.Processes.MomentLimit
public import AKMW.Defs.ConvergesInLaw
public import AKMW.Defs.ConvergesLocallyInTV

/-!
# Convergence in law from convergence in total variation on windows

If the restrictions of point processes to bounded Borel sets converge in total variation, then the
processes converge in law for the vague topology, and the Laplace functionals converge (paper
1684-1688).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

public section

namespace AKMW.Processes

open TauCeti

variable {P : ℕ → Measure (PointMeasure ℂ)} {P' : Measure (PointMeasure ℂ)}

/-- Bounded continuous functions for the vague topology are measurable. -/
theorem aestronglyMeasurable_of_continuous {F : PointMeasure ℂ → ℝ} (hF : Continuous F)
    (μ : Measure (PointMeasure ℂ)) : AEStronglyMeasurable F μ := by
  have := borelSpace_pointMeasure
  exact hF.measurable.aestronglyMeasurable

/-- Probabilities of events that depend on the points in a bounded set converge. -/
theorem tendsto_measure_of_local (hP : ∀ᶠ n in atTop, IsProbabilityMeasure (P n))
    [IsProbabilityMeasure P'] (h : ConvergesLocallyInTV P P') {B : Set ℂ} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) {A : Set (PointMeasure ℂ)} (hA : MeasurableSet A)
    (hAB : ∀ ξ : PointMeasure ℂ, ξ.restrict B ∈ A ↔ ξ ∈ A) :
    Tendsto (fun n ↦ P n A) atTop (𝓝 (P' A)) := by
  have hr := PointMeasure.measurable_restrict hB
  have hval (ν : Measure (PointMeasure ℂ)) [IsProbabilityMeasure ν] :
      ν A = ENNReal.ofReal (∫ ξ, A.indicator (fun _ ↦ (1 : ℝ)) ξ
        ∂(ν.map fun ξ ↦ ξ.restrict B)) := by
    have : IsProbabilityMeasure (ν.map fun ξ ↦ ξ.restrict B) :=
      inferInstance
    rw [integral_indicator_const _ hA, smul_eq_mul, mul_one, ofReal_measureReal,
      Measure.map_apply hr hA]
    congr 1
    ext ξ
    exact (hAB ξ).symm
  have h1 : ∀ᶠ n in atTop, IsProbabilityMeasure ((P n).map fun ξ ↦ ξ.restrict B) :=
    hP.mono fun n hn ↦ inferInstance
  have : IsProbabilityMeasure (P'.map fun ξ ↦ ξ.restrict B) :=
    inferInstance
  have h2 := tendsto_integral_of_etvDist h1 (h B hB hBb)
    (f := A.indicator fun _ ↦ (1 : ℝ)) (measurable_const.indicator hA) (C := 1) fun ξ ↦ by
      by_cases hξ : ξ ∈ A <;> simp [hξ]
  rw [hval P']
  refine (ENNReal.tendsto_ofReal h2).congr' ?_
  filter_upwards [hP] with n hn
  exact (hval (P n)).symm

/-- The test integral `p` only sees the points in the disc of radius `p.1 + 1`. -/
theorem testIntegrals_restrict (ξ : PointMeasure ℂ) {p : ℕ × Option ℕ} {r : ℝ}
    (hr : (p.1 : ℝ) + 1 ≤ r) :
    testIntegrals (ξ.restrict (Metric.closedBall 0 r)) p = testIntegrals ξ p := by
  unfold testIntegrals
  rw [PointMeasure.toMeasure_restrict]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ test_eq_zero ?_
  rw [mem_closedBall_zero_iff, not_le] at hz
  exact hr.trans hz.le

/-- An open set of the vague topology is a countable union of sets, each of which constrains
finitely many test integrals. -/
theorem exists_open_cover {G : Set (PointMeasure ℂ)} (hG : IsOpen G) (hne : G.Nonempty) :
    ∃ (I : ℕ → Finset (ℕ × Option ℕ)) (u : ℕ → ℕ × Option ℕ → Set ℝ),
      (∀ n p, IsOpen (u n p)) ∧ G = ⋃ n, {ξ | ∀ p ∈ I n, testIntegrals ξ p ∈ u n p} := by
  obtain ⟨O, hO, rfl⟩ := isInducing_testIntegrals.isOpen_iff.1 hG
  let T := {q : Finset (ℕ × Option ℕ) × (ℕ × Option ℕ → Set ℝ) //
    (∀ p, IsOpen (q.2 p)) ∧ (q.1 : Set (ℕ × Option ℕ)).pi q.2 ⊆ O}
  let c : T → Set (ℕ × Option ℕ → ℝ) := fun q ↦ (q.1.1 : Set (ℕ × Option ℕ)).pi q.1.2
  have hc (q : T) : IsOpen (c q) := isOpen_set_pi q.1.1.finite_toSet fun p _ ↦ q.2.1 p
  have hcO : ⋃ q, c q = O := by
    refine subset_antisymm (iUnion_subset fun q ↦ q.2.2) fun y hy ↦ ?_
    classical
    obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.1 hO y hy
    refine mem_iUnion.2 ⟨⟨(I, fun p ↦ if p ∈ I then u p else univ), fun p ↦ ?_, ?_⟩, ?_⟩
    · by_cases hp : p ∈ I
      · simpa [hp] using (hu p hp).1
      · simp [hp]
    · intro f hf
      refine hI fun p hp ↦ ?_
      have h1 := hf p hp
      have hp' : p ∈ I := hp
      simpa [hp'] using h1
    · intro p hp
      have hp' : p ∈ I := hp
      simpa [hp'] using (hu p hp').2
  obtain ⟨S, hS, hSc⟩ := TopologicalSpace.isOpen_iUnion_countable c hc
  have hSne : S.Nonempty := by
    obtain ⟨ξ, hξ⟩ := hne
    rw [mem_preimage, ← hcO, ← hSc] at hξ
    obtain ⟨q, hq, -⟩ := mem_iUnion₂.1 hξ
    exact ⟨q, hq⟩
  obtain ⟨f, hf⟩ := hS.exists_eq_range hSne
  refine ⟨fun n ↦ (f n).1.1, fun n ↦ (f n).1.2, fun n ↦ (f n).2.1, ?_⟩
  have h2 : O = ⋃ n, c (f n) := by rw [← hcO, ← hSc, hf, biUnion_range]
  refine (congrArg (testIntegrals ⁻¹' ·) h2).trans ?_
  exact preimage_iUnion

/-- Convergence in total variation on bounded windows implies convergence in law for the vague
topology (1684-1688). -/
theorem convergesInLaw_of_locallyInTV (hP : ∀ᶠ n in atTop, IsProbabilityMeasure (P n))
    [hP' : IsProbabilityMeasure P'] (h : ConvergesLocallyInTV P P') : ConvergesInLaw P P' := by
  have hB := borelSpace_pointMeasure
  -- the probability of an open set is lower semicontinuous
  have hopen (G : Set (PointMeasure ℂ)) (hG : IsOpen G) :
      P' G ≤ liminf (fun n ↦ P n G) atTop := by
    rcases G.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨I, u, hu, hGu⟩ := exists_open_cover hG hne
    set c : ℕ → Set (PointMeasure ℂ) := fun n ↦ {ξ | ∀ p ∈ I n, testIntegrals ξ p ∈ u n p}
      with hc
    have hcm (n : ℕ) : MeasurableSet (c n) := by
      have h1 : c n = ⋂ p ∈ I n, (fun ξ ↦ testIntegrals ξ p) ⁻¹' u n p := by
        ext ξ; simp [hc]
      rw [h1]
      exact Finset.measurableSet_biInter _ fun p _ ↦
        ((measurable_pi_apply p).comp measurable_testIntegrals) (hu n p).measurableSet
    rw [hGu]
    refine le_of_tendsto' (tendsto_measure_iUnion_accumulate (s := c)) fun k ↦ ?_
    -- finitely many tests see only a disc
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ n ≤ k, ∀ p ∈ I n, p.1 + 1 ≤ m := by
      refine ⟨(Finset.range (k + 1)).sup fun n ↦ (I n).sup fun p ↦ p.1 + 1, fun n hn p hp ↦ ?_⟩
      exact (Finset.le_sup (f := fun p : ℕ × Option ℕ ↦ p.1 + 1) hp).trans
        (Finset.le_sup (f := fun n ↦ (I n).sup fun p ↦ p.1 + 1)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))
    have hacc : MeasurableSet (accumulate c k) := MeasurableSet.biUnion (to_countable _) fun n _ ↦ hcm n
    have h2 := tendsto_measure_of_local hP h Metric.isClosed_closedBall.measurableSet
      (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := m)) hacc fun ξ ↦ by
        simp only [mem_accumulate]
        refine exists_congr fun n ↦ and_congr_right fun hn ↦ ?_
        refine forall₂_congr fun p hp ↦ ?_
        rw [testIntegrals_restrict ξ (by exact_mod_cast hm n hn p hp)]
    rw [← h2.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun n ↦ measure_mono ?_)
    exact iUnion₂_subset fun i _ ↦ subset_iUnion c i
  -- the portmanteau theorem
  have hex (n : ℕ) : ∃ ν : ProbabilityMeasure (PointMeasure ℂ),
      IsProbabilityMeasure (P n) → (ν : Measure (PointMeasure ℂ)) = P n := by
    by_cases hn : IsProbabilityMeasure (P n)
    · exact ⟨⟨P n, hn⟩, fun _ ↦ rfl⟩
    · exact ⟨⟨P', hP'⟩, fun h ↦ absurd h hn⟩
  choose μ hμ using hex
  have hμP : ∀ᶠ n in atTop, (μ n : Measure (PointMeasure ℂ)) = P n := hP.mono fun n hn ↦ hμ n hn
  have h3 : Tendsto μ atTop (𝓝 ⟨P', hP'⟩) := by
    refine tendsto_of_forall_isOpen_le_liminf_nat' fun G hG ↦ (hopen G hG).trans_eq ?_
    exact liminf_congr (hμP.mono fun n hn ↦ by rw [hn])
  intro F
  refine ⟨fun n ↦ aestronglyMeasurable_of_continuous F.continuous _,
    aestronglyMeasurable_of_continuous F.continuous _, ?_⟩
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h3 F).congr' ?_
  filter_upwards [hμP] with n hn
  rw [hn]

/-- Convergence in law gives convergence of the Laplace functionals of nonnegative continuous
functions with compact support. -/
theorem tendsto_laplace_of_convergesInLaw (h : ConvergesInLaw P P') {f : ℂ → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ z, 0 ≤ f z) :
    Tendsto (fun n ↦ ∫ ξ, Real.exp (-∫ z, f z ∂(ξ : Measure ℂ)) ∂P n) atTop
      (𝓝 (∫ ξ, Real.exp (-∫ z, f z ∂(ξ : Measure ℂ)) ∂P')) := by
  have h1 : Continuous fun ξ : PointMeasure ℂ ↦ Real.exp (-∫ z, f z ∂(ξ : Measure ℂ)) :=
    Real.continuous_exp.comp (PointMeasure.continuous_integral ⟨⟨f, hf⟩, hfc⟩).neg
  refine (h (BoundedContinuousFunction.ofNormedAddCommGroup _ h1 1 fun ξ ↦ ?_)).2.2
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
  exact integral_nonneg hf0

end AKMW.Processes

end
