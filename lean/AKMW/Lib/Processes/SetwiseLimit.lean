module

public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Uniform setwise limits of probability measures

If the values of probability measures converge uniformly over all measurable sets, the limit is a
probability measure and the convergence is in total variation. Moments with bounded second moments
pass to the limit.
-/

open MeasureTheory Filter Topology Set Function
open scoped ENNReal

public section

namespace AKMW.Processes

variable {X : Type*} [MeasurableSpace X]

/-- A uniform setwise limit of probability measures is a probability measure. -/
theorem exists_measure_of_uniform_limit {μ : ℕ → Measure X} (hμ : ∀ᶠ j in atTop, IsProbabilityMeasure (μ j))
    {L : Set X → ℝ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ᶠ j in atTop, ∀ A, MeasurableSet A → |(μ j).real A - L A| ≤ δ j) :
    ∃ Q : Measure X, IsProbabilityMeasure Q ∧ ∀ A, MeasurableSet A → Q.real A = L A := by
  have hlim (A : Set X) (hA : MeasurableSet A) : Tendsto (fun j ↦ (μ j).real A) atTop (𝓝 (L A)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hδ
    filter_upwards [h] with j hj
    exact hj A hA
  have h0 (A : Set X) (hA : MeasurableSet A) : 0 ≤ L A :=
    ge_of_tendsto' (hlim A hA) fun j ↦ measureReal_nonneg
  have hadd (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B) :
      L (A ∪ B) = L A + L B := by
    refine tendsto_nhds_unique (hlim _ (hA.union hB)) (((hlim A hA).add (hlim B hB)).congr' ?_)
    filter_upwards [hμ] with j hj
    exact (measureReal_union hd hB).symm
  have hempty : L ∅ = 0 := by
    have := hadd ∅ ∅ .empty .empty (disjoint_empty _)
    rw [union_empty] at this
    linarith
  -- countable additivity
  have hsum (f : ℕ → Set X) (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Disjoint on f)) :
      HasSum (fun i ↦ L (f i)) (L (⋃ i, f i)) := by
    have hfin (n : ℕ) : L (⋃ i, f i) = ∑ i ∈ Finset.range n, L (f i) + L (⋃ i, f (i + n)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [ih, Finset.sum_range_succ, add_assoc]
        congr 1
        have h1 : ⋃ i, f (i + n) = f n ∪ ⋃ i, f (i + (n + 1)) := by
          ext x
          simp only [mem_iUnion, mem_union]
          constructor
          · rintro ⟨i, hi⟩
            cases i with
            | zero => left; simpa using hi
            | succ i => right; exact ⟨i, by rwa [show i + (n + 1) = i + 1 + n by omega]⟩
          · rintro (hx | ⟨i, hi⟩)
            · exact ⟨0, by simpa using hx⟩
            · exact ⟨i + 1, by rwa [show i + 1 + n = i + (n + 1) by omega]⟩
        rw [h1, hadd _ _ (hf n) (.iUnion fun i ↦ hf _)]
        exact disjoint_iUnion_right.2 fun i ↦ hd (by omega)
    have htail : Tendsto (fun n ↦ L (⋃ i, f (i + n))) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨j, hj1, hj2, hj3⟩ := (hμ.and (h.and (hδ.eventually_lt_const (half_pos hε)))).exists
      have hm : Tendsto (fun n ↦ (μ j).real (⋃ i, f (i + n))) atTop (𝓝 0) := by
        have h2 : Tendsto (fun n ↦ μ j (⋃ i, f (i + n))) atTop (𝓝 0) := by
          have h3 : ⋂ n, ⋃ i, f (i + n) = ∅ := by
            rw [eq_empty_iff_forall_notMem]
            intro x hx
            rw [mem_iInter] at hx
            obtain ⟨i, hi⟩ := mem_iUnion.1 (hx 0)
            obtain ⟨k, hk⟩ := mem_iUnion.1 (hx (i + 1))
            exact disjoint_left.1 (hd (show i + 0 ≠ k + (i + 1) by omega)) hi hk
          rw [← measure_empty (μ := μ j), ← h3]
          refine tendsto_measure_iInter_atTop
            (fun n ↦ (MeasurableSet.iUnion fun i ↦ hf _).nullMeasurableSet) (fun n n' hn ↦ ?_)
            ⟨0, measure_ne_top _ _⟩
          refine iUnion_subset fun i ↦ ?_
          exact subset_iUnion_of_subset (i + (n' - n)) (by
            rw [show i + (n' - n) + n = i + n' by omega])
        have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
        exact h4
      obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 hm _ (half_pos hε)
      refine ⟨n₀, fun n hn ↦ ?_⟩
      have h5 := hj2 (⋃ i, f (i + n)) (.iUnion fun i ↦ hf _)
      have h6 := hn₀ n hn
      rw [Real.dist_eq, sub_zero] at h6 ⊢
      rw [abs_le] at h5
      rw [abs_lt] at h6 ⊢
      constructor <;> linarith [h0 _ (MeasurableSet.iUnion fun i ↦ hf (i + n))]
    rw [hasSum_iff_tendsto_nat_of_nonneg fun i ↦ h0 _ (hf i)]
    have h7 := tendsto_const_nhds (x := L (⋃ i, f i)) |>.sub htail
    rw [sub_zero] at h7
    exact h7.congr fun n ↦ by rw [hfin n]; ring
  let Q : Measure X := Measure.ofMeasurable (fun A _ ↦ ENNReal.ofReal (L A))
    (by simp [hempty]) fun f hf hd ↦ by
      have := hsum f hf hd
      rw [← this.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i ↦ h0 _ (hf i)) this.summable]
  have hQ (A : Set X) (hA : MeasurableSet A) : Q A = ENNReal.ofReal (L A) :=
    Measure.ofMeasurable_apply A hA
  have huniv : L univ = 1 := by
    refine tendsto_nhds_unique (hlim univ .univ) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hμ] with j hj
    exact probReal_univ.symm
  refine ⟨Q, ⟨by rw [hQ _ .univ, huniv, ENNReal.ofReal_one]⟩, fun A hA ↦ ?_⟩
  rw [measureReal_def, hQ A hA, ENNReal.toReal_ofReal (h0 A hA)]

/-- Uniform setwise convergence of probability measures is convergence in total variation. -/
theorem tendsto_etvDist_of_uniform {μ : ℕ → Measure X} (hμ : ∀ᶠ j in atTop, IsProbabilityMeasure (μ j))
    {Q : Measure X} [IsProbabilityMeasure Q] {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ᶠ j in atTop, ∀ A, MeasurableSet A → |(μ j).real A - Q.real A| ≤ δ j) :
    Tendsto (fun j ↦ etvDist (μ j) Q) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j ↦ 2 * ENNReal.ofReal (δ j)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.tendsto_ofReal hδ) (Or.inr ENNReal.ofNat_ne_top)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hμ, h] with j hj hA
  rw [etvDist_le_two_mul_iff (by simp)]
  intro A hAm
  have h2 := (abs_le.1 (hA A hAm)).2
  have h3 : (μ j).real A ≤ Q.real A + δ j := by linarith
  have h4 := ENNReal.ofReal_le_ofReal h3
  rw [ofReal_measureReal] at h4
  refine h4.trans (ENNReal.ofReal_add_le.trans ?_)
  rw [ofReal_measureReal]

end AKMW.Processes

end
