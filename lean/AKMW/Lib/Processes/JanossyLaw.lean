module

public import AKMW.Lib.Processes.Janossy
public import AKMW.Lib.Processes.JanossyCount
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Janossy densities of finite configurations (paper 1650-1661)

For the law of a finite configuration with correlation densities `ρ`, the alternating series
`janossy ρ E k` is the density of the ordered `k`-tuples of distinct points of the configuration on
the event that there are exactly `k` points in `E`. It is nonnegative almost everywhere, and its
integral over `E^k` is `k!` times the probability of exactly `k` points in `E`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

public section

namespace AKMW.Processes

open TauCeti

variable {P : Measure (PointMeasure ℂ)} {ρ : ∀ k : ℕ, (Fin k → ℂ) → ℝ} {E : Set ℂ} {C : ℝ}

open Classical in
/-- Source 1650-1661: `janossy ρ E k` is the density of the ordered `k`-tuples of distinct points
in `E`, on the event that exactly `k` points of the configuration lie in `E`. -/
theorem HasDensities.exists_janossy (h : HasDensities P ρ) (hE : MeasurableSet E)
    [IsFiniteMeasure (area.restrict E)] (hb : WindowBound ρ E C) :
    ∃ (N : ℕ) (G : Measure (Fin N → ℂ)), IsProbabilityMeasure G ∧ P = G.map PointMeasure.ofTuple ∧
      ∀ (k : ℕ) (F : (Fin k → ℂ) → ℝ), Measurable F → (∃ B, ∀ z, |F z| ≤ B) →
        ∫ z, F z * janossy ρ E k z ∂windowMeasure E k =
          ∫ x, (if (Finset.univ.filter fun i ↦ x i ∈ E).card = k then
            ∑ e : Fin k ↪ Fin N, (if ∀ i, x (e i) ∈ E then F (x ∘ e) else 0) else 0) ∂G := by
  obtain ⟨N, G, hG, hPG, hF⟩ := h.exists_law
  refine ⟨N, G, hG, hPG, fun k F hFm ⟨B, hB⟩ ↦ ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hEm (m : ℕ) : MeasurableSet (univ.pi fun _ : Fin m ↦ E) := MeasurableSet.univ_pi fun _ ↦ hE
  have hma {m : ℕ} (e : Fin m ↪ Fin N) : Measurable fun x : Fin N → ℂ ↦ x ∘ e :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (e i)
  set Φ : ∀ l : ℕ, (Fin (k + l) → ℂ) → ℝ := fun l ↦
    (univ.pi fun _ ↦ E).indicator fun y ↦ F fun i ↦ y (Fin.castAdd l i) with hΦ
  have hΦm (l : ℕ) : Measurable (Φ l) :=
    (hFm.comp (Measurable.of_eval fun i ↦ measurable_pi_apply _)).indicator (hEm _)
  have hΦb (l : ℕ) (y : Fin (k + l) → ℂ) : |Φ l y| ≤ B := by
    by_cases hy : y ∈ univ.pi fun _ ↦ E
    · rw [hΦ]; beta_reduce; rw [indicator_of_mem hy]; exact hB _
    · rw [hΦ]; beta_reduce; rw [indicator_of_notMem hy, abs_zero]; exact hB0
  -- the terms of the series as expectations
  have hterm (l : ℕ) : (-1 : ℝ) ^ l / l.factorial * ∫ y, ρ (k + l) y *
      F (fun i ↦ y (Fin.castAdd l i)) ∂windowMeasure E (k + l) =
      (-1) ^ l / l.factorial * ∫ x, ∑ g : Fin (k + l) ↪ Fin N, Φ l (x ∘ g) ∂G := by
    congr 1
    rw [integral_sum_embedding (h.measurable _) (h.nonneg _) (hF _) (hΦm l) (hΦb l),
      ← restrict_pi_eq, ← integral_indicator (hEm _)]
    congr 1
    funext y
    by_cases hy : y ∈ univ.pi fun _ ↦ E <;> simp [hΦ, hy]
  have hzero (l : ℕ) (hl : l ∉ Finset.range (N + 1)) : (-1 : ℝ) ^ l / l.factorial *
      ∫ y, ρ (k + l) y * F (fun i ↦ y (Fin.castAdd l i)) ∂windowMeasure E (k + l) = 0 := by
    have : IsEmpty (Fin (k + l) ↪ Fin N) := Function.Embedding.isEmpty_of_card_lt (by
      rw [Finset.mem_range, not_lt] at hl
      simp only [Fintype.card_fin]; omega)
    rw [hterm]
    simp
  have h1 := (hb.hasSum_integral_mul_janossy k hFm hB).unique (hasSum_sum_of_ne_finset_zero hzero)
  rw [h1]
  simp_rw [hterm, ← integral_const_mul]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have h2 := sum_alternating_extend (Finset.univ.filter fun i ↦ x i ∈ E) k
      fun e ↦ F (x ∘ e)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.card_fin] at h2
    beta_reduce
    rw [← h2]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp only [hΦ, indicator, mem_univ_pi, Function.comp_apply]
    rfl
  · refine fun l _ ↦ (integrable_finsetSum _ fun g _ ↦ ?_).const_mul _
    exact Integrable.of_bound ((hΦm l).comp (hma g)).aestronglyMeasurable B
      (ae_of_all _ fun x ↦ hΦb l _)

/-- The Janossy densities determine the law of the configuration in `E` with exactly `k` points
there. -/
theorem HasDensities.integral_indicator_mul_janossy (h : HasDensities P ρ) (hE : MeasurableSet E)
    [IsFiniteMeasure (area.restrict E)] (hb : WindowBound ρ E C) (k : ℕ)
    {A : Set (PointMeasure ℂ)} (hA : MeasurableSet A) :
    ∫ z, A.indicator (fun _ ↦ (1 : ℝ)) (cfg z Finset.univ) * janossy ρ E k z ∂windowMeasure E k =
      k.factorial * P.real {ξ | ξ.count E = k ∧ ξ.restrict E ∈ A} := by
  classical
  obtain ⟨N, G, hG, rfl, hj⟩ := h.exists_janossy hE hb
  have hr := PointMeasure.measurable_restrict hE
  have hcount : MeasurableSet {ξ : PointMeasure ℂ | ξ.count E = k} :=
    (PointMeasure.measurable_count hE) (measurableSet_singleton _)
  have hS : MeasurableSet {ξ : PointMeasure ℂ | ξ.count E = k ∧ ξ.restrict E ∈ A} :=
    hcount.inter (hr hA)
  rw [hj k (fun z ↦ A.indicator (fun _ ↦ (1 : ℝ)) (cfg z Finset.univ))
      ((measurable_const.indicator hA).comp (measurable_cfg _)) ⟨1, fun z ↦ by
      by_cases hz : cfg z Finset.univ ∈ A <;> simp [hz]⟩,
    map_measureReal_apply PointMeasure.measurable_ofTuple hS, ← integral_indicator_one
      (PointMeasure.measurable_ofTuple hS), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  beta_reduce
  set T := Finset.univ.filter fun i ↦ x i ∈ E with hT
  have h1 : ((PointMeasure.ofTuple x).count E = k) ↔ T.card = k := by
    rw [PointMeasure.count_ofTuple x hE]
    exact Nat.cast_inj
  have h2 := restrict_ofTuple x hE
  by_cases hk : T.card = k
  · have h3 := sum_embedding_eq k T fun S ↦ A.indicator (fun _ ↦ (1 : ℝ)) (cfg x S)
    have h4 : T.powersetCard k = {T} := by rw [← hk, Finset.powersetCard_self]
    simp only [cfg_map, h4, Finset.sum_singleton] at h3
    rw [ite_eq_left hk]
    have h5 : ∀ e : Fin k ↪ Fin N, (∀ i, x (e i) ∈ E) ↔ ∀ i, e i ∈ T := fun e ↦ by simp [hT]
    simp only [h5]
    rw [h3]
    congr 1
    by_cases hx : cfg x T ∈ A
    · rw [indicator_of_mem hx, indicator_of_mem]
      · rfl
      · refine ⟨h1.2 hk, ?_⟩
        rw [h2]; exact hx
    · rw [indicator_of_notMem hx, indicator_of_notMem]
      rintro ⟨-, h6⟩
      rw [h2] at h6
      exact hx h6
  · rw [ite_eq_right hk, indicator_of_notMem, mul_zero]
    exact fun h6 ↦ hk (h1.1 h6.1)

/-- Source 1651-1652, normalization: the integral of `janossy ρ E k` over `E^k` is
`k! P(exactly k points in E)`. -/
theorem HasDensities.integral_janossy (h : HasDensities P ρ) (hE : MeasurableSet E)
    [IsFiniteMeasure (area.restrict E)] (hb : WindowBound ρ E C) (k : ℕ) :
    ∫ z, janossy ρ E k z ∂windowMeasure E k = k.factorial * P.real {ξ | ξ.count E = k} := by
  simpa using h.integral_indicator_mul_janossy hE hb k MeasurableSet.univ

/-- The Janossy densities of a finite configuration are nonnegative almost everywhere. -/
theorem HasDensities.janossy_nonneg (h : HasDensities P ρ) (hE : MeasurableSet E)
    [IsFiniteMeasure (area.restrict E)] (hb : WindowBound ρ E C) (k : ℕ) :
    ∀ᵐ z ∂windowMeasure E k, 0 ≤ janossy ρ E k z := by
  classical
  obtain ⟨N, G, hG, -, hj⟩ := h.exists_janossy hE hb
  refine ae_nonneg_of_forall_setIntegral_nonneg (hb.integrable_janossy k) fun s hs _ ↦ ?_
  have h1 := hj k (s.indicator fun _ ↦ (1 : ℝ)) (measurable_const.indicator hs) ⟨1, fun z ↦ by
    by_cases hz : z ∈ s <;> simp [hz]⟩
  have h2 : ∫ z in s, janossy ρ E k z ∂windowMeasure E k =
      ∫ z, s.indicator (fun _ ↦ (1 : ℝ)) z * janossy ρ E k z ∂windowMeasure E k := by
    rw [← integral_indicator hs]
    congr 1
    funext z
    by_cases hz : z ∈ s <;> simp [hz]
  rw [h2, h1]
  refine integral_nonneg fun x ↦ ?_
  beta_reduce
  split_ifs
  · refine Finset.sum_nonneg fun e _ ↦ ?_
    split_ifs
    · exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
    · exact le_rfl
  · exact le_rfl

end AKMW.Processes

end
