module

public import AKMW.Lib.Processes.Mobius
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Extensions of ordered choices (paper 1659-1661)

Given an ordered choice of `k` points of a finite set `T` and `m` remaining points of `T`, the
alternating sum over the ordered extensions by `l` points, weighted by `(-1)^l / l!`, is
`∑_l (-1)^l (m choose l) = 1_{m = 0}`.
-/

open Finset

public section

namespace AKMW.Processes

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- An ordered choice of `k` points of `T` has `(|T| - k)_l` ordered extensions by `l` points. -/
theorem sum_embedding_extend (T : Finset α) (k l : ℕ) (Φ : (Fin k ↪ α) → ℝ) :
    ∑ g : Fin (k + l) ↪ α,
        (if ∀ i, g i ∈ T then Φ ((Fin.castAddEmb l).trans g) else 0) =
      ((T.card - k).descFactorial l : ℝ) *
        ∑ e : Fin k ↪ α, if ∀ i, e i ∈ T then Φ e else 0 := by
  classical
  let E : (Fin (k + l) ↪ α) ≃ Σ f : Fin k ↪ α, Fin l ↪ ↥(Set.range f)ᶜ :=
    (Equiv.embeddingCongr finSumFinEquiv.symm (Equiv.refl α)).trans
      Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted
  have h1 : ∑ g : Fin (k + l) ↪ α,
      (if ∀ i, g i ∈ T then Φ ((Fin.castAddEmb l).trans g) else 0) =
      ∑ p : Σ f : Fin k ↪ α, Fin l ↪ ↥(Set.range f)ᶜ,
        if (∀ i, p.1 i ∈ T) ∧ ∀ j, (p.2 j : α) ∈ T then Φ p.1 else 0 := by
    refine Fintype.sum_equiv E _ _ fun g ↦ ?_
    have h2 : (E g).1 = (Fin.castAddEmb l).trans g := by
      ext i; rfl
    have h3 (j : Fin l) : ((E g).2 j : α) = g (Fin.natAdd k j) := rfl
    have h4 : (∀ i, g i ∈ T) ↔ (∀ i, (E g).1 i ∈ T) ∧ ∀ j, ((E g).2 j : α) ∈ T := by
      have h2' (i : Fin k) : (E g).1 i = g (Fin.castAdd l i) := rfl
      simp only [h2', h3, Fin.forall_fin_add]
    simp only [h4, h2]
  rw [h1, Fintype.sum_sigma, mul_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases he : ∀ i, e i ∈ T
  · simp only [he, implies_true, true_and, ite_true]
    set T' : Finset ↥(Set.range e)ᶜ := univ.filter fun a ↦ (a : α) ∈ T with hT'
    have h5 := sum_embedding_eq l T' fun _ ↦ Φ e
    simp only [hT', mem_filter, mem_univ, true_and] at h5
    have hcard : T'.card = T.card - k := by
      have h6 : T'.map (Function.Embedding.subtype _) = T \ univ.map e := by
        ext a
        simp only [hT', mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype,
          mem_sdiff]
        constructor
        · rintro ⟨b, hb, rfl⟩
          exact ⟨hb, fun ⟨i, hi⟩ ↦ b.2 ⟨i, hi⟩⟩
        · rintro ⟨ha, hn⟩
          exact ⟨⟨a, fun ⟨i, hi⟩ ↦ hn ⟨i, hi⟩⟩, ha, rfl⟩
      rw [← card_map (Function.Embedding.subtype _), h6, card_sdiff_of_subset, card_map, card_univ,
        Fintype.card_fin]
      intro a ha
      obtain ⟨i, -, rfl⟩ := mem_map.1 ha
      exact he i
    rw [h5, sum_const, card_powersetCard, hcard, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    rw [nsmul_eq_mul]; ring
  · simp [he]

/-- `∑_l (-1)^l / l! (m)_l = 1_{m = 0}`. -/
theorem sum_alternating_descFactorial {m N : ℕ} (hm : m ≤ N) :
    ∑ l ∈ range (N + 1), (-1 : ℝ) ^ l / l.factorial * (m.descFactorial l : ℝ) =
      if m = 0 then 1 else 0 := by
  have h1 (l : ℕ) : (-1 : ℝ) ^ l / l.factorial * (m.descFactorial l : ℝ) =
      (-1) ^ l * (m.choose l : ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    field_simp
  simp_rw [h1]
  have h2 := congrArg (fun a : ℤ ↦ (a : ℝ)) (Int.alternating_sum_range_choose (n := m))
  push_cast at h2
  rw [← h2]
  symm
  refine sum_subset (range_subset_range.2 (by omega)) fun l _ hl ↦ ?_
  rw [Nat.choose_eq_zero_of_lt (by simpa using hl)]
  simp

/-- The alternating sum over the ordered extensions selects the sets `T` with exactly `k`
points. -/
theorem sum_alternating_extend (T : Finset α) (k : ℕ) (Φ : (Fin k ↪ α) → ℝ) :
    ∑ l ∈ range (Fintype.card α + 1), (-1 : ℝ) ^ l / l.factorial * ∑ g : Fin (k + l) ↪ α,
        (if ∀ i, g i ∈ T then Φ ((Fin.castAddEmb l).trans g) else 0) =
      if T.card = k then ∑ e : Fin k ↪ α, (if ∀ i, e i ∈ T then Φ e else 0) else 0 := by
  simp_rw [sum_embedding_extend, ← mul_assoc]
  rw [← sum_mul, sum_alternating_descFactorial ((Nat.sub_le _ _).trans (card_le_univ T))]
  by_cases h : T.card = k
  · simp [h]
  · rw [ite_eq_right h]
    by_cases h' : T.card - k = 0
    · have h2 : ∑ e : Fin k ↪ α, (if ∀ i, e i ∈ T then Φ e else 0) = 0 := by
        refine sum_eq_zero fun e _ ↦ ite_eq_right fun he ↦ h ?_
        have h3 : (univ.map e).card ≤ T.card := card_le_card fun a ha ↦ by
          obtain ⟨i, -, rfl⟩ := mem_map.1 ha
          exact he i
        rw [card_map, card_univ, Fintype.card_fin] at h3
        omega
      rw [h2, mul_zero]
    · rw [ite_eq_right h', zero_mul]

end AKMW.Processes

end
