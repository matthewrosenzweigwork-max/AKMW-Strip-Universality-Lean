module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import TauCeti.Data.Fintype.Card.Embedding

/-!
# Functions of finite sets as sums over embeddings

A function `g` of finite sets is recovered from its Möbius transform
`mob g S = ∑_{R ⊆ S} (-1)^{|S \ R|} g(R)`, and sums over the `m`-subsets of a set are sums over
embeddings of `Fin m`, divided by `m!`.
-/

open Finset

@[expose] public noncomputable section

namespace AKMW.Processes

variable {α : Type*} [DecidableEq α]

/-- The Möbius transform of a function of finite sets. -/
def mob (g : Finset α → ℝ) (S : Finset α) : ℝ :=
  ∑ R ∈ S.powerset, (-1) ^ (S.card - R.card) * g R

theorem mob_insert (g : Finset α → ℝ) {a : α} {S : Finset α} (ha : a ∉ S) :
    mob g (insert a S) = mob (fun R ↦ g (insert a R) - g R) S := by
  unfold mob
  rw [sum_powerset_insert ha, ← sum_add_distrib]
  refine sum_congr rfl fun R hR ↦ ?_
  have hRS := mem_powerset.1 hR
  have h1 : R.card ≤ S.card := card_le_card hRS
  rw [card_insert_of_notMem ha, card_insert_of_notMem fun h ↦ ha (hRS h),
    show S.card + 1 - R.card = S.card - R.card + 1 by omega,
    show S.card + 1 - (R.card + 1) = S.card - R.card by omega, pow_succ]
  ring

/-- Möbius inversion on finite sets. -/
theorem sum_mob (g : Finset α → ℝ) (T : Finset α) : ∑ S ∈ T.powerset, mob g S = g T := by
  induction T using Finset.induction_on generalizing g with
  | empty => simp [mob]
  | insert a T ha ih =>
    rw [sum_powerset_insert ha, ih g]
    have h : ∑ S ∈ T.powerset, mob g (insert a S) =
        ∑ S ∈ T.powerset, mob (fun R ↦ g (insert a R) - g R) S :=
      sum_congr rfl fun S hS ↦ mob_insert g fun h ↦ ha (mem_powerset.1 hS h)
    rw [h, ih]
    ring

omit [DecidableEq α] in
/-- The transform of a function with values in `[0, 1]` is at most `2^m`. -/
theorem abs_mob_le {g : Finset α → ℝ} (hg : ∀ R, |g R| ≤ 1) (S : Finset α) :
    |mob g S| ≤ 2 ^ S.card := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _R ∈ S.powerset, (1 : ℝ) := sum_le_sum fun R _ ↦ by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hg R
    _ = 2 ^ S.card := by simp

omit [DecidableEq α] in
/-- The transform commutes with relabelling along an embedding. -/
theorem mob_map {β : Type*} [DecidableEq β] (g : Finset α → ℝ) (e : β ↪ α) (S : Finset β) :
    mob g (S.map e) = mob (fun R ↦ g (R.map e)) S := by
  unfold mob
  symm
  refine sum_nbij (fun R ↦ R.map e) (fun R hR ↦ ?_) (fun R _ R' _ h ↦ map_injective e h)
    (fun R hR ↦ ?_) fun R _ ↦ by simp
  · exact mem_powerset.2 (map_subset_map.2 (mem_powerset.1 hR))
  · obtain ⟨R', hR', rfl⟩ := subset_map_iff.1 (mem_powerset.1 hR)
    exact ⟨R', mem_powerset.2 hR', rfl⟩

/-- Sums over the `m`-subsets of `T` as sums over embeddings with values in `T`. -/
theorem sum_embedding_eq [Fintype α] (m : ℕ) (T : Finset α) (H : Finset α → ℝ) :
    ∑ e : Fin m ↪ α, (if ∀ i, e i ∈ T then H (univ.map e) else 0) =
      m.factorial * ∑ S ∈ T.powersetCard m, H S := by
  have h1 (e : Fin m ↪ α) : (∀ i, e i ∈ T) ↔ univ.map e ∈ T.powersetCard m := by
    rw [mem_powersetCard, card_map, card_univ, Fintype.card_fin]
    constructor
    · refine fun h ↦ ⟨fun a ha ↦ ?_, rfl⟩
      obtain ⟨i, -, rfl⟩ := mem_map.1 ha
      exact h i
    · exact fun h i ↦ h.1 (mem_map_of_mem e (mem_univ i))
  simp_rw [h1]
  rw [← sum_filter, ← sum_fiberwise_of_maps_to (t := T.powersetCard m)
    (g := fun e : Fin m ↪ α ↦ univ.map e) fun e he ↦ (mem_filter.1 he).2, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  have hc : #{e ∈ ({e : Fin m ↪ α | univ.map e ∈ T.powersetCard m} : Finset (Fin m ↪ α)) |
      univ.map e = S} = m.factorial := by
    have h2 := TauCeti.natCard_embedding_map_univ_eq_factorial (α := Fin m) (t := S)
      (by rw [(mem_powersetCard.1 hS).2, Fintype.card_fin])
    rw [Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_subtype] at h2
    rw [← h2, filter_filter]
    congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    exact hS
  rw [← hc, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun e he ↦ by rw [(mem_filter.1 he).2]

/-- A function of the finite set `T` as a sum over embeddings with values in `T`. -/
theorem eq_sum_embedding [Fintype α] (g : Finset α → ℝ) (T : Finset α) :
    g T = ∑ m ∈ range (Fintype.card α + 1), (m.factorial : ℝ)⁻¹ *
      ∑ e : Fin m ↪ α, (if ∀ i, e i ∈ T then mob (fun R ↦ g (R.map e)) univ else 0) := by
  have h1 (m : ℕ) : (m.factorial : ℝ)⁻¹ *
      ∑ e : Fin m ↪ α, (if ∀ i, e i ∈ T then mob (fun R ↦ g (R.map e)) univ else 0) =
      ∑ S ∈ T.powersetCard m, mob g S := by
    simp_rw [← mob_map]
    rw [sum_embedding_eq m T (mob g), inv_mul_cancel_left₀ (by positivity)]
  simp_rw [h1]
  rw [← sum_mob g T, sum_powerset]
  refine sum_subset (range_subset_range.2 (by simpa using card_le_univ T)) fun m _ hm ↦ ?_
  rw [powersetCard_eq_empty.2 (by simpa using hm), sum_empty]

end AKMW.Processes

end
